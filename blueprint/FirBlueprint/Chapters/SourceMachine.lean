import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import Fir.LeanIR.PassCorrectness

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The source machine" =>
%%%
tag := "source-machine"
%%%

Lean's compiler represents a function near the end of compilation in
*Lean Compiler Normal Form* (LCNF). In the final impure phase, allocation,
reference counting and calls are explicit. FIR interprets a captured program
in this representation using an explicit stack. The specification below
explains that interpreter; connecting the capture to the original Lean
program is a separate adequacy question.

A call illustrates why we need more than a local environment. The callee can
allocate or change the external world while the caller is suspended. Returning
must restore the caller's bindings and continuation while keeping those runtime
changes. The machine separates these two kinds of state.

# Values, heaps and configurations
%%%
tag := "machine-domains"
%%%

:::definition "machine_semantic_domains" (autoDeps := false)
Let $`p` be a final impure program, $`r` a source runtime, $`E` a local
environment, $`J` the active join declarations and $`F_s` the source frame
stack. The environment maps free-variable identifiers to source values; it is
a shadowing association list whose lookup compares their name projections.

Source values include object references, scalar values, 64-bit USize
values, erased values and reuse tokens. An object reference is either a tagged
payload or a heap location. A reuse token contains an optional location; it is
not an ordinary object reference. Tagged source references are semantic values,
not the target machine's encoded words. Canonical literal and boxing helpers use $`2^{63}-1` as their tagging
threshold; raw tagged values still require representation invariants. The
concrete Wasm32 representation has its own bounds.

The runtime records a heap, the next allocation location, cached global values,
an external world and an ordered event trace. A heap cell has an object,
reference count, persistence flag and liveness flag. Objects include
constructors, closures, boxed values, strings, natural numbers, integers,
byte arrays, Arrays and opaque values. An Array contains its live elements and
capacity; the datatype alone does not enforce that capacity bounds its size.
Only the live elements contribute owned references, not unused capacity.

These are the current {name Fir.LeanIR.Impure.Value}`Value`, {name Fir.LeanIR.Impure.HeapObject}`HeapObject`, {name Fir.LeanIR.Impure.HeapCell}`HeapCell` and {name Fir.LeanIR.Impure.RuntimeState}`RuntimeState`
definitions in `Fir.LeanIR.Impure`. In particular, UInt64 and USize boxing uses
a heap box; a heap-boxed unbox returns the stored value rather than generally
checking it against the requested kind.

The program type is {name Fir.LeanIR.ImpureProgram}`ImpureProgram`;
{name Fir.LeanIR.Impure.Env}`Env` and {name Fir.LeanIR.Impure.JoinEnv}`JoinEnv`
are the local and join environments.
:::

Code $`e` is a sequence of instructions and continuations. A let binds the
result of a value operation or call; a local join declaration defines a jump
target; a jump transfers to it with arguments; a case selects a continuation.
Mutation and ownership instructions then continue, while return yields a
value and unreachable faults. These forms are described below at their
execution rules, rather than treated as implicit metalevel function calls.

:::definition "machine_control_modes" (uses := "machine_semantic_domains") (autoDeps := false)
Control $`\gamma` records the action being performed:

$$`\begin{aligned}
\gamma ::= {}&\mathsf{code}(e)\mid\mathsf{yielded}(v)\mid\\
&\mathsf{invokeName}(f,\bar v)\mid\mathsf{invokeValue}(v,\bar u).
\end{aligned}`

Here $`e` is code, $`f` a declaration name and $`v,\bar v,\bar u` source
values. Named invocation and value invocation are separate because partial
application and closure dispatch are operations of the machine itself.

The four modes are the constructors of {name Fir.LeanIR.Impure.Control}`Control`.
:::

:::definition "machine_frame_forms" (uses := "machine_control_modes") (autoDeps := false)
Let $`x` be a free-variable identifier and $`e` a continuation. A frame
records work to do when a value is yielded:

$$`F ::= \mathsf{bind}(x,e,E,J)\mid\mathsf{apply}(\bar v)\mid\mathsf{cache}(f).`

A bind frame saves the caller's destination, continuation, local environment
and joins. An apply frame holds excess arguments from an oversaturated call.
A cache frame asks the runtime to publish a returned nullary value as a global.
These are the three constructors of {name Fir.LeanIR.Impure.Frame}`Frame`.
:::

:::definition "machine_configuration_tuple" (uses := "machine_control_modes, machine_frame_forms") (autoDeps := false)
A machine state is the tuple

$$`\sigma=\langle p,\gamma,E,J,F_s,r\rangle.`

The state contains a program field, held fixed by the transitions described
here. The local environment, joins and frames describe the
current control context. The runtime holds effects that survive a return.
Restoring a caller never rolls the runtime back to its earlier snapshot.
{name Fir.LeanIR.Impure.MachineState}`MachineState` makes this separation explicit.
:::

# Calls and returns
%%%
tag := "source-calls-and-returns"
%%%

:::definition "machine_core_result" (uses := "machine_configuration_tuple") (autoDeps := false)
The deterministic function {name Fir.LeanIR.Impure.coreStep}`coreStep` inspects a state and produces one of

$$`\mathsf{next}(\sigma')\quad\mid\quad
\mathsf{external}(\mathrm{req},\sigma_w)\quad\mid\quad\mathsf{done}(o).`

An internal successor completes a transition. An external classification
exposes a request and a waiting state; the environment still has to answer it.
A terminal classification produces an observation. The result type is
{name Fir.LeanIR.Impure.CoreResult}`CoreResult`. Totality of this
classification does not imply that every external request has an admissible
response.
:::

:::definition "let_action_classification" (uses := "machine_core_result") (autoDeps := false)
On success, for a let declaration $`d`, {name Fir.LeanIR.Impure.evalLetValue}`evalLetValue` returns either an immediate value,
a named invocation or a value invocation, together with the updated runtime.
Literal evaluation and partial application may allocate.
These updates belong to let-value evaluation; closure consumption occurs
later, before named-declaration entry.

The three choices are represented by {name Fir.LeanIR.Impure.LetAction}`LetAction`.
:::

:::definition "let_transition_rules" (uses := "let_action_classification, machine_frame_forms") (autoDeps := false)
Suppose $`\sigma` has control $`\mathsf{code}(\mathsf{let}\ d\ e)` and
let $`x=d.\mathsf{fvarId}`. If evaluation yields $`v` and runtime $`r'`,
the next state continues with $`e`, environment $`E[x\mapsto v]` and $`r'`.
If it requests a call, the machine saves $`\mathsf{bind}(x,e,E,J)` on
$`F_s` and switches to that invocation with $`r'`.

The control premise and the destination identity matter: these are rules for
this let occurrence, not for an arbitrary state with a convenient binder.
The continuation receives the eventual call result through the saved frame.
Lookup or helper failure during let evaluation produces a terminal fault
observation at the current state, rather than a successor.
:::

:::definition "let_value_constructor_coverage" (uses := "let_action_classification") (autoDeps := false)
The impure let dispatcher covers literals and erased values, function and
constructor values, projections, full and partial applications, reset/reuse,
boxing/unboxing and sharing tests. The impure phase index excludes impossible
pure forms. Each clause delegates its value or heap operation to the relevant
runtime helper; describing the dispatcher is not an independent proof of
those helpers' safety or adequacy.
:::

:::definition "named_call_arity_split" (uses := "machine_frame_forms, let_action_classification") (autoDeps := false)
Invocation compares $`n` supplied arguments with $`m` declaration
parameters. If $`n<m`, it constructs a closure. If $`n\ge m`, it consumes
the first $`m` arguments, binds parameters and runs the body or exposes an
external request; any excess arguments are saved in an apply frame. Declaration lookup and parameter-binding errors
are source faults. Entering the callee installs a fresh parameter environment
and clears the active joins; its call frames and context are installed before
an external request is exposed. A proof about calls must account for the arity split rather
than treating every invocation as an exact call.

{name Fir.LeanIR.Impure.invokeDecl}`invokeDecl` implements this split.
:::

:::definition "nullary_cache_semantics" (uses := "named_call_arity_split") (autoDeps := false)
When no arguments are supplied, named invocation consults the runtime globals
before declaration lookup. A cache frame is added only when both the supplied
arguments and the declaration's parameters are empty. On return, the cache frame calls `setGlobal`, which performs the persistence
traversal and installs the returned value in the global table. A whole-graph
persistence guarantee requires the relevant runtime invariant; the raw
traversal skips missing, dead or already-persistent cells.
An oversaturated invocation of a declaration taking no parameters is therefore
a distinct path, not an automatic cache initializer. This cache behavior
also applies to syntactically nullary external declarations: the publication
frame is installed before the internal/external classification.

Cache identity, recursive initialization, faults and reuse across different
programs require additional reasoning about the intended admissible executions.

{name Fir.LeanIR.Impure.RuntimeState.setGlobal}`setGlobal` installs the published value.
:::

:::definition "closure_application_semantics" (uses := "named_call_arity_split") (autoDeps := false)
Value invocation checks for a closure, consumes or retains its captured values,
then invokes the stored declaration with captures followed by new arguments.
The executable path does not use the closure's stored arity field to choose the
arity split. Nonobject values, nonclosures, dead cells and ownership failures produce
faults rather than a call. Sharing, capture liveness, declaration identity and the meaning of
that metadata belong to the closure invariant, not to an implicit promise of
the dispatcher.

{name Fir.LeanIR.Impure.invokeClosure}`invokeClosure` uses
{name Fir.LeanIR.Impure.takeClosureApplication}`takeClosureApplication`
before declaration invocation.
:::

:::definition "machine_yield_rules" (uses := "machine_frame_forms, nullary_cache_semantics") (autoDeps := false)
A yielded value is handled by the head of $`F_s`. An empty stack returns an observation of that yielded value;
a bind frame restores its saved $`E,J`, binds the result and resumes its
continuation; an apply frame invokes the yielded value on excess arguments;
a cache frame publishes it before yielding to the remaining frames.

For example, with control $`\mathsf{yielded}(v)` and
$`F_s=\mathsf{bind}(x,e,E_0,J_0)::F_0`, the successor is

$$`\langle p,\mathsf{code}(e),E_0[x\mapsto v],J_0,F_0,r\rangle.`

The unchanged $`r` is the runtime at return, including callee effects, not the
runtime that existed when the frame was saved.
:::

# Local control and runtime operations
%%%
tag := "source-local-control"
%%%

:::definition "join_point_execution" (uses := "machine_configuration_tuple") (autoDeps := false)
Entering a join declaration extends $`J`. A jump looks up the join by name,
evaluates the supplied arguments, checks exact parameter arity, overlays the
parameters on the current $`E`, retains $`J`, and enters its
body without pushing a call frame. The implementation does not reconstruct a
lexically captured environment. Argument-evaluation, lookup and arity failures
produce faults. Name hygiene and admissibility must justify
any lexical account of this behavior.

The lookup and overlay are {name Fir.LeanIR.Impure.findJoinPoint?}`findJoinPoint?`
and {name Fir.LeanIR.Impure.bindParamsOver}`bindParamsOver`.
:::

:::definition "case_selection_policy" (uses := "machine_configuration_tuple") (autoDeps := false)
Case selection first searches for the first matching constructor alternative. If none
matches, it chooses the first default alternative. This two-pass policy makes
constructor matches take precedence over a default that appears earlier in
the list. If neither match nor default exists, selection faults with
`invalidCases`. Binder alignment and constructor-shape facts are separate premises
of a compiler-correctness argument.

{name Fir.LeanIR.Impure.chooseAlt}`chooseAlt` combines
{name Fir.LeanIR.Impure.findCtorAlt}`findCtorAlt` with
{name Fir.LeanIR.Impure.findDefaultAlt}`findDefaultAlt`.
:::

:::definition "return_and_unreachable" (uses := "machine_yield_rules") (autoDeps := false)
A return instruction resolves its value and changes control to yielded; the
next inspection handles the saved frame or terminates. Unreachable produces a
terminal fault. Hence the return instruction and final observation are separate
administrative inspections.
:::

:::definition "runtime_operation_coverage" (uses := "machine_semantic_domains") (autoDeps := false)
Object/scalar updates, tag changes, reference-count increments and decrements,
and deletion call runtime helpers, thread the resulting runtime and resume
their continuation on success.
The current heap operations and their faults are part of the executable model.
To prove compiler adequacy one must also show that compiler-produced uses
satisfy the helpers' representation, ownership and liveness requirements.
:::

:::definition "persistent_rc_erasure" (uses := "runtime_operation_coverage") (autoDeps := false)
A persistent reference-count instruction skips both the ordinary lookup and
its increment or decrement operation. This is an explicit semantic clause.
Even an unknown operand cannot cause a lookup fault in this erased branch.
Its agreement with generated code depends on the persistence facts at that
occurrence, rather than on a general assertion that reference counting is
unobservable.
:::
