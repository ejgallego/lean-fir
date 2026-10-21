import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import Fir.LeanIR.PassCorrectness
import Fir.LeanIR.InterpreterExamples

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "The source machine" =>
%%%
tag := "source-machine"
%%%

Before comparing a program with its compiled Wasm, we need to say how that
program runs. This chapter fixes the source behavior using FIR's interpreter
for captured final impure LCNF. Allocation, reference counting and calls are
explicit at this compiler stage. Relating the captured program to the behavior
of the original Lean program requires a separate proof. The function
{name Fir.LeanIR.Impure.coreStep}`coreStep` inspects the current state to
decide what happens next.

A small existing example makes the need for that state concrete.
{name Fir.LeanIR.InterpreterExamples.directCallCode}`directCallCode` binds the
number 11, calls an identity function and returns the call's result. Its
{name Fir.LeanIR.InterpreterExamples.idDecl}`idDecl` declaration returns its
parameter. A readable rendering of these named source fixtures is:

```
id(x):
  return x

main:
  let x := 11
  let r := id(x)
  return r
```

Here `r` names the caller's result variable. While `id` runs, the interpreter
must remember where to put its result and which part of the caller to execute
afterwards.

More generally, a callee can allocate or change the external world while the
caller is suspended. Returning must restore the caller's bindings and
continuation while keeping those runtime changes. We first introduce the
state that separates these responsibilities, then follow the small call
through it before giving the general rules.

# Values, heaps and configurations
%%%
tag := "machine-domains"
%%%

A configuration records both the work still to do and the state produced so
far. The current action, local variables, join targets and saved caller frames
describe that work. The runtime holds the heap, cached global values, external
world and event trace. A call can install new local bindings without replacing
this runtime; the caller later resumes with the runtime reached by the callee.
The following notation lets each rule state which parts change.

:::definition "source-value-forms" (lean := "Fir.LeanIR.Impure.ObjectRef, Fir.LeanIR.Impure.ScalarValue, Fir.LeanIR.Impure.Value") (autoDeps := false)
A source object reference is either a tagged `UInt64` payload or a natural-number
heap location. A scalar is a `UInt8`, `UInt16`, `UInt32` or `UInt64`, or the exact
32-bit or 64-bit pattern of a floating-point value. A source value is one of:
an object reference, a 64-bit USize value, a scalar, erased, or a reuse token
containing an optional heap location. These are the constructors of
{name Fir.LeanIR.Impure.ObjectRef}`ObjectRef`,
{name Fir.LeanIR.Impure.ScalarValue}`ScalarValue` and
{name Fir.LeanIR.Impure.Value}`Value`. A source tagged value is not yet a
physical Wasm encoding, and a reuse token is not an object reference.
:::

:::definition "source-runtime-model" (uses := "source-value-forms") (lean := "Fir.LeanIR.Impure.ConstructorObject, Fir.LeanIR.Impure.ScalarField, Fir.LeanIR.Impure.HeapObject, Fir.LeanIR.Impure.HeapCell, Fir.LeanIR.Impure.ExternalEvent, Fir.LeanIR.Impure.RuntimeState") (autoDeps := false)
A constructor object has a natural-number tag, object-value and USize arrays,
and a list of scalar fields; each scalar field records width, byte offset and
scalar value. A heap object is a constructor, closure (declaration name, arity
and captured values), typed box, String, natural, integer, byte array, Array
(elements and capacity), or opaque type name. A heap cell adds a reference
count, persistence flag and liveness flag, defaulting to one, false and true.

A heap is a list of location/cell pairs; globals and local environments are
name/value and free-variable/value lists. An external event records a name,
argument array and result. A runtime contains heap, next location, globals,
natural-number world and ordered event array. Its default has empty collections
and zero cursor/world. These records do not themselves enforce heap uniqueness,
Array capacity bounds or cursor validity; those are separate invariants.
:::

:::definition "machine_semantic_domains" (uses := "source-value-forms, source-runtime-model") (autoDeps := false)
Let $`p` be a final impure program, $`r` a source runtime, $`E` a local
environment, $`J` the active join declarations and $`F_s` the source frame
stack. The environment maps free-variable identifiers to source values; it is
a shadowing association list whose lookup compares their name projections.

Names are ranged over by $`f`, free-variable identifiers by $`x`, source
values by $`v,u`, code by $`e`, and runtime faults by $`\phi`. Overbars
denote finite arrays; $`\bar v_1\cdot\bar v_2` is concatenation. The head
of a stack is on the left. A helper result is written $`\mathsf{ok}(a)` or
$`\mathsf{error}(\phi)`. Extension $`E[x\mapsto v]` means the source
operation {name Fir.LeanIR.Impure.bind}`bind`, which conses a binding;
{name Fir.LeanIR.Impure.lookup}`lookup` takes the first matching name.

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

We write $`\gamma` for the current action, or *control*. Its four modes
distinguish executing code, yielding a value and the two forms of invocation.
A *frame* records work to do after a value is yielded. The stack of these
frames is $`F_s`; it belongs to the control context, while the heap and
external effects belong to $`r`.
The definitions following the table make each component precise.

The correspondence between source entities and mathematical notation is:

:::table +header
*
  * Source entity
  * Notation and role
*
  * {name Fir.LeanIR.Impure.MachineState}`MachineState`
  * $`\sigma=\langle p,\gamma,E,J,F_s,r\rangle`
*
  * {name Fir.LeanIR.Impure.Control}`Control`
  * Code, yielded value, named invocation or value invocation
*
  * {name Fir.LeanIR.Impure.Frame}`Frame`
  * Caller binding, pending application or global publication
*
  * {name Fir.LeanIR.Impure.CoreResult}`CoreResult`
  * $`\mathsf{next}(\sigma')`, $`\mathsf{external}(q,\sigma_w)` or $`\mathsf{done}(o)`
*
  * {name Fir.LeanIR.Impure.ExternalSpec}`ExternalSpec`
  * A response relation $`\mathcal E(q,r_w,\chi)`
*
  * {name Fir.LeanIR.Impure.ExternalImpl}`ExternalImpl`
  * An executable operation $`\varepsilon.\mathsf{call}(q,r_w)`
*
  * {name Fir.LeanIR.Impure.Observation}`Observation`
  * Outcome, heap, world and ordered trace
:::

Code $`e` is a sequence of instructions and continuations. A let binds the
result of a value operation or call; a local join declaration defines a jump
target; a jump transfers to it with arguments; a case selects a continuation.
Mutation and ownership instructions then continue, while return yields a
value and unreachable faults. These forms are described below at their
execution rules, rather than treated as implicit metalevel function calls.

:::definition "machine_control_modes" (uses := "source-value-forms") (lean := "Fir.LeanIR.Impure.Control") (autoDeps := false)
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

:::definition "machine_frame_forms" (uses := "machine_control_modes") (lean := "Fir.LeanIR.Impure.Frame") (autoDeps := false)
Let $`x` be a free-variable identifier and $`e` a continuation. A frame
records work to do when a value is yielded:

$$`F ::= \mathsf{bind}(x,e,E,J)\mid\mathsf{apply}(\bar v)\mid\mathsf{cache}(f).`

A bind frame saves the caller's destination, continuation, local environment
and joins. An apply frame holds excess arguments from an oversaturated call.
A cache frame asks the runtime to publish a returned nullary value as a global.
These are the three constructors of {name Fir.LeanIR.Impure.Frame}`Frame`.
:::

:::definition "machine_configuration_tuple" (uses := "machine_control_modes, machine_frame_forms, source-runtime-model, lcnf_phase_program") (lean := "Fir.LeanIR.Impure.MachineState") (autoDeps := false)
A machine state is the tuple

$$`\sigma=\langle p,\gamma,E,J,F_s,r\rangle.`

This notation lists the fields of the Lean
{name Fir.LeanIR.Impure.MachineState}`MachineState` record.
The state contains a program field, held fixed by the transitions described
here. The local environment, joins and frames describe the
current control context. The runtime holds effects that survive a return.
Restoring a caller never rolls the runtime back to its earlier snapshot.

We write $`\sigma[a_1:=b_1,\ldots,a_k:=b_k]` for record update: the
listed fields change and all others are preserved. The same convention
applies to a runtime. In particular, omitting $`r` from an update keeps the
current runtime, and omitting $`p` keeps the program.
:::

We can now follow the earlier call. Fix
{name Fir.LeanIR.InterpreterExamples.directCallProgram}`directCallProgram`
and start at its `directCallCode` body with empty local bindings, joins and
frames, and the default empty runtime. This is an explanatory unfolding of
`coreStep`. The example file separately checks the returned value of
{name Fir.LeanIR.InterpreterExamples.runMain}`runMain`, whose named `main`
entry also performs the nullary-call cache handling described below.

1. The first {bpref "let_transition_rules"}[Let-Value inspection] evaluates the
   literal and binds the caller's variable `x`. The value is
   `.object (.tagged 11)`, a source object value. Control moves to the let that
   calls `id`.
2. The {bpref "let_transition_rules"}[Let-Name inspection] saves a bind frame
   containing the result destination, caller bindings, joins and remaining
   code. It selects the named invocation of `id` on that value. Evaluating the
   let and saving the frame are parts of this one core inspection.
3. On the next inspection, {name Fir.LeanIR.Impure.invokeDecl}`invokeDecl`
   matches the one argument to the identity declaration's one parameter. The
   {bpref "named_call_arity_split"}[Call-Code case] installs fresh parameter
   bindings and enters its body, keeping the saved caller frame. Declaration
   entry is a helper within this inspection.
4. The callee's {bpref "return_and_unreachable"}[return instruction] looks up
   that parameter and changes control to yielded. The caller has not resumed
   yet.
5. The next inspection uses {bpref "machine_yield_rules"}[Y-Bind] to restore
   the caller's bindings and joins, bind the returned value to its result
   variable, and continue at the caller's return instruction.
6. That return again produces a yielded value. With no frame left, the
   following {bpref "machine_yield_rules"}[Y-Done inspection] produces the
   returned observation.

This path performs no heap allocation or external operation, so its runtime
stays unchanged. With an effectful callee, Y-Bind still restores the saved
control context while keeping the current runtime. A return instruction, a
resumption and a final observation are thus different operations of the
machine. The rules below make those distinctions explicit.

# Calls and returns
%%%
tag := "source-calls-and-returns"
%%%

:::definition "machine_core_result" (uses := "machine_configuration_tuple") (lean := "Fir.LeanIR.Impure.CoreResult") (autoDeps := false)
The result datatype {name Fir.LeanIR.Impure.CoreResult}`CoreResult` has three
forms:

$$`\mathsf{next}(\sigma')\quad\mid\quad
\mathsf{external}(\mathrm{req},\sigma_w)\quad\mid\quad\mathsf{done}(o).`

The `next` form carries an internal successor configuration. The `external`
form carries a request and its waiting configuration. The `done` form carries
a terminal observation.
:::

:::definition "core_step_function" (uses := "machine_configuration_tuple, machine_core_result") (lean := "Fir.LeanIR.Impure.coreStep") (autoDeps := false)
The core classifier determines what one inspection of a configuration does.
Its domain is the {bpref "machine_configuration_tuple"}[machine-state record]
and its codomain is the {bpref "machine_core_result"}[core result datatype]:

$$`\delta:\mathsf{MachineState}\longrightarrow\mathsf{CoreResult}.`

Write $`\delta(\sigma)=\mathsf{coreStep}(\sigma)`. The function
{name Fir.LeanIR.Impure.coreStep}`coreStep` is the machine's deterministic
classifier. It selects a branch from the current control:

* For a yielded value, it examines the saved frame stack. An empty stack
  finishes the computation; a bind frame resumes its caller, an apply frame
  selects a value invocation, and a cache frame publishes the value before
  yielding to the remaining frames.
* For a named invocation, an empty argument list first consults the global
  cache. A hit yields the cached value; otherwise declaration entry uses
  {name Fir.LeanIR.Impure.invokeDecl}`invokeDecl`.
* For a value invocation, it delegates closure application to
  {name Fir.LeanIR.Impure.invokeClosure}`invokeClosure`.
* For code, it dispatches on the outer instruction: evaluate a let, install or
  jump to a local join, select a case, yield a returned value, report
  unreachable code, or perform a runtime operation and continue on success. The impure
  phase index excludes the impossible pure forms.

Failed lookup, argument evaluation or helper operations produce terminal
fault observations. These cases are part of the classifier on raw
configurations, rather than an implicit restriction of its domain.

An internal result contains the next configuration. An external result
exposes the request and waiting configuration without choosing a response.
A terminal result contains the observation. Thus this function classifies one
inspection; it does not run the rest of the program.
:::

The association above identifies the executable definition. The expanded
case equations below retain their own evidence boundaries; identifying the
dispatcher does not certify each transcription as a checked equation.

An internal successor completes a transition. An external classification
exposes a request and a waiting state; the environment still has to answer it.
A terminal classification produces an observation. Totality of the classifier
does not imply that every external request has an admissible response.

The named rules below express conditional equations for this function. In a
displayed fraction,
the premises above the bar specify the control, successful helper results and
record updates; the conclusion below states the resulting classification.
All the premises must hold. The later
{bpref "core_step_graph_relation"}[specification step relation] will use these
classifications to define its transitions. The present equations describe the
existing executable core. They do not define an independent reference semantics.

Write $`\operatorname{obs}(\sigma,\omega)`
for its observation of outcome $`\omega` in the current runtime. The
{bpref "machine_observation_projection"}[observation definition] gives the
projection explicitly. Interpreter faults use

$$`\mathsf{fail}(\sigma,\phi)
=\mathsf{done}(\operatorname{obs}(\sigma,\mathsf{fault}(\phi))).`

The effect boundary has the following shape. Only the middle branch needs an
external specification or implementation before a successor can be formed:

$$`\begin{array}{ccccc}
&&\sigma&&\\
&&\downarrow&&\\
&&\delta(\sigma)&&\\
\swarrow&&\downarrow&&\searrow\\
\mathsf{next}(\sigma')&&\mathsf{external}(q,\sigma_w)&&\mathsf{done}(o)\\
&&\downarrow&&\\
&&\mathcal E\ \text{or}\ \varepsilon&&\\
&&\downarrow&&\\
&&\mathsf{resumeExternal}(q,\sigma_w,\chi)&&
\end{array}`

The outer branches classify local advancement and termination. In the
relational middle branch, $`\mathcal E` admits a response; in the executable
middle branch, $`\varepsilon` supplies one or fails.

On success, for a let declaration $`d`, {name Fir.LeanIR.Impure.evalLetValue}`evalLetValue` returns an action together with the updated runtime.
Literal evaluation and partial application may allocate. These updates belong
to let-value evaluation; closure consumption occurs later, before
named-declaration entry.

:::definition "let_action_classification" (uses := "source-value-forms") (lean := "Fir.LeanIR.Impure.LetAction") (autoDeps := false)
A let action is an immediate source value, a named invocation with argument
values, or a value invocation with argument values. These are the three
constructors of {name Fir.LeanIR.Impure.LetAction}`LetAction`:

$$`a ::= \mathsf{value}(v)
\mid\mathsf{invokeName}(f,\bar v)
\mid\mathsf{invokeValue}(v,\bar u).`
:::

:::definition "let_transition_rules" (uses := "core_step_function, let_action_classification, machine_frame_forms") (autoDeps := false)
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

Let $`L=\mathsf{let}\ d\ e`, with $`x=d.\mathsf{fvarId}`. Writing
$`\mathsf{rhs}(\sigma,d)` for `evalLetValue`, the three successful clauses
are:

$$`\begin{gathered}
\text{(Let-Value)}\\[0.3em]
\frac{\begin{gathered}
\gamma=\mathsf{code}(L)\qquad x=d.\mathsf{fvarId}\\
\mathsf{rhs}(\sigma,d)=\mathsf{ok}(r',\mathsf{value}(v))\\
\sigma'=\sigma[\gamma:=\mathsf{code}(e),E:=E[x\mapsto v],r:=r']
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\end{gathered}`

$$`\frac{\begin{gathered}
\gamma=\mathsf{code}(L)\qquad x=d.\mathsf{fvarId}\\
\mathsf{rhs}(\sigma,d)=\mathsf{ok}(r',\mathsf{invokeName}(f,\bar v))\\
\sigma'=\sigma[\gamma:=\mathsf{invokeName}(f,\bar v),r:=r',\\
F_s:=\mathsf{bind}(x,e,E,J)::F_s]
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\quad\text{(Let-Name)}`

$$`\begin{gathered}
\text{(Let-ValueCall)}\\[0.3em]
\frac{\begin{gathered}
\gamma=\mathsf{code}(L)\qquad x=d.\mathsf{fvarId}\\
\mathsf{rhs}(\sigma,d)=\mathsf{ok}(r',\mathsf{invokeValue}(v,\bar u))\\
\sigma'=\sigma[\gamma:=\mathsf{invokeValue}(v,\bar u),r:=r',\\
F_s:=\mathsf{bind}(x,e,E,J)::F_s]
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\end{gathered}`

For these call actions, the updated runtime is installed before invocation.
The saved bind frame contains only the caller's destination, code, environment
and joins. If $`\mathsf{rhs}(\sigma,d)=\mathsf{error}(\phi)`, the result
is $`\mathsf{fail}(\sigma,\phi)`; the helper has returned no replacement
runtime to install.
:::

::::definition "let_value_constructor_coverage" (uses := "let_action_classification") (autoDeps := false)
The impure let dispatcher covers literals and erased values, function and
constructor values, projections, full and partial applications, reset/reuse,
boxing/unboxing and sharing tests. The impure phase index excludes impossible
pure forms. Each clause delegates its value or heap operation to the relevant
runtime helper; describing the dispatcher is not an independent proof of
those helpers' safety or adequacy.

The complete dispatcher is given below. “Value” means a `LetAction.value`;
the other two result actions defer the call to the machine's invocation modes.

:::table +header
*
  * Constructor
  * Inputs
  * Runtime/helper action and result
*
  * `lit`
  * Literal payload
  * {name Fir.LeanIR.Impure.literal}`literal` may allocate. Result: Value.
*
  * `erased`
  * None
  * No runtime change; return `Value.erased`. Result: Value.
*
  * `fvar`
  * Function lookup and evaluated arguments
  * Empty arguments return the function value; nonempty arguments defer application. Result: Value or value invocation.
*
  * `ctor`
  * Evaluated constructor arguments
  * {name Fir.LeanIR.Impure.allocCtor}`allocCtor`. Result: Object value.
*
  * `oproj`
  * Object lookup and field index
  * {name Fir.LeanIR.Impure.getObjectField}`getObjectField`. Result: Value.
*
  * `uproj`
  * Object lookup and slot index
  * {name Fir.LeanIR.Impure.getUSizeSlot}`getUSizeSlot`. Result: Value.
*
  * `sproj`
  * Object lookup, width and offset
  * {name Fir.LeanIR.Impure.getScalarField}`getScalarField`. Result: Value.
*
  * `fap`
  * Evaluated arguments
  * Defer the named call to the invocation mode. Result: Named invocation.
*
  * `pap`
  * Evaluated fixed arguments
  * Declaration lookup; require $`n<m`; {name Fir.LeanIR.Impure.alloc}`alloc` a closure. Result: Object value.
*
  * `reset`
  * Object lookup and reset count
  * {name Fir.LeanIR.Impure.reset}`reset`. Result: Reuse-token value.
*
  * `reuse`
  * Token lookup and evaluated fields
  * {name Fir.LeanIR.Impure.reuse}`reuse`, with constructor metadata and header-update flag. Result: Value.
*
  * `box`
  * Scalar lookup and stated type
  * {name Fir.LeanIR.Impure.box}`box`. Result: Object value.
*
  * `unbox`
  * Object lookup and the let declaration's result type
  * {name Fir.LeanIR.Impure.unbox}`unbox`. Result: Value.
*
  * `isShared`
  * Object lookup
  * {name Fir.LeanIR.Impure.isShared}`isShared`. Result: Value.
:::

In the `pap` row, $`n` is the number of fixed arguments and $`m` the
declaration arity. The phase index makes `proj` and `const` let values,
nested `fun` code and the generic `alt` alternative impossible. Their
branches eliminate an impossible proof; they are not runtime faults.
Failed declaration lookup in `pap` gives `unknownDecl`; fixing at least the
declaration's arity gives `malformed` rather than a closure.
::::

The call actions in the let rules leave a bind frame waiting for the result.
We next follow named invocation through declaration entry. A successful value
invocation reaches the same entry operation after extracting a closure's
captures.

:::definition "named_call_arity_split" (uses := "machine_frame_forms, machine_core_result") (autoDeps := false)
Invocation compares $`n` supplied arguments with $`m` declaration
parameters. If $`n<m`, it constructs a closure. If $`n\ge m`, it consumes
the first $`m` arguments, binds parameters and runs the body or exposes an
external request; any excess arguments are saved in an apply frame. Declaration lookup and parameter-binding errors
are source faults. Entering the callee installs a fresh parameter environment
and clears the active joins; its call frames and context are installed before
an external request is exposed. A proof about calls must account for the arity split rather
than treating every invocation as an exact call.

{name Fir.LeanIR.Impure.invokeDecl}`invokeDecl` implements this split.

Declaration lookup below uses
{name Fir.LeanIR.Program.findDecl?}`Program.findDecl?`; the notation records
its successful `some decl` result.
Write $`p(f)=(\bar a,\tau,b)` for successful declaration lookup. Here
$`\bar a` is the array of typed formal parameters, $`\tau` is the declared
result type, and $`b` is a code body or an external declaration. The projection
$`\mathsf{types}(\bar a)` extracts the parameter types in declaration order.
Put $`m=|\bar a|` and $`n=|\bar v|`. For
$`n<m`, allocating $`\mathsf{closure}(f,m,\bar v)` yields an object
reference with the new runtime; ordinary named invocation can therefore create
a partial application as well as the explicit `pap` form.

For $`n\ge m`, split $`\bar v=\bar v_c\cdot\bar v_e` with
$`|\bar v_c|=m`. Binding $`\bar a` to the consumed prefix uses
{name Fir.LeanIR.Impure.bindParams}`bindParams`, starting from an empty
environment. Prepare the frame stack in this order:

$$`\begin{aligned}
F_1&=\begin{cases}
F_s&\bar v_e=[],\\
\mathsf{apply}(\bar v_e)::F_s&\text{otherwise},
\end{cases}\\[0.4em]
F_c&=\begin{cases}
\mathsf{cache}(f)::F_1&m=n=0,\\
F_1&\text{otherwise}.
\end{cases}
\end{aligned}`

For a successful $`\mathsf{bindParams}(\bar a,\bar v_c)=\mathsf{ok}(E_c)`,
let $`\sigma_c=\sigma[E:=E_c,J:=[],F_s:=F_c]`. Then:

$$`\begin{gathered}
\text{(Call-Code)}\\[0.3em]
\frac{\begin{gathered}
p(f)=(\bar a,\tau,\mathsf{code}(e))\qquad n\ge m\\
\mathsf{bindParams}(\bar a,\bar v_c)=\mathsf{ok}(E_c)
\end{gathered}}{\mathsf{invokeDecl}(\sigma,f,\bar v)
=\mathsf{next}(\sigma_c[\gamma:=\mathsf{code}(e)])}
\end{gathered}`

$$`\frac{\begin{gathered}
p(f)=(\bar a,\tau,\mathsf{extern})\qquad n\ge m\\
\mathsf{bindParams}(\bar a,\bar v_c)=\mathsf{ok}(E_c)\\
q=\langle f,\mathsf{types}(\bar a),\tau,\bar v_c\rangle
\end{gathered}}{\mathsf{invokeDecl}(\sigma,f,\bar v)
=\mathsf{external}(q,\sigma_c)}
\quad\text{(Call-Extern)}`

The waiting control is not overwritten by `invokeDecl`; resumption will
replace it with yielded. The environment, cleared joins and prepared frames
are already installed in $`\sigma_c`. Declaration lookup and parameter
binding failures observe the state passed to `invokeDecl`.
An absent declaration specifically produces `unknownDecl`.
:::

:::definition "nullary_cache_semantics" (uses := "core_step_function, named_call_arity_split") (autoDeps := false)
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

The cache hit precedes declaration lookup:

$$`\begin{gathered}
\text{(Invoke-Global)}\\[0.3em]
\frac{\begin{gathered}
\gamma=\mathsf{invokeName}(f,[])\\
\mathsf{findGlobal?}(r.\mathsf{globals},f)=\mathsf{some}(v)\\
\sigma'=\sigma[\gamma:=\mathsf{yielded}(v)]
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\end{gathered}`

On a miss, or with nonempty arguments, named control delegates to
`invokeDecl`. Publishing a successfully returned nullary external value
therefore suppresses a later request with the same name in that global table.
This does not claim that recursive initialization terminates or that failed
initialization publishes a value.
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

For a heap function value $`\mathsf{object}(\mathsf{heap}(\ell))`, the
successful helper result has the form

$$`\mathsf{takeClosureApplication}(r,\ell)
=\mathsf{ok}(r',f,m,\bar v_f).`

It gives the closure invocation equation

$$`\begin{aligned}
&\mathsf{invokeClosure}(\sigma,
\mathsf{object}(\mathsf{heap}(\ell)),\bar v)\\
&\qquad=\mathsf{invokeDecl}(\sigma[r:=r'],f,\bar v_f\cdot\bar v).
\end{aligned}`

The current helper frees an exclusive closure while transferring captures;
for a shared closure it consumes one closure reference and retains the
captures; persistent closures need no ownership update. It can fault before
returning a replacement runtime. The stored $`m` is ignored by this
dispatcher; declaration lookup determines the subsequent arity split. After
over-application, an apply frame invokes the first call's result, so a result
that is not a closure faults at that later invocation.
Any function value other than an object heap reference, including a tagged
object reference, gives `expectedClosure`; helper faults propagate unchanged.
:::

:::definition "machine_yield_rules" (uses := "core_step_function, machine_frame_forms, nullary_cache_semantics") (autoDeps := false)
A yielded value is handled by the head of $`F_s`. An empty stack returns an observation of that yielded value;
a bind frame restores its saved $`E,J`, binds the result and resumes its
continuation; an apply frame invokes the yielded value on excess arguments;
a cache frame publishes it before yielding to the remaining frames.

The four cases of `coreStep` are:

$$`\frac{\gamma=\mathsf{yielded}(v)\qquad F_s=[]}
{\delta(\sigma)=\mathsf{done}(\operatorname{obs}(\sigma,\mathsf{returned}(v)))}
\quad\text{(Y-Done)}`

$$`\frac{\begin{gathered}
\gamma=\mathsf{yielded}(v)\\
F_s=\mathsf{bind}(x,e,E_0,J_0)::F_0\\
\sigma'=\sigma[\gamma:=\mathsf{code}(e),E:=E_0[x\mapsto v],\\
J:=J_0,F_s:=F_0]
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\quad\text{(Y-Bind)}`

$$`\begin{gathered}
\text{(Y-Apply)}\\[0.3em]
\frac{\begin{gathered}
\gamma=\mathsf{yielded}(v)\qquad F_s=\mathsf{apply}(\bar u)::F_0\\
\sigma'=\sigma[\gamma:=\mathsf{invokeValue}(v,\bar u),F_s:=F_0]
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\end{gathered}`

$$`\frac{\begin{gathered}
\gamma=\mathsf{yielded}(v)\qquad F_s=\mathsf{cache}(f)::F_0\\
r'=r.\mathsf{setGlobal}(f,v)\\
\sigma'=\sigma[r:=r',F_s:=F_0]
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\quad\text{(Y-Cache)}`

In Y-Bind and Y-Apply, the unchanged $`r` is the runtime at return, including
callee effects, rather than the runtime that existed when the frame was saved.
Y-Cache explicitly changes that runtime through `setGlobal`.
:::

The earlier direct-call walkthrough used a single bind frame. In the general
case, pending apply or cache frames are handled before the waiting bind frame.
Once a yielded result $`v` reaches that frame, Y-Bind restores the caller's
bindings and joins, binds $`v` to the destination and resumes the continuation
with the current runtime. Publication and other callee effects survive this
return.

# Local control and runtime operations
%%%
tag := "source-local-control"
%%%

:::definition "join_point_execution" (uses := "core_step_function, machine_configuration_tuple") (autoDeps := false)
Entering a join declaration extends $`J`. A jump looks up the join by name,
evaluates the supplied arguments, checks exact parameter arity, overlays the
parameters on the current $`E`, retains $`J`, and enters its
body without pushing a call frame. The implementation does not reconstruct a
lexically captured environment. Argument-evaluation, lookup and arity failures
produce faults. Name hygiene and admissibility must justify
any lexical account of this behavior.

The lookup and overlay are {name Fir.LeanIR.Impure.findJoinPoint?}`findJoinPoint?`
and {name Fir.LeanIR.Impure.bindParamsOver}`bindParamsOver`.

For a join declaration $`d`, with $`x=d.\mathsf{fvarId}`, write
$`\mathsf{jp}\ d\ e` for its code occurrence. In Jump, $`\bar a`
denotes syntactic arguments evaluated in $`E`; the typed formal parameters
are $`d.\mathsf{params}`:

$$`\frac{\begin{gathered}
\gamma=\mathsf{code}(\mathsf{jp}\ d\ e)\qquad x=d.\mathsf{fvarId}\\
\sigma'=\sigma[\gamma:=\mathsf{code}(e),J:=(x,d)::J]
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\quad\text{(Join)}`

$$`\frac{\begin{gathered}
\gamma=\mathsf{code}(\mathsf{jmp}\ x\ \bar a)\\
\mathsf{findJoinPoint?}(J,x)=\mathsf{some}(d)\\
\mathsf{evalArgs}(E,\bar a)=\mathsf{ok}(\bar v)\\
\mathsf{bindParamsOver}(E,d.\mathsf{params},\bar v)=\mathsf{ok}(E')\\
\sigma'=\sigma[\gamma:=\mathsf{code}(d.\mathsf{value}),E:=E']
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\quad\text{(Jump)}`

The jump has no stack update and keeps $`J`. Its parameter bindings overlay
the current environment rather than the fresh environment used by a named
call. A missing join produces `unknownJoinPoint`; argument and arity faults
propagate through `fail`.
Name lookup takes the first matching entry in $`J`, so the most recently
installed declaration with that name wins.
:::

:::definition "case_selection_policy" (uses := "core_step_function, machine_configuration_tuple") (autoDeps := false)
Case selection first searches for the first matching constructor alternative. If none
matches, it chooses the first default alternative. This two-pass policy makes
constructor matches take precedence over a default that appears earlier in
the list. If neither match nor default exists, selection faults with
`invalidCases`. Binder alignment and constructor-shape facts are separate premises
of a compiler-correctness argument.

{name Fir.LeanIR.Impure.chooseAlt}`chooseAlt` combines
{name Fir.LeanIR.Impure.findCtorAlt}`findCtorAlt` with
{name Fir.LeanIR.Impure.findDefaultAlt}`findDefaultAlt`.

Equivalently, for constructor tag $`t` and alternative list $`A`,

$$`\begin{aligned}
\mathsf{findCtorAlt}(t,A)=\mathsf{some}(e)&\ \Longrightarrow\\
\mathsf{chooseAlt}(t,A)&=\mathsf{some}(e),\\[0.4em]
\mathsf{findCtorAlt}(t,A)=\mathsf{none}&\ \Longrightarrow\\
\mathsf{chooseAlt}(t,A)&=\mathsf{findDefaultAlt}(A).
\end{aligned}`

`coreStep` first looks up the discriminator and obtains its runtime tag; a
selected $`e` changes only control to $`\mathsf{code}(e)`. It does not
bind constructor fields at this instruction. Failed lookup or tag extraction
faults before selection.
:::

:::definition "return_and_unreachable" (uses := "core_step_function, machine_yield_rules") (autoDeps := false)
A return instruction resolves its value and changes control to yielded; the
next inspection handles the saved frame or terminates. Unreachable produces a
terminal fault. Hence the return instruction and final observation are separate
administrative inspections.

For a successful return lookup $`\mathsf{lookupValue}(E,x)=\mathsf{ok}(v)`,

$$`\begin{aligned}
\gamma=\mathsf{code}(\mathsf{return}\ x)
&\ \Longrightarrow\\
\delta(\sigma)&=\mathsf{next}(\sigma[\gamma:=\mathsf{yielded}(v)]).
\end{aligned}`

Unreachable code has no lookup premise:

$$`\begin{aligned}
\gamma=\mathsf{code}(\mathsf{unreach})
&\ \Longrightarrow\
\delta(\sigma)=\mathsf{fail}(\sigma,\mathsf{unreachable}).
\end{aligned}`
:::

::::definition "runtime_operation_coverage" (uses := "core_step_function, machine_semantic_domains") (autoDeps := false)
Object/scalar updates, tag changes, reference-count increments and decrements,
and deletion call runtime helpers, thread the resulting runtime and resume
their continuation on success.
The current heap operations and their faults are part of the executable model.
To prove compiler adequacy one must also show that compiler-produced uses
satisfy the helpers' representation, ownership and liveness requirements.

The interpreted code forms and their operands are given below. In the `inc`
and `dec` rows, “nonpersistent” means that the instruction's static
`persistent` Boolean is false. The dispatcher tests this flag before operand
lookup; it does not inspect a heap cell's persistence flag to choose the branch.

:::table +header
*
  * Instruction
  * Operand evaluation and runtime action
*
  * `oset`
  * Object lookup, argument evaluation; {name Fir.LeanIR.Impure.setObjectField}`setObjectField` with field index
*
  * `uset`
  * Object and field-value lookup; {name Fir.LeanIR.Impure.setUSizeSlot}`setUSizeSlot` with slot index
*
  * `sset`
  * Object and scalar lookup; {name Fir.LeanIR.Impure.setScalarField}`setScalarField` with width and offset
*
  * `setTag`
  * Object lookup; {name Fir.LeanIR.Impure.setTag}`setTag` with the supplied tag
*
  * `inc`
  * If nonpersistent, value lookup and {name Fir.LeanIR.Impure.incValue}`incValue` with amount and check flag; otherwise skip both
*
  * `dec`
  * If nonpersistent, value lookup and {name Fir.LeanIR.Impure.decValue}`decValue` with amount and check flag; otherwise skip both
*
  * `del`
  * Value lookup; {name Fir.LeanIR.Impure.deleteValue}`deleteValue`
:::

For branches that execute a runtime helper, a generic successful equation is:

$$`\frac{\begin{gathered}
\gamma=\mathsf{code}(\mathsf{op};e)\\
\mathsf{operands}(E)=\mathsf{ok}(\bar v)\\
\mathsf{op}(r,\bar v)=\mathsf{ok}(r')\\
\sigma'=\sigma[\gamma:=\mathsf{code}(e),r:=r']
\end{gathered}}{\delta(\sigma)=\mathsf{next}(\sigma')}
\quad\text{(Update)}`

The table specifies which lookup and primitive each schematic
$`\mathsf{op}` denotes. A helper may leave the runtime unchanged;
`deleteValue` accepts `Value.erased` as a no-op. Any lookup, argument or helper
error returns
$`\mathsf{fail}(\sigma,\phi)`. The extra metadata fields ignored in
`sset` and `dec` have no dynamic effect in this interpreter.
::::

:::definition "persistent_rc_erasure" (uses := "runtime_operation_coverage") (autoDeps := false)
When an `inc` or `dec` instruction's `persistent` flag is true, execution
skips both lookup and the increment or decrement. Even an unknown operand
cannot cause a lookup fault in this branch. A compiler argument justifying
this erasure needs persistence facts at that occurrence; treating reference
counting as unobservable does not supply them.
:::

This completes the local machine description. A core inspection either
advances internally, exposes a request with its waiting configuration, or
produces an observation. The next chapter defines the response interfaces for
those requests, identifies which parts of the runtime are observable, and
assembles individual advances into finite executions.
