import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import FirBlueprint.Chapters.W6
import FirBlueprint.RetainedInitializerScene

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Target execution and the correctness property" =>
%%%
tag := "target-refinement"
%%%

# From the source machine to the target
%%%
tag := "w6-machines"
%%%

The source state $`\sigma` and its fixed external implementation
$`\varepsilon` are those of the {ref "source-machine"}[source specification].
Its executable advances are written $`\sigma\FirSourceStep\sigma'` and
$`\sigma\FirSourceSteps{n}\sigma'`, as defined in
{ref "source-step-relations"}[the execution chapter]. We now compare these
semantic values and effects with physical Wasm values and linear memory.

The source premise is {bpref "executable_evaluation"}[finite executable
evaluation] for this captured final impure program. The relation
{bpref "core_step_graph_relation"}[`Step`] is induced by the same core, but
the current Wasm theorem consumes `ExecEvaluates` with a fixed implementation.
The {ref "semantic-research"}[independent source relations] remain proposals.
This fixes the semantic input to the backend proof while allowing earlier
compiler passes to be studied separately.

## The target package, export and result ABI

Compilation produces a Wasm module and selects an export $`e` corresponding to
the source entry. The target execution also needs implementations of imported
operations. Write $`M` for the compiled package: the compiler's symbolic module,
the Wasm module produced by its adapter, and the resolved host environment.
The host functions are required to satisfy the operation contracts used in the
proof. This is the contracted execution boundary; connecting it to a module
with resident implementations and to released bytes will require further
proofs.

:::definition "structured-target-state" (lean := "FirTalos.Correctness.StructuredWasmControl, FirTalos.Correctness.StructuredWasmFrame, FirTalos.Correctness.StructuredWasmState") (autoDeps := false)
A structured target state contains a Talos store, control and a frame stack,
parameterized by the store's host-state type. Control is running (locals and
remaining program), breaking (branch depth and locals), returning (value
stack), or halted (value stack). A label frame saves result arity, lower
operand stack and continuation; a loop frame also saves parameter arity and
body; a call frame saves result arity, caller operand remainder, caller locals
and continuation. These are the exact record fields and control/frame forms
of the structured machine.
:::

:::definition "finite-transition-path" (lean := "FirTalos.Correctness.FinitePath") (autoDeps := false)
For any state type and binary transition relation, `FinitePath step n a b`
is a path of exactly $`n` transitions. Its constructors are the zero-length
identity at any state and one head transition followed by a path of length
$`n`, giving length $`n+1`. This definition is generic; neither Wasm control
nor a simulation invariant is built into it.
:::

:::definition "structured-target-step" (uses := "structured-target-state") (lean := "FirTalos.Correctness.StructuredWasmStep") (autoDeps := false)
Fix a Wasm module and host environment. `StructuredWasmStep` is the relation
on structured states with the following constructor families:

* Atomic instructions and imported calls advance when a terminating Talos
  `execOne` judgment returns `Fallthrough`, using its new store and locals.
* A resolved internal call enters its function with parameter-derived locals
  and saves the caller's locals, operand remainder and continuation.
* Blocks and loops enter their bodies with a frame saving the lower stack;
  conditionals pop an `i32` condition and select the zero/nonzero body.
* Empty-body fallthrough exits a label/loop or returns through a call frame,
  keeping the requested result prefix above the saved lower stack.
* A branch starts depth-indexed unwinding. Crossing a label or loop decrements
  a positive depth; depth zero exits a label or restarts a loop with its
  parameter prefix, retaining that loop frame.
* A return starts with the current value stack, drops intervening label/loop
  frames, then restores a call's locals and continuation with its result
  prefix. Empty-frame fallthrough or return exposes a halted value stack.

Other arbitrary configurations need not have a successor. The relation
reifies the emitted control subset; it does not assert progress or validity
for arbitrary Wasm.
:::

Write $`\tau` for a target state and $`S` for its store. The store contains
concrete memory, while target locals and the operand stack contain physical
Wasm values. Target frames record how execution returns through calls, blocks
and loops. The structured target machine exposes this control flow and uses
Talos to execute the individual instructions and imported calls. Its finite
paths are written $`\tau\FirTargetSteps{M}{m}\tau'`, with $`m` target
steps: the {bpref "finite-transition-path"}[exact finite path] of
{bpref "structured-target-step"}[`StructuredWasmStep`]. The
{bpref "concrete-export-termination"}[named export termination predicate]
instead uses Talos's fuel-free termination judgment; adequacy connects these
levels.

## Executable target runs
%%%
tag := "target-fuel-runner"
%%%
The Talos runner takes fuel $`n`, a Wasm module $`T`, a function index $`i`,
an initial store $`S`, physical arguments $`Q` and a host environment $`H`.
Write $`\operatorname{run}_{n}(T,i,S,Q,H)` for
{name Wasm.run}`Wasm.run n T i S Q H`. A successful result contains a returned value list
and the final store. Other results include exhaustion of the fuel bound.

Fuel bounds recursive interpreter execution; it does not count executed Wasm
instructions. In particular, straight-line instructions can share the same
positive fuel. The export termination judgment quantifies over all sufficiently
large fuel values, so its guarantee does not depend on a client's choice of
one particular bound.

A compiler proof must allow different step counts. The source can finish a
binding in one step while the target needs several instructions to obtain and
store its representation. Conversely, saving a source continuation may require
no target instruction. We will relate the states reached by these unequal
paths, rather than ask the two machines to advance in lockstep.

The export fixes how its final result is represented. This is its result
application binary interface (ABI) kind, which we denote by $`A`. A nested
initializer can return an object even when the enclosing export returns a
scalar. The relation must remember the export's original $`A` while these
nested calls run, so that the final return has the representation the export
promised. The successful-return argument begins with a finite source evaluation;
it derives a target execution from that evaluation. Source totality is a
separate property, and interpreter fuel is only a limit on an executable runner.

The proof starts with {bpref "rooted-entry"}[related entry states], preserves
the relation by {bpref "rooted-step-matching"}[matching successful advances],
then uses {bpref "rooted-terminal-extraction"}[terminal extraction] and target
adequacy to obtain {bpref "conditional-return"}[the export return]. The
{ref "w6-proof-mechanism"}[finite simulation argument] develops these stages;
the relation below states the information they must preserve.

# Observations and the representation carried through a call
%%%
tag := "w6-rooted-relation"
%%%

Suppose a source variable refers to an Array at heap location $`\ell`. Its
compiled local contains a Wasm word $`q`, and the Array occupies a concrete
memory region beginning at byte address $`a`. Correctness must explain how
$`q` and that memory represent the source Array. A refinement witness $`w`
records this correspondence for source values and live heap objects.
The {bpref "concrete-value-relation"}[model lane relation] and its
{bpref "physical-value-relation"}[lift to Talos Wasm values] have distinct
domains; $`q` here is a physical Wasm value. At a
related state, it also relates the global cache, the state of external
operations and their ordered trace.

The invariant requires each witness to be valid. In particular, distinct source
locations visible through its mapping have distinct represented addresses.
When allocation or return changes the states, the proof may produce a new
witness. Each new witness has its own validity proof; the argument does not
require every phase to use the entry witness or an extra uniform extension
law between all witnesses.

Representation alone is insufficient during a call. The two machines must
also agree on what computation is running and what will happen when it returns.
Write $`\FirRooted{A}{w}(\sigma,\tau)` for this full execution relation. It combines
value and runtime representation with validated current code, generated
continuations, cache agreement and the facts saved for callers. The index $`A`
remembers the original export's result kind. The active callee retains the
representation facts appropriate to its own result, which may have a different
kind. Hiding the witness gives the relation

$$`\FirRootedAt{A}(\sigma,\tau)\quad\Longleftrightarrow\quad
\exists w,\ \FirRooted{A}{w}(\sigma,\tau).`

The initial relation is obtained from the correspondence between source entry
data and encoded target parameters. Carrying the saved caller facts through construction lets publication
re-establish this relation. The proof can then move from a locally represented
Array back to a validated caller, and finally to the representation promised
by the export.

The public observation and $`\FirReturned{r}{v}` are defined by the
{bpref "machine_observation_projection"}[source observation projection].
The source-to-source {bpref "observation_equivalence"}[observation relation]
allows partial renaming between semantic heaps. The witness here instead
relates a semantic source heap to physical Wasm memory. The target relation also
tracks globals and the allocation cursor, even though the observation omits
them. Thus relating machine states is stronger than equating their public
observations.

The {bpref "rooted-execution-relation"}[relation $`\FirRooted{A}{w}`] abbreviates
{name FirTalos.Concrete.ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt}`ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt`.
Its witness-hiding form is used by the conversion
{name FirTalos.Concrete.ConcreteStructuredCompilerCurrentStepAdmission.toRootedTraceSimulation}`toRootedTraceSimulation`.
These links identify the Lean relations underlying the mathematical notation.

# The precise successful-return guarantee
%%%
tag := "w6-notation"
%%%

Choose a supported source program $`p`, its compiled package $`M`, export $`e`
and the export's result ABI $`A`. These choices fix the code and representation
convention. They leave the input and the related entry states arbitrary. Also
fix the source external implementation $`\varepsilon`, subject to the operation
contracts used below.

An invocation starts with source runtime $`r_0` and environment $`E_0`, concrete
target store $`S_0`, a row $`\bar u` of encoded Wasm parameters, and an initial
refinement witness $`w_0`. It includes the caller's retained reuse facts and a
finite byte budget. The allowed invocations satisfy four conditions:

* The source primitive laws and installed implementation contracts cover the
  operations in the argument. Finite resource bounds and address-space safety
  hold for the execution.
* The compilation context and source program have the same cached declarations.
* The encoded parameter row has the selected target function's parameter count.
* The source runtime and environment are related to the target store and
  parameter-derived locals, including the required cache, reuse, capacity and
  closure-ABI facts.

The last two conditions are named by
{bpref "lcnf-entry-condition"}[`LCNFEntryCondition`]. This predicate keeps the
existing entry-frame relation intact. External behavior, resource laws and
cache alignment remain separately quantified execution conditions; compiler
current-step admission remains a proof obligation.

Let $`\sigma_0` be the source entry state for such an invocation. In the
current conditional theorem it is
{name FirTalos.Correctness.sourceCodeState}`sourceCodeState context r₀ E₀ code`:
the selected code body with the supplied environment and runtime, and empty
joins and frames. Connecting a named
{bpref "named-source-entry"}[`initialState` invocation] to this code-body
entry requires its own entry argument. Write
$`\sigma_0\Downarrow_{\varepsilon}(o,v)` when its finite source evaluation has
observation $`o` and returned value $`v`. This abbreviates
{name Fir.LeanIR.Impure.ExecEvaluates}`ExecEvaluates` with returned outcome.
For the target, write
$`\operatorname{Return}_{M,e}(S_0,\bar u;r,v,A)` when the export actually
terminates from $`S_0,\bar u` with the refined return postcondition for runtime
$`r`, value $`v` and ABI $`A`. That postcondition supplies one terminal witness
and physical result. It relates the live runtime and result, clears the target
failure channel, and leaves the represented result as the single returned
operand with an empty caller tail.

Successful-return correctness is the following requirement for every allowed
invocation:

$$`\begin{aligned}
&\forall o,v,\quad \sigma_0\Downarrow_{\varepsilon}(o,v)\\
&\quad\Longrightarrow\exists r,\quad
 o=\FirReturned{r}{v}\ \land\ \operatorname{Return}_{M,e}(S_0,\bar u;r,v,A).
\end{aligned}`

We denote the program property by $`\FirSuccess{p}`. It says that every
finite successful source computation from an allowed input forces an actual
export return with the same observation and the fixed result ABI. Fixing $`p`
fixes a program, not its input. Source termination for all inputs would be a
further theorem.

Its formal counterpart is {bpref "successful-export-property"}[`P_success`],
parameterized by the supported export, actual external specification and fixed
implementation. The notation suppresses those fixed parameters. The predicate
universally quantifies the entry data and successful evaluations and retains
the existential runtime and exact selected result ABI displayed above.

The existential runtime $`r` is part of the public statement. In the proved
conditional argument, it is chosen to be the actual final runtime of the source
execution. Observation equality by itself does not force that choice, because
it omits globals and the location cursor. Keeping this distinction preserves
the precise public guarantee while explaining how the proof establishes it.

The entry conditions supply related starting data and the independent operation
and resource contracts. The compiler proof must establish the semantic facts
needed at later states. The current conditional theorem does this from a supplied
*current-step admission* law: at every supported validated operation, the
argument/result representations, operation behavior and resource accounting
required by the step proof are available. Constructing that law from the actual
compiled code and the maintained invariant is one of the open compiler
obligations. Static validator acceptance supplies syntactic facts and does not
alone establish those semantic properties.

In Lean, $`A` is `spec.sourceResultKind`. The related-entry condition is
{name FirTalos.Concrete.ConcreteReuseCapacityCacheAbiFrame}`ConcreteReuseCapacityCacheAbiFrame`,
the frame component of {bpref "lcnf-entry-condition"}[], whose other component
is parameter count. The target return predicate is
{name FirTalos.Concrete.ConcreteExportTerminatesWith}`ConcreteExportTerminatesWith`
with {bpref "return-post"}[] and an empty operand tail. Its module and host
arguments are `adaptedModule.wasmModule` and `hosts.env`. The retained
{name FirTalos.Concrete.ConcreteStructuredCurrentStepAddressSpaceSafety}`ConcreteStructuredCurrentStepAddressSpaceSafety`
law checks admitted steps against each frame's current remaining budget.
The conditional result
is {bpref "conditional-return"}[]. The mathematical property above preserves
that result's public observation-facing shape.

The selected examples need not use every premise of this general route. For
the {bpref "uint64-identity-export-from-related-runtime"}[captured identity],
we compute the actual target body and prove that it preserves its entire store.
Its entry contract therefore needs only the corresponding scalar argument, a
related runtime/store and a clear failure channel. It needs no allocation or
external-operation law because this body performs neither operation. This
specialized proof does not establish the general current-step admission law.
The example and the general theorem concern the same source/target boundary,
with different explicitly stated hypotheses.

Connecting a new producer of final impure LCNF to this argument requires its
declarations and code to satisfy supported lowering and validation, together
with the source representation, ownership, call/closure and primitive laws
used by the proof. The source external implementation and installed target
operations must satisfy their respective contracts on the encountered states.
Related entry data, the selected ABI and finite Wasm resource bounds remain
execution premises. Neither a shared syntax name nor a successful capture
establishes these facts. Upstream pass correctness and source-to-capture
adequacy supply separate connecting proofs.
