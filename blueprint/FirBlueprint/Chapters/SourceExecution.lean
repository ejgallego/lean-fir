import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import Fir.LeanIR.NamedSafety
import Fir.LeanIR.PassCorrectness
import FirBlueprint.Targets.ExternalReplay

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Execution, effects and observations" =>
%%%
tag := "source-execution"
%%%

The preceding code-body execution finishes when a yielded value reaches an
empty frame stack and the core produces its returned observation. A source program can also
pause at an external request before a value is available.
The core machine determines where that foreign operation is requested. A
specification says which responses are allowed; an implementation chooses a
response or fails. Keeping these two interfaces separate lets us state the
finite correspondence results precisely, including their failure and fuel
boundaries.

The argument proceeds at three scales. First, one core inspection exposes an
internal successor, a request or an observation. A successful external response
resumes the waiting configuration. Second, finite evaluation consists of a path
counting successful advances between configurations and a terminal inspection.
Finally, the runner budgets all executable inspections with fuel. Keeping the
final inspection outside the path count explains the extra unit needed by a
completed run.

# Requests and effects
%%%
tag := "source-external-effects"
%%%

:::definition "external_request_protocol" (uses := "source-value-forms, source-runtime-model") (lean := "Fir.LeanIR.Impure.ExternalRequest, Fir.LeanIR.Impure.ExternalResponse, Fir.LeanIR.Impure.ExternalSpec, Fir.LeanIR.Impure.ExternalImpl, Fir.LeanIR.Impure.ExternalImpl.Implements") (autoDeps := false)
A request $`\mathrm{req}`, also written $`q`, is a record of declaration
name, parameter-type array, result type and argument-value array. A response
$`\chi` is a record of returned value, replacement heap, allocation cursor
and world. Arbitrary request records carry no arity-validity proof. Write
$`r_w` for the incoming runtime at which the interface is used.

An external specification $`\mathcal E(\mathrm{req},r_w,\chi)` is a relation
on the request, waiting runtime and response. It may allow several responses
or none. An {name Fir.LeanIR.Impure.ExternalImpl}`ExternalImpl` instead returns a response or a fault. Its
{name Fir.LeanIR.Impure.ExternalImpl.Implements}`Implements` law constrains every successful response to satisfy
$`\mathcal E`; it does not assert availability or constrain failures.

The fields are {name Fir.LeanIR.Impure.ExternalRequest}`ExternalRequest` and
{name Fir.LeanIR.Impure.ExternalResponse}`ExternalResponse`.

The response relation and implementation interface have the forms

$$`\mathcal E(q,r_w,\chi),\qquad
\varepsilon.\mathsf{call}(q,r_w)
\in\mathsf{ok}(\chi)+\mathsf{error}(\phi).`

The implementation law is precisely the implication

$$`\begin{aligned}
\varepsilon.\mathsf{Implements}(\mathcal E)
\ \Longleftrightarrow\
\forall q,r_w,\chi,\quad\\
\varepsilon.\mathsf{call}(q,r_w)=\mathsf{ok}(\chi)
\ \Longrightarrow\ \mathcal E(q,r_w,\chi).
\end{aligned}`
:::

At an actual external classification, $`r_w=\sigma_w.\mathsf{runtime}` is
the prepared waiting runtime. The {bpref "named_call_arity_split"}[declaration
entry helper] puts exactly the consumed argument prefix in the request;
excess arguments remain in an apply frame. These are operational facts about
request construction, rather than invariants of every request record.

:::definition "external_resumption" (uses := "external_request_protocol, machine_configuration_tuple") (lean := "Fir.LeanIR.Impure.resumeExternal") (autoDeps := false)
Successful {name Fir.LeanIR.Impure.resumeExternal}`resumeExternal` installs the response heap, cursor and world,
preserves the waiting globals, appends an event with the request name,
arguments and result, and changes control to yielded. The response does not
supply a replacement trace.

For $`r_w=\sigma_w.\mathsf{runtime}`, the appended event and resumed
runtime are explicit:

$$`\eta=\langle q.\mathsf{name},q.\mathsf{args},\chi.\mathsf{value}\rangle,`

$$`\begin{aligned}
r'=r_w[\;&\mathsf{heap}:=\chi.\mathsf{heap},\\
&\mathsf{nextLocation}:=\chi.\mathsf{nextLocation},\\
&\mathsf{world}:=\chi.\mathsf{world},\\
&\mathsf{trace}:=r_w.\mathsf{trace}\cdot[\eta]\;].
\end{aligned}`

Here trace concatenation appends one event. All unlisted runtime fields are
preserved, including the global table. Abbreviate the resumed state by

$$`\mathsf{res}(q,\sigma_w,\chi)
=\sigma_w[r:=r',\gamma:=\mathsf{yielded}(\chi.\mathsf{value})].`

:::

The request already carries the consumed argument prefix; pending excess
arguments remain on the waiting stack through this update.

On implementation failure, {name Fir.LeanIR.Impure.executeStep}`executeStep` observes the post-core waiting
runtime and appends no event. A handler-local error is transactional at that
boundary; preparing the request may already have changed the runtime. Thus
failure does not in general restore the pre-inspection state.


:::definition "machine_observation_projection" (uses := "source-runtime-model") (lean := "Fir.LeanIR.Impure.Outcome, Fir.LeanIR.Impure.Observation, Fir.LeanIR.Impure.observe") (autoDeps := false)
A terminal observation $`o` contains an outcome (returned value or runtime
fault), heap, world and event trace. It omits the allocation cursor and global
table. Write $`O(r,v)` for the returned observation made from runtime $`r`
and value $`v` (the record with returned outcome, heap, world and trace).

The source projection is {name Fir.LeanIR.Impure.observe}`observe`, producing
{name Fir.LeanIR.Impure.Observation}`Observation` with
{name Fir.LeanIR.Impure.Outcome}`Outcome`.

For $`\sigma=\langle p,\gamma,E,J,F_s,r\rangle`, write

$$`\operatorname{obs}(\sigma,\omega)
=\langle\omega,r.\mathsf{heap},r.\mathsf{world},r.\mathsf{trace}\rangle.`

The outcome $`\omega` is $`\mathsf{returned}(v)` or
$`\mathsf{fault}(\phi)`. Thus $`O(r,v)` abbreviates this projection with
returned outcome, independently of the administrative fields of $`\sigma`.
:::

The {name Fir.LeanIR.Impure.Observation.roots}`Observation.roots` operation
selects roots for semantic comparison. Raw heaps remain useful for debugging;
{bpref "observation_equivalence"}[semantic comparison] ignores unreachable
storage and allocation names.

The observable heap roots are a returned heap value and heap values in event
arguments or results. Fault diagnostics do not add heap roots. World equality,
event names and order, and the relation on event values remain part of the
comparison; address-bearing faults may be identical or related by the renaming.

:::definition "source-address-renaming" (uses := "source-value-forms") (lean := "Fir.LeanIR.Impure.AddressRenaming") (autoDeps := false)
An address renaming consists of partial forward and reverse maps on source
locations. If the forward map sends $`\ell` to $`\ell'`, the reverse map
sends $`\ell'` to $`\ell`; the converse inverse law also holds. Locations
outside the represented comparison may be unmapped. This is a partial
bijection, not a total permutation of allocated heaps.
:::

:::definition "observation_equivalence" (uses := "machine_observation_projection, source-address-renaming") (lean := "Fir.LeanIR.Impure.ObservationRel") (autoDeps := false)
Two observations are related by {name Fir.LeanIR.Impure.ObservationRel}`ObservationRel` when there exists a partial
address renaming with inverse laws relating their outcomes, ordered traces and
reachable heap cells, with equal worlds. The related cells preserve object
shape and the specified reference-count, liveness and persistence metadata.
Unreachable garbage may differ. This is an implemented relation, not a claim
that every desired equivalence or composition law has been proved.

:::

A compiler theorem comparing different allocation choices must use an
external compatibility law on the related request/runtime pairs in its
admissible domain. An unrestricted {name Fir.LeanIR.Impure.ExternalSpec}`ExternalSpec` supplies no such law.

# Specification steps and executable steps
%%%
tag := "source-step-relations"
%%%

:::definition "core_step_graph_relation" (uses := "core_step_function, external_resumption") (lean := "Fir.LeanIR.Impure.Step") (autoDeps := false)
Write $`\sigma\longrightarrow_{\mathcal E}\sigma'` for {name Fir.LeanIR.Impure.Step}`Step`. Its two
rules accept an internal {name Fir.LeanIR.Impure.coreStep}`coreStep` successor, or resume an external
classification with a response allowed by $`\mathcal E`. There is no step
for terminal `done` and no rule for a failed concrete implementation.

This relation is induced by the executable core: its rules premise the result
of `coreStep`. It is useful for reasoning about that machine, but it is not an
independent syntax-directed reference semantics.

With $`\delta=\mathsf{coreStep}` and `res` as above, its two constructors
are the following rules:

$$`\frac{\delta(\sigma)=\mathsf{next}(\sigma')}
{\sigma\longrightarrow_{\mathcal E}\sigma'}
\quad\text{(Step-Internal)}`

$$`\frac{\begin{gathered}
\delta(\sigma)=\mathsf{external}(q,\sigma_w)\\
\mathcal E(q,\sigma_w.\mathsf{runtime},\chi)
\end{gathered}}{\sigma\longrightarrow_{\mathcal E}\mathsf{res}(q,\sigma_w,\chi)}
\quad\text{(Step-External)}`

An exposed request can have several relational successors if $`\mathcal E`
admits several responses. The external rule tests the specification on the
waiting runtime, which need not equal the runtime before core inspection.
:::

:::definition "named-source-entry" (uses := "machine_configuration_tuple, source-runtime-model") (lean := "Fir.LeanIR.Impure.initialState") (autoDeps := false)
For program $`p`, entry name $`f`, argument array $`\bar v` and supplied
runtime $`r`, `initialState` starts a named invocation with empty local
bindings, joins and frames:

$$`\begin{aligned}
&\mathsf{initialState}(p,f,\bar v,r)\\
&\qquad=\langle p,\mathsf{invokeName}(f,\bar v),[],[],[],r\rangle.
\end{aligned}`

The runtime defaults to the empty runtime. This constructor does not enter
the selected code body or prove that the declaration/arguments are admissible.
The {bpref "nullary_cache_semantics"}[nullary call protocol] may install a
cache-publication frame. The
{bpref "source-export-entry-adapter"}[code-export adapter] instead binds
parameters and enters the body directly, as in the
{bpref "literal42-body-export-instance"}[proved literal fixture]. Its
{bpref "literal42-named-cache-publication"}[named-call diagnostic] makes the
different cache behavior explicit.
:::

The {bpref "named-source-entry"}[named entry] fixes the initial configuration.
We now count advances from such a state, separating the final observation
from the successful path.

:::definition "finite_machine_steps" (uses := "core_step_graph_relation, named-source-entry") (lean := "Fir.LeanIR.Impure.Steps, Fir.LeanIR.Impure.Evaluates") (autoDeps := false)
Let $`\sigma\longrightarrow_{\mathcal E}^{n}\sigma'` mean exactly
$`n` successful steps ({name Fir.LeanIR.Impure.Steps}`Steps`), including the zero-step identity path.
Relational evaluation reaches a state by such a path and requires a final
`coreStep` inspection to produce the observation.

{name Fir.LeanIR.Impure.Evaluates}`Evaluates` with arguments `𝓔 p entry args o` uses `initialState` with its default empty runtime.
It is not the arbitrary-entry-runtime interface. The terminal inspection is
excluded from the indexed path count.

The indexed path constructors are zero-step identity and one head step:

$$`\sigma\longrightarrow_{\mathcal E}^{0}\sigma,
\qquad
\frac{\begin{gathered}
\sigma\longrightarrow_{\mathcal E}\tau\\
\tau\longrightarrow_{\mathcal E}^{n}\sigma'
\end{gathered}}{\sigma\longrightarrow_{\mathcal E}^{n+1}\sigma'}.`

For the default runtime $`r_\emptyset`, the current program evaluation
interface is

$$`\begin{aligned}
&\mathsf{Evaluates}_{\mathcal E}(p,f,\bar v,o)
\ \Longleftrightarrow\ \exists n,\sigma_f,\\
&\quad\mathsf{initialState}(p,f,\bar v,r_\emptyset)
\longrightarrow_{\mathcal E}^{n}\sigma_f\\
&\quad\land\ \delta(\sigma_f)=\mathsf{done}(o).
\end{aligned}`

This uses the terminal core inspection, whereas executable evaluation below
uses the terminal executable inspection and can also end in an implementation
failure.
:::

:::definition "unbounded_finite_execution" (uses := "finite_machine_steps") (lean := "Fir.LeanIR.Impure.Diverges") (autoDeps := false)
The current predicate {name Fir.LeanIR.Impure.Diverges}`Diverges` means

$$`\forall n\in\mathbb N,\ \exists\sigma'.
\sigma\longrightarrow_{\mathcal E}^{n}\sigma'.`

:::

Different lengths may use different nondeterministic responses. This is
unbounded finite reachability. Finite branching can connect it to an infinite
branch under a suitable choice principle; it does not identify may-divergence
with must-divergence.

:::definition "executable_step_function" (uses := "core_step_function, external_resumption") (lean := "Fir.LeanIR.Impure.ExecResult, Fir.LeanIR.Impure.executeStep") (autoDeps := false)
For a fixed implementation $`\varepsilon`, `executeStep` leaves internal
successors as `next`, retains core terminal observations as `done`, resumes
successful external responses to `next`, and turns external failures into
terminal fault observations at the waiting runtime. This is a deterministic
executable inspection when the implementation is fixed.

Its result type {name Fir.LeanIR.Impure.ExecResult}`ExecResult` has two forms:
`next` with a successor state, and `done` with a terminal observation.
:::

The expanded clauses below describe this executable definition; they have no
separate checked-equation association.

Write $`\delta_\varepsilon(\sigma)=\mathsf{executeStep}(\varepsilon,\sigma)`.
Its internal and terminal clauses are

$$`\begin{aligned}
\delta(\sigma)=\mathsf{next}(\sigma')
&\ \Longrightarrow\ \delta_\varepsilon(\sigma)=\mathsf{next}(\sigma'),\\
\delta(\sigma)=\mathsf{done}(o)
&\ \Longrightarrow\ \delta_\varepsilon(\sigma)=\mathsf{done}(o).
\end{aligned}`

If $`\delta(\sigma)=\mathsf{external}(q,\sigma_w)` and
$`r_w=\sigma_w.\mathsf{runtime}`, its external clauses are

$$`\begin{aligned}
\varepsilon.\mathsf{call}(q,r_w)=\mathsf{ok}(\chi)
&\ \Longrightarrow\ \\
\delta_\varepsilon(\sigma)
&=\mathsf{next}(\mathsf{res}(q,\sigma_w,\chi)),\\[0.4em]
\varepsilon.\mathsf{call}(q,r_w)=\mathsf{error}(\phi)
&\ \Longrightarrow\ \\
\delta_\varepsilon(\sigma)
&=\mathsf{done}(\operatorname{obs}(\sigma_w,\mathsf{fault}(\phi))).
\end{aligned}`

The failure equation uses $`\sigma_w`, appends no event, and supplies no
replacement response runtime. This differs from resuming a successful response.

:::definition "executable_evaluation" (uses := "executable_step_function") (lean := "Fir.LeanIR.Impure.ExecSteps, Fir.LeanIR.Impure.ExecEvaluates") (autoDeps := false)
The notation $`\sigma\FirSourceSteps{n}\sigma'` denotes {name Fir.LeanIR.Impure.ExecSteps}`ExecSteps` with
fixed $`\varepsilon`. It counts only inspections returning `next`.
`ExecEvaluates ε σ o` is a finite such path followed by an `executeStep`
inspection returning `done o`, and allows an arbitrary initial machine state.

The precise executable judgment is

$$`\begin{aligned}
\mathsf{ExecEvaluates}_{\varepsilon}(\sigma,o)
\ \Longleftrightarrow\ \exists n,\sigma_f,\quad\\
\sigma\FirSourceSteps{n}\sigma_f
\ \land\ \delta_\varepsilon(\sigma_f)=\mathsf{done}(o).
\end{aligned}`

The path has a zero-step identity constructor; a successful inspection
$`\delta_\varepsilon(\sigma)=\mathsf{next}(\tau)` prepends one advance
to a path from $`\tau`. The final `done` inspection is outside this count,
including when the terminal observation contains a fault.
:::

The arrows indexed by $`\mathcal E` above denote specification steps;
the executable arrow here fixes an implementation. Every successful executable
prefix is a specification prefix under its `Implements` premise. The converse
is not supplied by these results, since the specification can allow other
responses. See {bpref "exec_steps_soundness"}[prefix soundness].

:::definition "source-fuel-runner" (uses := "executable_step_function, named-source-entry") (lean := "Fir.LeanIR.Impure.RunResult, Fir.LeanIR.Impure.run, Fir.LeanIR.Impure.runProgram") (autoDeps := false)
`RunResult` is either `done` with an observation or `outOfFuel` with the
uncompleted state. The runner inspects a state once per available fuel unit:

$$`\mathsf{run}(0,\varepsilon,\sigma)=\mathsf{outOfFuel}(\sigma),`

$$`\mathsf{run}(n+1,\varepsilon,\sigma)=\begin{cases}
\mathsf{done}(o)&\delta_\varepsilon(\sigma)=\mathsf{done}(o),\\
\mathsf{run}(n,\varepsilon,\sigma')&\delta_\varepsilon(\sigma)=\mathsf{next}(\sigma').
\end{cases}`

For the supplied runtime $`r` (default empty), `runProgram` constructs the
named entry and invokes this runner:

$$`\begin{aligned}
&\mathsf{runProgram}(n,\varepsilon,p,f,\bar v,r)\\
&\qquad=\mathsf{run}(n,\varepsilon,\mathsf{initialState}(p,f,\bar v,r)).
\end{aligned}`
:::

:::definition "fuel_runner_accounting" (uses := "source-fuel-runner, executable_evaluation") (autoDeps := false)
Even an initially terminal state needs one fuel unit. A completed run with
$`n` successful advances has one further inspection returning `done`; an
arbitrary finite prefix need not yet be terminal. The zero-fuel equation is
the definitional theorem {name Fir.LeanIR.Impure.run_zero}`run_zero`.

A run with fuel $`n` makes at most $`n` executable inspections, including its
terminal inspection when it completes. Exhaustion leaves a residual machine.
It establishes neither a source fault nor divergence.

Recursive release has a separate depth bound. Calling
{name Fir.LeanIR.Impure.decLocationFuel}`decLocationFuel` directly with zero
depth produces a `malformed` diagnostic. The public
{name Fir.LeanIR.Impure.decLocation}`decLocation` supplies the heap length
plus one. Each recursive descent marks a live cell dead before visiting its
children. The theorem `Fir.Wasm.Concrete.decLocation_ne_releaseFuelExhausted`
rules out this diagnostic for every public call.
:::

:::theorem "source-run-prefix" (uses := "source-fuel-runner, executable_evaluation") (lean := "FirBlueprint.Targets.SourceFuel.run_after_steps, FirBlueprint.Targets.SourceFuel.exhausted_iff") (autoDeps := false)
After $`k` successful advances from $`\sigma` to $`\tau`, running from
$`\sigma` with fuel $`k+m` gives exactly the result of running from
$`\tau` with fuel $`m`. In particular, fuel $`k` gives
`outOfFuel τ` if and only if there is such a path of length $`k`.
:::
:::proof "source-run-prefix"
Induct on the path, consuming one unit for each `next`. For the reverse
direction of exhaustion, induct on fuel. A terminal inspection would give
`done`, so each positive fuel unit exposes a successor.
:::

:::theorem "source-run-fuel-threshold" (uses := "source-fuel-runner, executable_evaluation") (lean := "FirBlueprint.Targets.SourceFuel.done_iff, FirBlueprint.Targets.SourceFuel.done_mono, FirBlueprint.Targets.SourceFuel.result_iff") (autoDeps := false)
A run with fuel $`n` finishes with observation $`o` exactly when a path
of length $`k < n` reaches a state whose next inspection gives `done o`.
Increasing the fuel preserves this observation.
:::
:::proof "source-run-fuel-threshold" (uses := "source-run-prefix")
Induction on fuel recovers the path up to the final inspection. Conversely,
consume its $`k` advances and use one of the remaining $`n-k` units to
inspect the last state. The same witness works for every larger bound.
:::

:::theorem "source-run-resume" (uses := "source-fuel-runner, finite_machine_steps") (lean := "FirBlueprint.Targets.SourceFuel.exhausted_before, FirBlueprint.Targets.SourceFuel.exhausted_exists_iff, FirBlueprint.Targets.SourceFuel.exhausted_at_iff") (autoDeps := false)
Suppose a path advances $`n` times. Stop after $`k ≤ n` advances.
The runner gives a state from which the remaining $`n - k` steps reach
the same endpoint, including the heap, globals and continuation.
If the next inspection ends the run, precisely the budgets below
$`n + 1` exhaust. This includes paths ending in a fault.
:::

:::proof "source-run-resume" (uses := "source-run-prefix, source-run-fuel-threshold")
The budget $`n` reaches the endpoint without inspecting it. A shorter
run cannot have finished, since completion persists at larger budgets.
Split the full run at the saved state. Executing the remainder
determines the endpoint. A terminal inspection rules out exhaustion
at any larger budget.
:::

# Correspondence results
%%%
tag := "source-correspondence-results"
%%%

Runner soundness and completeness connect fuel to finite executable evaluation.
Under `Implements` each successful executable advance satisfies the
specification step relation, and this one-step fact extends to a path
without changing its length. The last two results concern advances
returning `next`. An implementation failure ends with `done`, so it can appear
in executable evaluation without supplying a specification successor.

:::theorem "run_done_soundness" (uses := "source-fuel-runner, executable_evaluation") (lean := "Fir.LeanIR.Impure.run_done_sound") (autoDeps := false)
For every fuel bound, implementation $`\varepsilon`, initial state
$`\sigma` and observation $`o`, if `run fuel ε σ = .done o`, then
`ExecEvaluates ε σ o`. No external specification premise is needed: this
result connects the fuel loop to the executable evaluation relation.

$$`\mathsf{run}(n,\varepsilon,\sigma)=\mathsf{done}(o)
\ \Longrightarrow\ \mathsf{ExecEvaluates}_{\varepsilon}(\sigma,o).`

The {bpref "fuel_runner_accounting"}[runner accounting] explains why finishing
uses one last inspection. The proof is induction on fuel. Zero fuel cannot
meet the premise. At positive fuel, a terminal inspection gives a witness
with zero successful advances. A
successor inspection uses the induction hypothesis and prepends one
`ExecSteps.step`. The completed observation may be returned or faulty; the
statement does not assert successful return, completeness or a sufficient
fuel bound.
:::

:::theorem "source-run-completeness" (uses := "source-fuel-runner, executable_evaluation") (lean := "FirBlueprint.Targets.SourceFuel.evaluates_iff_eventually_done") (autoDeps := false)
Finite executable evaluation is equivalent to obtaining the same completed
observation for every sufficiently large fuel bound. This includes faults.

$$`\mathsf{ExecEvaluates}_{\varepsilon}(\sigma,o)\ \Longleftrightarrow\
\exists N,\ \forall n\ge N,\ \mathsf{run}(n,\varepsilon,\sigma)=\mathsf{done}(o).`
:::
:::proof "source-run-completeness" (uses := "source-run-fuel-threshold, run_done_soundness")
Use the length of the witnessing path plus one as the threshold. In the
reverse direction apply runner soundness at the threshold itself.
:::

:::theorem "execute_step_soundness" (uses := "executable_step_function, core_step_graph_relation") (lean := "Fir.LeanIR.Impure.executeStep_sound") (autoDeps := false)
If $`\varepsilon` implements $`\mathcal E` and
`executeStep ε σ = .next σ'`, then
$`\sigma\longrightarrow_{\mathcal E}\sigma'`. The successful-response
law is used in the external case. A failed implementation returns `done` and
is outside this theorem's premise.

$$`\frac{\begin{gathered}
\varepsilon.\mathsf{Implements}(\mathcal E)\\
\delta_\varepsilon(\sigma)=\mathsf{next}(\sigma')
\end{gathered}}{\sigma\longrightarrow_{\mathcal E}\sigma'}.`

Unfolding `executeStep` gives four cases. An internal successor uses
Step-Internal. A successful external response uses Step-External and the
implementation law. A core terminal result or failed implementation gives
`done`, contradicting the `next` premise.
:::

:::theorem "exec_steps_soundness" (uses := "finite_machine_steps, executable_evaluation, external_request_protocol") (lean := "Fir.LeanIR.Impure.execSteps_sound") (autoDeps := false)
If $`\varepsilon` implements $`\mathcal E`, every $`n`-step executable
prefix is an $`n`-step specification prefix:

$$`\sigma\FirSourceSteps{n}\sigma'
\ \Longrightarrow\ \sigma\longrightarrow_{\mathcal E}^{n}\sigma'.`

The implication above retains
$`\varepsilon.\mathsf{Implements}(\mathcal E)` as its hypothesis.
:::
:::proof "exec_steps_soundness" (uses := "execute_step_soundness")
The proof is induction on `ExecSteps`: its identity path uses `Steps.refl`, and
each head inspection is converted by one-step soundness before prepending
`Steps.step` to the inductive tail. It preserves the exact advance count.
Combining this successful-prefix correspondence with runner soundness does
not turn arbitrary external failures into relational evaluation.
:::

## Which executions can produce a fault?

A caller passes a byte to a function that branches on a Lean `Bool`. The
calling convention accepts all 256 byte values. If the captured case split
has only arms zero and one and no default, the other 254 values produce
`invalidCases`.

Now consider the identity function. After lowering, the identities on
`Bool`, `Ordering` and `UInt8` can all return the incoming byte directly.
All 256 bytes then run safely, even though only two encode a `Bool` and
three encode an `Ordering`. Keep the original input domain at capture.
Successful execution cannot recover it.

An ordinary `Except.error` is a constructor that the program can return.
The raw interpreter keeps every {name Fir.LeanIR.Impure.RuntimeFault}`RuntimeFault`
for diagnosis and pass comparison. A tag alone cannot assign blame. An
external provider can report `deadObject` even when the heap is empty.

:::definition "source-progress-contract" (uses := "external_request_protocol, finite_machine_steps, machine_observation_projection") (lean := "Fir.LeanIR.Impure.Safety.Progress, Fir.LeanIR.Impure.Safety.Safe, Fir.LeanIR.Impure.Safety.Advances, Fir.LeanIR.Impure.ExternalImpl.Serves") (autoDeps := false)
Fix a response specification and a predicate on returned values. A state
is safe if, after every finite specification path, it has either yielded
an acceptable value with an empty stack or can take a specification step.
This includes the empty path. A call with no permitted reply is stuck.

An invariant establishes safety by proving progress and preservation for
every permitted successor. A provider serves the specification if, whenever
at least one reply is permitted, it supplies a permitted reply. The earlier
`Implements` law checks successful replies only. The new law leaves requests
outside the specified domain unconstrained.
:::

:::theorem "source-safe-run" (uses := "source-progress-contract, source-fuel-runner") (lean := "Fir.LeanIR.Impure.Safety.invariant, Fir.LeanIR.Impure.Safety.Safe.run") (autoDeps := false)
From a safe state, running with a serving provider either returns an acceptable
value or exhausts fuel after exactly that many specification steps, leaving
a safe state. Safety alone allows an infinite computation.
:::
:::proof "source-safe-run"
Induct on the path length for the invariant and on fuel for the runner.
At an external call, progress supplies a possible reply. The provider may
choose a different permitted reply. Safety covers that successor too.
:::

:::theorem "source-protocol-breach" (uses := "source-progress-contract, executable_evaluation") (lean := "Fir.LeanIR.Impure.Safety.Safe.fault") (autoDeps := false)
If a run from a safe state reports a fault, some prefix shared by the
executable and specification reaches a request with a permitted reply.
There the provider refused the call or gave a reply outside the specification.
:::
:::proof "source-protocol-breach"
Follow the actual run while each advance is a specification step. A final
yield cannot explain a fault. An internal step would extend the common
prefix, so the first disagreement occurs at an external request. The
diagnostic can occur later.
:::

:::definition "named-source-contract" (uses := "named-source-entry, source-progress-contract") (lean := "Fir.LeanIR.Impure.NamedSafety.Calls, Fir.LeanIR.Impure.NamedSafety.Block, Fir.LeanIR.Impure.NamedSafety.Valid") (autoDeps := false)
A call contract relates a name and arguments to a result predicate and
a transition bound. Check every claimed call against its actual declaration.
Calls are saturated, internal and of positive arity. The rules cover local
returns, byte case splits, named calls, boxing `UInt64` and constructing
objects. The chosen arm must exist. Check the saved continuation for every
result allowed by the callee contract. Object references remain opaque.
:::

:::theorem "named-source-safety" (uses := "named-source-contract, source-safe-run") (lean := "Fir.LeanIR.Impure.Safety.bounded, Fir.LeanIR.Impure.NamedSafety.Valid.safe, Fir.LeanIR.Impure.NamedSafety.Valid.returns") (autoDeps := false)
For any call in a valid contract with bound $`n`, the initial state is
safe. Any fuel greater than $`n` suffices for a return satisfying its result
predicate, for every initial runtime and external implementation.
:::
:::proof "named-source-safety"
Add the bound for the active control to the costs of all pending bindings.
A call pays for saving and restoring its continuation as well as executing
the callee. Each transition decreases the sum. Positive arity rules out
global cache hits. Reading the final yield takes one more unit of fuel.
This argument gives no memory bound or liveness guarantee for objects.
:::

## Checking a finite prefix

:::definition "source-prefix-safety" (uses := "executable_step_function") (lean := "FirBlueprint.Targets.SourceSafety.SafeThrough") (autoDeps := false)
A local policy $`C(\sigma,c)` says that a step from $`\sigma` is permitted
at charge $`c`. With no fuel there is nothing to check. With fuel $`n+1`
and reserve $`b`, every `next τ` must admit some $`c \le b` satisfying
the policy, and the same check must hold at $`\tau` with fuel $`n` and
reserve $`b-c`. A terminal inspection ends the check, even for a fault.
This condition can hold for a prefix of a diverging computation. The
{bpref "source-progress-contract"}[progress contract] separately excludes
diagnostics under a serving provider.
:::

:::theorem "source-invariant-safety" (uses := "source-prefix-safety") (lean := "FirBlueprint.Targets.SourceSafety.SafeThrough.of_invariant") (autoDeps := false)
An invariant of machine states and remaining reserves establishes safety
for every fuel bound if it holds initially and each advance admits an
affordable charge and preserves the invariant with that charge subtracted.
:::
:::proof "source-invariant-safety"
Induct on fuel. Use the invariant step once for the head of the path and
the induction hypothesis at its successor.
:::

:::definition "source-meter" (uses := "source-fuel-runner, source-prefix-safety") (lean := "FirBlueprint.Targets.SourceMeter.measure, FirBlueprint.Targets.SourceMeter.Exact") (autoDeps := false)
A meter at a state either rejects an advance or returns its charge. It is
exact when, on states that advance, returning $`c` is equivalent to the local
policy admitting $`c`. The metered runner pairs the original result with
the sum of the charges. A rejected advance gives `none`. A terminal
inspection ends the run without querying the meter.
:::

:::theorem "source-meter-safety" (uses := "source-meter, source-prefix-safety") (lean := "FirBlueprint.Targets.SourceMeter.run_eq, FirBlueprint.Targets.SourceMeter.safe_iff, FirBlueprint.Targets.SourceMeter.sufficient_iff") (autoDeps := false)
A metered result agrees with the unmodified runner, including the complete
residual state on exhaustion. For an exact meter, a prefix is safe at
reserve $`b` precisely when metering succeeds with a charge at most $`b`.
This includes runs that exhaust their fuel or report a fault.
:::
:::proof "source-meter-safety"
Induct on fuel. At a successor step split the reserve between the current
charge and the rest of the computation. Exactness identifies the first
charge, and the induction hypothesis accounts for the suffix.
:::

:::definition "source-charged-steps" (uses := "executable_evaluation, source-prefix-safety") (lean := "FirBlueprint.Targets.SourceMeter.ChargedSteps") (autoDeps := false)
A charged path records the number of advances, the sum of their local
charges and the initial and final machine states. Each advance carries
its own evidence for the policy.
:::

:::theorem "source-meter-resume" (uses := "source-meter, source-charged-steps") (lean := "FirBlueprint.Targets.SourceMeter.resume, FirBlueprint.Targets.SourceMeter.ChargedSteps.measured, FirBlueprint.Targets.SourceMeter.ChargedSteps.finished, FirBlueprint.Targets.SourceMeter.ChargedSteps.take, FirBlueprint.Targets.SourceMeter.ChargedSteps.count_lt_of_done") (autoDeps := false)
A prefix that exhausts $`n` fuel can be resumed with $`m` more. Add the
prefix charge to the new charge and propagate rejection. This gives
exactly the result at $`n+m`. For an exact meter a charged path of length
$`n` reaches its final state at fuel $`n`. If this state is terminal, precisely
the larger fuel bounds report completion, at the same charge.
:::
:::proof "source-meter-resume"
Induct on the first fuel bound to split the run at its residual state.
Induction on a charged path accounts for each advance and bounds the
charge of every prefix. Resuming at a terminal state takes one inspection.
:::

:::definition "source-handler-inclusion" (parent := "contracts") (uses := "external_request_protocol") (lean := "FirBlueprint.Targets.ExternalReplay.Included") (autoDeps := false)
Every successful response of the first external implementation
is also a response of the second on the same request and runtime.
They may differ on rejected calls.
:::


:::theorem "source-handler-replay" (parent := "execution") (uses := "source-handler-inclusion, executable_evaluation, source-meter") (lean := "FirBlueprint.Targets.ExternalReplay.Included.advance, FirBlueprint.Targets.ExternalReplay.terminal, FirBlueprint.Targets.ExternalReplay.Included.replay, FirBlueprint.Targets.ExternalReplay.Included.evaluates") (autoDeps := false)
If the first implementation returns a value, the second has the
same evaluation. For every fuel and every meter the two runners
agree, including the complete suspended state at early exhaustion.
:::
:::proof "source-handler-replay" (uses := "source-run-completeness, run_done_soundness")
An external error would end the path in a fault. Every external
advance therefore transfers by inclusion. Induct along the returned
path and stop at either the fuel bound or the terminal inspection.
:::


:::definition "source-guarded-run" (parent := "contracts") (uses := "source-prefix-safety, source-fuel-runner") (lean := "FirBlueprint.Targets.SourceSafety.GuardedRun") (autoDeps := false)
A guarded run returns the specified observation with a value, and
its advances are safe at the given fuel and reserve.
:::


:::definition "current_machine_theorem_boundary" (uses := "source-run-completeness, exec_steps_soundness") (autoDeps := false)
These results connect the driver, its successful prefixes and the relation
induced by its core. The {bpref "named-source-safety"}[named fragment]
establishes progress and a return bound on its own domain. General heap
safety, adequacy with native Lean and the independent reference semantics
remain separate questions in {ref "semantic-research"}[the research chapter].
:::
