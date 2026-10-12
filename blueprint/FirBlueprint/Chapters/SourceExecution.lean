import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import Fir.LeanIR.PassCorrectness

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Execution, effects and observations" =>
%%%
tag := "source-execution"
%%%

The core machine determines where a foreign operation is requested. A
specification says which responses are allowed; an implementation chooses a
response or fails. Keeping these two interfaces separate lets us state the
finite correspondence results precisely, including their failure and fuel
boundaries.

# Requests and effects
%%%
tag := "source-external-effects"
%%%

:::definition "external_request_protocol" (uses := "named_call_arity_split, machine_core_result") (autoDeps := false)
A request $`\mathrm{req}` contains a declaration name, parameter and result
types, and exactly the arguments consumed by the declaration. Excess arguments
remain in an apply frame. A response $`u` supplies a returned value,
replacement heap, allocation cursor and world.

An external specification $`\mathcal E(\mathrm{req},r_w,u)` is a relation
on the request, waiting runtime and response. It may allow several responses
or none. An {name Fir.LeanIR.Impure.ExternalImpl}`ExternalImpl` instead returns a response or a fault. Its
{name Fir.LeanIR.Impure.ExternalImpl.Implements}`Implements` law constrains every successful response to satisfy
$`\mathcal E`; it does not assert availability or constrain failures.

The fields are {name Fir.LeanIR.Impure.ExternalRequest}`ExternalRequest` and
{name Fir.LeanIR.Impure.ExternalResponse}`ExternalResponse`.
:::

:::definition "external_resumption" (uses := "external_request_protocol") (autoDeps := false)
Successful {name Fir.LeanIR.Impure.resumeExternal}`resumeExternal` installs the response heap, cursor and world,
preserves the waiting globals, appends an event with the request name,
arguments and result, and changes control to yielded. The response does not
supply a replacement trace.

On implementation failure, {name Fir.LeanIR.Impure.executeStep}`executeStep` observes the post-core waiting
runtime and appends no event. A handler-local error is transactional at that
boundary; preparing the request may already have changed the runtime. Thus
failure does not in general restore the pre-inspection state.
:::

:::definition "machine_observation_projection" (uses := "machine_semantic_domains") (autoDeps := false)
A terminal observation $`o` contains an outcome (returned value or runtime
fault), heap, world and event trace. It omits the allocation cursor and global
table. Write $`O(r,v)` for the returned observation made from runtime $`r`
and value $`v` (the record with returned outcome, heap, world and trace). Raw heaps remain useful for debugging;
semantic comparison ignores unreachable storage and allocation names using
{bpref "observation_equivalence"}[a partial address renaming].

The observable heap roots are a returned heap value and heap values in event
arguments or results. Fault diagnostics do not add heap roots. World equality,
event names and order, and the relation on event values remain part of the
comparison; address-bearing faults may be identical or related by the renaming.

The source projection is {name Fir.LeanIR.Impure.observe}`observe`, producing
{name Fir.LeanIR.Impure.Observation}`Observation` with
{name Fir.LeanIR.Impure.Outcome}`Outcome`. Partial location maps with inverse
laws are {name Fir.LeanIR.Impure.AddressRenaming}`AddressRenaming`.
:::

:::definition "observation_equivalence" (uses := "machine_observation_projection") (autoDeps := false)
Two observations are related by {name Fir.LeanIR.Impure.ObservationRel}`ObservationRel` when there exists a partial
address renaming with inverse laws relating their outcomes, ordered traces and
reachable heap cells, with equal worlds. The related cells preserve object
shape and the specified reference-count, liveness and persistence metadata.
Unreachable garbage may differ. This is an implemented relation, not a claim
that every desired equivalence or composition law has been proved.

A compiler theorem comparing different allocation choices must use an
external compatibility law on the related request/runtime pairs in its
admissible domain. An unrestricted {name Fir.LeanIR.Impure.ExternalSpec}`ExternalSpec` supplies no such law.
:::

# Specification steps and executable steps
%%%
tag := "source-step-relations"
%%%

:::definition "core_step_graph_relation" (uses := "machine_core_result, external_resumption") (autoDeps := false)
Write $`\sigma\longrightarrow_{\mathcal E}\sigma'` for {name Fir.LeanIR.Impure.Step}`Step`. Its two
rules accept an internal {name Fir.LeanIR.Impure.coreStep}`coreStep` successor, or resume an external
classification with a response allowed by $`\mathcal E`. There is no step
for terminal `done` and no rule for a failed concrete implementation.

This relation is induced by the executable core: its rules premise the result
of `coreStep`. It is useful for reasoning about that machine, but it is not an
independent syntax-directed reference semantics.
:::

:::definition "finite_machine_steps" (uses := "core_step_graph_relation") (autoDeps := false)
Let $`\sigma\longrightarrow_{\mathcal E}^{n}\sigma'` mean exactly
$`n` successful steps ({name Fir.LeanIR.Impure.Steps}`Steps`), including the zero-step identity path.
Relational evaluation reaches a state by such a path and requires a final
`coreStep` inspection to produce the observation.

{name Fir.LeanIR.Impure.Evaluates}`Evaluates` with arguments `𝓔 p entry args o` uses `initialState` with its default empty runtime.
It is not the arbitrary-entry-runtime interface. The terminal inspection is
excluded from the indexed path count.
:::

:::definition "unbounded_finite_execution" (uses := "finite_machine_steps") (autoDeps := false)
The current predicate {name Fir.LeanIR.Impure.Diverges}`Diverges` means

$$`\forall n\in\mathbb N,\ \exists\sigma'.
\sigma\longrightarrow_{\mathcal E}^{n}\sigma'.`

Different lengths may use different nondeterministic responses. This is
unbounded finite reachability. Finite branching can connect it to an infinite
branch under a suitable choice principle; it does not identify may-divergence
with must-divergence.
:::

:::definition "executable_step_function" (uses := "machine_core_result, external_resumption") (autoDeps := false)
For a fixed implementation $`\varepsilon`, `executeStep` leaves internal
successors as `next`, retains core terminal observations as `done`, resumes
successful external responses to `next`, and turns external failures into
terminal fault observations at the waiting runtime. This is a deterministic
executable inspection when the implementation is fixed.

Its result type is {name Fir.LeanIR.Impure.ExecResult}`ExecResult`.
:::

:::definition "executable_evaluation" (uses := "executable_step_function") (autoDeps := false)
The notation $`\sigma\FirSourceSteps{n}\sigma'` denotes {name Fir.LeanIR.Impure.ExecSteps}`ExecSteps` with
fixed $`\varepsilon`. It counts only inspections returning `next`.
`ExecEvaluates ε σ o` is a finite such path followed by an `executeStep`
inspection returning `done o`, and allows an arbitrary initial machine state.

The arrows indexed by $`\mathcal E` above denote specification steps;
the executable arrow here fixes an implementation. Every successful executable
prefix is a specification prefix under its `Implements` premise. The converse
is not supplied by these results, since the specification can allow other
responses.
:::

:::definition "fuel_runner_accounting" (uses := "executable_evaluation") (autoDeps := false)
The runner {name Fir.LeanIR.Impure.run}`run` inspects the state once per fuel unit. At fuel zero it returns
`outOfFuel`; at positive fuel it either returns `done` or recurs on `next`.
Even an initially terminal state needs one unit. A completed run with $`n` successful advances has one further inspection
returning `done`; an arbitrary finite prefix need not yet be terminal.

Runner fuel exhaustion is not a source fault or evidence of divergence. This
fuel is distinct from internal runtime release fuel, whose exhaustion can be
a malformed-runtime fault. Completeness for enough runner fuel, fuel
monotonicity and reachability of an exhausted state require their own theorems.

{name Fir.LeanIR.Impure.RunResult}`RunResult` records completion or exhaustion;
{name Fir.LeanIR.Impure.runProgram}`runProgram` constructs a named initial invocation.
:::

# Three established correspondence results
%%%
tag := "source-correspondence-results"
%%%

:::theorem "run_done_soundness" (uses := "fuel_runner_accounting, executable_evaluation") (lean := "Fir.LeanIR.Impure.run_done_sound") (autoDeps := false)
For every fuel bound, implementation $`\varepsilon`, initial state
$`\sigma` and observation $`o`, if `run fuel ε σ = .done o`, then
`ExecEvaluates ε σ o`. No external specification premise is needed: this
result connects the fuel loop to the executable evaluation relation.
:::

:::theorem "execute_step_soundness" (uses := "executable_step_function, core_step_graph_relation") (lean := "Fir.LeanIR.Impure.executeStep_sound") (autoDeps := false)
If $`\varepsilon` implements $`\mathcal E` and
`executeStep ε σ = .next σ'`, then
$`\sigma\longrightarrow_{\mathcal E}\sigma'`. The successful-response
law is used in the external case. A failed implementation returns `done` and
is outside this theorem's premise.
:::

:::theorem "exec_steps_soundness" (uses := "execute_step_soundness, finite_machine_steps, executable_evaluation") (lean := "Fir.LeanIR.Impure.execSteps_sound") (autoDeps := false)
If $`\varepsilon` implements $`\mathcal E`, every $`n`-step executable
prefix is an $`n`-step specification prefix:

$$`\sigma\FirSourceSteps{n}\sigma'
\ \Longrightarrow\ \sigma\longrightarrow_{\mathcal E}^{n}\sigma'.`

Induction on the executable path applies one-step soundness at each advance.
This is successful-prefix correspondence. Combining it with runner soundness
does not turn arbitrary external failures into relational evaluation.
:::

:::definition "current_machine_theorem_boundary" (uses := "run_done_soundness, exec_steps_soundness") (autoDeps := false)
These three results connect the existing driver, its successful prefixes and
the relation induced by its core. They do not supply an independent reference
semantics, progress, preservation, response well-formedness, heap safety or
adequacy with native Lean. The compiler proof develops additional invariants
for supported operations; the independent-semantics questions are stated
separately in {ref "semantic-research"}[the research chapter].
:::
