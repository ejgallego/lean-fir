import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Notation
import Fir.LeanIR.PassCorrectness

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Semantic adequacy and further proof questions" =>
%%%
tag := "semantic-research"
%%%

The current source machine gives a precise executable account, and its three
correspondence theorems explain how successful runs follow that account. Two
further questions remain. Does an independently stated rule system agree with
the executable dispatcher? Does this machine describe the behavior intended by
compiler-produced LCNF and, ultimately, original Lean programs? Agreement with
the dispatcher answers the first question; it cannot answer the second alone.

This chapter recovers the research draft's proposed interfaces and ten semantic
review questions. The six theorem statements below are proposals, with no
associated Lean implementation or proof. They organize future work without
becoming extra premises of the existing W6 conditional return theorem.

# An independent account of the dispatcher
%%%
tag := "independent-source-semantics"
%%%

:::definition "relational_semantics_scope" (uses := "current_machine_theorem_boundary, lcnf_program_strata") (autoDeps := false)
Raw-machine fidelity means that independent rules classify the same internal,
external and terminal cases as the dispatcher, including deliberate faults on
malformed states. Compiler adequacy additionally establishes that states from a
named compiler checkpoint satisfy the program, runtime, ownership and external
premises required by the public theorem. Raw fidelity does not itself justify
excluding a malformed case or identify the machine with native Lean.
:::

:::definition "relational_kernel_boundary" (uses := "relational_semantics_scope, runtime_operation_coverage") (autoDeps := false)
An independent control semantics can use named contracts for lookup,
allocation, mutation, ownership and scalar operations, but its rules must not
premise an equation about `coreStep`, `executeStep` or `run`. A reused helper
is either an explicitly trusted semantic substrate or an implementation with
a separate relational specification and correspondence theorem.

Such rules can detect a wrong dispatcher branch. They do not independently
validate mutations inside a reused helper. Testing or proving that layer
requires a separate oracle or helper specification.
:::

:::definition "proposed_core_relation" (uses := "machine_configuration_tuple, relational_kernel_boundary") (tags := "proposal") (autoDeps := false)
Fix the program field $`p` and write
$`\sigma\Downarrow_{\mathrm{core}}b` for the proposed classification of a
state, where $`b` is a successor, an external request with waiting state, or
a terminal observation. Rules inspect control and the outermost instruction.
They cover yielded frames, lets, named and closure calls, joins, cases,
returns, mutations, ownership instructions and faults.

The result shape matches `CoreResult`, but no rule assumes the value of the
executable classifier. A let rule must explicitly identify its code control
and destination binder; call and join rules retain their arity, environment
and hygiene premises. This is a schema for a future relation, not an
implemented inductive definition.
:::

:::definition "proposed_external_outcome" (uses := "proposed_core_relation, external_request_protocol") (tags := "proposal") (autoDeps := false)
A proposed outcome specification $`\mathcal X` relates a request and waiting
runtime to either a response or a fault:

$$`\mathcal X(\mathrm{req},r_w)\Downarrow\mathsf{respond}(u)
\qquad\text{or}\qquad
\mathcal X(\mathrm{req},r_w)\Downarrow\mathsf{fail}(\phi).`

Successful resumption is specified by equations for heap, cursor, world,
event append and yielded value. Failure has an explicit effect policy at the
post-core waiting runtime. The current implementation uses that waiting
runtime without appending an event; a different partial-effect policy would
require a different contract. The success-only `ExternalSpec` does not already
supply this proposed success-and-failure interface.
:::

:::definition "proposed_machine_relation" (uses := "proposed_core_relation, proposed_external_outcome, machine_observation_projection") (tags := "proposal") (autoDeps := false)
The proposed public inspection judgment has successor and terminal forms:

$$`\mathcal X\vdash\sigma\longmapsto\mathsf{next}(\sigma')
\qquad\text{or}\qquad
\mathcal X\vdash\sigma\longmapsto\mathsf{done}(o).`

Internal and terminal core classifications lift directly. An external
classification composes with a permitted response or failure. This gives
failed externals a semantic place without calling termination a state-to-state
step. Progress would additionally require availability of outcomes and the
appropriate state invariants; a total core classifier alone is insufficient.
:::

:::definition "proposed_relational_execution" (uses := "proposed_machine_relation, finite_machine_steps, unbounded_finite_execution") (tags := "proposal") (autoDeps := false)
Finite execution is an indexed prefix of successor inspections followed by
one terminal inspection. The trace is the runtime trace, not a second log
with an unstated agreement invariant. Exact counts support correspondence;
existence of some finite derivation can be the interface of a compiler theorem
that does not observe administrative step counts.

May-divergence means one coherent infinite branch. Must-divergence means every
maximal execution is infinite. Unbounded finite reachability is the current
`Diverges` property. Their relationships require explicit determinism,
branching and choice assumptions; none is inferred from a runner timeout.
:::

# Six proposed correspondence and adequacy results
%%%
tag := "proposed-semantic-results"
%%%

The initial core-correspondence target is all raw machine states, including
malformed cases. Any unavoidable helper or state restriction must be the
smallest named hypothesis, not an implicit admissibility filter. The two
directions below use the same declared domain.

The first five statements concern the proposed source relations. The sixth
connects an admissible source account to generated Wasm. No proof association
is attached to any of them.

:::theorem "core_relation_soundness_obligation" (uses := "core_step_function, proposed_core_relation") (tags := "proposal, open") (autoDeps := false)
For every state $`\sigma` and classification $`b` in the declared domain,
`coreStep σ = b` implies $`\sigma\Downarrow_{\mathrm{core}}b`.
All helper contracts and state restrictions used by the rules remain named
hypotheses. Internal, external and terminal classifications are included.
:::

:::theorem "core_relation_completeness_obligation" (uses := "core_step_function, proposed_core_relation") (tags := "proposal, open") (autoDeps := false)
For every state and classification in the same declared domain,
$`\sigma\Downarrow_{\mathrm{core}}b` implies `coreStep σ = b`.
Together with soundness this would validate the dispatcher against the rules;
it would not establish compiler adequacy or the safety of a trusted helper.
:::

:::theorem "core_relation_functionality_obligation" (uses := "proposed_core_relation") (tags := "proposal, open") (autoDeps := false)
For a state in the same helper/state domain as the correspondence results,
two core derivations have the same classification.
Determinism of the public machine judgment additionally requires functional
external outcomes; it is not a consequence of core functionality alone.
:::
:::proof "core_relation_functionality_obligation" (uses := "core_relation_completeness_obligation")
The proposed-to-executable direction would identify both classifications with
the same deterministic core result on the declared domain. This is a proof
plan, not an established functionality theorem.
:::

:::theorem "step_relation_graph_adapter" (uses := "proposed_machine_relation, core_step_graph_relation, finite_machine_steps") (tags := "proposal, open") (autoDeps := false)
When the successful response fragment of $`\mathcal X` agrees with an
external specification $`\mathcal E`, and on that same helper/state
domain, the proposed public successor
judgment is equivalent to `Step 𝓔`. Their indexed successor closures agree at
the same count for paths whose intermediate states stay in that domain; a
preservation theorem can supply this condition. This adapter concerns successor fragments; terminal failure
is handled by the separate public outcome interface.
:::
:::proof "step_relation_graph_adapter" (uses := "core_relation_soundness_obligation, core_relation_completeness_obligation")
Use both core-correspondence directions on the same domain, then lift the
successor comparison along paths that remain in that domain. These
correspondence and preservation obligations remain open.
:::

:::theorem "executable_relation_adapter" (uses := "proposed_machine_relation, proposed_external_outcome, proposed_relational_execution, executable_step_function, executable_evaluation") (tags := "proposal, open") (autoDeps := false)
Assume executable-core classifications imply the proposed independent core
judgments on the declared helper/state domain. An implementation whose
responses and failures both satisfy $`\mathcal X` then implements each public
relational inspection on that domain. Its executable prefixes whose intermediate states remain in the domain
transport at the same length. Under the same condition, including the terminal
inspected state, `ExecEvaluates` transports to finite relational evaluation. Existing success-only `Implements` remains sufficient
for the established successor theorem, but is insufficient for this statement
about failed calls.
:::
:::proof "executable_relation_adapter" (uses := "core_relation_soundness_obligation")
The independent-core correspondence is essential, including terminal
classifications. Split the executable inspection by core classification, use
the correspondence and the chosen response/failure's conformance, then lift
by induction over prefixes that remain in the domain. The existing
{bpref "execute_step_soundness"}[one-step] and
{bpref "exec_steps_soundness"}[prefix] results reach only the current
core-induced relation; they do not supply the independent/failure adapter.
:::

:::theorem "wasm_adequacy_obligation" (uses := "proposed_relational_execution, compiler_adequacy_boundary, w6_source_runtime_bridge") (tags := "proposal, open") (autoDeps := false)
For every compiler-supported entry and admissible related source/target entry,
each finite relational source evaluation is matched by generated Wasm with
the declared semantic ABI and observation relation. Faults and failed externals
are matched explicitly or excluded by a named admissibility condition.
The theorem must identify its compilation, external and finite-resource
premises. Source/target external compatibility must cover each admitted
response actually used by a source derivation; success-only `Implements`
does not ensure that a fixed target can reproduce every response allowed
by a larger nondeterministic specification. This is a proposed broader interface, not a replacement or newly
proved consequence of the current successful-return result.
:::

# The mathematical packages a broader proof needs
%%%
tag := "semantic-proof-organization"
%%%

:::definition "compiler_adequacy_boundary" (uses := "lcnf_program_strata, proposed_relational_execution") (autoDeps := false)
A compiler-facing admissibility package must state declaration identity and
arity, join hygiene, normalized case tables, value/runtime compatibility,
ownership validity, program-scoped globals and response admissibility. Each
field needs evidence from the compiler checkpoint or a validator. Structural
{name Fir.LeanIR.WellFormedAt}`WellFormedAt` alone is not this entire semantic package. Pass proofs must not
silently strengthen its meaning to make a local argument work.
:::

:::definition "semantic_adequacy_obligation" (uses := "compiler_adequacy_boundary, observation_equivalence") (autoDeps := false)
An adequacy statement identifies the source fragment and compiler checkpoint,
external world, data representation and observation projection that connect
FIR execution to native Lean behavior. Agreement with native Lean, C/Wasm, V8
or Talos is differential evidence for that statement, not its proof.
Earlier-phase `toMono` and `toImpure` semantics require their own value and
observation interfaces before cross-phase correctness can be instantiated.
:::

:::definition "w6_source_runtime_bridge" (uses := "compiler_adequacy_boundary, proposed_relational_execution, executable_relation_adapter") (autoDeps := false)
A future bridge from independent source derivations to the supported-export
relation must align program identity, arity, runtime ownership, external ABI,
world, trace and terminal observations. It should state whether it needs exact
source counts or only a finite derivation and the target silence rank.

The current W6 proof continues to consume executable source evaluation. An
independent relation can be adopted through checked adapters; its proposal
alone adds no prerequisite to that proof.
:::

The recovered architecture groups these obligations into an independent
control kernel, executable correspondence, compiler admissibility, observations
and finite execution, then a source/runtime bridge and Wasm adequacy. This is
a proposed mathematical organization, not an exclusive permitted route.
Pass consumers need the successor/indexed adapter, hygiene and observation
transport, including nullary-effect premises. Wasm consumers need finite and
terminal derivations aligned with the supported export and its rank. Shared
interfaces need coherent names, helper contracts, failure policy and module
placement. These consumer requirements preserve the old handshake's substance
without assigning operational ownership in the mathematical argument.

Before replacing a shared semantics, correspondence must be checked, consumers
must agree on the result shapes and admissibility projection, and a seeded
wrong dispatcher branch should be rejected by proof or independent validation.
A reused-helper mutation needs separate evidence. Integration, file leases
and publication follow the checkout's existing policy; they are not additional
mathematical edges.

# Ten questions that determine the admissible model
%%%
tag := "semantic-design-questions"
%%%

:::definition "card_independent_semantics" (uses := "relational_kernel_boundary, core_relation_soundness_obligation, core_relation_completeness_obligation") (autoDeps := false)
Independent rules should expose terminal success and external failure without
an executable-function premise. Their correspondence must name the program,
runtime and external assumptions. A dispatcher mutation tests the stated
independence; a helper mutation tests a different boundary.
:::

:::definition "card_nullary_admissibility" (uses := "nullary_cache_semantics, lcnf_program_strata") (autoDeps := false)
When does a call taking no arguments denote a persistent global constant?
The contract must cover effectful externals, cache identity and lifetime,
overapplication, recursive initialization, faults and cross-program runtime
reuse. Removing a dead nullary full application needs a named purity or
stuttering premise; the raw effectful example cannot simply be called a
compiler bug. Repeated calls and elimination must agree on world and trace.
Force-then-apply and direct overapplication must agree or have an explicit
exclusion premise.
:::

:::definition "card_program_admissibility" (uses := "compiler_adequacy_boundary") (autoDeps := false)
Which invariants follow from compiler checkpoints, and which from validators?
Inventory call/entry arity, declaration classes, join scope and freshness,
case normalization, value/runtime compatibility, ownership and persistence.
Every theorem names its stratum and each consumed fact's supplier. Malformed
raw syntax needs deliberate fault semantics or an explicit exclusion, not a
hidden strengthening of `WellFormedAt`.
:::

:::definition "card_external_runtime_contract" (uses := "external_request_protocol, external_resumption, observation_equivalence") (autoDeps := false)
An admissible response must preserve references reachable from environments,
frames, globals, requests and results, keep allocation fresh, and represent
its result with the expected type and ownership. Specify whether it replaces
a whole heap or describes a constrained delta, and how world and trace change.
Success and failure need explicit effect rules. The theorem's external
compatibility law must cover the related request/runtime pairs it uses;
unrestricted foreign relations provide no address abstraction automatically.
:::

:::definition "card_observation_relation_laws" (uses := "observation_equivalence, card_external_runtime_contract") (autoDeps := false)
Which laws of `ObservationRel` does each compiler proof need? Dead allocation
and location-renaming examples motivate reflexivity, inverse/composition and
external-step transport, but any claimed law needs a named theorem and its
scope. The observable roots come from returned values and event arguments or
results; fault diagnostics contribute no heap roots. Decide explicitly which
reference-count and ownership metadata remains observable. The current
`ObservationRel` already preserves reference count, liveness and persistence;
a different policy requires a separately reviewed interface, not a local
weakening of that relation.
:::

:::definition "card_join_environment_discipline" (uses := "join_point_execution, lcnf_program_strata") (autoDeps := false)
Why does name-based lookup with jump-site environment overlay implement the
intended lexical join? Connect alpha-renaming and compiler hygiene to the
lookup identity used by execution. Characterize live versus stored environment
growth in repeated join loops. Any storage optimization must preserve the
independent rules, rather than become a semantic change by accident.
:::

:::definition "card_closure_metadata_audit" (uses := "closure_application_semantics, compiler_adequacy_boundary") (autoDeps := false)
The unique/shared closure helpers transfer or retain captures. Local guards do
not yet supply the full alias-safety theorem: two aliases must preserve capture
liveness and required counts. Decide whether stored arity is validated or
redundant, and tie initial closures to the current declaration table and
program. Constructor- and global-reachable closures need coverage as well as
directly held ones; stale names or metadata must not silently dispatch to an
incompatible declaration.
:::

:::definition "card_divergence_notions" (uses := "unbounded_finite_execution, proposed_relational_execution") (autoDeps := false)
A nondeterministic machine can choose arbitrarily large finite countdowns and
still have no infinite execution. Such a case separates unbounded finite
reachability from may-divergence. May and must behavior remain different even
when a branch exists. Any equivalence or preservation theorem states its
branching, determinism and choice assumptions and the precise nontermination
property it preserves.
:::

:::definition "card_fuel_laws" (uses := "fuel_runner_accounting, run_done_soundness") (autoDeps := false)
Beyond successful-run soundness, prove completion at a stated fuel bound for
finite `ExecEvaluates`, monotonic success at larger fuel, and reachability of
the state returned by `outOfFuel`. Counts and experiments must include the
extra terminal inspection. These are proposed laws about runner fuel, not new
claims established by the existing three theorems.
:::

:::definition "card_semantic_debug_experiments" (uses := "card_nullary_admissibility, card_closure_metadata_audit, card_external_runtime_contract, card_divergence_notions") (autoDeps := false)
A proposed adversarial campaign covers nullary effects and overapplication,
cache/program isolation, recursive initialization, closure aliases and stale
metadata, malformed responses and IR, countdowns, alpha-renaming, heap
isomorphism and minimal fuel. Each record identifies its hypothesis, program
stratum, source and compiler revisions, inputs or generation seed, exercised
features, participating engines, observation projection, exact command,
retained artifacts, outcome and interpretation. Corpus coverage counts are
revision-specific.

The proposed differential and metamorphic campaign generates well-formed,
closed impure LCNF programs under an explicit size bound and compares their
observations with a held-out oracle corpus. The generator and oracle stay
independent of the implementation proof dependency graph. This tests whether
the candidate model and its stated assumptions survive cases not chosen by
the proof's construction.

Candidate transformations include alpha-renaming, join-loop unrolling,
reordering independent lets, direct application versus partial-then-closure
application, case-alternative permutation and balanced reference-count
transformations. Each needs its own equivalence conditions: renaming preserves
binding identity; unrolling preserves join scope and effects; reordered lets
have no binding, heap or effect dependency; application variants preserve
arity, cache effects and ownership; case permutations preserve the selection
policy; balanced counts preserve liveness, persistence and ownership. These
are proposed test families, not unconditional rewrite laws.

On a mismatch, shrink syntax, the runtime heap, external response choices and
trace prefixes independently, retaining a replayable seed and the exact
invariant assumptions. Seeded mutations of dispatcher branches and runtime
primitives test different layers; a suite that misses either kind of seeded
error supplies no validation of that layer.

Optional breadcrumbs identify declaration, control, span and compact frames
without changing semantic observations. Dispatcher and runtime mutations need
separate detection; join loops, deep lets and overapplication measure
storage/frame growth separately from denotational correctness. These are
planned experiments, not evidence that the campaign has already run.
:::

Together these questions retain the research draft's semantic agenda. The
remaining earlier-phase question asks what semantics and value relations
support `toMono` and `toImpure`; the publication question asks which pass and
Wasm cases form a small coherent result. Choosing such cases does not resolve
the independent-rule, adequacy or metadata questions by itself. Evidence and
reproduction are collected in the appendices rather than in a second proof
status registry.
