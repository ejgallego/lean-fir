import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.W6

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Frontier explanations and acceptance cases" =>
%%%
tag := "frontier-cases"
%%%

This chapter specifies useful selected-goal explanations. Its original queue
and status evidence was measured at FIR `4b260be59`, VBP
`b2c83f7f14d8d247783bd71421b1215ae2ac8916`, Lean 4.34.1. That dated report
has reproduction inputs in the {ref "pr475-status-cases"}[completion evidence cases]. The scenarios below describe
desired explanations, not newly run status-transition tests or a claim about
latest upstream behavior.

# Start with a selected goal

## Current capture: compiler preservation

The current Nat capture separates three results that a useful frontier must
keep distinct:

:::table +header
*
  * Result
  * Evidence or next compiler action
*
  * {bpref "nat-add-capture-totality"}[Captured source execution]
  * Checked from two decoded Nat inputs, with separate source-heap preservation and runtime-effect results. Reuse this evidence; it does not construct a compiled execution.
*
  * {bpref "nat-add-compiler-preservation"}[Compiler preservation]
  * The {bpref "nat-add-preservation-of-lowering"}[conditional proof] covers represented invocations with space for the result. Prove {bpref "nat-add-supported-lowering"}[successful lowering], {bpref "nat-add-canonical-type-recognition"}[canonical object ABI recognition] and {bpref "nat-add-cache-collector-empty"}[source cache emptiness] for this capture.
*
  * {bpref "nat-add-export-instance"}[Encoded-sum application corollary]
  * Later composition of compiler preservation with the available source execution/decoding theorem. Its source-totality ingredient is not a prerequisite of compiler preservation.
:::

Successful source execution is the antecedent being preserved, rather than an
unexplained admission/readiness certificate. The fixed-capture proof need not
wait for a general Nat-fragment checker or {bpref "validated-return"}[general
return assembly]. It must still prove the concrete entry, operation/invariant,
implementation and resource facts it consumes. Its reviewed input domain does
not automatically establish the broader `P_success`, faults or divergence.
This is a current reading case, not a newly executed VBP status test.

## General assembly as a selected goal

For {bpref "validated-return"}[], the composition is written and checked;
the external specification and admission construction remain incomplete.
A useful answer should identify what would advance this goal and why.

:::table +header
*
  * Work item
  * Local evidence
  * Useful next action
*
  * {bpref "external-spec"}[external-spec]
  * An explicit definition hole; intended primitive semantics under review
  * Review clauses, implementation coverage and retained assumptions using the {ref "external-domains"}[external-domain account].
*
  * {bpref "admission-closure"}[admission-closure]
  * An elaborated theorem with a direct proof hole and an unsettled specification dependency
  * Review its statement and develop the authored branch/invariant plan; a frozen contributor task is premature.
*
  * {bpref "validated-return"}[validated-return]
  * Checked assembly using incomplete specification/proof ancestors
  * Work on those prerequisites and recheck their consumer when they change; its existing body needs no independent proof task.
*
  * {bpref "provenance-closure"}[provenance-closure]
  * Prose target, now split into static coverage and semantic preservation plans
  * Review the {ref "provenance-design"}[shared interfaces and alternatives] before fixing formal signatures.
*
  * {bpref "heap-miss-closure"}[heap-miss-closure]
  * Prose target with checked entry/return/publication ingredients
  * Review the documented maintained relation; compose general heap-result admission. Accepted W6 `f6850d79f` already retains the fresh saved validated caller; the unassociated newer result is identified in the heap/caller chapter.
:::

The last two rows are authored subproblems of admission. Their detailed
{ref "heap-caller-invariant"}[heap/caller account] distinguishes accepted
construction/caller progress from the remaining central admission assembly.
These accepted results remain cited source evidence without direct Blueprint
Lean associations.

The concrete {bpref "stored-export-instance"}[] has a separate current proof
route through program-specific admission and {bpref "conditional-return"}[].
Its scope is every related admitted input of one fixed program. Later
specialization of the general {bpref "validated-return"}[] is a planned proof
replacement; a frontier must not add that unfinished theorem as the independent
instance's prerequisite. The {ref "retained-example-boundary"}[concrete account]
distinguishes existing source/initializer theorems from this open whole-export
claim and finite execution validation.

The
{ref "admission-coverage"}[coverage chapter] now accounts for all twenty audit
rows, including other open families. Neither table claims an exhaustive minimal
frontier or a kernel-checked decomposition. Statement design and exploratory
proof work may proceed together; an unsettled specification need not serialize
every activity. The graph alone does not establish mathematical independence.

# Keep paths and their evidence

Read each arrow below as “consumer needs prerequisite”:

```
validated-return -- statement, inferred --> external-spec
validated-return -- proof, inferred -----> admission-closure
admission-closure -- statement, inferred -> external-spec
admission-closure -- proof, authored ----> provenance-closure
admission-closure -- proof, authored ----> heap-miss-closure
```

Deduplicate {bpref "external-spec"}[external-spec] as a work item while retaining both reasons it
matters. Show an immediate prerequisite and its proposed subproblems together,
preserving statement/proof axes and inferred/authored origin. An empty edge
list for a prose target does not establish a settled statement or independence.

{bpref "address-space"}[] and {bpref "finite-runtime"}[] are retained execution
conditions, not requests to prove those bounds universally.
{bpref "conditional-return"}[] is reusable for its stated assumptions.
{bpref "fault-closure"}[] and {bpref "resident-linking"}[] are outside this
successful-return goal's prerequisite cone. Selecting {bpref "closed-export"}[]
adds fault work; selecting resident linking adds another implementation boundary.

The captured identity gives a concrete test of how an agent explains retained
hypotheses. Its {bpref "uint64-identity-export-from-related-runtime"}[execution theorem]
is proved for every input and initially related runtime/store with a clear
failure channel, under three static equations. Its
{bpref "uint64-identity-export-instance"}[unconditional instance] remains open.
A useful selected-goal explanation should distinguish:

:::table +header
*
  * Question
  * Required explanation
*
  * What is already proved?
  * Named source return and exact concrete export return, assuming successful lowering, symbolic validation and exact parameter classification. The adapted output is derived; its exact body preserves the whole target store. The initial runtime relation and clear failure channel remain hypotheses.
*
  * Which facts still need proofs for this capture?
  * The {bpref "uint64-identity-parameter-classification"}[parameter classifier], {bpref "uint64-identity-lowering"}[lowering success] and {bpref "uint64-identity-adaptation"}[adaptation of the lowered output]. The lowering calculation now reduces to classification and the {bpref "uint64-identity-type-scope"}[signature scope check]; the checked adapter calculation reduces adaptation to {bpref "uint64-identity-symbolic-validation"}[symbolic validation]. For identity, the remaining validation proof must establish the {bpref "uint64-identity-cache-names"}[cache-table equation] and apply the {bpref "symbolic-validator-straight-line-equations"}[production validator equations] to its generated body.
*
  * Is result classification another independent task?
  * No. The {bpref "uint64-identity-result-classification-from-parameters"}[checked implication] derives it from parameter classification because the capture's result and parameter have the same type. The parameter equation itself is still open.
*
  * Does the conditional execution proof depend on closing those goals?
  * No. They are hypotheses of that theorem. Proving them is part of constructing the unconditional instance, whose proof plan links the corresponding open goals.
:::

The scope and cache-table goals also test whether an agent can identify a
missing proof interface without declaring the compiler definition incomplete.
Both functions exist and execute. Their partial implementations currently lack
the kernel equations needed for these closed facts. A repair must preserve the
production computation; adding another checker or an assumption would not close
the displayed goals.

This is an acceptance scenario for CLI/API consumers, not a claim that graph
status alone encodes every hypothesis or its quantifiers. In particular, an
agent must preserve each theorem's stated entry conditions, its actual compiled
module outputs and the distinction between impure LCNF execution and the
separate original-Lean semantic bridge.

## Distinguish a compiler obligation from an invocation condition
%%%
tag := "identity-premise-reading-case"
htmlSplit := .never
%%%

A useful frontier explains *why* a condition appears, not just which node is
complete. The identity gives three different cases:

:::table +header
*
  * Condition
  * Role in this example
  * Consequence for the next action
*
  * Exact parameter classification, successful lowering and symbolic validation
  * Facts about one fixed captured program and its actual compiler output
  * Prove them once to remove the compiler assumptions from the fixed-instance guarantee.
*
  * A source `UInt64` scalar and its matching `i64` argument
  * The allowed argument domain, characterized by the checked {bpref "uint64-identity-argument-shape"}[argument relation theorem]
  * Retain this input condition; proving that every source value has this representation would be false.
*
  * Initially related runtime/store and clear failure channel
  * The state contract of {bpref "uint64-identity-export-from-related-runtime"}[the stronger execution theorem]
  * Establish it for a particular invocation, or use the earlier initialized-store result which constructs its own entry relation.
:::

The last two rows are not missing proofs inside the conditional theorem. They
define which invocations it covers. A work queue that presents them as universal
lemmas to discharge would change the intended guarantee. Conversely, a complete
conditional theorem does not prove the first row for the captured program.
The {bpref "uint64-identity-export-instance"}[fixed-instance goal] records that
remaining work.

### A reproducible agent-reading case

At FIR `b877b1fbd43370eef696c4893a40ae395b067c2f`, on Lean 4.35.0 and VBP
`7bd0c10f0b77d75ab81fe2a2005f6a6428983d27`, the persisted-site check and the
public CLI/API resolve the three new identity results as complete while the
eight existing static/package/instance goals remain unassociated. The old
node statuses are unchanged. This checks the current development artifact,
not the separate VBP data-model redesign. It is a tool-interface check, not
an independent reader study.

Start with `vbp query status uint64-identity-export-from-related-runtime`,
then request its full node and associated declaration. Follow
`vbp query uses uint64-identity-export-instance` to the remaining fixed-program
work. A correct explanation must recover the following distinctions:

* The adapted module is fixed before the runtime and input are chosen.
* The new execution theorem permits an existing related runtime; the earlier
  initialized-store theorem has a narrower entry statement and remains valid.
* The target-run theorem preserves *any* store, but source/target correctness
  additionally requires a runtime relation and clear failure channel.
* The source machine returns a single `usize` argument too; that fact does
  not admit it at the `uint64` ABI.
* The proof of an empty cache table *from* symbolic validation cannot discharge
  the independent cache-table obligation *used to prove* that validation.

Compact completion status alone cannot answer these questions. The theorem's
type and informal statement carry its quantifiers and premises; its proof plan
explains which obligations would remove the remaining compiler assumptions.
An agent-facing view should return those together with status and dependency
intent, preserving the distinction between an open construction goal and a
retained invocation condition. This is a requirement for evaluation, not a
claim that VBP already infers premise roles.

# Selecting the full closed export

{bpref "closed-export"}[] has the broader property $`P_{\mathrm{closed}}`:
finite-prefix agreement, exact returns and corresponding source semantic faults.
Its selected-goal advice must cover all three components:

:::table +header
*
  * Component
  * Existing consumer and remaining work
*
  * Finite prefixes
  * {bpref "rooted-steps"}[] retains world and ordered trace agreement once compiler admission and the entry/resource conditions are supplied.
*
  * Successful returns
  * {bpref "validated-return"}[] assembles the selected-ABI return contract; its external specification and admission construction remain incomplete.
*
  * Semantic faults
  * {bpref "conditional-fault"}[] consumes a fault-simulation certificate. {bpref "fault-closure"}[] must construct the fault evidence and executable trap from compiler validation and the maintained relation, including source/concrete external-failure agreement.
:::

The rough fault plan includes terminal leaves, transport through successful
prefixes and trap/export adequacy. Its interface alternatives are in
{bpref "fault-closure"}[] and the {ref "fault-safety"}[fault/safety account].
The successful-response external specification alone supplies no agreement for
external `.error` outcomes. Target-only failure exclusion (T4S) is a distinct
claim; it needs an explicit statement and its own justification when included
in a selected goal. Neither terminal-return closure nor an operation audit
establishes the full fault theorem. Resident implementation, encoding and
released artifacts remain further boundaries.

# Evidence comes before advice

The reviewed candidate recommended proof work for both the admitted admission
theorem and the already-written return assembly. It also recommended proof
work for prose targets without formal signatures. A single `nextStep` field
did not distinguish a local hole, inherited incompleteness, or statement design.

A separate classifier bug at that candidate lost proof-gap evidence when a
statement dependency was incomplete. The inspected admission and return bodies
were available: one contained a direct hole and the other did not, yet both
exported only statement/dependency evidence. The
{ref "pr475-status-cases"}[independent-axis reproduction] identifies the pipeline
scoping error. The classifier must
preserve the evidence before frontier logic derives advice; a graph algorithm
should not compensate for evidence discarded earlier.

For hidden imported bodies, a cached {name}`sorryAx` footprint can establish
incompleteness without locating a direct hole in the consumer. Preserve that
uncertainty or consult evidence captured when the body was available. Absence
of a direct marker alone cannot certify local completion.

# What a frontier explanation must contain

1. What is locally present: prose, elaborated statement, unfinished definition
   or proof, or checked composition, with declaration and source location.
2. What is incomplete: direct/inherited evidence and statement/proof axes,
   including simultaneous gaps and any uncertainty about imported bodies.
3. Why it matters to the selected goal: a dependency path with its origin and
   intent, including the difference between a plan and checked dependencies.
4. What can start: statement design, local proof, prerequisite work or consumer
   rechecking, without hiding unsettled interfaces.
5. What must be reviewed before contribution handoff: exact statement and
   revision, environment and consumer. An owner, priority or tag is insufficient.

These are acceptance questions, not a proposed storage schema. Existing tags
record editorial review notes; this experiment does not give arbitrary tag
strings new automatic readiness semantics.

# Eight acceptance cases
%%%
tag := "frontier-transitions"
%%%

These preserve the original eight cases while linking to the current argument.
“Complete” and “revise” rows are hypothetical transitions to evaluate against a
future implementation; no proofs or specifications were changed to run them.

:::table +header
*
  * Case
  * Expected explanation or transition
*
  * Case 1: {bpref "external-spec"}[external-spec] as it stands
  * Definition/statement design, with intended semantics and source; its sorry body is not an ordinary theorem proof task.
*
  * Case 2: {bpref "admission-closure"}[admission-closure] as it stands
  * A local proof hole and an unsettled specification coexist. Exploratory proof/design work is allowed; immutable external task publication is premature.
*
  * Case 3: {bpref "validated-return"}[validated-return] as it stands
  * A checked assembly with incomplete dependencies, linked to {bpref "external-spec"}[external-spec] and {bpref "admission-closure"}[admission-closure]; no independent task to rewrite its existing proof.
*
  * Case 4: Provenance and heap targets as they stand
  * Formal statement/design work with authored routes and review notes. Complete graph prerequisites do not supply missing Lean signatures.
*
  * Case 5: Complete {bpref "external-spec"}[external-spec] while preserving its signature
  * Recompute statement dependencies. Admission's direct proof hole remains, and return still waits on admission.
*
  * Case 6: Complete the admission proof
  * Recheck the consumer and recompute Lean status and dependencies. Review obsolete authored plan edges rather than leaving unexplained blockers.
*
  * Case 7: Revise either statement
  * Identify the changed source revision and recheck consumers. Prior successful assembly is evidence for the previous statement.
*
  * Case 8: Select closed-export instead
  * Include fault work and its path. Successful-return completion does not establish the broader theorem.
:::

FIR's trust policy and accepted integration evidence are separate from these
completion/readiness explanations. Passing a local proof check does not by
itself satisfy those gates or publish a contribution task.

# Relation to the VBP findings and formalization roadmap

BP-FIR-03 concerns actionable stage and contributor readiness; BP-FIR-06 concerns
selected-goal paths; BP-FIR-08 concerns compact node inspection with status and
reasons. BP-FIR-09 supplies the transitive-hole baseline; the mixed-axis report
adds a distinct classifier case. BP-FIR-10 concerns statement revisions, and
BP-FIR-11 the scope/evidence of a proposed decomposition. The
{ref "evaluation-findings"}[acceptance cases] contain their reviewed revisions
and useful reproduction inputs.

The proposed upstream formalization roadmap asks for completion to exclude a
known {name}`sorryAx` dependency, preservation of independent gap evidence, and
frontier answers with justified actions and valid explanatory paths. Its
extraction boundary must account for uncertainty; proposed frontier laws must
also address cycles, missing nodes and unsettled statements. These are proposed
properties and design questions, not laws proved by this FIR documentation.

The immediate review is case by case: establish the evidence, explain the
mathematical work, and then decide whether existing authoring/query surfaces
suffice or a VBP change is needed. The status-classifier correction and the
frontier-algorithm design remain separate upstream concerns.
