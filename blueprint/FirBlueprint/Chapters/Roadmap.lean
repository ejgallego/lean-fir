import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.W6

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Development roadmap" =>
%%%
tag := "development-roadmap"
%%%

The paper begins with {ref "compiler-argument"}[the guarantee and scope],
then defines the {ref "source-machine"}[source machine] and
{ref "source-execution"}[execution and observations].
{ref "target-refinement"}[Target refinement] leads to
{ref "worked-examples"}[worked theorems] and the
{ref "compiler-proof"}[selected-program and general proof argument].
This roadmap is the development appendix to that account, rather than another
entry point.

The mathematical statements and open obligations appear in the paper and
{ref "w6-formal-catalog"}[technical catalog]. The
{ref "semantic-research"}[semantic research chapter] distinguishes independent
source semantics and native adequacy from the current executable-machine and
Wasm results. Navigation here adds no planning dependencies to the graph.
A checked conditional lemma, an unsettled statement and a completed endpoint
remain different milestones.

The {ref "documentation-migration"}[source and evidence boundaries] distinguish
this maintained account from production definitions, owner audits and build
instructions. Proof work follows the current checkout's ownership rules; tool
evaluation asks whether the graph can explain the argument and its holes.

# Blueprint work: capture, review, evaluate

## 1. Make the selected argument recoverable

Start with {bpref "compiler-return-preservation"}[the intended public theorem]
and its open status. Compare {bpref "validated-return"}[] with that goal,
including its conclusion, retained execution assumptions, unfinished
specification and admission proof.
The {ref "w6-invariant-design"}[invariant questions] are motivated by the
guarded step proof, rather than introduced as an unexplained list of predicates.
The formal slice already exposes {bpref "external-spec"}[] and
{bpref "admission-closure"}[] as holes. Explain how the broader
{bpref "closed-export"}[] adds faults and how {bpref "resident-linking"}[]
adds another implementation boundary.

The {ref "admission-coverage"}[Admission coverage chapter] now maps all twenty audit rows to existing
ingredients and open obligations, reviewed at experiment FIR `93c2e7ec7` with accepted-main comparison at
`8f4222cb2`. Four previously
unrepresented families have explicit nodes: {bpref "direct-let-closure"}[],
{bpref "closure-call-closure"}[], {bpref "object-field-closure"}[] and
{bpref "scalar-field-closure"}[]. This closes the inventory gap in the prose;
it does not prove exhaustive assembly or preservation of the required invariant.

The {ref "provenance-design"}[shared provenance argument] now separates the
precise row's construction/coverage from semantic preservation and its existing
call/return consumers. Producer, projection and join transfer rules and the
checked-program alternatives are documented; their final formal signatures
still require mathematical owner review.
The {ref "external-domains"}[external-domain account] and
{ref "frontier-cases"}[frontier acceptance brief] now have rendered destinations.
The {ref "heap-caller-invariant"}[maintained heap/caller invariant] covers
construction regions, retained caller entries and publication alternatives.
The {ref "proof-scope"}[proof scope and boundaries] places this selected W6
argument within pass correctness, observations, trust and resident generation.
The accepted-main source review is dated 2026-10-05 at `8f4222cb2`; current
associations use the accepted-pin package and checkout described in the W6
chapter. Historical candidate evaluations retain their original environments.

## 2. Encode the reasoning behind open work

For each open obligation, capture the intended statement, retained hypotheses,
proposed argument, prerequisites, intended consumers and unresolved choices.
Use formal stubs where the statement is sufficiently understood; keep unsettled
alternatives explicit rather than freezing a guessed signature. Review whether
every missing premise has a visible obligation and a path from its consumer.

The existing Nat slice is a useful example: {bpref "nat-add-realization"}[]
proves handler behavior, {bpref "nat-add-admission"}[] proves a conditional
bridge, and {bpref "nat-add-site"}[] records the missing input construction.
The immediate Blueprint task is to make that distinction understandable and
queryable. Selecting its next lemma belongs to the FIR proof track below.

The rendered chapters capture the branch subfamilies, maintained heap/caller
relations, provenance transfer choices, external clauses, frontier cases and
{ref "statement-revisions"}[statement revision workflow]. Their open items
are mathematical/design questions.

Move conclusions and live design choices into their existing rendered account
as they are reviewed, with the source needed to assess the claim.

## 3. Turn each representation difficulty into a VBP acceptance case

First try existing declarations/stubs, associations, statement/proof `uses`,
dependency intent, owners, groups, tags and prose references. Mathematical
edges express dependencies; `bpref` links express navigation and planning.
Tags can record editorial review state but do not change computed readiness.

Evaluate these concrete cases, one at a time:

* *Hole evidence:* preserve statement and proof gaps simultaneously, including
  direct and inherited evidence. A checked assembly with incomplete prerequisites
  must remain distinguishable from an admitted local proof.
* *Selected-goal frontier:* explain what advances {bpref "validated-return"}[],
  why it matters, and whether statement design, proof, or consumer review remains.
  Retained resource assumptions must remain visible as conditions.
* *Dependency meaning:* preserve authored/inferred origin, statement/proof axis
  and auxiliary intent; make the overview's incomplete branch coverage clear.
* *Revision and contribution readiness:* identify the reviewed statement and
  environment. Keep a stable label while identifying changes to its statement.

For each case, record what current VBP can express, what requires prose, the
observed limitation at an exact revision, and the desired behavior. Distinguish
a correctness bug from a missing feature or an authoring problem before
requesting upstream work. The {ref "evaluation-findings"}[numbered evaluation findings] and
{ref "formalization-roadmap"}[formalization roadmap] make these cases
discoverable. Reproduction inputs and reviewed revisions belong with their
cases; historical review chronology remains in Git. Earlier observations
describe their tested revisions, not the latest upstream state.

The proposed upstream formalization roadmap covers completion soundness,
preservation of gap evidence and justified frontier explanations. These remain
proposals; this experiment does not establish those laws.

## Working agreement and review criterion

Keep the authoritative target statements, holes and proof plans in the
Blueprint. Use Lean and existing FIR gates for proof/trust evidence. Do not
build a second status database or a local replacement for VBP analysis.
Prioritize concrete compiler obligations and record how each proof advances its
preservation consumer. Proof implementation and Blueprint authoring follow the
current user instructions and lane assignments.

Review a case by asking: can a reader explain the target, remaining work,
retained assumptions, design alternatives and route to its consumer without
recovering the chat history? The maintainer's most useful input is correction
of that mathematical account and prioritization of the resulting VBP cases.
The authoring work and evidence collection can proceed autonomously.

# FIR proof roadmap being documented

This track records mathematical development, proof owners and the current
compiler frontier. Live lane assignments follow the repository's coordination
state and current user instructions. The milestones below explain the proof
priorities and their consumers.

## Complete the captured scalar instance

For the {bpref "uint64-identity-fixture"}[fixed captured identity],
{bpref "uint64-identity-named-source-return"}[named source return] is proved for
every `UInt64` input and arbitrary initial source runtime, preserving that full
runtime. The {bpref "uint64-identity-export-from-related-runtime"}[execution theorem]
connects the named source invocation to concrete Wasm execution for every input
and any initially related runtime and store with a clear failure channel.
Its static inputs are successful lowering, symbolic
validation of the actual output and exact parameter classification. It
constructs one adapted module before the input is chosen. The
{bpref "uint64-identity-result-classification-from-parameters"}[result-classifier implication]
derives public result classification from the parameter equation, using the
capture's equal result and parameter types.

The {bpref "uint64-identity-generated-export-of-pipeline"}[joint construction]
now derives the generated parameter row and supported export at the same
context and symbolic function. The
{bpref "uint64-identity-package-of-pipeline"}[conditional package theorem]
derives empty imports and host resolution; adaptation supplies validation.
The checked {bpref "uint64-identity-closure-flow"}[closure-flow equation] supplies
another construction input. These are consequences of the retained static
facts, rather than additional certificates for an execution caller to provide.

The execution theorem still has three input equations, but the proof plan now
opens up their internal checks. The
{bpref "uint64-identity-lowering-of-type-scope"}[checked lowering theorem]
derives lowering success from the
{bpref "uint64-identity-parameter-classification"}[parameter classifier] and
{bpref "uint64-identity-type-scope"}[signature scope check]. The scope check
calls Lean's partial free-variable collector and lacks a usable equation for
the constant type in this stack. No native decision assumption is added.

The checked {bpref "uint64-identity-adaptation-of-validation"}[adaptation theorem]
now reduces the adapter's success to
{bpref "uint64-identity-symbolic-validation"}[symbolic validation] of the
lowered output, together with classification. It calculates the actual target
translation and its Talos validation. The remaining FIR validation proof must
establish the {bpref "uint64-identity-cache-names"}[cache-name equation] and
check the local read and return, including the absence of labels. The compiler
cache collector remains partial. The now-checked symbolic instruction and
label-collection equations still need to be applied to this identity proof.

Validation already {bpref "uint64-identity-cache-names-of-validation"}[implies
cache emptiness] for this module, because its only function is not nullary.
That consequence helps construct the adapter output once validation is given;
it cannot be used circularly to prove validation. These open checks remain
prerequisites of the {bpref "uint64-identity-export-package"}[closed package construction].
That will discharge the remaining premises of the
{bpref "uint64-identity-export-instance"}[fixed export instance]. This scalar
route needs no general entry frame or uniform compiler admission law. Relating
the original Lean function to its capture, and proving the general compiler
theorem, remain separate obligations.

The scalar entry domain is now characterized by the checked
{bpref "uint64-identity-argument-shape"}[argument equivalence]. The
{bpref "uint64-identity-entry-from-arguments"}[entry construction] derives
source binding, related initial states and arity from that simple argument
relation and the same static generated-row/classifier evidence. The
{bpref "uint64-identity-untyped-source-return"}[source machine's larger domain]
is deliberate: the {bpref "uint64-identity-same-carrier-not-entry"}[same-carrier
diagnostic] demonstrates why a compiler entry contract must retain semantic
value shape, not just argument count and physical lane width. None of these
results closes the outstanding static compiler checks.

## Concrete plan: compilation contract before larger examples

The {ref "compilation-input-plan"}[ordered action plan] starts with the compiler
input, actual generated package and represented invocation, with local readiness
derived by the proof. The existing check map and source/backend judgments
organize reusable facts, beginning with a finite Nat source predicate and
body membership check independent of the production guard.
The proposed {bpref "compilation-source-contract"}[source contract] and
{bpref "compilation-backend-domain"}[backend domain] still require general
operational and compiler coverage laws;
{bpref "compilation-evidence-soundness"}[evidence soundness] is a proof obligation.
The first fixed Nat-add preservation proof can establish its needed facts
directly; a new general checker and whole-fragment soundness theorem are not
gates to it. Compare its input scope with the existing successful-export
property before claiming that broader instance.

The {ref "nat-input-rules"}[check map and first mathematical rules] distinguish proved
pipeline implications from finite Nat source rules, a conservative backend
profile and a source invocation relation with a fresh allocation cursor. The
fragment is small enough for syntax and fixed signatures to determine a finite
derivation. The {bpref "nat-fragment-body-check"}[body reflection theorem]
checks that finite membership problem. The checked
{bpref "nat-fragment-support-split"}[uniform support split] proves closure-flow
and reuse-capacity safety for every fragment member, leaving precisely the
production declaration checks for {bpref "nat-fragment-guard-coverage"}[guard
coverage]. Whole-fragment operational soundness remains open.

The {bpref "nat-add-capture-shape"}[actual parameterized Nat-add capture] now
matches that fragment. Its {bpref "nat-add-capture-totality"}[complete named
source execution] takes exactly five transitions from two decoded inputs, and
{bpref "nat-add-capture-preservation"}[source-heap preservation] is separate.
The next bounded static obligation is
{bpref "nat-add-compiled-package"}[actual compilation/package construction].
Its {bpref "nat-add-capture-static-checks"}[closure-flow, reuse-capacity and
external-parameter retention equations] are now available. They do not close
ABI classification. The checked
{bpref "nat-add-support-of-canonical-abi-scope-and-retention"}[production support proof]
reduces declaration support to canonical ABI recognition, the empty-scope type
equation and the two {bpref "nat-add-entry-parameter-retention"}[entry-parameter
retention equations]. These remain explicit inputs to the proof. The
{bpref "nat-add-direct-external-uses"}[two exact external operand positions]
are checked, and the
{bpref "nat-add-retention-of-direct-external-use-rule"}[joint retention consumer]
reduces those entry equations to the open
{bpref "direct-external-use-blocks-universal-erasure"}[production direct-use law]
and the canonical non-sink equation. The structural erasure flag of an
external parameter is false even for raw `void`, so it cannot replace that
non-sink premise. The individually tagged obligations
are {bpref "nat-add-canonical-type-recognition"}[canonical recognition],
{bpref "nat-add-type-scope"}[type scope],
{bpref "nat-add-parameter-classification"}[parameter rows],
{bpref "nat-add-effective-result"}[effective results],
{bpref "nat-add-supported-lowering"}[actual supported lowering] and
{bpref "nat-add-symbolic-validation"}[validation of that output]. The selected
ABI probe confirms the expression-equality boundary; separate entry-use probes
stop at the private partial erasure core. A fresh executable
{bpref "nat-add-compiled-package"}[capture pipeline witness] passes lowering,
symbolic validation, adaptation and host resolution; the corresponding kernel
pipeline-success equations remain open.
For any module returned by lowering, the
{bpref "nat-add-generated-module"}[generated-module theorem] identifies
the sole export as the captured entry. Its
{bpref "nat-add-generated-instructions"}[six instructions] read the two operands,
call the sole import `Nat.add`, bind its result and return it. The runtime
operation table is empty.
The conditional validator results identify its
{bpref "nat-add-validation-call-signature"}[indexed call signature],
{bpref "nat-add-validation-local-rows"}[actual local rows and index], and
{bpref "nat-add-validation-stack-operands"}[operand-stack primitives].
The executable regression checks every prefix of the actual generated body
and rejects a copy missing its second argument read with stack underflow.
Actual lowering also fixes the
{bpref "nat-add-lowering-metadata"}[ancillary module fields]. The checked
{bpref "nat-add-validation-remaining-goals"}[remaining-goals equivalence]
reduces whole-module validation exactly to an empty source cache table and
validation of the actual sole function. For this output, every callable
signature has parameters, so {bpref "nat-add-validation-cache-boundary"}[cache
validity requires emptiness]. The independent
{bpref "nat-add-cache-names-of-collector-equations"}[source calculation]
has a checked consumer of the open
{bpref "cache-collector-direct-call-equations"}[production collector laws];
{bpref "nat-add-validation-module-shape"}[module shape] passes once that cache
equation is supplied. The production
{bpref "symbolic-validator-straight-line-equations"}[checker equations] are
now checked. The actual {bpref "nat-add-validated-body"}[body traversal] has
no labels and returns a terminal flow with no escaping branch; the
{bpref "nat-add-validated-function"}[generated function validates] under
successful lowering and canonical ABI recognition. The stronger
{bpref "nat-add-validation-iff-cache-empty"}[module equivalence] therefore
leaves only source cache-table emptiness under those two hypotheses.
The regression independently rejects an invalid initializer and unknown
export in copies of the actual output. The complete
{bpref "nat-add-symbolic-validation"}[validation theorem] remains open.
The unused forwarding conjunct is not a prerequisite. The `proof-interface`
tag denotes an obligation category, not
completion; package construction and compiler preservation remain open.
Together with concrete entry, the actual addition-site proof, installed
implementation and resource obligations, it feeds
{bpref "nat-add-compiler-preservation"}[compiler preservation for the capture].
The exit is an actual generated-export return for every successful source
invocation on the reviewed domain; the existing source sum theorem can then
give the later application corollary. Any future
capture outside the fragment requires an explicit rule extension, never an
edited capture. No production checker, shared theorem
signature or existing input domain is changed by this specification.

The contract now separates three modules: compiler input/output and
preservation; the {bpref "compiler-runtime-interface"}[fixed primitive
behavior] and a separately proved local source-$`I`/target-$`J` refinement law;
and current invocation representation/resources. The first Nat acceptance
subset returns a locally produced result, distinguishing its ownership check
from the broader membership-typing grammar. Its body checker reflects these
finite rules; operational soundness and compiler sufficiency remain open.

The next bounded compiler action is
{bpref "nat-add-canonical-type-recognition"}[canonical type recognition].
Continue through the six static obligations without waiting for an installed
runtime proof. Independently, prove the chosen runtime's local laws and
installation alignment, and derive entry/resource facts; compose them with
preservation at the same module/export/ABI. Source response, availability and
sum evidence are already available for the validation Nat handler and should
be reused. No all-LCNF typing/checker project or new arithmetic proof is needed
for this next step.

## Admission assumptions before the next whole-program instance

The {ref "admission-assumption-audit"}[assumption audit] governs both routes.
A selected capture proves the current-state facts and operations its simulation
actually consumes. For a reusable general invariant route, prove
{bpref "source-invariant-entry"}[initialization],
{bpref "source-invariant-preservation"}[preservation] and
{bpref "source-invariant-readiness"}[readiness law] separately. Then review the
{bpref "source-invariant-rooted-return"}[connection to exact export return].
The existing finite-prefix machinery is available; this connection is not yet
established by the Blueprint. These general obligations do not all become
prerequisites of an independent direct proof for the fixed Nat capture.

The entry frame bundles current state facts with installed-handler correctness
laws, and the resource premises quantify over guarded steps. Expose each one's
justification. Neither a renamed admission hypothesis nor “all future states
are ready” counts as discharging a compiler obligation. If initialization needs
more than the current input contract, review the contract change explicitly.
The new open nodes describe this work; they do not replace the existing uniform
admission target or upgrade any program instance.

## From program instances to general correctness

1. Keep {bpref "compiler-input-acceptance"}[compilation success] and
   {bpref "compiler-return-preservation"}[return preservation] as separate
   goals. The current `P_success` defines a body-level property; its completed
   definition is not proof of either public theorem.
2. Prove {bpref "nat-add-compiler-preservation"}[compiler preservation] for the
   {bpref "nat-add-capture-shape"}[checked actual Nat-add capture]
   and {bpref "nat-add-capture-entry-staging"}[entry/staging equations]. Its
   borrowed binary addition-let/return body fits the proposed grammar, with
   no literal or RC instructions. Its
   {bpref "nat-add-capture-totality"}[all-input source result] is now checked
   from only two `NatArgument` premises; reuse it after preservation for the
   later {bpref "nat-add-export-instance"}[encoded-sum corollary]. Source
   {bpref "nat-add-capture-preservation"}[freshness/old-cell preservation] and
   {bpref "nat-add-capture-runtime-effects"}[exact runtime effects] remain
   separate checked evidence. Construct the
   {bpref "nat-add-compiled-package"}[actual compiled package] and concrete
   entry facts from explicit data, using the
   {bpref "compiler-entry-construction"}[general entry obligation] as a design
   guide. Prove {bpref "nat-runtime-implementation"}[implementation laws];
   discharge the {bpref "nat-add-site"}[actual call site] and derive usable
   resource conditions, as described by the
   {bpref "compiler-resource-adequacy"}[general resource obligation]. Preserve each
   successful source invocation, without requiring source totality. The
   {ref "nat-add-capture-walkthrough"}[prerequisite matrix] keeps source,
   backend, invocation, implementation and resource evidence distinct.
3. Use {bpref "compiler-named-entry-bridge"}[exactly saturated positive-arity
   entry] for the first named-call theorem. The
   {bpref "nullary-entry-compatibility"}[nullary policy] is an independent
   boundary: the literal example already distinguishes source cache publication
   from a body-only export. Preserve its existing theorem and diagnostics.
4. Generalize the compiler facts only as actual examples require, working toward
   {bpref "stored-export-instance"}[stored compression]. Generalize the
   constructed static and semantic proofs. A completed general theorem may
   then replace an instance's independent proof by specialization, preserving
   that instance's input domain and conclusion. Reuse the already available
   stored source roundtrip when composing its later application result.

The existing {bpref "validated-return"}[draft assembly] is one conditional
route with unfinished external specification and admission dependencies. It
must be compared with the public theorem's scope rather than treated as its
completed formal statement. The {ref "public-theorem-obligations"}[interface
review] records the input-domain and resource-quantification differences.
Closed equations may reduce with {tactic}`cbv`; semantic preservation and
implementation/resource contracts still require their own proofs. A compiled
compression roundtrip further needs the source/capture, ByteArray, resident
and released-byte bridges in the {ref "retained-example-boundary"}[concrete
account].

## Nat call from semantics to admission

The existing example slice is Nat addition in the actual validation interpreter.

1. *Checked:* {bpref "nat-add-contract"}[] states the exact sum response, including
   heap, next location and world. {bpref "nat-add-realization"}[] proves the real
   dispatcher succeeds on decoded tagged/heap arguments and supplies that response.
2. *Checked with explicit inputs:* {bpref "nat-add-admission-from-call"}[]
   recovers the natural operands from an actual successful call and supplies
   production admission at the exact cost. The call shape, `tobject` result
   and parameter/argument ABI-row equality remain inputs.
3. *Checked phase boundary:* {bpref "nat-add-source-staging"}[] saves the caller
   without invoking the handler. {bpref "nat-add-response-from-external-step"}[]
   recovers response semantics at the actual external step. A successful staging
   transition cannot stand in for the successful handler equation.
4. *Checked operand producer:* {bpref "nat-add-literal-prefix"}[] reaches staging
   after two literal bindings and derives the natural domain there, including
   heap-backed inputs. It supplies a source prefix, not compiler admission.
5. *Open proof-design task:* {bpref "nat-add-site"}[] must reconstruct the
   compiler facts and place response evidence at the correct phase. Review the
   {ref "nat-add-phase-boundary"}[staging/admission alternatives], then resolve
   directional ABI refinement versus the row equality required by admission.

For the actual captured Nat-add let, the next semantic step is to reconstruct
the production call shape, `tobject` result and exact parameter/argument ABI-row
equality from its generated metadata and maintained current-state relation.
At staging, derive handler availability from the operand meanings; at the
external step, obtain the handler equation from the successful source step.
These alternatives must place the evidence where it is consumed.

The exit criterion is a reviewed Nat-addition slice whose admission follows
from the existing validated state and primitive semantics, without a new
caller-supplied call-shape or canonical-response premise. A theorem count or
a green conditional node does not establish this milestone. Blueprint-local
proofs require W6 review and normal integration before becoming accepted
production results.

## Shared semantic decision: Int responses

W6/root have the request to reconcile validation's tagged small-Int responses
with the present heap-only W6 contract. The recommended first acceptance case
is {InlineLean.lean}`Int.ofNat 0`: response, heap effects, refinement and allocation cost must
agree. The reviewed discrepancy is between a tagged small-Int validation
response and an always-allocating W6 response. One option is a representation-aware
W6 response/refinement and cost model, preserving validation behavior. Another
is an explicit normalization bridge with observation and ownership proofs.
The first is the review recommendation; the semantic owners must settle it.
This decision is still open in this Blueprint; it does not block documenting
the other obligations.

The {ref "external-int-response-boundary"}[Int representation decision] gives
the discrepancy, checked example and implementation sources.
{bpref "external-spec"}[] remains an explicit hole while this and the wider
primitive coverage are reviewed. We must not make the specification reject
successful supported calls just to obtain admission.

## Assemble the external contract and implementation coverage

After the first slice, expand the reviewed primitive families and their effect
clauses. {bpref "external-realization"}[] must establish both correct successful
responses and availability on a stated, independently defined request domain.
Its current Nat proof is one component, not the global realization.

{bpref "external-admission"}[] connects those primitive contracts to compiler
admission. External initializers, mutating operations and families outside the
current pure admission inventory remain visible coverage work. The detailed
contract review is the {ref "external-domains"}[external-domain chapter].

## Close compiler admission and the selected endpoint

{bpref "provenance-closure"}[] and {bpref "heap-miss-closure"}[] can advance as
independent design strands under their owners. Together with external coverage
and the other branches of the source-admission audit, they feed
{bpref "admission-closure"}[]. The graph is a selected overview; the
{ref "admission-coverage"}[twenty-branch inventory] gives the broader coverage.

The general successful-return assembly is {bpref "validated-return"}[]. Its
composition is already written; completing admission and the specification must be followed
by rechecking that composition at their reviewed statements. Address-space and
finite-runtime conditions remain explicit execution assumptions.

The broader {bpref "closed-export"}[] also needs {bpref "fault-closure"}[].
{bpref "resident-linking"}[] is a further implementation boundary. These are
later goals for this slice, not claims that return-only progress proves them.

## Contribution handoff comes after statement review

Once a precise local obligation is stable, use the
{ref "contribution-packet"}[rendered contribution packet] to prepare its pinned
statement, environment, proof prerequisites and production consumer. Evaluate the eventual Prove2Me integration on that concrete packet.
No external task is published or assigned by this roadmap. The {ref "scalar-trust-history"}[historical scalar trust-reduction case]
records the earlier candidates and their blockers with the tested revisions. Evaluating whether the Blueprint
can supply a complete, revision-pinned task packet is Blueprint work; solving
the selected theorem is proof work.
