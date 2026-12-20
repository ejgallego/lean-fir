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
starting from the {bpref "successful-export-refuted"}[wrong-kind input]
and the {bpref "admission-closure-refuted"}[valid step excluded by admission].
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
bridge, and {bpref "nat-fragment-admission"}[] reconstructs its inputs
for the canonical fragment. The {bpref "nat-add-site"}[general criterion]
now decides admission at any validated ordinary external addition
with a returning source suffix.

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
* *Selected-goal frontier:* explain what a successor to {bpref "validated-return"}[] needs,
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

Use the {ref "proof-task-selection"}[selection rule] when assigning work
toward {bpref "compiler-return-preservation"}[general return preservation].
The examples below exercise that argument. Review their
{ref "program-proof-retirement"}[specialized proofs] as the relevant
general results become available.

## What the captured scalar instance establishes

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

The {bpref "uint64-identity-export-instance"}[fixed export instance] uses
the captured return to prove {bpref "uint64-identity-parameter-classification"}[parameter classification].
The {bpref "uint64-identity-type-scope"}[constant type-scope check] then supplies
the other input to {bpref "uint64-identity-lowering-of-type-scope"}[supported lowering].
The {bpref "uint64-identity-cache-names"}[empty source cache table] is calculated
before {bpref "uint64-identity-symbolic-validation"}[symbolic validation].
Adaptation and host resolution select a module and empty environment once for
all scalar inputs. The original Lean semantic bridge and general compiler
theorem remain separate obligations.

The scalar entry domain is now characterized by the checked
{bpref "uint64-identity-argument-shape"}[argument equivalence]. The
{bpref "uint64-identity-entry-from-arguments"}[entry construction] derives
source binding, related initial states and arity from that simple argument
relation and the same static generated-row/classifier evidence. The
{bpref "uint64-identity-untyped-source-return"}[source machine's larger domain]
is deliberate: the {bpref "uint64-identity-same-carrier-not-entry"}[same-carrier
diagnostic] demonstrates why a compiler entry contract must retain semantic
value shape, not just argument count and physical lane width. These facts explain the invocation domain of the fixed result.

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
The {bpref "nat-add-compiler-preservation"}[captured addition] instantiates
the {bpref "nat-fragment-compiler-preservation"}[general Nat theorem].
A second program can use the same proof once it meets the source and
backend conditions.

The {ref "nat-input-rules"}[check map and first mathematical rules] distinguish proved
pipeline implications from finite Nat source rules, a conservative backend
profile and a source invocation relation with a fresh allocation cursor. The
fragment is small enough for syntax and fixed signatures to determine a finite
derivation. The {bpref "nat-fragment-body-check"}[body reflection theorem]
checks that finite membership problem.
{bpref "nat-fragment-compiler-acceptance"}[Fragment acceptance] then
establishes the production guard, symbolic validation, adaptation and host
resolution. {bpref "nat-fragment-compiler-preservation"}[Fragment preservation]
uses the represented inputs and installed provider with a budget for the
whole body. The {bpref "nat-fragment-multistep-preservation"}[four-let example]
applies that theorem to a program with the external declaration first.
The {bpref "nat-fragment-executable"}[affine analysis and runner] also
give an exact success criterion. The {bpref "nat-fragment-multistep-run"}[same
example] reaches the predicted trap on the final addition just above
the equal-input width bound.

The Core fragment's {bpref "core-fragment-compiler-acceptance"}[acceptance
theorem] adds constructor cases, construction, projection and direct calls
to the checked compiler pipeline. Its
{bpref "core-fragment-universal-preservation"}[preservation theorem] maintains
the {bpref "core-fragment-all-object-fields"}[object-field invariant] along a
charged source derivation, including finite recursive calls. The
{bpref "core-fragment-preservation-refuted"}[erased-field counterexample]
exhibits the invocation that static acceptance alone admits. The
{bpref "core-fragment-option-pair-preservation"}[option-to-pair example]
constructs its entries, and {bpref "core-fragment-recursive-length-preservation"}[list
length] derives a return for each permitted finite list encoding.

For the {bpref "unified-program"}[unified fragment], source admission now
{bpref "unified-source-acceptance"}[constructs the compiler outputs]. The
{bpref "unified-named-execution"}[forward theorem] turns a charged derivation
into runs on both machines. In the other direction, the
{bpref "unified-interpreter-bridge"}[recovery theorem] reconstructs the
derivation from an actual successful run. On that run,
{bpref "unified-safety-converse"}[local safety] is necessary and sufficient
for a derivation within the chosen reserve. Without a chosen reserve,
{bpref "unified-guards-exact"}[four local guards] characterize whether
any charge exists. They concern unboxing, increments, Array push and
Array read. The {bpref "unified-first-exact"}[diagnostic] identifies
the offending operation and the {bpref "unified-last-accepted"}[last safe
prefix]. The {bpref "unified-failure-boundary"}[counterexamples] show why
the checks matter. In {bpref "diagnostic-wasm-runs"}[compiled examples]
one failure gives a return at the wrong width and three give traps.
The {bpref "increment-headroom"}[increment theorem] gives the exact
count bound for one fresh box, including
{bpref "increment-sequence-bound"}[arbitrary increment sequences]. A {bpref "increment-overflow-run"}[compiled overflow]
shows the last representable count still in the header after the trap.
At {bpref "zero-push-rejection"}[zero
capacity] the source grows the Array while the installed provider
rejects the push.
The {bpref "typed-unbox-roundtrip"}[seven scalar round trips] use
the actual operand. A {bpref "known-box-guards"}[source check] follows
a 64-bit literal through a box and unbox even after renaming.
A {bpref "known-box-parameter-guards"}[second check] follows a
real scalar parameter through the same operations, with a
{bpref "known-box-parameter-run"}[compiled result] for every 64-bit word.
A {bpref "scalar-flow-safe"}[forward scan] follows boxed values through
increments and checks the count {bpref "scalar-flow-rebox-bound"}[separately
for each box]. For straight-line code the {bpref "scalar-flow-entry-safe"}[entry scan]
uses the physical parameters to establish binding and guards. For a sequence
of increments its {bpref "scalar-flow-count-iff"}[count test] is exact.
For a {bpref "scalar-chain-run"}[chain ending in the original scalar],
the scan also proves source termination. A
{bpref "scalar-rebox-run"}[two-box example] returns all input bits on
each of the three integer ABIs supported by the unified checker.
For {bpref "scalar-rounds-admitted"}[arbitrary rounds] the
{bpref "scalar-rounds-source"}[raw source] can finish even when
the {bpref "scalar-rounds-trap"}[compiled export traps]. With space
for the boxes, {bpref "scalar-rounds-success"}[Wasm success] depends
on each individual count only for `UInt64`. The same crossing explains
{bpref "increment-sequence-success"}[failure when returning the box].
The {bpref "scalar-forecast-exact"}[first-failure test] also covers
unpaid allocations. One unit of Wasm fuel suffices to expose either
fault or the returned bits. In {bpref "scalar-batch-exact"}[repeated
calls on a shared store], only inputs that allocate consume space.
The {bpref "unbox-admission-exclusion"}[structured
admission rule] still excludes every unbox. The
{bpref "unified-guarded-preservation"}[compiled theorem]
then applies to every represented invocation with enough space.
A {bpref "unified-static-guards"}[static scan] discharges all four guards
for the {bpref "captured-raw-returns"}[three arithmetic and list captures].
The
{bpref "unified-meter-at-fuel"}[meter] recovers the exact charge even
when it exceeds the Wasm32 address space. The
{bpref "unified-capacity-meter"}[largest legal Array capacity] illustrates
this distinction. Input-only bounds are proved for the
{bpref "unified-mixed-trace"}[word round trip] and a
{bpref "unified-capacity-boundary"}[variable-capacity push]. At capacity zero the
{bpref "zero-push-run"}[compiled push traps] on the first write.
An {bpref "array-capacity-trap"}[oversized immediate capacity] traps
earlier, at allocation, with no external event.
The {bpref "array-immediate-iff"}[whole export] succeeds for precisely
the immediate capacities from 1 to 536,870,780 at positive gas.
An {bpref "array-read-fresh"}[Array read] can instead retain the receiver as
its fallback. Each such read consumes one reference count increment, even
though the allocation cursor stays fixed. With
{bpref "array-read-comparison"}[mixed indices], the trace locates the
first unpaid fallback even if several immediate reads succeed after
saturation. For {bpref "array-push-many-budget"}[push chains], the
available slots determine how long the in-place update applies.
For {bpref "unified-factorial-range"}[recursive factorial], the exact
address budget covers inputs through 70,201. The
{bpref "unified-showcase-range"}[mixed export] also covers this range,
returns every input word unchanged and releases its Option and box.
Larger inputs still have
a {bpref "unified-factorial-fuel"}[source run] at the stated fuel. The
{bpref "captured-metered-exports"}[captured recursive exports] have the
same linear fuel threshold. The {bpref "captured-length-return"}[length
export] needs no fresh space for any represented input on which the
source returns. Its {bpref "captured-spine-reader"}[input test] ignores
head values. The {bpref "captured-sum-return"}[sum export] recovers the
heads from the initial heap, although the interpreter decodes each
one after recursion. A {bpref "captured-forward-head"}[dangling head]
shows why that reordering needs a location bound. The
{bpref "captured-affine-return"}[affine export] recovers both arguments
at the first addition. Both exports decode their actual Wasm result
once the measured charge fits. For any two unsigned 32-bit inputs,
the {bpref "affine-fresh-execution"}[fresh affine invocation] constructs
the entry itself. The {bpref "affine-exact-depth"}[executable runner]
uses one level of Wasm nesting and at most
{bpref "affine-total-bound"}[200 bytes including both inputs].
The {bpref "affine-natural-execution"}[arbitrary-precision version]
uses the same fuel whenever its allocations fit, including
{bpref "affine-width"}[all 64-bit pairs within 224 bytes].
The {bpref "affine-exact-space"}[converse] identifies a trap at the
third addition for equal inputs one limb over the diagonal limit.
For {bpref "affine-batch-execution"}[a sequence of calls on the same store],
the runner reports the completed answers before a failure.
The {bpref "affine-batch-width"}[sharp batch limits] explain how
{bpref "affine-batch-stop"}[the next call fails] at maximal inputs.
When each {bpref "affine-iteration-run"}[result becomes the next input],
the two operands are allocated only once. The cumulative cost determines
the {bpref "affine-iteration-trap"}[first failing iteration] and the
{bpref "affine-iteration-iff"}[success criterion] for every longer run.

The
{bpref "resident-list-contiguous-agreement"}[contiguous layout] connects a
mathematical list to both the source heap and decoded export.
The {bpref "captured-list-execution"}[fresh list runner] also constructs
the input using the actual allocation hosts. For $`n` words it needs
{bpref "captured-list-depth"}[$`3n+2` levels of Wasm nesting].
The {bpref "captured-list-space"}[space bounds] count promotions of
individual heads and partial sums separately. For any natural inputs,
the {bpref "captured-sum-exact"}[sum criterion] distinguishes input
failure, insufficient fuel and a trap at the
{bpref "captured-first-unpaid"}[first unpaid addition].
The {bpref "captured-sum-prediction"}[executable predictor] also gives
the trace length and final cursor. The {bpref "captured-sum-index"}[trap
criterion] applies to arbitrary limb counts. The
{bpref "captured-width-limits"}[uniform length and sum limits] are
sharp at every positive limb width.
{bpref "captured-repeat-boundary"}[Repeated calls] can reuse the
encoded list. Every successful call consumes the same additional
space and appends one event per element.

At the byte boundary, the {bpref "active-data-segment-adaptation"}[memory
theorem] covers active data initialization. The
{bpref "resident-heap-object-wasm-bytes"}[boxing example] and
{bpref "resident-array-bounded-universal-wasm-bytes"}[bounded Array exports]
allocate in linear memory under the empty host. The next steps differ by
operation. {bpref "resident-reuse-import-boundary"}[Constructor reuse] still
leaves two imports, while the {bpref "resident-bytearray-wasm-bytes-fixture"}[ByteArray
fixture] needs a proof connecting the resident linker to its concrete image.

The {bpref "nat-add-capture-shape"}[actual parameterized Nat-add capture] now
matches that fragment. Its {bpref "nat-add-capture-totality"}[complete named
source execution] takes exactly five transitions from two decoded inputs, and
{bpref "nat-add-capture-preservation"}[source-heap preservation] is separate.
The {bpref "nat-add-supported-lowering"}[fixed-capture lowering theorem]
proves that production lowering succeeds for the retained addition.
{bpref "nat-add-canonical-type-recognition"}[Canonical ABI recognition],
{bpref "nat-add-type-scope"}[type scope] and
{bpref "nat-add-entry-parameter-retention"}[operand retention] supply the
production support guard. The {bpref "nat-add-cache-collector-empty"}[source cache table]
is empty by the production collector equations.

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
uses the checked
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
export in copies of the output. The
{bpref "nat-add-compiler-preservation"}[fixed-capture preservation theorem]
specializes the Nat fragment theorem. The {bpref "nat-add-preservation-of-lowering"}[conditional result]
then follows by uniqueness of the lowered module. Invocation
still requires represented operands, the installed provider and a budget for
allocating the result. The {bpref "nat-add-compiled-package"}[package theorem]
ties validation to those same outputs. The
{bpref "nat-add-run-boundary"}[execution theorem] also determines the
trap and unchanged runtime when the result does not fit.

The contract now separates three modules: compiler input/output and
preservation; the {bpref "compiler-runtime-interface"}[fixed primitive
behavior] and a separately proved local source-$`I`/target-$`J` refinement law;
and current invocation representation/resources. The first Nat acceptance
subset returns a locally produced result, distinguishing its ownership check
from the broader membership-typing grammar. Its body checker reflects these
finite rules. The {bpref "nat-source-sound"}[source theorem] covers
arbitrary stored annotations. The {bpref "nat-fragment-guard-coverage"}[guard]
and {bpref "nat-source-laws"}[production invariant laws] additionally
use the canonical profile.

For the addition application, combine preservation with the available source
execution and decoding result. Installation and entry facts belong to the
concrete invocation, while the general compilation and preservation statements
continue to require their own proofs.

## Admission assumptions before the next whole-program instance

The {ref "admission-assumption-audit"}[assumption audit] governs both routes.
A selected capture proves the current-state facts and operations its simulation
actually consumes. For a reusable general invariant route, prove
{bpref "source-invariant-entry"}[initialization],
{bpref "source-invariant-preservation"}[preservation] and
{bpref "source-invariant-readiness"}[readiness law] separately. The
{bpref "source-invariant-rooted-return"}[bridge to exact export return]
now consumes these results. For the canonical Nat fragment the
{bpref "nat-rooted-success"}[uniform theorem] is vacuous. Its
{bpref "nat-uniform-incompatible"}[entry and address requirements]
conflict even for a {bpref "nat-constant-run"}[free literal body].
Use the {bpref "nat-rooted-paid"}[invocation theorem] with the measured
charge and existing frame, including the frame's installed handler laws.
The {bpref "nat-generated-entry"}[generated entry] accepts any table
satisfying those laws. The {bpref "nat-rooted-compile"}[invocation proof]
installs the restricted addition table. Its
{bpref "nat-rooted-promotions"}[promotion examples] spend 40 and 120 bytes.
Uniform safety fails already at entry, even for a zero-cost body.
The {bpref "nat-rooted-strict"}[strict provider counterexample] explains
why import-local correctness alone does not supply the frame.
The {bpref "nat-body-paid"}[guarded return theorem] now gives a
computable fuel and reserve test on the actual entry environment,
including {bpref "nat-partial-double"}[missing unused bindings].
For a {bpref "nat-table-exchange"}[compatible table], the
{bpref "nat-body-boundary"}[actual space test] decides refined return
or the first trap, even on a {bpref "nat-pressure-entry"}[zero reservation].

The entry frame bundles current state facts with installed-handler correctness
laws, and the resource premises quantify over guarded steps. Expose each one's
justification. Neither a renamed admission hypothesis nor “all future states
are ready” counts as discharging a compiler obligation. If initialization needs
more than the current input contract, review the contract change explicitly.
The {bpref "address-space-zero"}[zero-cost consequence] rules out
the current uniform resource premise for admitted positive charges.
Use the {bpref "box-reader-pair"}[two generated exports] as a test of
a replacement that pays for an actual invocation.

## From program instances to general correctness

1. Keep {bpref "compiler-input-acceptance"}[compilation success] and
   {bpref "compiler-return-preservation"}[return preservation] as separate
   general goals. The canonical Nat fragment has separate
   {bpref "nat-fragment-compiler-acceptance"}[acceptance] and
   {bpref "nat-fragment-compiler-preservation"}[preservation] theorems.
   The Core fragment has its own
   {bpref "core-fragment-compiler-acceptance"}[acceptance] and
   {bpref "core-fragment-universal-preservation"}[preservation] theorems.
   Use their premises and outputs to identify what a larger fragment needs.
2. The {bpref "nat-add-export-instance"}[encoded-sum theorem] composes
   representation and source arithmetic with the fixed compilation. The
   {bpref "nat-add-executable"}[runner] includes both input allocations.
   The {ref "nat-add-capture-walkthrough"}[worked example] lists the assumptions.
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

The {bpref "validated-return"}[draft assembly] has a false conclusion
under its current assumptions. Use the {bpref "reader-criterion"}[reader
criterion] to test proposed input domains. The {ref "public-theorem-obligations"}[interface
review] records the input-domain and resource-quantification differences.
Closed equations may reduce with {tactic}`cbv`; semantic preservation and
implementation/resource contracts still require their own proofs. A compiled
compression roundtrip further needs the source/capture, ByteArray, resident
and released-byte bridges in the {ref "retained-example-boundary"}[concrete
account].

## Which part of the proof should generalize next?

The {bpref "named-body-evidence"}[named execution theorem] separates two
jobs. The body proof supplies a returning trace and an export run for
the same terminal runtime with an empty caller suffix. The shared theorem
accounts for entry, fuel and the caller stack. The
{bpref "named-paid-body"}[paid body], {bpref "named-option-pair"}[branching
example] and {bpref "named-entry-example"}[closure receiver] obtain the
body proof in different ways. The receiver still uses a compiled run
specific to that program.

The {bpref "paid-external-advance"}[external binding rule] now serves
both {bpref "paid-external-promotion"}[promoted addition] and the
{bpref "paid-external-counter"}[two-call counter]. A price must fit
the actual invocation reserve. Requiring it to fit every smaller bound
would repeat the {bpref "nat-uniform-incompatible"}[uniform budget problem].

* The {bpref "named-effectful-counter"}[direct counter proof] and the
  paid proof share the {bpref "named-effectful-counter-response"}[single-call response].
  The {bpref "paid-external-counter-domain-separations"}[three entry examples] show why the full frame excludes some direct inputs.
  The paid proof obtains its {bpref "named-entry-frame"}[entry frame]
  from the {bpref "named-entry-generated"}[generated declaration].
  The {bpref "paid-external-returning"}[returning binding rule]
  carries the shorter source execution into an arbitrary continuation.
  Both the {bpref "paid-external-returning-pair"}[two-call body] and the
  {bpref "paid-external-returning-export"}[single-call export] use it.
  A {bpref "paid-external-staged-rejection"}[staged call] can still
  fail, and a {bpref "paid-external-direction-control"}[returning call]
  can lack the required operand representation. Which source invariant
  supplies the directional check, domain membership and a sufficient
  budget at each admitted site?
  The {bpref "paid-external-tick"}[shifted handler test] checks the
  response law independently of the pure laws.
* The {bpref "shared-box-continuation-run"}[saved caller] reads the box
  after releasing the closure. Require liveness for values that can still
  be read. The dead closure remains representable in a local. The concrete
  heap proof leaves the compiled execution for arbitrary payloads open.
* Keep {bpref "closure-target-padaccepted"}[adapter acceptance] separate.
  For the padded family, distinct source names can still print identically.
  The {bpref "closure-target-padcontrols"}[collision example] tests the
  boundary where those names become Wasm exports.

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
5. *Checked canonical fragment:* {bpref "nat-fragment-admission"}[]
   uses the returning source suffix to justify handler success at the
   {ref "nat-add-phase-boundary"}[staging boundary]. The generated
   local kinds give exact ABI equality at every addition. Production
   admission holds at the meter's charge for every reached code state.
6. *Checked generalization.* The {bpref "nat-add-site"}[site theorem]
   derives the response from a returning suffix and decides admission
   by the exact row test. The {bpref "external-site-decision"}[executable
   checks] also handle nonreturning states, malformed operands and the
   four signed operations. {bpref "external-site-wide"}[Directional
   refinement] suffices to obtain a priced response at the ordinary
   object signature. Paying for it still requires a frame and space.

The {ref "numeric-bodies"}[mixed-body proof] composes these decisions
with natural literals and signed calls. The {bpref "numeric-recognition"}[source
reader] determines the minimum fuel and complete return observation.
{bpref "numeric-preservation"}[Preservation] uses the combined provider
and the actual free space, even with zero initial reserve.
The {bpref "numeric-exact"}[converse] identifies the first unpaid
binding and the cursor of the actual trap on every overflow. In the
{ref "mixed-arithmetic"}[five-import example] the source location count
and the Wasm reserve change at different thresholds. The
{bpref "mixed-agreement"}[execution theorem] reads the full
sequence of arithmetic results from the final heap.
With less space, the {bpref "mixed-pressure-exact"}[trap reader]
recovers the failing binder from the number of completed calls
and its charge from the reported end address.

The {bpref "numeric-rejection"}[failure premise] matters for
this converse. The {bpref "unpaid-criterion"}[one-import theorem]
isolates the exact equation on the failing request.
A {bpref "unpaid-separation"}[checked pair of tables] obeys the
same three result laws, yet on exhaustion one traps and the
other can return any chosen immediate with a matching trace.
For all tables satisfying the result laws, even the weaker
requirement that successful returns are correct has an
{bpref "unpaid-robust"}[exact space criterion].

## Shared semantic decision: Int responses

The {bpref "signed-realization"}[four validation operations] now
have an exact operand domain and response. The
{bpref "signed-provider-laws"}[concrete implementation] handles
both tags and heap integers with the existing result laws.
The {bpref "signed-acceptance"}[zero and minus-one cases] check
the different allocation effects. The
{bpref "signed-boundary"}[invocation theorem] includes the
decoded result, both traces, remaining space and exact failure.

The {ref "tagged-calls"}[five generated examples] now exercise
strict refinement on every 32-bit argument pair. Their
{bpref "tagged-generated"}[actual runs] satisfy the paid theorem
even though the exact-row test rules out every one of these sites.

The {bpref "signed-admission"}[production admission criterion]
still excludes every signed 32-bit result on these aligned
calls. W6 and root must decide how to admit the tagged branch.
The current name restriction prevents treating it as a
natural call. The {ref "external-int-response-boundary"}[representation
review] records this boundary. The {bpref "external-spec"}[global
specification] remains open beyond the individual families.

## Assemble the external contract and implementation coverage

After the first slice, expand the reviewed primitive families and their effect
clauses. {bpref "external-realization"}[] must establish both correct successful
responses and availability on a stated, independently defined request domain.
Its current Nat proof is one component, not the global realization.

{bpref "external-admission"}[] connects those primitive contracts to compiler
admission. External initializers, mutating operations and families outside the
current pure admission inventory remain visible coverage work. The detailed
contract review is the {ref "external-domains"}[external-domain chapter].

## Redesign compiler admission and the selected endpoint

The {bpref "admission-closure"}[] draft excludes valid unboxes. Recover
the simulation at the reached operand and maintain its typing through
the surrounding program. The {ref "admission-coverage"}[twenty-branch
inventory], {bpref "provenance-closure"}[] and {bpref "heap-miss-closure"}[]
remain relevant to that work.

The {bpref "validated-return"}[] draft also allows ill-typed boxed
inputs. Check a replacement against both counterexamples and separate
source validity from the executable resource and installation contracts.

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
