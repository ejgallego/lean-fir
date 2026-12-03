import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.W6
import Fir.LeanIR.Passes.Structural

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Compiler phases, observations and evidence boundaries" =>
%%%
tag := "proof-scope"
%%%

The {ref "compiler-argument"}[introduction] states the successful-return
promise. The {ref "worked-retained-initializer"}[worked initializer account]
follows a proved block through publication and caller resumption. This chapter
describes how that boundary connects to compiler
passes, source observations, faults, trust inventories and executable evidence.
These interfaces determine what additional proofs are needed to extend the
contracted export result to original Lean programs and released Wasm bytes.

# From a contracted export to released bytes

The stored-compression source roundtrip is already available as reviewed
theorem source at the nominated lean-zip revision, as described alongside the
{bpref "stored-export-instance"}[selected compression theorem]. A future
released-output roundtrip would reuse it by
composition with compiler preservation and source/capture semantic
correspondence.
The following implementation bridges also remain explicit:

:::table +header
*
  * Boundary
  * Required correspondence
*
  * Contracted compiled export
  * The selected captured program, production supported-export assembly and encoded-entry/decoded-result ByteArray refinement. The lean-zip closed-closure compiler route needs explicit correspondence with W6 lowering/adaptation wherever they differ.
*
  * Resident-linked module
  * Installed helper-to-host refinement, external availability/failure contracts and semantic link preservation; W7 implementation/signature and engine acceptance supply separate evidence.
*
  * Exact released bytes
  * Encoding and release-transform preservation for the digest-pinned artifact, followed by its execution/decoded-byte bridge.
:::

The compiler property has a successful-source-run antecedent. Totality or
coverage of every failure would require further arguments. A finite regression
input range does not restrict the universal instance statement, and stored
compression does not certify Level-1 or arbitrary DEFLATE.

# Compiler phases and pass composition
%%%
tag := "compiler-phases"
%%%

The intended chain is earlier LCNF, final impure LCNF, contracted Wasm, then
resident-linked executable Wasm. Lean's normal C emitter also consumes final
impure LCNF directly; {name Lean.IR.toIR}`Lean.IR.toIR` is a parallel metadata/interpreter/LLVM
branch, not an intermediate C-emission phase. FIR's impure interpreter defines
the semantic boundary at which backward pass proofs and forward Wasm proofs
meet.

:::table +header
*
  * LCNF phase
  * Syntax and phase invariant
*
  * Base
  * Pure syntax; polymorphism and source type structure remain.
*
  * Mono
  * Pure syntax; polymorphism has been eliminated.
*
  * Impure
  * Impure syntax; representation, mutation, ownership and runtime operations are explicit.
:::

{name Fir.LeanIR.Program}`Program` $`phase` keeps base and mono theorem inputs distinct despite their shared
purity index. {name Fir.LeanIR.CheckedProgram}`CheckedProgram` $`phase` adds the phase invariant; the AST is not
duplicated. The `Pipeline` module checks pass keys, occurrences and phase transitions
against the pinned compiler. {name Fir.LeanIR.reverseProofCampaign}`reverseProofCampaign` derives the reverse order:
final impure passes, late mono/impure, SCC/early mono, then base/frontend.
The historical exact pass list stays in the [captured compiler-pipeline account](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/docs/lcnf-to-c.md) and
[versioned pass history](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/docs/pass-correctness-history.md) as versioned compiler evidence.

:::definition "phase-semantic-interfaces" (uses := "lcnf_phase_program") (lean := "Fir.LeanIR.PhaseSemantics, Fir.LeanIR.PhaseSimulation") (autoDeps := false)
For each LCNF phase, `PhaseSemantics` supplies a value type, observation type
and evaluation relation on a phase program, entry name, argument array and
observation. It does not choose an interpreter or admissibility condition.
For fixed source/target phases and their semantics, `PhaseSimulation` supplies
a relation on their values and a relation on their observations.
:::

:::definition "same-phase-correctness" (uses := "phase-semantic-interfaces") (lean := "Fir.LeanIR.SamePhaseCorrect") (autoDeps := false)
Fix a phase semantic interface, before/after programs at that phase and an
array $`E` of original entry names. `SamePhaseCorrect` requires the following
for every entry $`e`, argument array $`a` and observation $`o`:


$$`e\in E\Longrightarrow
\bigl(\operatorname{Eval}(P,e,a,o)\iff\operatorname{Eval}(P',e,a,o)\bigr).`

Only names in $`E` are compared; newly introduced helper declarations do not
become additional source entries. No admissibility restriction is implicit.
:::

:::definition "cross-phase-correctness" (uses := "phase-semantic-interfaces") (lean := "Fir.LeanIR.LoweringCorrect") (autoDeps := false)
Fix source/target phases and semantics, a `PhaseSimulation`, before/after
programs at those phases and original entry array $`E`. `LoweringCorrect`
requires, for every original entry and pair of argument arrays related
pointwise by the simulation's value relation, that each source evaluation has
a related target observation reached by target evaluation:

$$`e\in E\land R_V(a,a')\land\operatorname{Eval}(P,e,a,o)
\Longrightarrow\exists o',\ \operatorname{Eval}(P',e,a',o')\land R_O(o,o').`

Here $`R_V` is the simulation's value relation lifted pointwise over the
argument lists by `Fir.LeanIR.ListRel`, and $`R_O` is its observation relation.
The target argument array is arbitrary subject to that relation; this is a
forward evaluation guarantee, rather than a same-phase equivalence.
:::

:::definition "admissible-pass-correctness" (uses := "phase-semantic-interfaces") (lean := "Fir.LeanIR.Passes.NonLockstep.Structural.SamePhaseCorrectOn") (autoDeps := false)
Fix the same phase interface, before/after programs and original entries, plus
`admissible : Name → Array semantics.Value → Prop`.
`SamePhaseCorrectOn` requires the same evaluation equivalence only for each
original entry and argument array satisfying this explicit predicate. It does
not prove every input admissible. An unrestricted `SamePhaseCorrect` result
and a restricted result therefore state different guarantees.
:::

A semantic transformation kernel is one layer. Conformance of the actual {name Lean.Compiler.LCNF.CompilerM}`CompilerM` implementation, including names,
declaration groups and environment updates, is another.

For `simpCase`, transparent recursive traversal and alpha-renaming soundness
support a whole-program semantic result. Agreement with private upstream
traversal is source-hash-guarded executable evidence, while the compiler-facing
alpha specialization retains the isolated upstream correspondence axiom.
Its removal requires an upstream equation or proof-facing API and a proof of
`UpstreamBridge`
([source](https://github.com/ejgallego/lean-fir/blob/340f4612ac622aa39d6a870528f96d6b827d97b8/Fir/LeanIR/Passes/AlphaEqvLocal.lean#L165)). The exact source boundary is
[private simpCase correspondence case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-impure-simpCase-private-proof-interface.md).

For `elimDeadVars`, deleted allocations demand a relation over reachable heaps
with partial address renaming; retained/deleted instructions may take different
numbers of steps. The exact compiler graph and ownership ledger must construct
and preserve readiness for arbitrary checked entry states. The dated history
records the intermediate hereditary-readiness premise. The general argument
still needs source-only allocation, mapped ownership and reset/reuse
interfaces. Finite fixture enumeration cannot
establish the arbitrary-entry endpoint.

Three semantic boundaries remain explicit: effectful nullary full applications
are conservatively excluded unless constant purity or stuttering is established;
foreign semantics must respect the heap renaming; retained reuse tokens need
reachable ownership. Their minimized evidence is respectively
[effectful nullary-application case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-impure-elimDeadVars-nullary-fap-effects.md),
[external address-parametricity case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-impure-none-external-spec-address-parametricity.md) and
[retained-token root case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-impure-elimDeadVars-reuse-token-root-gap.md).

Finite-stuttering and observable weak simulations compose through the common
interface. A first successful-return compiler-chain test can compose one
already-proved backward pass with selected-capture compiler preservation,
after the concrete entry and compiler obligations for that capture are proved.
The earlier pass retains its own semantic and well-formedness conditions;
composition must not relocate W6's unfinished admission into a renamed premise.
The broader {bpref "closed-export"}[] additionally requires fault closure;
that extension is not a prerequisite of the first return-preservation composition.
Resident linking is the separate {bpref "resident-linking"}[] layer.

# Observations and terminal correctness
%%%
tag := "observable-contract"
%%%

An allocation-removing pass can change heap locations while preserving the
returned data and external effects. Requiring raw equality of its before and
after heaps would therefore reject transformations that leave the program's
observable behavior unchanged. The observation relation instead compares the
parts of the heaps that the returned value and external events can reach,
allowing a partial renaming of addresses.

Two observations $`o,o'` are related by
{name Fir.LeanIR.Impure.ObservationRel}`ObservationRel` when there exists a
partial address renaming $`\rho` satisfying

$$`\begin{aligned}
&R_{\mathrm{outcome}}(\rho,o,o')\ \land\
 o.\mathrm{world}=o'.\mathrm{world}\\
&\quad\land\ R_{\mathrm{trace}}(\rho,o,o')\ \land\
 R_{\mathrm{heap}}(\rho,o,o').
\end{aligned}`

The outcome relation preserves whether execution returned or faulted and relates
its returned values through $`\rho`. Fault diagnostics may be literally the
same; address-bearing dead-object and underflow diagnostics can instead be
related through $`\rho`. The trace relation preserves event names and order
and relates each argument and result. The heap relation
compares reachable roots from returned values and external-event arguments and
results, so unreachable garbage may differ. World equality preserves the
observable external state. Together these clauses express the behavior that
pass correctness needs to preserve.

FIR's impure machine provides both the relational
{name Fir.LeanIR.Impure.Step}`Step` and an executable runner for the same core
transition. The {ref "source-correspondence-results"}[three correspondence theorems]
separate a completed run in `ExecEvaluates` from successful-prefix transport
to `Steps` under `Implements`. They supply no blanket relational evaluation
theorem for failed external implementations. A returned value or runtime fault is source
behavior; exhaustion of runner fuel is a backend limit. Validation uses native
Lean execution as its source-language oracle and keeps the legacy evaluator
as a differential fixture.

The public {name FirTalos.Concrete.ConcreteFiniteTraceCorrect}`ConcreteFiniteTraceCorrect` interface exposes world and external
trace agreement. Its sensitivity theorem
`finiteTraceCorrect_of_terminal_prefix`
([source](https://github.com/ejgallego/lean-fir/blob/340f4612ac622aa39d6a870528f96d6b827d97b8/integration/talos/FirTalos/ConcreteObservationSensitivity.lean#L52)) shows that this alone permits a stopped
target without constraining its terminal result. This is a limit of the
interface, not a counterexample to the actual compiler relation. Finite prefixes
also remain meaningful for executions that never terminate.

{name FirTalos.Concrete.RefinedReturnPost}`RefinedReturnPost` preserves the exact source observation, represented result
at the selected root ABI, target runtime state, singleton return and restored
caller operand tail, with a clear structured failure channel. {name FirTalos.Concrete.RefinedFaultPost}`RefinedFaultPost`
relates the exact source fault to a source-classified concrete failure.
The successful-return chain is entry validation, rooted simulation, terminal
yield extraction and Talos execution adequacy. The existing conditional
{bpref "conditional-return"}[] derives its target path and sufficient target
fuel from source evaluation. Uniform compiler current-step admission still
needs the construction documented in {bpref "admission-closure"}[].
Finite-runtime safety remains an explicit hypothesis of the draft admission
construction. The conditional-return endpoint directly retains admission,
address-space safety and its entry conditions.
Clients must not supply a future target path or simulation certificate.

Deterministic Talos execution supports common-result overlap, uniqueness of
returned UInt64 values and incompatibility of success with trap for one
invocation. The pretty observation theorem retains text and ordered styling
events, so identical text with different styles remains distinguishable.
It exercises the generated facade type; it does not prove the Wasm decoder or
the facade's compilation. Terminal root-kind transport is explained at
{bpref "rooted-steps"}[]; maintained caller transport is in
{ref "heap-caller-invariant"}[the heap and caller argument].

# Source faults and target safety
%%%
tag := "fault-safety"
%%%

The fault audit separates T4 from T4S. T4 starts with a source fault and requires
an executable target trap satisfying {bpref "fault-post"}[]. Its concrete error
relation accepts source and address-related source errors. Malformed target
memory, ABI-shape failures, native Wasm traps and global failures cannot serve
as the corresponding source fault.

T4S instead excludes target-only failure for an admitted related operation:

$$`\operatorname{Related}(s,t)\land\operatorname{Admitted}(s,t)
\land\operatorname{Resources}(t)\Longrightarrow
\neg\operatorname{TargetOnlyFailure}(t).`

This is the audit's intended theorem shape. Concrete runtime/resolver
invariants must rule out malformed headers, padding, missing closure metadata
and invalid globals. Allocation additionally needs wasm32 headroom; in-place
reuse needs retained capacity. The unbounded semantic heap cannot supply these
finite-machine facts automatically.

The audited matrix covers allocation, object/USize/scalar projection and
mutation, cases/tag lookup, sharing and reference counts, deletion, boxing,
reset/reuse, partial/closure application, externals and explicit unreachable.
Exact terminal leaves exist for many runtime failures, including arbitrary
external source failure. Lookup/control errors are intended to be ruled out
by validation and reachability. The matrix is an operation inventory, not a
closed compiler-fault theorem.

Four dated discrepancy cases remain discoverable from the audit:
[unreachable-fault classification case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-wasm-none-unreachable-fault-classification.md) (unreachable and
missing alternatives collapse to an unclassified native trap),
[uninitialized scalar-projection case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-wasm-none-uninitialized-scalar-projection.md) (missing semantic
coordinate versus zero-filled storage),
[constructor-arity fault case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-wasm-none-constructor-arity-fault-classification.md) (malformed
allocation classification), and
[erased-child release case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-wasm-none-reset-erased-child-release.md) (erased ownership slot).
These links identify historical reproducers; they do not reopen fixed cases
or determine current theorem status. Current behavior must be checked against
accepted source. The general {bpref "fault-closure"}[] also needs
trap-aware structured-machine transport and adequacy. Return-only closure
does not discharge that obligation.

# Trust and theorem-contract evidence
%%%
tag := "proof-trust"
%%%

Three questions are independent: whether a proof is kernel-checked, which
axioms its transitive compiled proof uses, and whether its public statement
preserves the intended contract. FIR's maintained source scan sees textual
axioms/placeholders; it cannot measure opaque imported/generated dependencies.
Lean's {name Lean.collectAxioms}`collectAxioms` supplies the compiled endpoint footprint.

[The compiled-endpoint trust checker](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/FirTalos/TrustInventory.lean) records exact axiom sets per endpoint, including removals.
Missing/non-theorem endpoints, changed sets and {name sorryAx}`sorryAx` are rejected.
Standard logical axioms are {name propext}`propext`, {name Classical.choice}`Classical.choice` and {name Quot.sound}`Quot.sound`.
The current Wasm trust inventory admits zero non-standard axioms across its
332 audited endpoints. The {ref "fragment-atlas"}[fragment theorems] and the
{ref "compiler-consolidations"}[unified, resident and binary endpoints] likewise
use only those standard logical assumptions, including the transitive proofs
behind the decoded Nat.add return. Earlier inventories recorded generated native
axioms on boxing, byte assembly and legacy exports. Those counts describe the
older revisions. The upstream pass-correspondence assumption above and the
explicit holes in the general admission proposal lie outside these Wasm results.

`ConcreteExportContractTests.lean` independently states rooted evaluation/run,
fault and admission-prefix contracts. Ten same-axiom weakening mutations must
be rejected, including lost exact ABI/source-observation identity or an added
false premise. Separate kernel clients extract actual target execution,
represented results, faults, state and ordered traces. A strengthening or
changed statement also requires explicit fixture review; matching an old
axiom set does not establish theorem adequacy.

The gate forces direct elaboration of the audit after building the official
Talos overlay; stale audit oleans cannot establish acceptance. Source hashes
authenticate the pinned upstream alpha-checker input but do not prove its
correspondence axiom. The retained initializer has separate exact inventories.
New public Wasm endpoints start with the standard-logical-axiom budget.
The {ref "frontier-cases"}[remaining compiler obligations] concern admission,
closure calls, counter overflow, heap-allocating resident helpers and active
data segments.
Blueprint presents these reports alongside completion, without maintaining a
second gate or approval database.

# Runtime generation and validation boundaries
%%%
tag := "runtime-generation-boundary"
%%%

FIR-native symbolic lowering and compiler-native C/Emscripten share final LCNF
but have different lowering, runtime, ABI, manifests and loaders. The first is
the subject of W6/W7 simulation/refinement; the second supplies executable
coverage and differential/performance evidence. Their common logical prettyM
facade does not identify the raw artifact boundaries.

For resident Arrays, trusted representation and erased index proofs are
independent facts. Closed typed calls may omit repeated header checks; only
proof-indexed APIs omit index/bounds validation. Dynamic APIs retain their
source failure behavior, and public foreign helpers validate malformed input.
W6 must derive the representation and index premises, ownership, copy-on-write
and result relation; generation-shape tests do not establish those proofs.

Scalar boxing conformance covers seven final-LCNF scalar families and exact
upstream `_boxed` result annotations as well as generic tobject paths.
The named wasm32-lean64 contract carries Lean64 semantics through wasm32
addresses, including promoted tags. Historical scalar conformance claims are
versioned; native wasm32 layout is a different contract. Exact alias generation,
zero imports and bit-transport tests remain distinct from helper refinement.

The resident-runtime audit at FIR `631fe8e1e3cbb8e2b4893db24231011b5ac78091`,
2026-08-25, makes the remaining semantic boundary concrete. A reachable generic
inhabited fallback cannot be replaced by an unreachable trap; checked Array
out-of-bounds behavior must retain the recoverable panic observation; semantic
Nat reference counts need finite-header headroom. Its dated cases and subsequent follow-up record are
[dated generic-inhabited follow-up case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-wasm-none-generic-inhabited-fallback-trap.md),
[Array panic-observation case](https://github.com/ejgallego/lean-fir/blob/631fe8e1e3cbb8e2b4893db24231011b5ac78091/bugs/FIR-BUG-wasm-none-array-panic-observation.md) and
[finite-header reference-count case](https://github.com/ejgallego/lean-fir/blob/631fe8e1e3cbb8e2b4893db24231011b5ac78091/bugs/FIR-BUG-wasm-none-finite-trace-refcount-overflow.md).
The retained-token ordinaryness/result-kind and tagged partial-application
cases are in [retained-token ordinaryness case](https://github.com/ejgallego/lean-fir/blob/631fe8e1e3cbb8e2b4893db24231011b5ac78091/bugs/FIR-BUG-wasm-none-reuse-retained-token-ordinary.md),
[retained-result kind case](https://github.com/ejgallego/lean-fir/blob/631fe8e1e3cbb8e2b4893db24231011b5ac78091/bugs/FIR-BUG-wasm-none-reuse-retained-result-kind.md) and
[tagged partial-application case](https://github.com/ejgallego/lean-fir/blob/631fe8e1e3cbb8e2b4893db24231011b5ac78091/bugs/FIR-BUG-wasm-none-partial-apply-tagged-result.md).
The {ref "heap-caller-invariant"}[maintained heap/reuse account] and
{ref "provenance-design"}[provenance account] explain their invariant boundaries;
the dated audit is not a fresh claim that its historical statuses still hold.

Trusted Array coverage must include all helpers selected by production policy,
and trusted ByteArray behavior needs direct executable coverage beyond the
checked-only fixture. The Array history explains the checked/public versus
trusted/typed policy and rejects mixed selection; its timing experiments do
not derive the trusted representation or erased-proof premises. Resident
runtime closure requires helper implementation refinement, exact failures,
target safety, compiler-derived trusted premises and import-closure composition.
Zero imports establishes only the syntactic frontier.

The {ref "resident-observation-bridge"}[resident observation bridge] records the
accepted host-versus-resident execution boundary: the unchanged
`ResidentReplacement` post-{name FirTalos.Concrete.StateRelated}`StateRelated` premise, current negative boundary
tests and the proposed ghost-execution versus product-observation projections.
Its source discrepancy is
[resident/host observation-boundary case](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/bugs/FIR-BUG-wasm-none-resident-host-observation-boundary.md).
The bridge alternatives and their resident-linking consumer remain a shared
semantic decision; rendered choice documentation does not prove either bridge.

## Resident numeric helpers and their admission consumers
%%%
tag := "resident-numeric-helper-boundary"
%%%

This section describes the numeric and typed-Array boundary, reviewed against
accepted source `8f4222cb2` on 2026-10-05. The
[reviewed runtime proof chronology](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/W6-THEOREM-ROADMAP.md) preserves the earlier development account. Its old
scratch-cast descriptions and “next”
BigNumeric/heap-sum instructions are historical. Accepted source already has
the accessor and heap-addition results below; the following dated source
account adds no new Lean association or stub.

Let $`B` be `maxImmediatePayload`. A canonical immediate natural $`n\le B`
has word $`E(n)=2n+1`. `ImmediateNaturalPairRel` supplies source references,
payloads and exact encodings; successful adaptation and installation at the
non-import indices supply the actual defined helper bodies.

:::table +header
*
  * Numeric slice and checked body result
  * Premises and extent
*
  * {name Nat.mod}`Nat.mod`: divisor zero returns the left word, matching $`n\bmod0=n`. Nonzero division decodes payloads, executes unsigned remainder and calls adapted immediate makeNatural.
  * [The immediate remainder return theorem](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/FirTalos/ConcreteResidentNat.lean#L13213) joins both immediate paths. Exact local writes and the result bridge preserve store and caller tail; the nonzero path retains needed scratch availability/restoration facts. The adapted checked fallback remains present but unexecuted under the immediate-pair premise.
*
  * Bounded {name Nat.add}`Nat.add`: the generic 64-bit sum chain proves low addition, carry, both high-word overflow guards, constructor-call composition and exact store threading.
  * $`x+y\le B` derives no-carry facts in the adapted naturalSum/makeNatural chain. [The bounded immediate addition theorem](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/FirTalos/ConcreteResidentNat.lean#L12503) returns $`E(x+y)`, preserving store/tail. Its accepted typed result roundtrip is scratch-free; the physical helper layer retains semantic result validity instead of treating an arbitrary i32 as a Nat.
*
  * {name Nat.decEq}`Nat.decEq`, {name Nat.decLt}`Nat.decLt`, {name Nat.decLe}`Nat.decLe`: encoded-word equality and unsigned order equal payload equality/order.
  * The three wasmWords correspondence laws feed [the immediate decision theorem](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/FirTalos/ConcreteResidentNatDecision.lean#L323). It returns exactly the source decision byte through the accepted scratch-free i32-to-i64-to-UInt8 suffix. The complete checked fallback for non-immediate/mixed/arbitrary-limb inputs is retained, without a correctness claim for that branch from this immediate theorem.
*
  * {name USize.ofNat}`USize.ofNat`, {name USize.ofNatLT}`USize.ofNatLT`: immediate decode/extension returns the exact USize word; ofNatLT's generated erased parameter is accounted for.
  * The checked arm validates before zero-index high/low reads and uses a restored scratch cast. The `CheckedNaturalCalls` interface in `ResidentUSize` requires these calls to preserve store/tail and to recombine to UInt64.ofNat of the source natural. The valid-input theorem retains the original invalid-representation failure path.
:::

The decision laws and USize recombination can be read as

$$`\begin{aligned}
E(x)=E(y)&\iff x=y,\\
E(x)<_uE(y)&\iff x<y,\\
E(x)\le_uE(y)&\iff x\le y.
\end{aligned}`

$$`2^{32}h+\ell\equiv n\pmod{2^{64}}.`

The precise USize interface uses UInt64 shift/or and `UInt64.ofNat n`, so its
result is the source natural modulo $`2^{64}`. It does not require all natural
values to fit 64 bits.

Accepted source has advanced beyond the roadmap's old accessor task.
[The installed validator theorem](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/FirTalos/ConcreteResidentBigNumeric.lean#L3009) derives installed
validator execution from `NaturalValidatorAdmission` and `ResidentMemoryRel`,
including header, ownership and top-limb checks. Installed low/high helpers
execute at arbitrary in-range indices; natural-flavor magnitude count/read
helpers provide exact words or out-of-range zero padding. The `checkedNaturalCalls_of_validate` theorem in `NaturalObjectRel` constructs
the USize zero-index package for a related ordinary heap natural above {name Fir.LeanIR.Impure.maxTaggedPayload}`maxTaggedPayload`, retaining
a validator call. `NaturalValidatorAdmission.heapBacked` supplies that strict
bound when canonical validator admission is available; the validator theorem
supplies the call when its admission and installation premises hold. This is not blanket promoted/mixed-representation coverage.

Checked heap/heap addition likewise has actual allocator/header/writer and
one-limb/multiple-limb producer composition, culminating in
the `terminatesWith_heap_of_admissions` theorem in `NaturalAddInstallation`. It retains both
`NaturalObjectRel` and `NaturalValidatorAdmission` operand rows, frontier
validity, `ResidentAllocatorRel`, `LiveHeapRel` and
`CheckedNaturalAddProducerResources`. That branch-indexed package records
actual allocation/constructor execution or multiple-limb allocation/count/
frontier/memory-capacity facts, rather than trusted compiler admission.
The conclusion carries exact semantic sum, typed return, live-heap refinement,
witness extension and restored caller tail. These accepted body/producer results
must not be described as missing because an older plan called them “next.”

The shared consumer is `ResidentPrimitives.wp_definedCallResultSet`, the
host-polymorphic termination bridge, then
the `externalLetStepSimulates_of_definedCall` theorem in `ResidentReplacement`.
The replacement still takes a successful source external step, initial and
*post* {name FirTalos.Concrete.StateRelated}`StateRelated`, physical argument readiness, exact helper termination
and checked destination write. Helper execution supplies one input; it does
not derive the operation's post-StateRelated, compiler argument/provenance
admission or global resource headroom. Operation-specific successor refinement
and the {ref "resident-observation-bridge"}[observation bridge] remain the actual
integration obligations for {bpref "resident-linking"}[]. The unchanged
pure-scalar source external and admission contracts retain their own premises.

Typed Arrays have the analogous compiler obligation: transport the erased
bound and canonical Nat/USize operand from validation/lowering to
`ProofIndexedResidentArrayNatAdmission` or its USize counterpart. The live
`ResidentArrayObjectRel` supplies checked header, exact size, capacity and
related elements; its wasm32 extent bounds the immediate Nat index and makes
USize narrowing exact. General checked Array bounds-fault semantics remain
unchanged. Neither numeric execution nor a typed Array proof manufactures
compiler provenance or finite-machine headroom.

The focused Nat multiplication diagnostic records a concrete arithmetic design
to refine: 32-bit digits inside 64-bit limbs, with accumulator bound

$$`(2^{32}-1)^2+2(2^{32}-1)=2^{64}-1.`

For nonzero canonical operands with $`m` and $`n` 64-bit limbs, the product
needs $`m+n-1` or $`m+n` limbs. The $`m+n` upper-bound allocation therefore has
at most one leading zero limb, so canonicalization needs at most one
exact-extent copy. It publishes no unfinished natural buffer and retires
through the ordinary recycler. Borrowed inputs and
persistent promoted values keep their ownership contracts. BigInt differentials
and poisoned-reuse plateau checks are executable evidence for this design;
the general multiplication refinement remains W6 work.

Source-prose correction, 2026-10-05 at accepted `8f4222cb2`:
[reviewed multiplication test guide](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/Fir/Wasm/Emit/Tests/README.md) says nonzero operands need “at most one fewer”
limb than the sum. That wording is incorrect: two maximal one-limb values
produce a two-limb product, $`(2^{64}-1)^2`, with $`m=n=1`.
`ResidentNatMultiplication` allocates $`m+n`; its `finish` handles at most
one leading zero under the nonzero canonical operand conditions. This is a
mathematical source-text correction; it changes no runtime and claims no
fresh execution test. The owner README remains owner-maintained evidence.

The shared external runtime closes remaining externs through exact names and
signatures and preserves the frontier export inventory. Source-compiled
{name Float.ofNat}`Float.ofNat` and {name Float.ofScientific}`Float.ofScientific` use Lean's exposed definitions and the
complete resident arbitrary-precision Nat/Int/BitVec/Float model path; they are
not left at the C-provider frontier. The six genuine platform-libm externals
instead use the separate binary64-only C runtime, with its stated special-value/
bit-transport checks and platform-dependent finite libc results.
Only packages that actually link that provider reserve 65536 low-memory bytes
for its C data and stack and advance the FIR heap frontier past them.
Provider-free resident modules retain their separate closed-module route.
Linker and Binaryen rejection/determinism checks are executable evidence; full
semantic linking/optimization preservation remains a theorem boundary.
Instruction provenance binds origins to exact encoded offsets and distinguishes
mapped, deleted, unknown and ambiguous transformed code. A debug companion
whose stripped bytes differ cannot certify the canonical release; profiling
origin transport is separate from semantic correctness.
The provenance-cost report's opt-in, regenerable origin table remains separate
from exact-release final-function profiling. Caller attribution identifies
workload-specific allocation/release locations, not a universal List-only cost
or an ownership theorem. Its proposed generic release fast path and constructor
consolidation need the same stable carrier/provenance contracts as other
generation changes.

The render-core v0 host-binding profile is a draft synchronous adapter contract:
exact import/export descriptors, checked scalars/UTF-8 and live opaque resource
tokens with borrow/take/return ownership. Retained callbacks, effects, hooks,
RPC and async require separate reviewed profiles. Adapter conformance does not
prove React lifecycle or rendered-output correctness.

Validation compares portable observations from native Lean, final-LCNF
interpretation and real Wasm engines on the admitted corpus. Source-produced
and handwritten direct-machine cases retain distinct provenance. Static form
presence, executed forms/counts/ordered traces and semantic observations answer
different coverage questions. Exact-zero requirements detect a branch that
must not execute; set membership alone cannot. Product digests, contracts and
case bindings prove which bytes were supplied; file-access tracing establishes
that the engine/runner process tree opened them, not which process instruction
executed which case. None of these finite checks proves universal correctness.

The semantic-fidelity portfolio covers ownership/memory, calls/control,
effects/termination, floating computation, aggregates/erasure/initialization
and real-engine promotion. Protocol observations distinguish returned results,
exceptions, exits, runtime faults and controlled divergence from timeout/crash/
unsupported/fuel failures. Its historical source/native/V8 adapters' returned
observations do not establish coverage of every protocol constructor.
Counts and floors are regression evidence, not a theorem-completeness metric.

# Supporting evidence
%%%
tag := "source-disposition-inventory"
%%%

The Blueprint maintains mathematical statements, assumptions, dependencies and
proof plans. Lean definitions, proofs and their compiled checks determine the
formal results. The records below provide reproduction instructions, source
censuses and dated audit evidence; they are not a parallel proof-status map.
The {ref "documentation-migration"}[source-reading account] below explains
how a checked association differs from a cited source review.

The following interfaces govern the argument:

* *Executable source semantics.* The
  {bpref "core_step_function"}[core classifier]
  {name Fir.LeanIR.Impure.coreStep}`coreStep`,
  {bpref "core_step_graph_relation"}[induced `Step` relation] and
  {bpref "executable_evaluation"}[`ExecEvaluates`] are the implemented
  interfaces described in the source chapters. The current Wasm theorem takes
  executable evaluation with a fixed external implementation as its antecedent.
  Its code-body entry is
  {name FirTalos.Correctness.sourceCodeState}`sourceCodeState`, with the
  supplied runtime and environment; the runner's named invocation has a
  separate entry interface.
  The {ref "independent-source-semantics"}[independent rule system] is proposed
  research and does not replace that antecedent.
* *Observations and representation.* The
  {bpref "machine_observation_projection"}[observation projection] and
  {bpref "observation_equivalence"}[`ObservationRel`] describe source outcomes
  and source-to-source comparison. Concrete finite prefixes use
  {name FirTalos.Concrete.ConcretePrefixObservationRel}`ConcretePrefixObservationRel`
  to relate worlds and event values under a representation witness;
  {bpref "prefix-contract"}[] alone does not constrain the terminal result. The
  {bpref "rooted-execution-relation"}[rooted concrete relation] and
  {bpref "return-post"}[return postcondition] instead use witnesses relating
  source values and heaps to Wasm values and memory. The
  {bpref "successful-export-property"}[`P_success`] formalizes the existing
  compiler goal, using the named {bpref "lcnf-entry-condition"}[entry condition].
  The property takes the actual external specification explicitly; neither
  new definition uses the draft global specification. The conditional result and
  open compiler premises remain at their existing catalog nodes. The checked
  {bpref "conditional-return"}[] consumes uniform admission and address-space
  laws. The {bpref "validated-return"}[validation assembly] uses the visible
  {bpref "external-spec"}[external specification] and
  {bpref "admission-closure"}[admission-construction] holes; the
  {bpref "stored-export-instance"}[selected whole-program instance] remains open.
* *External operations.* The
  {bpref "external_request_protocol"}[`ExternalSpec` interface] permits a
  relation on requests and successful responses; its implementation law alone
  supplies no response availability or representation guarantee. The reviewed
  {bpref "external-spec"}[`FirBlueprint.Targets.externalSpec`] is the exposed
  specification hole for the intended primitive contract; its elaboration
  does not establish that contract or its satisfiability. The
  {bpref "proposed_external_outcome"}[success-and-failure interface] is a
  separate research proposal.
* *Formal and historical evidence.* Loaded Lean definitions and checked
  associations identify the operative declarations. Dated source citations
  identify other reviewed results; proposed statements carry their own open
  boundaries. Earlier TeX, converted drafts and owner records retain the
  development history and reproduction evidence. They do not override the
  maintained definitions or establish a new proof result.

The initial port took the source specification and research questions from
`research/lcnf-semantics` at `44855a3e23ab40cb5f0cf9559def873199296c15`,
against accepted FIR `167c2a4f9b15886888099c6cb902105c8ba72a27`. The port
retains the executable dispatcher's three existing correspondence results,
updates Arrays and boxing to the accepted runtime, and keeps the six proposed
independent-semantics/adequacy results unassociated. The original TeX machine specification and technical-review DOCX were
converted to Verso at `60b27f6e3` and retired after review at `53a5bfc45`.
Their converted presentation remained on the unlanded research branch until
this port; its README preserves the original artifact identities. The later
direct-original restoration accepted by `22a83e6f4` recovered the original
machine rules, equations, coverage tables, effect-boundary diagram and correspondence proof
sketches in the maintained source chapters, retaining the accepted runtime
corrections.
The old charter and review cards are consolidated into the paper's scope, semantic questions and evidence
appendices. Its separate package, pins, CI plan and ownership workflow are not
part of the maintained build. The local coverage crosswalk is review working
state, not a second specification or status authority.

Formal declarations, conditional results, executable checks, reproducible
experiments, conjectures and refuted cases are different kinds of evidence;
several can apply to the same claim. Kernel-checked results still expose their
trusted assumptions. A trusted-boundary account identifies the Lean kernel and
compiler implementation, opaque upstream definitions, project axioms, engines,
adapters and unproved compiler invariants at a revision. A hash or differential
agreement identifies evidence; neither turns an assumption into a theorem.

The links in this inventory fix published snapshots at FIR `8f4222cb2`.
The admission census and provenance design match the records reviewed at the
local base `93c2e7ec7`; that local review identity is retained in the chapters
without implying that it is a published revision. Historical cases elsewhere
retain their own reviewed source or follow-up revisions.

* *Compiler and pass evidence.* The [captured compiler-pipeline account](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/docs/lcnf-to-c.md), [pass campaign inventory](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/docs/pass-correctness-plan.md) and [versioned pass history](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/docs/pass-correctness-history.md) identify compiler versions, proof modules and earlier checkpoints. The
  {ref "compiler-phases"}[compiler-phase argument] states their mathematical
  role in the chain.
* *Admission and heap evidence.* The [source-admission census](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/docs/w6-source-admission-audit.md) and [carrier/provenance design record](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/docs/wasm-object-carrier-provenance-plan.md) preserve extraction data and precise fixtures. The [runtime construction history](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/PLAN.md), [operation coverage record](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/W6-COVERAGE.md), [runtime proof chronology](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/W6-THEOREM-ROADMAP.md) and [released-block source contract](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/W6-RELEASED-BLOCK-REUSE-CONTRACT.md) retain implementation identities behind the
  {ref "admission-coverage"}[admission] and
  {ref "heap-caller-invariant"}[heap/caller] accounts.
* *Trust and fault evidence.* The [compiled-endpoint trust checker](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/FirTalos/TrustInventory.lean), [dated observation and trust report](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/W6-OBSERVABLE-CONTRACT-AND-TRUST.md) and [operation fault audit](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/W6-FAULT-AUDIT.md) record checks and classifications supporting the
  {ref "proof-trust"}[trust] and {ref "fault-safety"}[fault] boundaries.
* *Reproduction and repository protocol.* The [retained-input recipe](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/retained-initializer/README.md) and [artifact-validation guide](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/integration/talos/artifact/README.md) identify captures, packages and executable gates. Follow your current
  checkout's ownership, worktree, cache and integration rules; the [published repository protocol](https://github.com/ejgallego/lean-fir/blob/8f4222cb2b540b20020fd1c246da968e772295d6/AGENTS.md) is a reference snapshot of those operational rules.

The local owner record FIR-BUG-impure-none-external-int-response-contract
identifies the {ref "external-int-response-boundary"}[reviewed Int response
discrepancy]. It has no published bug-card permalink at these revisions; the
argument links to immutable published implementation sources instead. The
record is supporting audit evidence, not a reading prerequisite.

## Reading source evidence
%%%
tag := "documentation-migration"
number := false
htmlSplit := .never
%%%

A checked Lean association describes a declaration in the loaded package.
A dated source citation identifies the revision inspected for a result outside
that environment; it creates neither an association nor a fresh proof or trust
receipt. Chapters distinguish this source identity from semantic correctness
and the retained execution and resource assumptions. The
{ref "retained-example-boundary"}[concrete-to-general account] illustrates
these boundaries for lean-zip.

The formal catalog's original declaration narrative was reviewed at FIR
`81bb0e2ab`. The earlier association review used VBP `19451b009`, Lean 4.34.1
and a worktree-local Talos overlay. The accepted-main text review of
2026-10-05 inspected FIR `8f4222cb2`, including W6 checkpoint `f6850d79f`.
Later accepted construction and saved-caller results are explained in the
{ref "heap-caller-invariant"}[heap/caller argument] as reviewed source evidence.
Their absence from this catalog's association set does not mean the accepted
proof is missing. General heap-miss admission and resident linking for heap-producing operations
remain open. The {bpref "resident-nat-fragment"}[immediate Nat fragment] has a
closed-module execution theorem. Historical PR475 candidate evaluations keep their
separate revisions in the {ref "evaluation-findings"}[evaluation cases].

This edition uses Lean 4.37.0-rc1. Read a checked declaration
through the source link emitted with this site: that snapshot records its
actual loaded source, checksum and documentation revision. Historical versions
above describe their own reviews, not this build. Native document checks,
compiled proof checks, offline reader-link checks and main acceptance are
different results; a successful one does not certify the others.

Record new proof knowledge at its existing statement or chapter, with supporting
source and consumer references. Owner-maintained records retain operational
instructions, source inventories and dated audits; repository setup and
integration follow the rules in the contributor's current checkout. The
completed migration census and review chronology remain in Git history.
Generated sites and local receipts are disposable working state, not a second
proof-status registry.
