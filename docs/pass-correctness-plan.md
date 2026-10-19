# Retained FIR verification roadmap and pass campaign

This document preserves verification planning, pass-campaign obligations and
recorded implementation milestones. The [compiler correctness Blueprint](../blueprint/README.md)
maintains current proof knowledge for the final impure LCNF-to-Wasm boundary;
production Lean definitions, proofs and their compiled checks determine the
formal results. Earlier-pass correctness and original-source-to-capture
adequacy remain connecting obligations, even when a future compiler changes
its pass sequence.

Read priority and completion wording below as part of the recorded snapshot,
not as a current assignment or a second proof-status map. The accepted
toolchain is recorded in [lean-toolchain](../lean-toolchain). Detailed
landed-proof chronology is retained in
[pass-correctness-history.md](pass-correctness-history.md).

[Research notes](research.md) retain broader rationale, [the LCNF-to-C account](lcnf-to-c.md)
preserves the Lean 4.33 pipeline, and `integration/talos/PLAN.md` records the
W6/W7 implementation ledger. Owner-maintained audits retain source censuses,
fixtures and reproduction evidence; their dated results do not override the
current definitions or Blueprint statements. Assignments and integration
coordination follow the canonical local mailbox and integration board.
Tracked lane files remain milestone handoffs.

The Blueprint's [evaluation findings](../blueprint/FirBlueprint/Chapters/Experiment.lean)
retain the original pilot's tests of conditional proofs, premise elimination
and contributor readiness.

## Recorded verification frontier — 2026-09-09

### Repository goal

Prove preservation of finite external-event prefixes, represented terminal
results, and semantic faults for the actual compiler chain:

```text
earlier LCNF
    | verified pass simulations
    v
final impure LCNF
    | closed W6 compiler simulation
    v
generated Wasm under runtime contracts
    | resident-runtime linking
    v
self-contained executable Wasm
```

A finite observable prefix is matched even when execution continues forever.
When the source terminates, the target must return a corresponding result or
semantic fault under the explicit entry, runtime, and resource contracts.
This does not require a termination proof for arbitrary source programs or
establish an application-specific postcondition.

The current `ConcreteFiniteTraceCorrect` interface exposes world and external
trace agreement only. The W6 sensitivity theorem
`finiteTraceCorrect_of_terminal_prefix` demonstrates that this interface alone
does not constrain a terminal target result. Existing `RefinedReturnPost` and
`RefinedFaultPost` provide the stronger contracts. The accepted
`ConcreteSupportedExport.terminatesWith_of_rootedExecEvaluates` now derives
executable successful return at the export's exact result ABI. Production
validation constructs the initial rooted relation; general current-step
admission, address-space safety, and the entry runtime relation remain explicit
premises. Closing admission and the general fault counterpart remain part of
PA3. The
[W6 review](../integration/talos/W6-OBSERVABLE-CONTRACT-AND-TRUST.md) records the
exact result/fault and styled pretty-trace sensitivity proofs.

### Critical path

1. **PA0 — admission audit (complete).** All 20 branches have exact
   dependencies and dispositions in
   [`w6-source-admission-audit.md`](w6-source-admission-audit.md). The initial
   inventory was 9 A, 3 B, 8 C, 0 E; PA1 extraction subsequently exposed one
   exact runtime discrepancy and one directional compiler-policy gap.
2. **PA1 — minimal semantic provenance (active).** Add only source facts that
   PA0 proved cannot be reconstructed from the guarded validated relation.
   Ordinary residual-local typing and shared call/cache publication are now
   derived from the existing physical relation; the active result gap is only
   compiler construction of precise non-directional use-site provenance,
   followed by the object/schema families. Case admission is now fully
   compiler-derived: normalized order, discriminator mode, and all three
   default/scalar/object branches feed
   `admit_cases_of_validated_step`, while exact i64 object tags remove the
   former live-tag premise. The dynamic half of direct-call admission is
   factored. A production census found no non-refining named-call result edge
   in `prettyM` or `lean-zip`, so ordinary non-cached calls now require
   directional result refinement. The complete validation corpus also exposed
   a legitimate reverse object-family result on a nullary cached declaration;
   that lane deliberately retains `leanCompatible`. The same census found real
   `tobject → object` argument edges in both products. The proof now carries
   `SemanticArgumentsAtAbi` only at the current call, transports the related
   physical row with `ConstructorArgumentsRelated.ofSemanticValuesAtAbi`, and
   derives every directionally refining row from the existing live-state
   relation. Argument origin must therefore be preserved only for those 158
   non-refining uses rather than replaced by a blanket directional restriction. The
   lazy-cache validator boundary is now also compiler-derived:
   `lazyCacheValidatorSound` consumes public validation accessors, and the
   supported-pipeline constructors no longer accept a validator-soundness
   premise. Internal-function and external-import table theorems now derive
   exact declaration/result-lane alignment as well, so the canonical generated
   lazy-cache environment has no cache-specific client premise. The current
   runtime lookup now selects hit versus miss, and lazy-call validation stores
   only the compiler's actual `leanCompatible` result condition. Production
   lowering now supplies a reusable residual-local alignment at the function
   root. The recursively validated relation now retains that alignment through
   lets, mutation/reference-count continuations, case selection, and suspended
   callers; lazy admission projects it directly rather than accepting a
   cache-specific destination premise. `admit_lazyHit_of_compiler` now closes
   the hit branch at exact cost zero from the recursively validated outcome,
   and `admit_lazy_of_compiler` isolates all miss-only debt behind
   `ConcreteStructuredLazyMissBackendCoverageAt`. The remaining lazy work is
   genuine backend coverage for external and object-result cache misses,
   followed by final assembly into the compiler current-step admission law.
3. **PA2 — compiler-derived guarded admission.** Derive the current-step
   compiler admission package from production validation, the active relation,
   and one successful source step. The admission law now consumes
   `ConcreteStructuredValidatedCodeOutcome` directly, and its generated trace
   simulation preserves that recursively validated relation. The direct-call
   branch now reaches exact zero-cost `ConcreteStructuredCodeStepAdmission`
   through `admit_directCall_of_compiler`; the remaining argument input is the
   current semantic row at the compiler-selected callee ABI, not compiler
   locals, call-site equations, or a future invariant. Return nodes likewise
   reach exact zero-cost admission through `admit_return_of_compiler`; only a
   genuinely non-directional object-family return needs precise producer
   origin.
4. **PA3 — closed W6 theorem.** Publish an export-facing finite-prefix theorem
   with no caller-provided `SourceInvariant`, source laws, constructor schema,
   future trace, or program certificate. From the internally constructed
   relation and a terminating source observation, derive the executable
   refined-return or refined-fault contract. Audit the structured machine's
   terminal return/trap relation and Talos adequacy bridge for this corollary.
5. **PA4a — one backward composition.** Precompose the nearest already-proved
   pass as an interface test.
6. **PA4b — resident linking.** Discharge contracted runtime operations through
   verified resident helpers as a distinct theorem layer.

No further backward pass hop is on the shared critical path before PA3.
New runtime features, program-specific verification of `sumTo`, a broad
`ValueInfo` redesign, unrelated pass coverage, and performance changes that
reshape shared proof contracts are not on this path.

### Definition of closed W6

The canonical export theorem:

- starts from a real compiler-produced `ConcreteSupportedExport`;
- constructs its initial validated source/target relation internally;
- constructs the initial constructor schema from the actual entry refinement;
- derives current-node admission from compiler validation and semantic
  provenance;
- contains no caller-chosen source invariant, future execution, target path,
  translation certificate, or reachability enumeration;
- retains external/runtime compatibility and finite machine-resource safety as
  explicit execution premises;
- transports terminating source observations to the executable refined-return
  or refined-fault contract, including returned styling when represented; and
- has a reviewed transitive axiom inventory, with new public endpoints limited
  to standard logical axioms and existing generated dependencies tracked as
  unresolved trust debt.

`ConcreteSupportedExport.finiteTraceCorrect_of_sourceInvariant` and its
schema-indexed form remain internal or compatibility layers after PA3. The
roadmap and examples then reference only the closed endpoint.

### Theorem contracts

| Milestone | Current theorem or interface | Premises to eliminate | Premises retained | Owner | Definition of done |
|---|---|---|---|---|---|
| PA0 (complete) | `ConcreteStructuredSourceAdmissionSafeAt`; `ConcreteStructuredSchemaSourceAdmissionSafeAt`; `ConcreteStructuredCodeStepAdmission` | None during audit | Existing compiler, semantic, and resource boundaries unchanged | W6 audit owner | Met: 20/20 branches classified; later PA1 discrepancies are explicitly tracked |
| PA1 (active) | `SemanticEnvAtLocalKinds.ofStateRelated`; `SemanticBindingAtUseSite`; `SemanticArgumentsAtAbi`; `ConcreteStructuredDirectCallArgumentsAt`; `ConstructorArgumentsRelated.ofSemanticValuesAtAbi`; `ConcreteStructuredReturnUseSiteProvenanceAt`; `ConcreteResidualLocalAlignment`; `effectiveDeclarationResultKind?_declared_refines`; `ConcreteStructuredAlignedValidationState.directInternalCallBoundary`; `ConcreteStructuredValidatedCodeOutcome.admit_directCall_of_compiler`; `ConcreteStructuredValidatedCodeCoreRel.productionCasesSupported_of_validation`; `ConcreteStructuredValidatedCodeCoreRel.admit_cases_of_validated_step`; `lazyCacheValidatorSound`; operation-specific source-safety lemmas | Precise non-directional producer origin for 158 named-call argument uses, closure ingress, field, and layout provenance | Ordinary local typing, every directional call-argument row, residual compiler-local alignment, non-cached named-call result refinement and exact destination selection, direct-call current admission modulo its exact semantic argument row, call/cache publication, complete case admission, and lazy-cache validator soundness are compiler-derived | W6 result/object/case helper owners | All remaining class-C facts are compiler-derived without a public provenance map or universal source invariant; shared publication and case admission laws are factored |
| PA2 | `ConcreteStructuredCompilerCurrentStepAdmission`; `ConcreteStructuredValidatedCodeOutcome.advance_of_admission` | `ConcreteStructuredSchemaSourceReadyAt` as a client-provided current-node law | `ConcreteStructuredCurrentStepFiniteRuntimeSafety`; `ConcreteStructuredCurrentStepAddressSpaceSafety` | W6 owner | Production compiler facts construct current-step admission from the exact validated outcome for every successful guarded source step |
| PA3 | `ConcreteSupportedExport.terminatesWith_of_rootedExecEvaluates` for successful returns; legacy `finiteTraceCorrect_of_schemaSourceInvariant` for prefixes | Caller-provided general current-step admission; legacy source-invariant/schema premises | Entry relation; runtime/external contracts; finite header/capture safety; allocation headroom | W6 owner | Closed compiler-derived prefix theorem plus executable terminal result/fault correspondence, with exact axiom regressions |
| PA4a | Generic finite-stuttering/pass bridge, including `precomposeStutteringPass` | Any renamed form of the W6 source-invariant premise | The earlier pass's real semantic and well-formedness hypotheses | Composition owner | One existing pass theorem yields an earlier-LCNF-to-contracted-Wasm finite-prefix theorem |
| PA4b | Helper-specific implementation-to-concrete-runtime refinements | Abstract runtime-operation implementations covered by resident helpers | External operations not yet resident; finite wasm32 resources | W6/W7 linking owners | A separately named contracted-Wasm-to-self-contained-Wasm theorem composes with W6 |
| EDV-general | `ElimDeadSourceOwnedExactContract` and strict checked endpoints | Fixture-specific source-state and target-ledger classifications | Nullary full-application exclusion; foreign-spec compatibility | LCNF proof owner | Arbitrary checked compiler entries construct mapped-owner, source-only allocation, reset/reuse, and ledger interfaces |

### Assumption budget

Compiler facts that must be derived inside the proof:

- supported export/declaration identity and residual structured validation;
- hygiene, local kinds, call signatures, directional non-cached named-call
  result refinement, the explicit compatible nullary-cache exception,
  argument provenance where carrier compatibility is coarser, and case
  normalization;
- the canonical initial constructor schema and active schema/witness agreement;
- exact producer result information where ABI carrier compatibility is too
  coarse;
- call, closure, cache, constructor, projection, and field provenance; and
- current-node admission plus its exact allocation cost.

Execution and resource premises deliberately retained:

- correct initial source/target runtime relation and runtime invariant;
- external and resident-operation refinement contracts;
- finite reference-count header and saturated-capture retention capacity; and
- exact allocation headroom within the current wasm32 frame budget.

Semantic exclusions and contracts kept visible:

- effectful nullary full applications remain conservatively excluded until a
  checked declaration/external contract supplies semantic purity or
  stuttering;
- address-renamed heaps require address-parametric or explicitly compatible
  foreign semantics; and
- address-space premises remain until resource exhaustion is represented as a
  matched observable outcome.

Measured proof trust:

- The textual source registry contains one upstream-to-transparent
  alpha-equivalence correspondence axiom in `AlphaEqvTrusted.lean`. Pinned
  upstream source hashes are authenticated against the official Lean 4.34 RC2
  compiler; the historical `lean433UpstreamBridge` name is retained. The
  maintained-source scan runs in `make check`, including
  `integration/talos/FirTalos/` and `integration/talos/retained-initializer/`.
- This textual count does not measure transitive compiled axioms. The two
  public source-invariant W6 export endpoints each retain 57 generated axioms
  plus `propext`, `Classical.choice`, and `Quot.sound`. The sampled installed
  UInt64 theorem retains 20 generated axioms; the literal-export example
  retains 27. These are existing debt recorded in
  [TrustInventory.lean](../integration/talos/FirTalos/TrustInventory.lean).
- `make talos-check` forces the compiled endpoint inventory audit after building
  the official 4.34 overlay; `make proof-trust` prepares and audits that same
  project independently. `TrustInventory.lean` defines the maintained endpoint
  set. Changed dependencies, missing or
  non-theorem endpoints, and placeholder axioms fail the audit. Removing a
  dependency also requires an explicit inventory update.
- `ConcreteExportContractTests.lean` independently states the public rooted
  evaluation/run, fault-simulation and current-admission prefix contracts.
  The forced audit checks their signatures and rejects ten same-axiom
  weakenings, including loss of exact ABI/source-observation identity and
  an added false premise. Separate kernel-checked clients extract actual
  target execution, represented results, structured faults, runtime state
  and ordered trace contents. Intentional signature changes, including
  strengthened theorems with fewer premises, require explicit fixture review.
- CI additionally reconstructs the immutable retained initializer input and
  directly elaborates its proof consumers and separate exact inventories via
  `make retained-initializer-check`. Local runs accept `LEAN_ZIP_REPO` and
  `ZIP_COMMON_REPO` repositories containing the pinned source commits.
- All ten new observation-sensitivity lemmas have only standard logical axioms
  or none. The native rejection fixture is isolated from production theorem
  dependencies. New public endpoints start with a standard-logical-axiom
  budget; existing native dependencies must be removed in owner-scoped slices.

`FIR-BUG-wasm-none-endpoint-native-axiom-audit` remains confirmed. Passing the
gate records the measured trust budget; it does not discharge it. Resource
and foreign-semantics premises remain explicit contracts.

## Parallel `elimDeadVars` lane

The LCNF lane proceeds independently of PA0–PA3 and does not edit W6 theorem
interfaces. Its next general endpoint is arbitrary compiler-produced checked
entry states, not another family of local instruction matchers.

The work order is:

1. thread durable source-only allocation through the generic ledger dispatcher
   and strong simulation;
2. derive `TargetMappedOwnerPrefix`-style ownership from arbitrary exact
   checked residual states;
3. replace remaining finite reset/reuse classifications with generic local
   operation-shape and ownership preservation lemmas;
4. reach the strict compiler-facing whole-program theorem without fixture
   enumeration; and
5. retain the conservative nullary full-application exclusion until the
   semantic constant-purity contract is resolved.

After that endpoint, resume the reverse campaign through projection movement
and later ownership/mono boundaries only when each theorem implements the
common simulation interface.

## Proof architecture that remains stable

### Three explicit LCNF phases

Lean has three named LCNF phases but two syntax purity indices:

| Phase | Underlying type | Principal invariant |
|---|---|---|
| base | `LCNF.Decl .pure` | polymorphic source structure remains |
| mono | `LCNF.Decl .pure` | polymorphism has been eliminated |
| impure | `LCNF.Decl .impure` | representation, effects, and ownership are explicit |

FIR's `Program phase` distinguishes base and mono theorem inputs even though
both use `.pure` syntax. `CheckedProgram phase` pairs a program with its phase
invariant. FIR does not maintain three duplicate AST implementations.

### Common correctness interfaces

Same-phase passes compare behavior at source entry points. Cross-phase and
backend theorems use explicit value, observation, heap-renaming, and weak-step
relations. Unreachable heap garbage may differ; observable worlds, traces,
results, faults, and reachable storage must agree under the stated relation.

Compiler proofs have two layers:

1. a semantic transformation or simulation kernel; and
2. conformance of Lean's actual compiler implementation, including generated
   names, declaration groups, validation, and environment updates.

Generic observable weak simulations, finite-stuttering pass simulations, and
finite-prefix packages already compose. Their presence is infrastructure; it
does not close W6 until compiler-derived current-node admission is available.

### Backward campaign order

`reverseProofCampaign` remains the executable source of the guarded reverse
pass order. The strategic order is final impure passes, the late-mono/impure
boundary, SCC and early-mono transformations, then base/frontend lowering.
The exact historical list and rationale are preserved in
[`pass-correctness-history.md`](pass-correctness-history.md).

## Ownership and task acceptance

Only the W6 owner edits
`integration/talos/FirTalos/ConcreteResumableWasm.lean` while PA0–PA3 are
active. Result- and object-provenance contributors add focused helper modules
or isolated lemmas and publish immutable handoffs. Shared relation, ABI,
layout, interpreter, and symbolic-Wasm changes follow the contract queue.

Before implementation, every proof task records:

1. target theorem name and intended signature;
2. the public premise it removes or discharges;
3. classification of every remaining premise as compiler, semantic, resource,
   or trusted;
4. the shared relation or theorem surface it must not redesign;
5. the condition that signals a semantic discrepancy rather than a tactic or
   elaboration failure; and
6. focused and complete validation gates.

Proof-only exit gates are:

```text
Lean Beam iteration
lake build <focused proof cone>
make check
make talos-check
git diff --check
trusted-axiom and source-hash gates
make proof-trust
#print axioms <new public endpoint>
```

Emitter, resident-runtime, layout, ABI, or artifact changes additionally run
the complete deterministic artifact and differential gates. Gate names, not a
fixed corpus count, define acceptance.

## Trust and release closure

`simpCase`'s transparent recursive proof is mature. Its single upstream
checker correspondence axiom remains isolated and source-hash audited. The
durable resolution is an upstream equation theorem or proof-facing API,
followed by a proof of `UpstreamBridge` and removal of that axiom.

W6 trust closure also requires removing the generated native-evaluation
dependencies measured by its compiled endpoint audit, starting with fixed
scalar/boxing facts. A source-only axiom count cannot establish this result.

Hosted automation should eventually separate a required pull-request gate
(focused Lean build, `make check`, trust hashes, bug-card validation, exact
axiom count) from a heavyweight nightly/manual gate (Talos, deterministic
generation, artifact execution, and native/LCNF/V8 differentials). Protect
`main` only after those hosted checks are stable and required.

## Phase milestones

| Milestone | Result |
|---|---|
| M1 — Closed W6 | Final-LCNF-to-Wasm prefix and terminal result/fault theorems without caller source invariant |
| M2 — First compiler-chain theorem | One earlier verified pass composed with W6 |
| M3 — Executable theorem | Contracted Wasm linked to verified resident helpers |
| M4 — General `elimDeadVars` | Arbitrary checked compiler entries without finite fixture enumeration |
| M5 — Backward campaign resumed | Projection movement and later passes composed through the common interface |
| M6 — Trust/release closure | Alpha bridge and generated endpoint dependencies resolved; hosted required gates and protected `main` |
