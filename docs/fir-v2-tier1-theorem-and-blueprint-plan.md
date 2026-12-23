# FIR v2 Theorem Architecture, Salvage Manifest, and Blueprint Reset Plan

- **Status:** Phase 1 execution blueprint — incorporates all 5 independent reviews (**Fable**, **Astra**, and the **3-agent Agy review swarm**), grounded in [compiler-verification-literature.md](compiler-verification-literature.md).
- **Pre-cleanup Archive:** Git tag `archive/pre-phase0-main` (`dcd05d809`) preserves all 1,240 pre-cleanup Blueprint files and 1,891 source labels as a read-only reference vault.

---

## 1. Single Unified Theorem Architecture (No Parallel Disconnected Fragments)

FIR v1 failed to converge because the W6 central simulation (`ConcreteStructuredSimulation.lean`) relied on two refuted uniform premises (`admission_of_validation` and `ConcreteStructuredCurrentStepAddressSpaceSafety`), causing agents to spawn ~1,100 disconnected fragment files under `blueprint/FirBlueprint/Targets/`.

FIR v2 replaces that with **one single, incrementally extended compiler theorem** living in proper library modules (`Fir/` and `integration/talos/FirTalos/`), never in `blueprint/FirBlueprint/Targets/`:

### 1.1 Core Theorem Signature (Implemented & Meta-Checked in `Fir/Compiler/Target.lean` + `TargetProbes.lean`)

We separate four concerns cleanly — **pipeline provenance** (`Lcnf.compileEntry` + init metadata/order), **module-level static typing (`TypedImpureProgram arch program`)**, **concrete backend coverage**, and **actual backward behavioral refinement (`ArtifactRefines` + `NoExhaustionWithinHeadroom`)** — fixing one returned `CompiledArtifact` (artifact, export symbol, and ABI) prior to any entry inputs:

- **`Behavior E R X`** (CompCert 5-outcome + typed evidenced exhaustion): `terminates`, `definedFail` (`panic` | `externalRefusal`), `silentDiverges`, `reacts (Nat → E)`, `goesWrong (trace : Array E)`, and target-only `exhausted (trace, world, evidence)` guarded by `ValidCut`.
- **`Behavior.Refines EventRel ResultRel ValidCut`** (heterogeneous, proved reflexive in `Refines.refl` and fully transitive across all 6×6×6 combinations in `Refines.trans`).
- **`ArtifactRefines`**: requires `startExists` (non-vacuity), `targetTotal` (defeats stuck/empty targets), and `allRelatedRefine` (universal over ALL related starts with run-indexed `ValidCut targetInit`, preserving `goesWrong` prefixes without an `isSafe` shortcut), lifted from forward simulation via CakeML's deterministic oracle pattern (`artifactRefines_of_forward_oracle`).
- **`NoExhaustionWithinHeadroom`**: scoped to `LegalInput` and `RelatedStart`, defeating trivial always-OOM compilers when paired with a concrete non-vacuous `FitsHeadroom` witness and `SourceMeter` headroom.
- **Concrete backend coverage** (proved per concrete backend — Wasm32 `bits32` first, future `arm64`/`x86_64` `bits64` later — never quantified over an arbitrary unconstrained `TargetBackend`).
- **Permanent negative meta-checks (`Fir/Compiler/TargetProbes.lean`)**: kernel-checked theorems proving that stuck targets, unwitnessed OOM, wrong worlds at full OOM, silent-refines-reactive, dropped `goesWrong` prefixes (both in `Behavior.Refines` and in `ArtifactRefines`), hidden bad starts, and unrelated headroom starts are all properly handled under `Target.lean`.

### 1.2 Staged Language Tiers & Execution Ordering (Amended per Fable #18 & Astra Review)

**Critical ordering principle (Fable #18 + Astra `InputPromotion` catch):** Do **not** bulk-port ~25k LOC of 64-bit-hybrid `UnifiedFragment*`/`Entry*`/`Closure*` files into `FirTalos/` before migrating `Fir/LeanIR/` to `bits32` + sticky RC + moved-out slots. The size-neutral core (Steps 1a–1d: `Source*`, `ValidateLaws`, `Binary/*`, `Transport`, `LinkFacts`, `AddressSpaceZero`, `StructuredWasm{Lift,Halt,Call}`) is **already promoted**. Next:
1. Reset `blueprint/` to the clean **~90-node `autoDeps := true` parallel-Codex DAG** targeting the FIR v2 theorem (keeping `archive/pre-phase0-main` as a read-only reference vault for selective lemma porting).
2. Implement the revised `WordSize`-parametric `Fir/LeanIR/` semantics (with `lcnf-c-wasm` as the `bits32` differential oracle and an executable `TypedImpureProgram` checker tracking real coverage over the 439-entry corpus).
3. Prove one **vertical end-to-end slice** through the real compiler pipeline exercising return, silent loop, repeated visible calls, refusal, and one reached limit through the exact same `ArtifactRefines` relation.
4. Fan out parallel Codex workers across the Blueprint frontier DAG across Tiers 1 → 2 → 3:

| Tier | Language Features Added to `TypedImpureProgram` & `ArtifactRefines` | Architecture Notes |
|---|---|---|
| **Tier 1** | Mixed scalars (`uint8`/`16`/`32`/`64`/`usize`/`float32`/`64`), objects/tagged/`tobject`, constructors, `oproj`/`uproj`/`sproj`, `cases`, lexical `jp`/`jmp`, recursion + silent/reactive divergence, sticky RC `inc`/`dec`, heap-only `isShared`, public I/O vs private `Nat`/`Array` primitives, and **`reset`/`reuse`** (with moved-out field tracking & preserved scalar/usize bytes). | Pure Wasm32 (`bits32`, deleting `PromotedTag`); `lcnf-c-wasm` oracle; call-stack depth noted as Tier 1–2 trust limit. |
| **Tier 2** | **Closures / PAP / indirect `.fvar` calls** via **CakeML `closLang`-style uniform boxed-ABI local heap invariants** (replacing fragile whole-program `ClosureOrigin` flow sets; keeping static dispatch tables purely inside Wasm32 lowering). | Preserves clean reuse for native `arm64`/`x86_64` direct indirect calls (`BLR`/`CALL`). |
| **Tier 3** | **Emitted Wasm bytes & production resident linking** (`FirTalos/Binary/{Decoder,RoundTrip,ClosedBinary,Transport}` + Wasm-level host-import elimination with shared heap/global framing for re-entrant helpers & `elem` table remapping + removing `partial` from resident rewriters). | Closed zero-import coverage restricted to private primitives unless an explicit visible I/O channel is linked. |

---

## 2. Complete Salvage Manifest (From `blueprint/` → Core Libraries)

Merging both audits, **~200–250 high-value general files (~25k LOC)** should be promoted or kept; the remaining **~950+ fixed-program sprawl files (~175k LOC) and 15 mega-chapters** should be archived (already preserved at `archive/pre-phase0-main`).

### P0 — Permanent Counterexample Guard Suite (~1,500 LOC core)
Keep in a dedicated library/test module (e.g., `integration/talos/FirTalos/Counterexamples/`), detached from legacy `NatFragment*`/`UnifiedFragment*` chains where needed, so FIR v2 never re-states a false theorem:

1. **Erased-field projection** (`CoreFragmentPreservation.lean` L53–170: `coreFragmentCompilerPreservation_refuted`, `erasedReturnImpossible`).
2. **Unbox / `P_success` refutation** (`UnboxRefutation.lean`, `UnboxRoot.lean`, `UnboxBoundary.lean`, `BoxBoundary.lean` — refactor to compile directly on `FirTalos` in ~250 LOC instead of pulling 110 files).
3. **Uniform address-space vacuity** (`NatFragmentVacuity.lean` — refactor to a single 1-function `Nat.add` witness in ~250 LOC instead of pulling 151 files).
4. **Scalar representation limits** (`ScalarFragmentAcceptance.lean` / `ScalarFragmentPreservation.lean`: `wideScalarCasesRejected`, `annotatedScalarProgramsNeedRepresentationChecks`, `objectFieldTypingDoesNotSuffice`).
5. **Reuse acceptance & release counterexamples** (`ReuseFragmentAcceptance.lean`, `ReuseFragmentTrackedPreservation.lean`: `reuseFragmentCompilerAcceptance_refuted`, `reuseValidation_iff_tracked`, `trackedReuseUniversalPreservation_refuted`).
6. **Closure/PAP ABI-gap & tagged-PAP counterexamples** (`UnifiedReuseClosureExtension.lean` L300–462: `taggedHeapReturn_impossible`, `taggedPartialApplication_boundary`, `saturatedClosureCandidate_boundary`).
7. **Array capacity & wasm32 overflow boundaries** (`UnifiedCapacityRejection.lean`, `ResidentArrayWasmBytesCapacityBoundary.lean`: `zeroCapacityCompiledExportTraps`, `residentArrayCapacityBoundary` — note: recompute layout thresholds when migrating from `wasm32-lean64` to Pure Wasm32 `bits32`).
8. **Unpaid OOM handler ambiguity & host-choice/staging controls** (`UnpaidBoundary.lean`, `UnpaidUniversal.lean`: `Unpaid.arbitrary`, `Unpaid.robust`; plus `EffectfulNamedReturn.lean:858,1041` for host-choice/order controls — still imported by `Tests/FirstRequest.lean` — and `RootedPaidExternalExamples.lean:1582,2359` for staging-vs-reply and same-store distinct closure witnesses).
9. **RC 32-bit overflow, void-operand probes, & minimal duplicate-printed-name rejection** (`UnifiedIncrementOverflowTrace.lean`, `Tests/ErasureProbe.lean`, `Tests/LiveMatcherProbe.lean`, and a **standalone minimal extraction** of `PapPadAcceptance.lean:600-619` `padded_adapt_rejects_duplicate_printed` — do **not** pull `PapPadAcceptance.lean` wholesale, which blows P0's closure from 285 to 816 files!).
10. **Zero-import address-space impossibility** (`AddressSpaceZero.lean`: `safety_iff`, `impossible_at_entry` — promoted to `FirTalos/Counterexamples/AddressSpaceZero.lean`).

### P1 — Promote Out of `blueprint/FirBlueprint/Targets/` Into Real Libraries

| Step | Source Files in `blueprint/FirBlueprint/` | LOC | Target Location | Refactoring Needed |
|---|---|---:|---|---|
| **1a** | `Targets/SourceFuel.lean`, `SourceSafety.lean`, `SourceMeter.lean`, `ExternalReplay.lean` | 484 | `Fir/LeanIR/` | **DONE (`f4eae4d01`)**: moved `execSteps_of_run_outOfFuel` / `execSteps_trans_exact` into `Fir.LeanIR.SourceFuel` (keeping `ConcreteArrayExternal` delegating for `TrustInventory:225`). |
| **1b** | `Targets/SymbolicValidatorEquations.lean`, `Common.lean`, `noDuplicate`/`foldLocalIndex`/`foldRuntimeIndex`/`runtimeDeclFold` | ~410 | `Fir/Wasm/ValidateLaws.lean` + `FirTalos/ValidateLaws.lean` | **DONE (`f4eae4d01`)**: promoted pure validator equations + `CallTarget` `LawfulBEq` + `firstDuplicateIndexed_eq_none_of_nodup` (deduplicating `FunctionCtorProjectionExample.lean`). |
| **1c** | `Targets/WasmBinaryDecoder.lean`, `WasmDecoderEquations.lean`, `BinaryRoundTrip.lean`, `ClosedBinary.lean`, `ResidentBignumNatAddWasmBytesTransport.lean`, `ResidentLinkFacts.lean` | 3,829 | `integration/talos/FirTalos/Binary/` + `FirTalos/Resident/LinkFacts.lean` | **DONE (`f4eae4d01`)**: zero Blueprint deps! Direct promotion + `setup.sh` hash pin updated. |
| **1d** | `Targets/AddressSpaceZero.lean`, `PapResumeLift.lean` (L83), `PapResumeHalt.lean` (L46), `PapResumeCall.lean` (L29,147,166) | 423 | `FirTalos/Counterexamples/AddressSpaceZero.lean` + `FirTalos/Correctness/StructuredWasm{Lift,Halt,Call}.lean` | **Zero Blueprint deps!** Added per Astra review. |
| **1e** | `Targets/ResidentArithZeroImportHost.lean`, `ResidentLinkerRefinementExecution.lean` | 342 | `integration/talos/FirTalos/Resident/` | General host-import elimination (`wp_hostElimination`, `wp_replaceHostImportWithDefined`); 3 cut-edges (`NatFragmentExecution`, `ResidentArithZeroImportExecution`, `ResidentLinkerRefinementPass`). |
| **2a** | `Targets/ScalarRouting/*.lean` (28f) + `FirstRequest.lean`, `FirstReturn.lean`, `Relay.lean` + `Tests/{ScalarRouting,Relay,FirstRequest}.lean` | 6,994 | `integration/talos/FirTalos/ScalarRouting/` | **Amended per Astra review:** dropping only `Compiler → UnifiedFragmentModuleAcceptance` still leaves 269f via `Typing → UnifiedCodeOrigin → ... → UnifiedFragmentEndToEnd` AND 204f via `FirstRequest → RootedExternalBinding`. Extract `ExternalSiteRows`, `ExternalSiteShape`, `ExternalSiteCurrent.currentRows` (L26), `RootedExternalBinding.rows_directional_of_signature` (L147); split source reachability in `UnifiedCodeOrigin` before `checked` (L288, incl. `selectedAlternative`); keep `InputCanonical.checked_fresh_iff` (for `Forward:116`), `NameSpelling`, `NamedChecked`, `NamedGenerated`, `ReturnParameterKinds`. |
| **2b** | `Targets/Pipeline{Export,ArgNames,Arity,Values,ValidateArgs}.lean`, `Named{FirstStep,Steps,Alias,Terminal,Trace,Stack,Nullary,Evidence}.lean`, `Input{Encode,Readback,Fresh,Inverse,Allocation,Promotion,Stable,Static,Scalar,Reference,Stack,Typed}.lean`, `Return{KindAt,Support}.lean`, `CountInversion.lean`, `ExportResult.lean`, `SemanticRows.lean`, `EvaluatedArguments.lean`, `ExceptBind.lean`, `PhysicalWord.lean` | ~4,600 | `integration/talos/FirTalos/Entry/` | **Amended per Astra review:** include `InputStack`, `InputTyped`, `ReturnKindAt`, `ReturnSupport`; extract `appendSourceSteps` from `CompiledPapRcCall:16` separately for `NamedNullary:129`. |
| **2c** | `Contracts/UnifiedFragment.lean` + `Targets/UnifiedFragment*.lean` (28f) | ~7,060 | `integration/talos/FirTalos/Unified/` (or Tier 1 successor) | **Amended per Astra review:** audit all **68 distinct private name/module pairs** from 10 legacy modules in `open private` clauses (see `UnifiedFragmentAdapterAcceptance:6-22`, `PhysicalAcceptance:5-11`, `ExternalValues:12-13`) before moving! |
| **2d** | `Targets/Closure*.lean` (28f), `Dispatch*.lean` (13f), `Call*.lean` (21f), `UnifiedUnderapplication*.lean` (5f), `Rc*.lean` (12f) | ~6,700 | `integration/talos/FirTalos/Closures/` (Tier 2 staging) | General closure ownership, retain-fold, remaining-arity, flow-step, and dispatch lemmas — preserve out of archive sweep! |
| **2e** | `Tests/{Capacity,ErasureProbe,LiveMatcherProbe,NamedInput}.lean` | 385 | Main FIR/Talos tests | Decouple `Capacity`/`NamedInput`/`ErasureProbe` from `Unified*`/`Warm*`/`Pap*`. |

### P2 — Archive / Delete from `blueprint/` (~900+ Sprawl Files, ~160k+ LOC)
All preserved permanently at `archive/pre-phase0-main`:
- **Targets sprawl:** `Pap*` example/prefix files (209f, 27.9kL), `Pair*` (124f, 12.6kL), `NatAdd*` & `NatFragment*` (116f, 16.1kL), `Object*` (61f, 8.9kL), `Resident*` fixed instances (~48f, 9.9kL), `Captured*` fixed instances (51f, 8.5kL — keeping only the 3-lemma `EncodedNatList.length_le_heap` gem if desired), `Origin*` (41f, 3.1kL), `UnifiedScalarFlow*` (25f), `Warm*` (17f), `Embed*` (18f), `Scheduled*` (12f), `UnifiedGet*` (9f), `Signed*` (9f), `Tagged*` (7f), `Mixed*` (6f), `Literal42*`, `UInt64Identity`, `EffectfulNamedReturn`, and superseded `Core*`/`Join*`/`Scalar*`/`Arith*`/`Array*`/`Reuse*` standalone fragment stacks once their counterexamples are in P0 and their 4 borrowed lemmas are factored into `UnifiedFragment`.
- **Tests sprawl (16–18 files, ~4.9kL):** `PapSource`, `EnlargedClosure`, `CapturedClosureEntry`, `ClosureProjection`, `ClosureRc`, `PapTargets`, `ScalarFlow`, `EffectfulNamedReturn`, `SharedBoxContinuation`, `NatAddRetention`, `RelocatedEntry`, `PapPadAcceptance`, `CapturedAffine`, `RetainedRead`, `ObjectBoundary`, `CapturedLists` (+ `NatAddPipeline`/`RootedPaidExternal` once their `TrustAuditCore` mutation-check pattern is extracted).
- **15 mega-catalog chapters (~23kL, ~1,500+ nodes):** `Consolidations`, `ClosureOrigins`, `ClosureTargets`, `WorkedExamples`, `CompilerProof`, `NamedEntry`, `ExternalDomains`, `W6` (after distilling ~10 canonical nodes), `Roadmap`, `Contribution` (after moving `program-instance` policy to `docs/` and updating `AGENTS.md`), `AdmissionMap`, `HeapInvariant` (after distilling separation/retirement/resident-bridge nodes), `Provenance` (after distilling 3-axis descriptor), `SemanticResearch`, `FragmentAtlas`, `CompilerArgument`.

---

## 3. Kernel-Opacity Cleanup List (`partial def`s Blocking Proofs)

From scanning `Fir/Wasm/`, the following `partial def`s are kernel-opaque and block direct kernel proofs of lowering and resident linking (should be converted to structural recursion on `LCNF.Code` / `Instruction` / `List Instruction` in Phase 1–2):
- **Tier 1 blocker (`Fir/Wasm/Lower.lean`):** `fvarUsesOnlyInFalseGuard` (L964), `fvarUsesOnlyInFalseGuardAlt` (L997). *(Note per Astra review: `collectRuntimeOpsInstruction` at L2886 has only self-references — production uses total `collectRuntimeOpsFrom:2893`, so L2886 can simply be removed or ignored for proofs.)*
- **Tier 3 blockers (`Fir/Wasm/Emit/`):** `rewriteInstruction` / `instructionContains` in `ResidentFloat.lean` (L306, 476, 754), `ResidentByteArray.lean` (L1232, 1289), `ResidentCache.lean` (L89, 274, 482, 515), `ResidentString.lean` (L2193), `ResidentArray.lean` (L714, 1409), `ResidentNatArithmetic.lean` (L1004, 1035), `ResidentFixedWidth.lean` (L773, 975, 983, 993), `ResidentNatMod.lean`, `ResidentNatShift.lean`, `ResidentFallback.lean`, `ResidentHash.lean`, `ResidentName.lean`, `ResidentPlatform.lean`, `ResidentBigNumeric.lean`, `ResidentRuntime.lean`, `ResidentUSize.lean`, `ResidentCallSite.lean`, `TailCall.lean`, `ClosureDispatch.lean`, and `Binary.lean` (`traceInstruction`, `unsignedLebPrefixSize`, `decodeU32At`, `findCodeSection?`).

---

## 4. Lean Verso Blueprint Design (~85–95 Nodes, `autoDeps := true`)

Goal: transform `blueprint/` from a 1,887-node, 950 MiB catalog into a **clean, publication-grade compiler paper (~85–95 nodes)** that cleanly evaluates Verso Blueprint (`vbp`) on a real compiler correctness proof.

### Target Chapter Structure

| # | Chapter | Est. Nodes | Content & Source |
|---|---|---:|---|
| 1 | `Introduction.lean` | ~6 | Target theorem `ArtifactRefines` + `NoExhaustionWithinHeadroom` (distinct from legacy `compiler-return-preservation`), **Literature & Verified-Compiler Foundations** ([compiler-verification-literature.md](compiler-verification-literature.md)), `WordSize`/`TargetBackend` split, FRO boundary. |
| 2 | `SourceMachine.lean` | ~18 | Final Impure LCNF operational rules, effect boundary, updated for FIR v2 revised semantics (`docs/lcnf-semantics-spec.md`). |
| 3 | `SourceExecution.lean` | ~20 | `Step` vs `ExecSteps` vs `run`, `SourceFuel`/`SourceMeter`, `ObservationRel`, `Behaves`/`Refines`. (Trimmed from current `SourceExecution.lean`.) |
| 4 | `Refinement.lean` | ~12 | Talos structured Wasm machine, witness-indexed heap/runtime refinement, distilled **Provenance** (3-axis descriptor) & **Heap Separation / Witness Retirement / Resident-Bridge** insights (from `HeapInvariant` & `Provenance`), plus T4/T4S fault specs (from `W6` L2282–2337). |
| 5 | `Counterexamples.lean` | ~10 | All **9 P0 refutations** (`UnboxRefutation`, `NatFragmentVacuity`, `CoreFragment` erased field, `Reuse` capacity & release, `UnifiedReuseClosureExtension` ABI gap, `Array` wasm32 capacity overflow, `Unpaid` OOM ambiguity, RC overflow) + `Admission.lean` draft holes. |
| 6 | `UnifiedCompiler.lean` | ~15 | Tier 1 unified compiler acceptance & invocation-budgeted preservation + Tier 2 closure/PAP roadmap + Tier 3 `BinaryRoundTrip` & host-elimination bridge. |
| 7 | `ScalarRouting.lean` | ~14 | Full forward+backward observation agreement with recursion, divergence (ranked simulation), missing-case traps, and visible word imports (`FirstRequest`/`Relay`/`Visible`). |
| 8 | `ProofScope.lean` | ~4 | FRO pass composition boundary (`PhaseSemantics`, `LoweringCorrect`, `SamePhaseCorrectOn`), zero-axiom trust audit (`TrustInventory`). (Cut 300L of dated Oct-2026 commit logs.) |
| 9 | `Experiment.lean` + `Frontier.lean` | 0 | Clean VBP evaluation suite (`BP-FIR-01..11`, `pr475-status-cases`, 8 frontier acceptance cases) with all `bpref` links updated to the lean graph! |

**Total:** **~90–99 nodes** across **9–10 chapters** (down from 1,887 nodes / 24 chapters / 1,240 files).

### VBP Evaluation Policy & Build Hygiene for the Reset (Amended per Astra & Agy Swarm Reviews)
1. **Strict bottom-up chapter import DAG for `autoDeps := true`:** VBP's `DependencyAnalysis.inferDeclUses` snapshots `labelsForLeanDecl` at elaboration time — sibling chapters miss each other's labels! Wire chapters in strict bottom-up dependency order, opt in via chapter-level `set_option verso.blueprint.autoDeps true` (do **not** modify pinned `blueprint/lakefile.lean`), prune manual `(uses := ...)` proof duplicates when flipping, and keep promoted proof files non-`module` (since `DependencyAnalysis.lean` uses `env.find?`).
2. **Atomic build/site hygiene during the prune:**
   - Prune/retarget the **11 archived section routes** in `blueprint/FirBlueprint/Compatibility.lean` (so `check-site.py` stays green).
   - Move `W6.lean:42-59` `:::author` / `:::group` declarations before removing `W6`.
   - Switch `scripts/proof_swarm.py:11,55` (+ `scripts/test_proof_swarm.py`) to the reviewed v2 goal while keeping `ScalarRouting:233,249` `program-instance` controls.
   - Update `scripts/audit_blueprint_axioms.py` (+ `scripts/test_audit_blueprint_axioms.py`) to audit promoted library modules (preventing exit-2 on draft-only `Targets/` and preventing silent zero-target passes) and guard `Makefile:211-218`'s POSIX `Tests/*.lean` loop.
   - Update `AGENTS.md`, `README.md`, and `blueprint/README.md` (keeping `docs/` free of bare forbidden placeholder words).
3. **Keep `Targets/Admission.lean` isolated** alongside `Fir/Compiler/TargetProbes.lean` and the 10 P0 counterexample groups as permanent live regression fixtures.
4. **Headline metric:** Track real validation-corpus coverage (`lcnf-c-wasm` `bits32` oracle + executable `TypedImpureProgram` checker across all 439 corpus entries) alongside Blueprint frontier completion.

---

## 5. Machine-Verified Import Cut-Edges & Blueprint Link Audit (Amended per Astra Review)

Computed directly over all 1,240 `.lean` files in `blueprint/` (1,891 source labels matching `^:{3,}`, 87 in the 8 retained chapters):

### 5.1 Exact Import Cut-Edges per Salvage Cluster

| Cluster | Seed Files (LOC) | Transitive BP Closure (LOC) | Exact Direct Cut-Edges & Required Extractions |
|---|---:|---:|---|
| **Step 1a–1d (`Source*`, `ValidateLaws`, `Binary/*`, `Transport`, `LinkFacts`, `AddressSpaceZero`, `PapResume*`)** | 15 (4,736) | **15 (4,736)** | **0 cut-edges** (standalone — Step 1a–1c already promoted in `f4eae4d01`!) |
| **Step 1e (`ResidentArithZeroImportHost`, `ResidentLinkerRefinementExecution`)** | 2 (342) | 40 (6,947) | 3 edges: `NatFragmentExecution`, `ResidentArithZeroImportExecution`, `ResidentLinkerRefinementPass` |
| **Step 2a (`ScalarRouting/*`, `FirstRequest/Return`, `Relay`)** | 31 (6,994) | 269 (66,497) | **Must cut BOTH** `Typing → UnifiedCodeOrigin` (split source reachability before `checked` L288, incl. `selectedAlternative`) **AND** `FirstRequest → RootedExternalBinding` (extract `ExternalSiteRows`, `ExternalSiteShape`, `ExternalSiteCurrent.currentRows` L26, `RootedExternalBinding.rows_directional_of_signature` L147), plus `Compiler → UnifiedFragmentModuleAcceptance`. Also keep `InputCanonical.checked_fresh_iff`, `NameSpelling`, `NamedChecked`, `NamedGenerated`, `ReturnParameterKinds`. |
| **Step 2b (`Entry/*`)** | 29 (~4,600) | 199 | Needs `InputStack`, `InputTyped`, `ReturnKindAt`, `ReturnSupport`; extract `CompiledPapRcCall:16` `appendSourceSteps` separately for `NamedNullary:129`. |
| **Step 2c (`UnifiedFragment*`)** | 28 (~7,060) | — | Audit **68 distinct private name/module pairs** from 10 legacy modules in `open private` clauses (`UnifiedFragmentAdapterAcceptance:6-22`, `PhysicalAcceptance:5-11`, `ExternalValues:12-13`). |
| **Step 2d (Tier 2 `Closure*`, `Dispatch*`, `Call*`, `UnifiedUnderapplication*`, `Rc*`)** | 79 (6,694) | 166 (28,106) | 8 direct edges: `InputStable`, `NamedAlias`, `OriginValidationHost`, `PapFreshCaptures`, `PhysicalWord`, `UnifiedClosureAllocation`, `UnifiedClosureConsumption`, `UnifiedFragmentPreservationCore` (`RcDecEffect`/`RcIncEffect`). |
| **P0 Counterexamples (16 files + minimal `PapPadAcceptance` extraction)** | 16 (5,592) | 285 (72,142) | Do **not** pull `PapPadAcceptance.lean` whole (blows closure to 816 files); extract minimal duplicate-printed-names rejection (`L600-619`). Refactor `UnboxRefutation`/`UnboxRoot` and `NatFragmentVacuity` directly onto `FirTalos`. |

### 5.2 Blueprint Cross-Reference Audit (8 Core Chapters → 15 Archived Chapters)

Counting `^:{3,}` across `blueprint/` yields **1,891 source labels** (**87** in the 8 retained chapters, including `SourceMachine:787 runtime_operation_coverage`, `let_value_constructor_coverage`, and 2 four-colon `CompilerProof` theorems):
- **Foundational nodes to relocate (~24 core nodes):**
  - From `Provenance.lean` (2): `abi-kinds-and-carriers`, `semantic-value-at-abi`
  - From `HeapInvariant.lean` (4): `concrete-runtime-relation`, `concrete-value-relation`, `physical-argument-row`, `physical-value-relation`
  - From `W6.lean` (~12 core + **author/group declarations at `W6.lean:42-59`**): `concrete-export-termination`, `return-post`, `fault-post`, `conditional-return`, `conditional-fault`, `admission-interface`, `external-spec`, `admission-closure`, `validated-return`, `closed-export`, `fault-closure`, `resident-linking`
  - From `Consolidations.lean` (3): `admission-closure-refuted`, `successful-export-refuted`, `resident-array-wasm-bytes-capacity-boundary`
  - From `NamedEntry.lean` (2): `named-entry-stackencoder`, `named-entry-readback`
  - From `CompilerProof.lean` (1): `unified-compilation-equations` (or `compiler-input-acceptance`)
- **Additional cross-links to relocate/rewrite before pruning (identified by Astra):**
  - **16 remaining cross-chapter `uses` targets** (11 in `Introduction.lean:185,209` plus `named-entry-prepare`, `external-site-static`, `paid-external-direction`, `ranked-trace-simulation`, and `unified-source-acceptance` in `ScalarRouting.lean`).
  - **74 `bpref` and 16 ordinary `ref` targets** beyond the 24 relocated nodes.
  - **W6 author/group declarations (`W6.lean:42-59`)** must be moved before removing `W6` chapter imports.
- **Stale references to trim** during chapter cleanup: `nat-add-*`, `literal42-*`, `uint64-identity-*`, `captured-list-*`, `resident-sum-*`, `heap-miss-closure`, `provenance-closure`.

