# FIR v2 Theorem Architecture, Salvage Manifest, and Blueprint Reset Plan

- **Status:** Phase 1 execution blueprint — merges the primary Blueprint audit and the second-opinion re-scan (`Gemini Neon Medium`).
- **Pre-cleanup Archive:** Git tag `archive/pre-phase0-main` (`dcd05d809`) preserves all 1,240 pre-cleanup Blueprint files and 1,887 nodes.

---

## 1. Single Unified Theorem Architecture (No Parallel Disconnected Fragments)

FIR v1 failed to converge because the W6 central simulation (`ConcreteStructuredSimulation.lean`) relied on two refuted uniform premises (`admission_of_validation` and `ConcreteStructuredCurrentStepAddressSpaceSafety`), causing agents to spawn ~1,100 disconnected fragment files under `blueprint/FirBlueprint/Targets/`.

FIR v2 replaces that with **one single, incrementally extended compiler theorem** living in proper library modules (`Fir/` and `integration/talos/FirTalos/`), never in `blueprint/FirBlueprint/Targets/`:

### 1.1 Core Theorem Signature (Target Shape)

```lean
/-- Sound static judgment on Final Impure LCNF (evolved from UnifiedFragment + ScalarRouting). -/
structure TypedImpureProgram (arch : WordSize) (program : ImpureProgram) (entry : Name) : Prop

/-- 1. Compilation Acceptance: fixed module/export/ABI chosen before any invocation inputs. -/
theorem compile_acceptance
    (hProg : TypedImpureProgram arch program entry) :
    ∃ (symbolic : Fir.Wasm.Module) (target : AdaptedModule) (hosts : ResolvedHosts),
      lowerSupported program = .ok symbolic ∧
      validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧
      FirTalos.Concrete.resolveHosts symbolic = .ok hosts

/-- 2. Invocation-Budgeted Observation Agreement (returns + divergence + faults). -/
theorem compile_observation_agreement
    (hProg : TypedImpureProgram arch program entry)
    (hComp : CompiledArtifact program entry symbolic target hosts)
    (hExt  : ExternalPairRefines extSpec sourceExt targetExt)
    (hEntry : TypedEntryInvocation hComp sourceInit targetInit budget) :
    ObservationAgreement sourceExt targetExt hComp sourceInit targetInit budget
```

**Why this fixes every v1 failure mode:**
- **Fixes `UnboxRefutation`:** `TypedImpureProgram` enforces directional ABI refinement and finite `ScalarType` matching on `box`/`unbox`/`sproj`/`sset`.
- **Fixes `NatFragmentVacuity`:** Allocation space (`budget`) and 32-bit RC headroom are **invocation-scoped** (computed from the execution / entry), never quantified uniformly over unreachable or near-full heaps.
- **Fixes `UnpaidBoundary`:** `ExternalPairRefines` explicitly constrains both successful responses **and** exhaustion traps.
- **Fixes partial-correctness blind spots:** `ObservationAgreement` covers terminating returns (exact declared ABI, world, snapshot trace, reachable heap), non-termination/divergence (ranked simulation from `ScalarRouting`), and semantic faults/traps (T4).

### 1.2 Staged Language Tiers (Extending the Same Theorem)

| Tier | Language Features Added to `TypedImpureProgram` & `compile_observation_agreement` | Existing Salvaged Spine |
|---|---|---|
| **Tier 1** | Mixed scalars (`uint8`/`16`/`32`/`64`/`usize`/`float32`/`64`), objects/tagged/`tobject`, constructors, `oproj`/`uproj`/`sproj`, `cases`, lexical `jp`/`jmp`, recursion + divergence (ranked sim), checked `inc`/`dec`, `Nat`/`Array` externals, and **`reset`/`reuse`** (with layout-capacity & exclusivity in source semantics). | `UnifiedFragment*` + `ScalarRouting/*` + `ReuseFragmentTracked*` + `Source{Fuel,Safety,Meter}` |
| **Tier 2** | **Closures / PAP / indirect calls** (`.pap`, `.fvar` under-, exact-, and over-application) via whole-program closure-flow typing (`ClosureRemainingArity`, `ClosureOrigin`). | `Closure*` (28f) + `Dispatch*` (13f) + `Call*` (21f) + `UnifiedUnderapplication*` (5f) + `Rc*` (12f) |
| **Tier 3** | **Emitted Wasm bytes & production resident linking** (zero-import decoded module execution + host-import elimination + removing `partial` from resident rewriters). | `WasmBinaryDecoder` + `BinaryRoundTrip` + `ClosedBinary` + `ResidentArithZeroImportHost` + `ResidentLinkerRefinementExecution` |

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
7. **Array capacity & wasm32 overflow boundaries** (`UnifiedCapacityRejection.lean`, `ResidentArrayWasmBytesCapacityBoundary.lean`: `zeroCapacityCompiledExportTraps`, `residentArrayCapacityBoundary` at `cap = 536870908`).
8. **Unpaid OOM handler ambiguity** (`UnpaidBoundary.lean`, `UnpaidUniversal.lean`: `Unpaid.arbitrary`, `Unpaid.robust`).
9. **RC 32-bit overflow & void-operand probes** (`UnifiedIncrementOverflowTrace.lean`, `Tests/ErasureProbe.lean`, `Tests/LiveMatcherProbe.lean`, `PapPadAcceptance.lean` L448–672 `padded_adapt_rejects_duplicate_printed`).

### P1 — Promote Out of `blueprint/FirBlueprint/Targets/` Into Real Libraries

| Step | Source Files in `blueprint/FirBlueprint/` | LOC | Target Location | Refactoring Needed |
|---|---|---:|---|---|
| **1a** | `Targets/SourceFuel.lean`, `SourceSafety.lean`, `SourceMeter.lean`, `ExternalReplay.lean` | 484 | `Fir/LeanIR/` | Narrow single `FirTalos.ConcreteArrayExternal` import to `Fir.LeanIR.Interpreter` (0 BP deps!). |
| **1b** | `Targets/SymbolicValidatorEquations.lean` + `noDuplicate`, `foldLocalIndex`, `foldRuntimeIndex`, `importKeysNodup`, `importNamesNodup` (from `NatFragmentAcceptance.lean` L37–370) | ~410 | `Fir/Wasm/ValidateLaws.lean` | Expose public lemmas so no downstream proof ever needs `open private firstDuplicateIndexed?`. |
| **1c** | `Targets/WasmBinaryDecoder.lean`, `WasmDecoderEquations.lean`, `BinaryRoundTrip.lean`, `ClosedBinary.lean`, `Common.lean` | 3,388 | `integration/talos/FirTalos/Binary/` | **Zero Blueprint deps!** Direct promotion. |
| **1d** | `Targets/ResidentArithZeroImportHost.lean`, `ResidentLinkerRefinementExecution.lean`, `ResidentBignumNatAddWasmBytesTransport.lean`, `ResidentLinkFacts.lean` | 808 | `integration/talos/FirTalos/Resident/` | General host-import elimination (`wp_hostElimination`, `wp_replaceHostImportWithDefined`). |
| **2a** | `Targets/ScalarRouting/*.lean` (28f) + `FirstRequest.lean`, `FirstReturn.lean`, `Relay.lean` + `Tests/{ScalarRouting,Relay,FirstRequest}.lean` | 6,994 | `integration/talos/FirTalos/ScalarRouting/` | Detach `Compiler.lean`/`Image.lean` from `UnifiedFragmentModuleAcceptance` (eliminates 80-file `Nat*` chain; drops transitive footprint 65kL → ~8kL). |
| **2b** | `Targets/Pipeline{Export,ArgNames,Arity,Values,ValidateArgs}.lean`, `Named{FirstStep,Steps,Alias,Terminal,Trace,Stack,Nullary,Evidence}.lean`, `Input{Encode,Readback,Fresh,Inverse,Allocation,Promotion,Stable,Static,Scalar,Reference}.lean`, `CountInversion.lean`, `ExportResult.lean`, `SemanticRows.lean`, `EvaluatedArguments.lean`, `ExceptBind.lean`, `PhysicalWord.lean` | ~4,300 | `integration/talos/FirTalos/Entry/` | Shared entry/codec/stack/trace infrastructure consumed by Tiers 1 & 2. |
| **2c** | `Contracts/UnifiedFragment.lean` + `Targets/UnifiedFragment*.lean` (28f) | ~7,060 | `integration/talos/FirTalos/Unified/` (or Tier 1 successor) | Factor out the 4 lemmas borrowed from legacy `Core`/`Scalar`/`Array`/`NatAdd` before dropping legacy fragments. |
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
- **Tier 1 blocker (`Fir/Wasm/Lower.lean`):** `fvarUsesOnlyInFalseGuard` (L964), `fvarUsesOnlyInFalseGuardAlt` (L997), `collectRuntimeOpsInstruction` (L2886).
- **Tier 3 blockers (`Fir/Wasm/Emit/`):** `rewriteInstruction` / `instructionContains` in `ResidentFloat.lean` (L306, 476, 754), `ResidentByteArray.lean` (L1232, 1289), `ResidentCache.lean` (L89, 274, 482, 515), `ResidentString.lean` (L2193), `ResidentArray.lean` (L714, 1409), `ResidentNatArithmetic.lean` (L1004, 1035), `ResidentFixedWidth.lean` (L773, 975, 983, 993), `ResidentNatMod.lean`, `ResidentNatShift.lean`, `ResidentFallback.lean`, `ResidentHash.lean`, `ResidentName.lean`, `ResidentPlatform.lean`, `ResidentBigNumeric.lean`, `ResidentRuntime.lean`, `ResidentUSize.lean`, `ResidentCallSite.lean`, `TailCall.lean`, `ClosureDispatch.lean`, and `Binary.lean` (`traceInstruction`, `unsignedLebPrefixSize`, `decodeU32At`, `findCodeSection?`).

---

## 4. Lean Verso Blueprint Design (~85–95 Nodes, `autoDeps := true`)

Goal: transform `blueprint/` from a 1,887-node, 950 MiB catalog into a **clean, publication-grade compiler paper (~85–95 nodes)** that cleanly evaluates Verso Blueprint (`vbp`) on a real compiler correctness proof.

### Target Chapter Structure

| # | Chapter | Est. Nodes | Content & Source |
|---|---|---:|---|
| 1 | `Introduction.lean` | ~6 | Target theorem `compiler-return-preservation` / `compile_observation_agreement`, 7 assumption categories, `Program`/`WellFormedAt`, LCNF↔FRO boundary. (Trimmed from current `Introduction.lean`.) |
| 2 | `SourceMachine.lean` | ~18 | Final Impure LCNF operational rules, effect boundary, updated for FIR v2 revised semantics (`docs/lcnf-semantics-spec.md`). |
| 3 | `SourceExecution.lean` | ~20 | `Step` vs `ExecSteps` vs `run`, `SourceFuel`/`SourceMeter`, `ObservationRel`, `Behaves`/`Refines`. (Trimmed from current `SourceExecution.lean`.) |
| 4 | `Refinement.lean` | ~12 | Talos structured Wasm machine, witness-indexed heap/runtime refinement, distilled **Provenance** (3-axis descriptor) & **Heap Separation / Witness Retirement / Resident-Bridge** insights (from `HeapInvariant` & `Provenance`), plus T4/T4S fault specs (from `W6` L2282–2337). |
| 5 | `Counterexamples.lean` | ~10 | All **9 P0 refutations** (`UnboxRefutation`, `NatFragmentVacuity`, `CoreFragment` erased field, `Reuse` capacity & release, `UnifiedReuseClosureExtension` ABI gap, `Array` wasm32 capacity overflow, `Unpaid` OOM ambiguity, RC overflow) + `Admission.lean` draft holes. |
| 6 | `UnifiedCompiler.lean` | ~15 | Tier 1 unified compiler acceptance & invocation-budgeted preservation + Tier 2 closure/PAP roadmap + Tier 3 `BinaryRoundTrip` & host-elimination bridge. |
| 7 | `ScalarRouting.lean` | ~14 | Full forward+backward observation agreement with recursion, divergence (ranked simulation), missing-case traps, and visible word imports (`FirstRequest`/`Relay`/`Visible`). |
| 8 | `ProofScope.lean` | ~4 | FRO pass composition boundary (`PhaseSemantics`, `LoweringCorrect`, `SamePhaseCorrectOn`), zero-axiom trust audit (`TrustInventory`). (Cut 300L of dated Oct-2026 commit logs.) |
| 9 | `Experiment.lean` + `Frontier.lean` | 0 | Clean VBP evaluation suite (`BP-FIR-01..11`, `pr475-status-cases`, 8 frontier acceptance cases) with all `bpref` links updated to the lean graph! |

**Total:** **~90–99 nodes** across **9–10 chapters** (down from 1,887 nodes / 24 chapters / 1,240 files).

### VBP Evaluation Policy for the Reset
1. **Default `autoDeps := true`** on all checked formal nodes (reversing the 1,824 `false` vs 34 `true` ratio) so VBP's actual dependency inference is genuinely tested rather than bypassed.
2. **Keep `Targets/Admission.lean`** (the 2 intentional draft holes: `externalSpec`, `admission_of_validation`) plus standalone `UnboxRefutation` and `NatFragmentVacuity` as live VBP evaluation fixtures for `BP-FIR-02/03/05/06/11` and the frontier cases.
3. **Track VBP tooling gaps cleanly** (statement-vs-proof status separation, retained-hypothesis vs open-obligation distinction, statement-identity drift, absolute-path `.olean` cache invalidation in `Makefile`).
4. **Update `AGENTS.md`** link currently pointing to `blueprint/FirBlueprint/Chapters/Contribution.lean` once policy notes move to `docs/`.

---

## 5. Machine-Verified Import Cut-Edges & Blueprint Link Audit

Computed directly over all 1,240 `.lean` files in `blueprint/` so Codex's promotions and Blueprint prune are deterministic:

### 5.1 Exact Import Cut-Edges per Salvage Cluster

| Cluster | Seed Files (LOC) | Transitive BP Closure (LOC) | Exact Direct Cut-Edges Out of Cluster |
|---|---:|---:|---|
| **Step 1a (`Source*`, `ExternalReplay`)** | 4 (484) | **4 (484)** | **0 cut-edges** (standalone!) |
| **Step 1b (`SymbolicValidatorEquations`)** | 1 (75) | **1 (75)** | **0 cut-edges** (standalone!) |
| **Step 1c (`WasmBinaryDecoder`, `BinaryRoundTrip`, `ClosedBinary`)** | 5 (3,388) | **5 (3,388)** | **0 cut-edges** (standalone!) |
| **Step 1d (`Resident*Host`, `ResidentLinkerRefinementExecution`)** | 4 (808) | 42 (7,413) | 3 edges: `NatFragmentExecution`, `ResidentArithZeroImportExecution`, `ResidentLinkerRefinementPass` |
| **Step 2a (`ScalarRouting/*`, `FirstRequest/Return`, `Relay`)** | 31 (6,994) | 269 (66,497) | 13 edges: `SourceFuel` (Step 1a), `Contracts.UnifiedFragment`, `Input{Canonical,Encode,Readback}`, `Named{Checked,Generated}`, `NameSpelling`, `ReturnParameterKinds`, `RootedExternalBinding`, `UnifiedCodeOrigin`, `UnifiedFragmentAcceptance`, and **`UnifiedFragmentModuleAcceptance`** (the single edge pulling in the 200-file `Nat*` chain!) |
| **Step 2d (Tier 2 `Closure*`, `Dispatch*`, `Call*`, `UnifiedUnderapplication*`, `Rc*`)** | 79 (6,694) | 166 (28,106) | Only **8 edges**: `InputStable`, `NamedAlias`, `OriginValidationHost`, `PapFreshCaptures`, `PhysicalWord`, `UnifiedClosureAllocation`, `UnifiedClosureConsumption`, `UnifiedFragmentPreservationCore` (only `RcDecEffect`/`RcIncEffect`) |
| **P0 Counterexamples (16 files)** | 16 (5,592) | 285 (72,142) | 21 edges; refactoring `UnboxRefutation`/`UnboxRoot` (drop `UnboxAddress`/`UnboxFinite`) and `NatFragmentVacuity` (drop `NatFragmentUniform`) directly onto `FirTalos` cuts >45k LOC of transitive sprawl |

### 5.2 Blueprint Cross-Reference Audit (8 Core Chapters → 15 Archived Chapters)

The 8 kept chapters (`Introduction`, `SourceMachine`, `SourceExecution`, `Refinement`, `ScalarRouting`, `ProofScope`, `Experiment`, `Frontier`) currently define **85 nodes** and have cross-references to archived chapters that must either be **relocated (~20 foundational nodes)** or **trimmed (stale micro-fragment prose)**:
- **Foundational nodes to relocate into `Refinement.lean` / `Counterexamples.lean` / `UnifiedCompiler.lean` (~24 nodes):**
  - From `Provenance.lean` (2): `abi-kinds-and-carriers`, `semantic-value-at-abi`
  - From `HeapInvariant.lean` (4): `concrete-runtime-relation`, `concrete-value-relation`, `physical-argument-row`, `physical-value-relation`
  - From `W6.lean` (~12 core): `concrete-export-termination`, `return-post`, `fault-post`, `conditional-return`, `conditional-fault`, `admission-interface`, `external-spec`, `admission-closure`, `validated-return`, `closed-export`, `fault-closure`, `resident-linking`
  - From `Consolidations.lean` (3): `admission-closure-refuted`, `successful-export-refuted`, `resident-array-wasm-bytes-capacity-boundary`
  - From `NamedEntry.lean` (2): `named-entry-stackencoder`, `named-entry-readback`
  - From `CompilerProof.lean` (1): `unified-compilation-equations` (or `compiler-input-acceptance`)
- **Stale references to trim** during chapter cleanup: `nat-add-*`, `literal42-*`, `uint64-identity-*`, `captured-list-*`, `resident-sum-*`, `heap-miss-closure`, `provenance-closure`, and the pre-existing dangling reference `runtime_operation_coverage`.

