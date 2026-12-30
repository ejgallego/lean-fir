import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.WasmAndBinary
import Fir.Compiler.TargetProbes
import Fir.Compiler.PrimitiveHeadroom
import Fir.Compiler.GeneralCoverage
import FirTalos.Counterexamples.AddressSpaceZero
import FirBlueprint.Targets.Admission

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Permanent counterexamples and statement probes" =>
%%%
tag := "counterexamples"
%%%

Before proving a compiler correctness theorem, FIR v2 locks in permanent
kernel-checked negative theorems ensuring that broken theorem shapes—stuck
targets, arbitrary OOM, silent loops refining reactive servers, late source UB
excusing early miscompilation, hidden bad starts, and uniform address-space
vacuity—can never silently pass review.

# Statement meta-checks (`Fir.Compiler.TargetProbes`)

:::theorem "probe-no-silent-refines-reactive" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_silent_refines_reactive, Fir.Compiler.TargetProbes.no_lost_silent_event")
A silent infinite loop can neither refine a reactive infinite event stream nor
drop a visible event emitted before silent divergence.
:::

:::theorem "probe-no-unwitnessed-oom" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_unwitnessed_oom, Fir.Compiler.TargetProbes.no_wrong_world_at_full_oom")
Unwitnessed resource exhaustion (`ValidCut = False`) cannot refine any
terminating source run, and exhausting at the full source trace with a wrong
world is rejected even when `ValidCut` holds.
:::

:::theorem "probe-no-stuck-target" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_stuck_target")
An empty/stuck target semantics (`TargetBehaves = fun _ _ => False`) can never
satisfy `ArtifactRefines` whenever a legal entry input exists.
:::

:::theorem "probe-no-dropped-before-wrong" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_wrong_prefix_drop, Fir.Compiler.TargetProbes.no_dropped_before_wrong")
Both `Behavior.Refines` and `ArtifactRefines` reject a target that drops an
event emitted before a late source `goesWrong` fault (closing the `isSafe`
shortcut identified in Fable's `Probe2.lean`).
:::

:::theorem "probe-no-hidden-bad-start" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.TargetProbes.no_hidden_bad_start, Fir.Compiler.TargetProbes.headroom_ignores_unrelated_start")
Universal `allRelatedRefine` prevents a good related target start from hiding a
buggy related start, and `NoExhaustionWithinHeadroom` constrains only related
starts of legal inputs.
:::

:::theorem "probe-impure-type-canonical-12" (parent := "counterexamples") (owner := "semantics") (lean := "Fir.Compiler.TargetProbes.impureType_canonical_12, Fir.Compiler.TargetProbes.impureType_rejects_nonempty_univ")
Regression guard verifying that `ImpureType.ofExpr?` classifies all 12
canonical `LCNF.ImpureType.*` constants (including `lcVoid`) and rejects
non-empty universe lists.
:::

:::theorem "probe-nat-pow-not-frugal" (parent := "counterexamples") (owner := "root") (lean := "Fir.Compiler.Primitives.nat_pow_leaf, Fir.Compiler.Primitives.pow_answer, Fir.Compiler.Primitives.pow_must_exhaust_on_full_heap, Fir.Compiler.Primitives.pow_has_frugal_host")
Proves that any host implementing `Nat.pow` as Lean defines it must exhaust
memory on an already full 32-bit linear memory (`pow_must_exhaust_on_full_heap`),
and that under the frozen headroom-conditioned `Contract.Frugal`, every module
admits a related frugal host for the full `scalarPrimitives` table
(`pow_has_frugal_host`).
:::

# Live contract boundaries and bug-card status (synced at `0c0c1e319`)

Beyond abstract statement probes, FIR maintains executable reproductions and
kernel-checked counterexamples for semantic and proof-boundary bugs discovered
during Phase 2:

:::theorem "probe-general-coverage-admissions" (parent := "counterexamples") (owner := "wasm32") (lean := "Fir.Compiler.GeneralCoverage.erasedCachedCall_rejected_by_wasmSupported, Fir.Compiler.GeneralCoverage.fvarErasedGuardedJump_rejected_by_wasmSupported, Fir.Compiler.GeneralCoverage.applyNameCollision_rejected_by_wasmSupported")
Three kernel-checked Stage 1 coverage admission regressions in
`Fir.Compiler.GeneralCoverage` (formerly counterexamples, now rejected by
`Fir.Wasm.WasmSupported` so Stages 1–3 of `Covers` are unconditional):
(1) `erasedCachedCall_rejected_by_wasmSupported` closes `FIR-BUG-wasm-none-erased-cached-call-admission`;
(2) `fvarErasedGuardedJump_rejected_by_wasmSupported` closes `FIR-BUG-wasm-none-fvar-erased-guarded-join-admission`; and
(3) `applyNameCollision_rejected_by_wasmSupported` confirms `WasmSupported`
rejects declarations colliding with generated `fir_apply.<n>` dispatcher names.
:::

:::theorem "probe-usize-repr-capacity-mismatch" (parent := "counterexamples") (owner := "wasm32") (lean := "FirTalos.Linking.FixedWidthNat.usizeRepr_exact_allocation_bytes, FirTalos.Linking.FixedWidthNat.usizeRepr_mem_eq_writeStringBytesWasm, FirTalos.Linking.FixedWidthNat.usizeRepr_runs, FirTalos.Linking.FixedWidthNat.usizeRepr_oom_runs, FirTalos.Linking.Joint.USizeRepr.usizeReprOperates")
The 56-byte reservation in `FIR-BUG-wasm-none-usize-repr-storeview-capacity-mismatch`
could exhaust memory even when the host allocation fit. For every 32-bit
`USize`, the allocation now matches the aligned decimal string size. Values
below 100,000,000 use 40 bytes and all other values use 48. The linked proof
covers the writes, success and allocation failure. The joint table has an
operation proof for this helper.
:::

:::theorem "probe-closure-matches-obstructions" (parent := "counterexamples") (owner := "wasm32") (lean := "FirTalos.Linking.hostedStoreRel_closureMatches_unjustified_mismatch_rejected, FirTalos.Linking.hostedStoreRel_closureMatches_dirtyGlobal_traps, FirTalos.Linking.hostedStoreRel_closureMatches_exclusive_post_memory_diverges")
Three kernel-checked boundary theorems in `FirTalos.Binary.HostedClosureMatches`
for `.closureMatches` on `HostedStoreRel` under `CallGuard.strict`:
(1) `hostedStoreRel_closureMatches_unjustified_mismatch_rejected` confirms the
strict closure guard (`d5671a6c3`) now rejects calls pointing at a released
block's free-list link word, closing the guard half of
`FIR-BUG-wasm-none-closure-matches-guard-and-globals`;
(2) `hostedStoreRel_closureMatches_dirtyGlobal_traps` proves untracked
closure-application globals `(objGlobal, remGlobal)` still trap when dirty; and
(3) `hostedStoreRel_closureMatches_exclusive_post_memory_diverges` proves
immediate host deletion vs. deferred resident deletion diverges on exclusive
closures with `projectedCaptureCount > 0`. These last two controls still
apply to the old relation and immediate-deletion host. The joint proof
({bpref "v2-joint-closure-operations"}[]) tracks the two cells and uses
the reusing host.
:::

:::table +header
*
  * Bug card (`bugs/*.md`)
  * Status
  * Impact on current end theorems
*
  * `FIR-BUG-wasm-none-ground-repeat-io` (`bugs/repro/GroundRepeatIO.lean`)
  * `fixed`
  * Resolved in `Fir/LeanIR/Spec/Step.lean`: closed-lazy / simple-ground constants are now cached on first evaluation in `Spec` as well as in `Fir.Wasm.Lower`, removing the `noGround` side-condition from {bpref "v2-hosted-unified-contract"}[] and {bpref "v2-binary-routed-constants"}[].
*
  * `FIR-BUG-wasm-none-unslotted-closed-lazy-persist`
  * `fixed`
  * Resolved by {bpref "v2-hosted-unslotted-lazy"}[] (`persistAt_preserves_content`, `same_of_persistAt`, `UnslottedTopReturnOutcome`), eliminating `entry ∈ instanceSlots` from the hosted contract.
*
  * `FIR-BUG-wasm-none-binary-model-warm-cache` (`bugs/repro/BinaryModelWarmCache.lean`)
  * `fixed`
  * Resolved in {bpref "v2-binary-target-model"}[] (`binarySlots`, D1 Option B warm slot installation in `binaryInitialStore`, slot readback in `returnedBehavior`, and `BytesOnlyRuns` comparing `T.slots a = T.slots b`).
*
  * `FIR-BUG-wasm-none-warm-cache-returned-list` (`bugs/repro/BinaryPrunedCache.lean`)
  * `fixed`
  * Resolved in `BinaryModel` and `SlotsStart`: binary readback returns only filled surviving slots in slot order, enabling warm `HostedStoreRel` in {bpref "v2-binary-routed-constants"}[] without restricting caller caches.
*
  * `FIR-BUG-wasm-none-cached-export-operation-order` (`bugs/repro/RouteOrder.lean`)
  * `fixed`
  * Repaired in `Fir.Wasm.Validate` and `CachedExport.route`: validator checks exact runtime operation membership and assigned import indices, so both declaration orders pass and {bpref "v2-binary-routed-constants"}[] (`validated_route_of_binary`) proves routed symbolic validation from `compileBinaryArtifact`.
*
  * `FIR-BUG-wasm-none-excess-closure-arguments` / `FIR-BUG-wasm-none-erased-argument-dispatch` / `FIR-BUG-wasm-none-array-size-erased-shape`
  * `fixed`
  * Resolved by generated `apply_n` dispatchers ({bpref "wasm-generated-apply-n"}[]), typed external requests, and the reusing-host closure-application repair.
*
  * `FIR-BUG-wasm-none-closure-application-recycle-mismatch`
  * `fixed`
  * `reuseStep?` now covers both closure operations and proves reusing-host closure application follows the source (`1160d7e5a`).
*
  * `FIR-BUG-wasm-none-closure-matches-guard-and-globals`
  * `confirmed` (guard fixed, globals open)
  * Guard half closed at `d5671a6c3` (`hostedStoreRel_closureMatches_unjustified_mismatch_rejected`); untracked stale closure-application globals (`hostedStoreRel_closureMatches_dirtyGlobal_traps`) remain open in {bpref "probe-closure-matches-obstructions"}[].
*
  * `FIR-BUG-wasm-none-erased-cached-call-admission` & `FIR-BUG-wasm-none-fvar-erased-guarded-join-admission`
  * `fixed`
  * Both are now rejected by `Fir.Wasm.WasmSupported` and witnessed by {bpref "probe-general-coverage-admissions"}[] in `GeneralCoverage.lean`, making Stages 1–3 of `Covers` ({bpref "v2-general-coverage"}[]) unconditional.
*
  * `FIR-BUG-wasm-none-spec-heap-big-numeric-canonical` & `FIR-BUG-wasm-none-string-pos-multilimb-nat`
  * `fixed`
  * `Numbers` in `Free`/`BinaryBlocks` now enforces canonical heap numerics directly (closing `Decision.entry` without `CanonicalArgsAt`), and `ResidentString` now decodes arbitrary multi-limb `Nat` positions.
*
  * `FIR-BUG-wasm-none-usize-repr-storeview-capacity-mismatch`
  * `fixed`
  * The helper uses the exact decimal string allocation and clears the aligned padding on reuse. See {bpref "probe-usize-repr-capacity-mismatch"}[].
*
  * `FIR-BUG-impure-none-erased-value-applied` (`bugs/repro/ErasedApplication.lean`)
  * `confirmed`
  * Records that Lean can apply an erased value; tracked alongside {bpref "v2-ownership-closures"}[] (`checkTier1Erased`).
*
  * `FIR-BUG-wasm-none-public-report-collision`
  * `confirmed`
  * `externalImplOfOracle` discards the reply's `Observed` event; distinct reports on identical concrete event fields cannot be disambiguated by the hosted observer.
*
  * `FIR-BUG-wasm-none-cache-read-order`
  * `confirmed`
  * `Spec` prepends newly cached globals while Wasm reads occupied slots in declaration order; multi-slot cold cache simulations cannot require positional equality on raw source globals.
*
  * `FIR-BUG-wasm-none-hosted-allocation-ignores-released-blocks`
  * `confirmed`
  * Motivates `Hosting.lists` (free-list-aware hosted allocation) used in `HostedModel` and `HostedStoreRel` instead of frontier-only `.frontier` hosting for binary linking.
*
  * `FIR-BUG-wasm-none-fixed-width-ofbitvec-owned-leak` (`bugs/repro/FixedWidthOfBitVecOwnedLeak.lean`)
  * `fixed`
  * `ResidentFixedWidth` now emits `ResidentRelease.checkedDecrementLocal` in `UInt{8,32,64}.ofBitVec`, matching `lean_uint{8,32,64}_of_nat_mk`; verified end-to-end in `FirTalos.Binary.JointOfBitVec` and `SignatureGaps.Pipeline` ({bpref "v2-signature-gaps"}[]).
*
  * `FIR-BUG-contract-erased-object-projection` (`bugs/repro/ErasedProjection.lean`) & `FIR-BUG-contract-erased-closure-result` (`bugs/repro/ErasedClosureResult.lean`)
  * `confirmed`
  * Document two erased-result divergences between `Spec.continueLet` and Wasm lowering (0/748 occurrences across corpus + real apps + `compileBinary`); excluded by the draft `Format` predicate in `phase2/compiler-statement`.
:::

# Legacy v1 refutations and isolated draft holes

:::theorem "address-space-zero-impossibility" (parent := "counterexamples") (owner := "wasm32") (lean := "FirTalos.Counterexamples.AddressSpaceZero.weaken, FirTalos.Counterexamples.AddressSpaceZero.cost_eq_zero, FirTalos.Counterexamples.AddressSpaceZero.safety_iff, FirTalos.Counterexamples.AddressSpaceZero.impossible_at_entry")
Proves that the v1 uniform address-space safety premise
(`ConcreteStructuredCurrentStepAddressSpaceSafety`) forces zero recorded
allocation cost and is impossible at entry—justifying FIR v2's run-indexed
`ValidCut` and headroom corollary.
:::

:::definition "legacy-admission-external-spec" (parent := "counterexamples") (owner := "vbp") (tags := "refuted, active-design") (lean := "FirBlueprint.Targets.externalSpec")
*Isolated legacy VBP draft hole (do NOT assign):* Retained solely as a live VBP
draft-hole fixture (`BP-FIR-02`). Refuted in `archive/pre-phase0-main` by
`UnboxRefutation` for every choice of `externalSpec`.
:::

:::theorem "legacy-admission-of-validation" (parent := "counterexamples") (owner := "vbp") (tags := "refuted, active-design") (lean := "FirBlueprint.Targets.admission_of_validation, FirBlueprint.Targets.return_of_validation")
*Isolated legacy VBP draft hole (do NOT assign):* Retained solely as a live VBP
draft-hole fixture comparing open-hole display against proved theorems. Replaced
in FIR v2 by {bpref "compiler-v2-refinement"}[].
:::
