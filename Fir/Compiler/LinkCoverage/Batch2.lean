import Lean.Elab.Command
import Fir.Compiler.LinkCoverage.Batch1
import Fir.Compiler.LinkCoverage.Batch2.CacheSets
import Fir.Compiler.LinkCoverage.Batch2.ReserveRange

namespace Fir.Compiler.LinkCoverageGeneral

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage
open Fir.Compiler.LinkCoverage
open Internal

set_option maxHeartbeats 1600000 in
/-- Phase D.2: Full `ResidentLinker.linkModule` + `ResidentPanicReport.installBounds` +
`ResidentPanicReport.reserveRange` succeeds on any post-`CachedExport.route` core-linkable
installed module, producing the final linked module `final` of `ResidentPanicReport.link`. -/
theorem linkModule_and_finalize_ok_of_core
    (prep inst routed : Fir.Wasm.Module) (entries : Array Name)
    (hEntNd : entries.toList.Nodup)
    (hValInst : validateModule inst = .ok ())
    (hRouteOk : CachedExport.route inst
        ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
          ResidentPanicReport.resetName) = .ok routed)
    (hValR : validateModule routed = .ok ())
    (hCacheR : CacheGlobalsBacked routed)
    (hMemR : routed.memory = some ResidentRuntime.residentMemory)
    (hDataR : routed.dataSegments = #[])
    (hNoExtR : routed.imports.filter (·.operation?.isNone) = #[])
    (hRtTagSame : routed.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag)
    (hRtShSame : routed.runtimeOperations.contains .isShared = prep.runtimeOperations.contains .isShared)
    (hCoreR : CoreLinkableModule routed)
    (hSrcZero : ∀ fn ∈ routed.functions.toList, coreFamilyOfName fn.name = 0)
    (hNoProbe : ∀ fn ∈ routed.functions.toList, fn.name ≠ rlRewriteProbeName)
    (hNoFallback : ∀ fn ∈ routed.functions.toList, fn.name ∉ ResidentFallback.helperNames.toList)
    (hNoBounds : ∀ fn ∈ routed.functions.toList,
      (∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn.name ≠ b.name) ∧
      (∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, fn.name ≠ b.name))
    (hRepFns : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ routed.functions.toList, c.name = f.name → c = f)
    (hExpNoMem : routed.exports.any (·.toString == "memory") = false)
    (hEntInExp : ∀ e ∈ entries.toList, binaryName e ∈ routed.exports.toList)
    (hResetInExp : ResidentPanicReport.resetName ∈ routed.exports.toList)
    (hNoGTLoc : ∀ fn ∈ routed.functions.toList,
      (fn.params.any (·.1 == rrInlineGetTagObjectLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagObjectLocal) = false) ∧
      (fn.params.any (·.1 == rrInlineGetTagResultLocal) = false ∧
       fn.locals.any (·.1 == rrInlineGetTagResultLocal) = false)) :
    ∃ (linked final : Fir.Wasm.Module),
      ResidentLinker.linkModule (closedReportPolicy prep entries) inst = .ok linked ∧
      ResidentPanicReport.installBounds floorReportDescriptor linked = linked ∧
      ResidentPanicReport.reserveRange floorReportDescriptor linked = .ok final := by
  let policy := closedReportPolicy prep entries
  let pubExports := (entries.map binaryName ++ ResidentLinker.allocatorExports).push
    ResidentPanicReport.resetName
  have hPolVal : rlValidatePolicy policy = .ok () :=
    validatePolicy_closedApplicationAvailable_ok prep hEntNd
  have hPubNd : pubExports.toList.Nodup := closedReportPolicy_pubExports_nodup entries hEntNd
  -- Step 4 of `linkModule`: `availableCallSiteRewrites` is `#[rrGetTagCS]` or `#[]`, so `validateRewrites = .ok ()` and `refineFunctionLocals = id`!
  have hNoExtDeclR : routed.imports.filterMap (·.declaration?) = #[] := by
    rw [Array.filterMap_eq_empty_iff]; intro imp himp
    cases hK : imp.key with
    | runtime _ => simp [Import.declaration?, hK]
    | external d =>
        have hIn : imp ∈ (routed.imports.filter (·.operation?.isNone)).toList := by
          rw [Array.toList_filter, List.mem_filter]; exact ⟨Array.mem_toList_iff.mpr himp, by simp [Import.operation?, hK]⟩
        rw [hNoExtR] at hIn; cases hIn
  have hAvailCS : rlAvailableCallSiteRewrites policy.steps routed =
      if routed.runtimeOperations.contains .getTag then ResidentRuntime.callSiteRewrites else #[] :=
    closedReportPolicy_availableCallSiteRewrites prep routed entries hNoExtDeclR hRtTagSame
  have hFactsR : ModuleShapeFacts routed := (moduleShapeFacts_iff routed).mp (ecValidateModuleParts hValR).1
  have hRImps : routed.imports = routed.runtimeOperations.mapIdx runtimeImport :=
    imports_eq_runtimeImports_of_noExt routed hFactsR.importPrefixValid hNoExtR
  have hRFnNd : (routed.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ hFactsR.fnNamesNodup
  have ⟨hRIdxRt, _, hRCallEq⟩ := checkIndex_eq_of_runtimeImports routed hRImps hRFnNd
  have hValCS : ResidentCallSite.validateRewrites (rlAvailableCallSiteRewrites policy.steps routed) routed = .ok () :=
    closedReportPolicy_validateCallSiteRewrites prep routed entries hAvailCS fun hGT => by
      have hInGT : RuntimeOp.getTag ∈ routed.runtimeOperations.toList :=
        Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hGT)
      rw [hRCallEq, hRIdxRt]; simp [hInGT]
  have hRefIdR : (routed.functions.map (ResidentCallSite.refineFunctionLocals (rlAvailableCallSiteRewrites policy.steps routed))) =
      routed.functions := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map, hAvailCS]
    split
    · exact refineFunctionLocals_eq_self_of_no_refinement ResidentRuntime.callSiteRewrites _ (by
        intro rw hrw; unfold ResidentRuntime.callSiteRewrites at hrw
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hrw
        rw [hrw]; rfl)
    · exact refineFunctionLocals_eq_self_of_no_refinement #[] _ (fun _ h => by simp at h)
  -- Step 5: `specializeCheckedDecrements routed`
  have hHasRel : policy.steps.contains .releases = true :=
    closedReportPolicy_hasReleases prep entries
  let mS := ResidentRelease.specializeCheckedDecrements routed
  have hMSAll := specializeCheckedDecrements_ok_of_validated_closed routed hValR hNoExtR hCacheR
  have hMSVal : validateModule mS = .ok () := hMSAll.1
  have hMSFns : mS.functions = routed.functions := by
    unfold mS ResidentRelease.specializeCheckedDecrements
    dsimp only; apply Array.ext (by simp); intro i _ _
    simp [ResidentRelease.specializeCheckedDecrementFunction_eq]
  have hMSRtSub : ∀ op, op ∈ mS.runtimeOperations.toList → op ∈ routed.runtimeOperations.toList := by
    intro op hop
    have hCov := (runtimeOperationsValid_iff routed routed.checkIndex.callSignature? routed.runtimeOperations (collectRuntimeOps routed.functions)).mp hFactsR.rtOpsCover
    have hMapId : routed.functions.map ResidentRelease.specializeCheckedDecrementFunction = routed.functions := hMSFns
    simp only [mS, ResidentRelease.specializeCheckedDecrements, hMapId, Array.mem_toList_iff] at hop ⊢
    exact hCov.1 op hop
  have hMSRtNonCache : ∀ op, (∀ n k, op ≠ .cacheSet n k) →
      (op ∈ mS.runtimeOperations.toList ↔ op ∈ routed.runtimeOperations.toList) := by
    intro op hNC
    have hCov := (runtimeOperationsValid_iff routed routed.checkIndex.callSignature? routed.runtimeOperations (collectRuntimeOps routed.functions)).mp hFactsR.rtOpsCover
    have hMapId : routed.functions.map ResidentRelease.specializeCheckedDecrementFunction = routed.functions := hMSFns
    simp only [mS, ResidentRelease.specializeCheckedDecrements, hMapId, Array.mem_toList_iff]
    constructor
    · exact hCov.1 op
    · intro hop
      rcases hCov.2 op hop with hCol | hDC
      · exact hCol
      · cases op with
        | cacheSet n k => exact absurd rfl (hNC n k)
        | _ => simp [isDeclaredInitializerCacheSet] at hDC
  have hMSNoExt : mS.imports.filter (·.operation?.isNone) = #[] := hMSAll.2.2.2.1
  -- Step 6: `sourceTailCalls policy.steps mS = .ok mT`
  let mT : Fir.Wasm.Module := { mS with functions := mS.functions.map fun f => (TailCall.rewriteFunction f).1 }
  have hSTCOk : rlSourceTailCalls policy.steps mS = .ok mT :=
    sourceTailCalls_closedApplicationAvailable_ok prep mS entries
  have hMTVal : validateModule mT = .ok () := by
    obtain ⟨r, _, hElimF, hValR'⟩ := TailCall.eliminateDirectSelfCalls_total mS hMSVal
    have hEqR : r.module = mT := by
      unfold TailCall.eliminateDirectSelfCalls at hElimF
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, TailCall.rewriteFold] at hElimF
      rw [← hElimF]
    rw [← hEqR]; exact hValR'
  have hMTInits : mT.initializers = routed.initializers := rfl
  have hMTCache : CacheGlobalsBacked mT := by
    have hCacheBridge : ∀ fnName calls xs,
        CacheGlobalIndicesBackedInInstrs routed fnName calls xs →
        CacheGlobalIndicesBackedInInstrs mT fnName calls xs := by
      intro fnName calls xs
      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; cases xs with
          | nil => intro _; simp [CacheGlobalIndicesBackedInInstrs]
          | cons hd tl =>
              intro hAll
              unfold CacheGlobalIndicesBackedInInstrs at hAll ⊢
              refine ⟨?_, ih (sizeOf tl) (by simp +arith) tl rfl hAll.2⟩
              cases hd with
              | globalGet _ _ | globalSet _ _ => exact hAll.1
              | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hAll.1
              | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hAll.1.1, ih (sizeOf e) (by simp +arith) e rfl hAll.1.2⟩
              | _ => trivial
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hfn
    have h1 : i < routed.functions.size := by simpa [mT, hMSFns] using hi
    have hAt : mT.functions[i] = (TailCall.rewriteFunction routed.functions[i]).1 := by
      simp [mT, hMSFns]
    rw [hAt]
    exact hCacheBridge _ _ _ (tailCall_rewriteFunction_preserves_cacheGlobalBacked routed routed.functions[i]
      (hCacheR routed.functions[i] (Array.getElem_mem h1)))
  have hMTShapeAt : ∀ i (h1 : i < routed.functions.size) (h2 : i < mT.functions.size),
      mT.functions[i] = (TailCall.rewriteFunction routed.functions[i]).1 ∧
      mT.functions[i].name = routed.functions[i].name ∧
      mT.functions[i].params = routed.functions[i].params ∧
      mT.functions[i].results = routed.functions[i].results ∧
      mT.functions[i].locals = routed.functions[i].locals := by
    intro i h1 h2
    have hAt : mT.functions[i] = (TailCall.rewriteFunction routed.functions[i]).1 := by simp [mT, hMSFns]
    have hTC := Coverage.tailCall_rewrite_preserves_shape routed.functions[i]
    exact ⟨hAt, hAt ▸ hTC.1, hAt ▸ hTC.2.1, hAt ▸ hTC.2.2.1, hAt ▸ hTC.2.2.2⟩
  have hMTFnsSz : mT.functions.size = routed.functions.size := by simp [mT, hMSFns]
  have hMTCore : CoreLinkableModule mT :=
    ⟨fun op hop => hCoreR.1 op (Array.mem_toList_iff.mp (hMSRtSub op (Array.mem_toList_iff.mpr hop))),
     hCoreR.2.1, hCoreR.2.2.1, hCoreR.2.2.2⟩
  have hMTTagSame : mT.runtimeOperations.contains .getTag = prep.runtimeOperations.contains .getTag := by
    rw [← hRtTagSame]; cases h : routed.runtimeOperations.contains .getTag with
    | true => exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp ((hMSRtNonCache _ (fun _ _ h => by cases h)).mpr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))))
    | false =>
        cases h2 : mT.runtimeOperations.contains .getTag with
        | false => rfl
        | true =>
            have hIn := hMSRtSub _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h2))
            rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)] at h; cases h
  have hMTShSame : mT.runtimeOperations.contains .isShared = prep.runtimeOperations.contains .isShared := by
    rw [← hRtShSame]; cases h : routed.runtimeOperations.contains .isShared with
    | true => exact Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp ((hMSRtNonCache _ (fun _ _ h => by cases h)).mpr (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h))))
    | false =>
        cases h2 : mT.runtimeOperations.contains .isShared with
        | false => rfl
        | true =>
            have hIn := hMSRtSub _ (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h2))
            rw [Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp hIn)] at h; cases h
  -- Phase A: `plan1_ok_of_core_linkable` on `mT`!
  have hMTNoExt : mT.imports.filter (·.operation?.isNone) = #[] := hMSNoExt
  have hMTExpNoMem : mT.exports.any (·.toString == "memory") = false := hExpNoMem
  have hMTMem : mT.memory = some ResidentRuntime.residentMemory := hMemR
  obtain ⟨m2, hPlan1Ok, hM2Val, hM2Cache, hM2Mem, hM2Imps, hM2Inits, hM2CD, hM2CDesc, hM2DS,
      hM2Sz, hM2Pref, hM2NewFam, hM2ExpSub, hM2AllocExp, hM2FamFns, hM2FamExps, hM2RtSpec, hM2RtNd,
      frontPos, hFrontLt2, hFrontGlob2, hAllocIn2, hOnceIn2, hDecIn2⟩ :=
    plan1_ok_of_core_linkable mT hMTVal hMTCache hMTNoExt
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        have hR : i < routed.functions.size := hMTFnsSz ▸ hi
        rw [(hMTShapeAt i hR hi).2.1]
        exact hSrcZero routed.functions[i] (Array.getElem_mem_toList hR))
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        have hR : i < routed.functions.size := hMTFnsSz ▸ hi
        rw [(hMTShapeAt i hR hi).2.1]
        exact hNoProbe routed.functions[i] (Array.getElem_mem_toList hR))
      hMTExpNoMem (Or.inr hMTMem)
      (fun fn hfn => by
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
        have hR : i < routed.functions.size := hMTFnsSz ▸ hi
        have hS := hMTShapeAt i hR hi
        rw [hS.2.2.1, hS.2.2.2.2]
        exact hNoGTLoc routed.functions[i] (Array.getElem_mem_toList hR))
      hMTCore
  -- Phase B: `internalizeCacheSets_ok_of_post_plan1` on `m2`!
  obtain ⟨m3, floorPos?, hCacheOk, hM3Val, hM3Cache, hM3Mem, hM3Imps, hM3Inits, hM3CD, hM3CDesc, hM3DS,
      hM3Sz, hM3Pref, hM3NewFam, hM3ExpSub, hM3FamFns, hM3FamExps, hM3RtSpec, hM3RtNd,
      hFrontLt3, hFrontGlob3, hFrontFn3, hSetFrontFn3, hAllocFn3, hRecFn3, hOomFn3, hOnceFn3, hDecIn3, hRewind3⟩ :=
    internalizeCacheSets_ok_of_post_plan1 m2 frontPos hM2Val hM2Cache hM2Mem hM2Imps
      hM2FamFns hM2FamExps (hM2CDesc ▸ hMTCore.2.2.1) (hM2CDesc ▸ hMTCore.2.2.2)
      hFrontLt2 hFrontGlob2 hAllocIn2 hOnceIn2 hDecIn2
  -- Phase C: `plan2_ok_of_post_cacheSets` on `m3`!
  have hM3NoProbe : ∀ fn ∈ m3.functions.toList, fn.name ≠ rlRewriteProbeName := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    by_cases hLt2 : i < m2.functions.size
    · rw [(hM3Pref i hLt2 hi).1]
      by_cases hLtT : i < mT.functions.size
      · rw [(hM2Pref i hLtT hLt2).1, (hMTShapeAt i (hMTFnsSz ▸ hLtT) hLtT).2.1]
        exact hNoProbe routed.functions[i] (Array.getElem_mem_toList (hMTFnsSz ▸ hLtT))
      · have hGe1 := hM2NewFam i (Nat.le_of_not_lt hLtT) hLt2
        intro hEq; rw [hEq, coreFamilyOfName_zero_specials.1] at hGe1; omega
    · have hGe1 := hM3NewFam i (Nat.le_of_not_lt hLt2) hi
      intro hEq; rw [hEq, coreFamilyOfName_zero_specials.1] at hGe1; omega
  have hM3AllOps : ∀ op ∈ m3.runtimeOperations.toList,
      (rsbRuntimeName? op).isSome = true ∨
      ((rfRuntimeName? op).isSome = true ∧ ∀ w o k, op ≠ .scalarProj w o k) ∨
      (ResidentLiteral.isStringLiteral op = true ∧ (ResidentLiteral.literalFunction 0 op).isOk = true) := by
    intro op hop
    obtain ⟨hIn2, hNoCS⟩ := hM3RtSpec op hop
    obtain ⟨hInT, hKeep13⟩ := hM2RtSpec op hIn2
    exact coreOp_post_cacheSets_classify op (hMTCore.1 op (Array.mem_toList_iff.mp hInT)) hKeep13 hNoCS
  obtain ⟨m4, hPlan2Ok, hM4Val, hM4Cache, hM4Mem, hM4NoImp, hM4NoRt, hM4Globs, hM4Inits, hM4CD, hM4CDesc, hM4DS,
      hM4Sz, hM4Pref, hM4NewFam, hM4ExpSub, hM4FamFns, hM4FamExps⟩ :=
    plan2_ok_of_post_cacheSets m3 hM3Val hM3Cache hM3Mem hM3Imps hM3RtNd hM3FamFns hM3NoProbe hM3FamExps
      hM3AllOps
      ⟨_, hAllocFn3, rfl, rfl⟩ ⟨_, hRecFn3, rfl, rfl⟩ ⟨_, hOomFn3, rfl, rfl⟩ ⟨_, hOnceFn3, rfl, rfl⟩ hDecIn3
  -- Phase D.1: `helperTailCalls` on `m4`!
  let m5 := rlHelperTailCalls mT.functions.size m4
  obtain ⟨hM5Val, hM5Cache, hM5Mem, hM5NoImp, hM5NoRt, hM5Exps, hM5Globs, hM5Inits, hM5CD, hM5CDesc, hM5DS,
      hM5Sz, hM5ShapeAt, hM5FamFns⟩ :=
    helperTailCalls_ok_of_post_plan2 m4 mT.functions.size hM4Val hM4Cache hM4Mem hM4NoImp hM4NoRt hM4FamFns
  -- Combine `applyStepsPlanned`
  have hApplyPlannedOk : rlApplyStepsPlanned mT.functions.size policy.steps.toList #[] mT = .ok m5 := by
    rw [applyStepsPlanned_closedApp_split mT.functions.size prep mT entries]
    simp only [← hMTTagSame, ← hMTShSame]
    simp only [hPlan1Ok, hCacheOk, hPlan2Ok, Bind.bind, Except.bind, pure, Except.pure, m5]
  -- Track `pubExports ⊆ m5.exports`
  have hPubSub5 : ∀ e ∈ pubExports.toList, e ∈ m5.exports.toList := by
    intro e he
    rw [hM5Exps]
    simp only [pubExports, Array.toList_push, Array.toList_append, List.mem_append, List.mem_singleton] at he
    rcases he with (hEnt | hAllocE) | rfl
    · rw [Array.toList_map] at hEnt; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hEnt
      exact hM4ExpSub _ (hM3ExpSub _ (hM2ExpSub _ (hEntInExp x hx)))
    · exact hM4ExpSub _ (hM3ExpSub _ (hM2AllocExp e hAllocE))
    · exact hM4ExpSub _ (hM3ExpSub _ (hM2ExpSub _ hResetInExp))
  -- Phase D.2: Dead-code pruning via Part 2 `pruneToExports_ok_of_validated_closed`
  obtain ⟨pruned, kept, hPruneOk, hPrVal, hPrNoImp, hPrNoRt, hPrExp, hPrGlobs, hPrMem, hPrDS,
      hPrCD, hPrCDesc, hPrInits, hPrFnsSz, hPrFnsAt, hKeptExp, _⟩ :=
    pruneToExports_ok_of_validated_closed m5 pubExports hM5Val hM5NoImp hM5Cache hPubNd hPubSub5
  -- Prove `ResidentLinker.linkModule policy inst = .ok pruned`
  have hCheckPost : rlCheckPostconditions policy pruned = .ok () := by
    unfold rlCheckPostconditions
    rw [hPrMem, hM5Mem]
    have hMemNe : (some ResidentRuntime.residentMemory != some ResidentRuntime.residentMemory) = false := by decide
    simp only [policy, closedReportPolicy, ResidentLinker.closedApplicationAvailablePolicy,
      Option.map, hPrVal, hMemNe, hPrNoImp, hPrNoRt, hPrExp, pubExports,
      beq_self_eq_true, decide_true, Array.isEmpty, Array.size_empty,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]
  have hLinkModOk : ResidentLinker.linkModule policy inst = .ok pruned :=
    linkModule_of_parts policy inst routed mT m5 pruned pubExports
      hPolVal hValInst rfl rfl hRouteOk hValCS hRefIdR hHasRel hSTCOk hMTVal
      hApplyPlannedOk (hPruneOk false) hCheckPost
  -- Track every function in `m5` back to `mT` (routed) or an added helper (`coreFamilyOfName ≥ 1`)
  have hM5FnOrigin : ∀ fn ∈ m5.functions.toList,
      (∃ (i : Nat) (h1 : i < routed.functions.size), fn.name = routed.functions[i].name ∧
        ((∀ x ∈ routed.functions[i].body, NoRuntimeOpInstr x) →
          (TailCall.rewriteFunction routed.functions[i]).1 = routed.functions[i] →
          routed.functions[i].name ≠ ResidentAllocator.rewindName →
          fn = routed.functions[i])) ∨
      1 ≤ coreFamilyOfName fn.name := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h4 : i < m4.functions.size := hM5Sz ▸ hi
    have h5Sh := hM5ShapeAt i h4 hi
    by_cases hLt3 : i < m3.functions.size
    · by_cases hLt2 : i < m2.functions.size
      · by_cases hLtT : i < mT.functions.size
        · have hR : i < routed.functions.size := hMTFnsSz ▸ hLtT
          left
          refine ⟨i, hR, ?_, fun hNR hTC hNotRew => ?_⟩
          · rw [h5Sh.1, (hM4Pref i hLt3 h4).1, (hM3Pref i hLt2 hLt3).1, (hM2Pref i hLtT hLt2).1, (hMTShapeAt i hR hLtT).2.1]
          · have hEqT : mT.functions[i] = routed.functions[i] := by rw [(hMTShapeAt i hR hLtT).1, hTC]
            have hEq2 : m2.functions[i] = routed.functions[i] := by
              rw [(hM2Pref i hLtT hLt2).2.2 (hEqT ▸ hNR), hEqT]
            have hEq3 : m3.functions[i] = routed.functions[i] := by
              rw [(hM3Pref i hLt2 hLt3).2.2 (hEq2 ▸ hNotRew) (hEq2 ▸ hNR), hEq2]
            have hEq4 : m4.functions[i] = routed.functions[i] := by
              rw [(hM4Pref i hLt3 h4).2.2 (hEq3 ▸ hNR), hEq3]
            rw [h5Sh.2.2.2.1 hLtT, hEq4]
        · right
          rw [h5Sh.1, (hM4Pref i hLt3 h4).1, (hM3Pref i hLt2 hLt3).1]
          exact hM2NewFam i (Nat.le_of_not_lt hLtT) hLt2
      · right
        rw [h5Sh.1, (hM4Pref i hLt3 h4).1]
        exact hM3NewFam i (Nat.le_of_not_lt hLt2) hLt3
    · right
      rw [h5Sh.1]
      exact hM4NewFam i (Nat.le_of_not_lt hLt3) h4
  -- Every function in `pruned` corresponds to a kept function in `m5` with identical name
  have hPrFnMem : ∀ fn ∈ pruned.functions.toList,
      ∃ orig ∈ (m5.functions.filter (fun f => kept.contains f.name)).toList,
        fn.name = orig.name ∧
        orig.body.mapM (remapInstruction m5.initializers
          ((m5.initializers.filter kept.contains).zipIdx.foldl
            (init := Std.HashMap.emptyWithCapacity (m5.initializers.filter kept.contains).size)
            fun indices (name, index) => indices.insert name index)
          m5.cacheGlobalCount (2 * (m5.initializers.filter kept.contains).size)) = .ok fn.body ∧
        fn.params = orig.params ∧ fn.results = orig.results ∧ fn.locals = orig.locals := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size := hPrFnsSz ▸ hi
    have hAt := hPrFnsAt i h1 hi
    exact ⟨(m5.functions.filter (fun f => kept.contains f.name))[i],
      Array.getElem_mem_toList h1, hAt.1, hAt.2.2.2.2, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1⟩
  -- `installBounds floorReportDescriptor pruned = pruned`
  have hNoSilentBounds : ∀ fn ∈ pruned.functions.toList,
      ∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn ≠ b := by
    intro fn hfn b hb hEq
    obtain ⟨orig, hOrigF, hNm, _, _, _, _⟩ := hPrFnMem fn hfn
    have hOrigM5 : orig ∈ m5.functions.toList := by
      rw [Array.toList_filter, List.mem_filter] at hOrigF; exact hOrigF.1
    rcases hM5FnOrigin orig hOrigM5 with ⟨i, hR, hOrigNm, _⟩ | hGe1
    · exact (hNoBounds routed.functions[i] (Array.getElem_mem_toList hR)).1 b hb (by rw [← hOrigNm, ← hNm, hEq])
    · have h0 := beq_iff_eq.mp (List.all_eq_true.mp coreFamilyOfName_zero_specials.2.2.2.2.2.1 b hb)
      rw [← hNm, hEq, h0] at hGe1; omega
  have hInstBoundsEq : ResidentPanicReport.installBounds floorReportDescriptor pruned = pruned :=
    installBounds_eq_self_of_no_array_bounds floorReportDescriptor pruned hNoSilentBounds
  -- Now discharge all hypotheses of Part 3 `reserveRange_ok_of_general_linked`!
  have hM5CK : m5.cacheGlobalKinds.size = m5.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hM5Val
  have hPrCK : pruned.cacheGlobalKinds.size = pruned.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hPrVal
  have hM3CK : m3.cacheGlobalKinds.size = m3.cacheGlobalCount :=
    Module.cacheGlobalKinds_size_of_validateModule hM3Val
  have hCK35 : m3.cacheGlobalKinds.size = m5.cacheGlobalCount := by
    rw [hM3CK]; unfold Module.cacheGlobalCount
    rw [show m5.initializers = m4.initializers from hM5Inits, hM4Inits]
  have hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size := by
    rw [hPrCK]; simp [Module.cacheGlobalCount, hPrInits]
  have hM5PresNoRt : ∀ f ∈ m3.functions.toList,
      (∀ x ∈ f.body, NoRuntimeOpInstr x) → (TailCall.rewriteFunction f).1 = f → f ∈ m5.functions.toList := by
    intro f hf hNR hTC
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hf)
    have h4 : i < m4.functions.size := Nat.lt_of_lt_of_le hi hM4Sz
    have h5 : i < m5.functions.size := hM5Sz.symm ▸ h4
    have hEq4 : m4.functions[i] = m3.functions[i] := (hM4Pref i hi h4).2.2 hNR
    have hEq5 : m5.functions[i] = m3.functions[i] := by
      rw [(hM5ShapeAt i h4 h5).2.2.2.2 (hEq4 ▸ hTC), hEq4]
    rw [← hEq5]; exact Array.getElem_mem_toList h5
  have hPrFnNd : (pruned.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff pruned).mp (ecValidateModuleParts hPrVal).1).fnNamesNodup
  have hM5FnNd : (m5.functions.map (·.name)).toList.Nodup :=
    firstDuplicateIndexed?_none_nodup _ ((moduleShapeFacts_iff m5).mp (ecValidateModuleParts hM5Val).1).fnNamesNodup
  have hAlloc5 : ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hM5PresNoRt _ (hCK35 ▸ hAllocFn3)
      (allocator_functions_noRuntimeOp (m5.cacheGlobalCount + frontPos)
        (ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos))
        (by unfold ResidentAllocator.functions; simp))
      (allocator_tailCall_eq_self _ 0).2.2.1
  have hFront5 : ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hM5PresNoRt _ (hCK35 ▸ hFrontFn3)
      (allocator_functions_noRuntimeOp (m5.cacheGlobalCount + frontPos)
        (ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos))
        (by unfold ResidentAllocator.functions; simp))
      (allocator_tailCall_eq_self _ 0).1
  have hSetFront5 : ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList :=
    hM5PresNoRt _ (hCK35 ▸ hSetFrontFn3)
      (allocator_functions_noRuntimeOp (m5.cacheGlobalCount + frontPos)
        (ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos))
        (by unfold ResidentAllocator.functions; simp))
      (allocator_tailCall_eq_self _ 0).2.1
  have hAllocKept : ResidentAllocator.allocateName ∈ kept :=
    hKeptExp _ (by simp [pubExports, ResidentLinker.allocatorExports])
  have hRew5 : RewindInM5 m5 pruned frontPos floorPos? := by
    cases floorPos? with
    | none =>
        exact hM5PresNoRt _ (hCK35 ▸ hRewind3)
          (allocator_functions_noRuntimeOp (m5.cacheGlobalCount + frontPos)
            (ResidentAllocator.rewindFunction (m5.cacheGlobalCount + frontPos))
            (by unfold ResidentAllocator.functions; simp))
          (allocator_tailCall_eq_self _ 0).2.2.2.2.2.1
    | some floorPos =>
        obtain ⟨hFlLt, hFlNe, hFlGlob, hCARew3⟩ := hRewind3
        exact ⟨by rw [hPrGlobs, hM5Globs, hM4Globs]; exact hFlLt, hFlNe,
          by rw [hPrGlobs, hM5Globs, hM4Globs]; exact hFlGlob,
          hM5PresNoRt _ (hCK35 ▸ hCARew3)
            (cacheAwareRewind_noRt_noCacheGlob _ _ 0 (Nat.zero_le _) (Nat.zero_le _)).1
            (allocator_tailCall_eq_self _ _).2.2.2.2.2.2⟩
  obtain ⟨final, hResOk⟩ := reserveRange_of_pruned_core routed m5 pruned kept _ frontPos floorPos?
    hPrVal hPrNoRt (hPrMem.trans hM5Mem) (by rw [hPrDS, hM5DS, hM4DS, hM3DS, hM2DS]; exact hDataR)
    (by rw [hPrExp]; simp [pubExports]) hPrFnNd hM5FnNd hPrCKEq hPrFnsSz hPrFnsAt
    hM5FnOrigin hRepFns hNoFallback hNoBounds
    (by rw [hPrGlobs, hM5Globs, hM4Globs]; exact hFrontLt3)
    (by rw [hPrGlobs, hM5Globs, hM4Globs]; exact hFrontGlob3)
    hAllocKept hAlloc5 hFront5 hSetFront5 hRew5
  exact ⟨pruned, final, hLinkModOk, hInstBoundsEq, hResOk⟩

end Fir.Compiler.LinkCoverageGeneral
