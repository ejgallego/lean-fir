import Fir.Compiler.LinkCoverage.Batch2.TailCalls
import Fir.Compiler.LinkCoverage.Batch2.Remap

/-! Reserving memory for the panic report. -/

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

private theorem panicReport_floor_helpers_facts :
    floorReportDescriptor.finish < UInt32.size ∧
    (ResidentPanicReport.appendFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor).body.all noRuntimeOpBool = true ∧
    (TailCall.rewriteFunction (ResidentPanicReport.appendBoundsFunction floorReportDescriptor)).1 =
      ResidentPanicReport.appendBoundsFunction floorReportDescriptor ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body.all noGlobalAccessBool = true ∧
    (ResidentPanicReport.appendFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName ∧
    (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor).name ≠ ResidentAllocator.rewindName := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold TailCall.rewriteFunction
  have hF : tcContainsDirectSelf (ResidentPanicReport.appendBoundsFunction floorReportDescriptor)
      (ResidentPanicReport.appendBoundsFunction floorReportDescriptor).body = false := by
    decide +kernel
  simp [hF]

private theorem body_eq_of_remap_noGlobal {inits newMap cgc newCgc body body'}
    (h : List.mapM (remapInstruction inits newMap cgc newCgc) body = .ok body')
    (hNo : body.all noGlobalAccessBool = true) : body = body' :=
  Except.ok.inj ((remapInstrs_id_of_noGlobalAccess inits newMap cgc newCgc body hNo).symm.trans h)

private theorem body_eq_of_remap_mapGlobals {inits newMap cgc newCgc fg gg body body'}
    (h : List.mapM (remapInstruction inits newMap cgc newCgc) (mapInstrsGlobals fg body) = .ok body')
    (hSh : ∀ k, cgc ≤ fg k ∧ gg k = newCgc + (fg k - cgc)) :
    mapInstrsGlobals gg body = body' :=
  Except.ok.inj ((remapInstrs_of_mapGlobals_ge inits newMap cgc newCgc fg gg hSh body).symm.trans h)

private theorem remapAllocFind_of_pruned
    (m5 pruned : Fir.Wasm.Module) (kept : Std.HashSet Name)
    (newMap : Std.HashMap Name Nat)
    (hPrFnsSz : pruned.functions.size = (m5.functions.filter (fun f => kept.contains f.name)).size)
    (hPrFnsAt : ∀ i (h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size) (h2 : i < pruned.functions.size),
      pruned.functions[i].name = (m5.functions.filter (fun f => kept.contains f.name))[i].name ∧
      pruned.functions[i].params = (m5.functions.filter (fun f => kept.contains f.name))[i].params ∧
      pruned.functions[i].results = (m5.functions.filter (fun f => kept.contains f.name))[i].results ∧
      pruned.functions[i].locals = (m5.functions.filter (fun f => kept.contains f.name))[i].locals ∧
      (m5.functions.filter (fun f => kept.contains f.name))[i].body.mapM
        (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok pruned.functions[i].body)
    (hPrFnNd : (pruned.functions.map (·.name)).toList.Nodup)
    (hM5FnNd : (m5.functions.map (·.name)).toList.Nodup)
    (hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size)
    (f0 f5 fPr : Function) (fg gg : Nat → Nat)
    (hF5 : f5 ∈ m5.functions.toList)
    (hN5 : f5.name = f0.name) (hNP : fPr.name = f0.name)
    (hP5 : f5.params = f0.params) (hPP : fPr.params = f0.params)
    (hR5 : f5.results = f0.results) (hRP : fPr.results = f0.results)
    (hL5 : f5.locals = f0.locals) (hLP : fPr.locals = f0.locals)
    (hB5 : f5.body = mapInstrsGlobals fg f0.body)
    (hBP : fPr.body = mapInstrsGlobals gg f0.body)
    (hSh : ∀ k, m5.cacheGlobalCount ≤ fg k ∧ gg k = pruned.cacheGlobalKinds.size + (fg k - m5.cacheGlobalCount)) :
    (∀ g, pruned.functions.find? (·.name == f0.name) = some g → g = fPr) ∧
    (f0.name ∈ kept → pruned.functions.find? (·.name == f0.name) = some fPr) := by
  have hUniqM5 : ∀ x ∈ m5.functions.toList, x.name = f0.name → x = f5 := by
    intro x hx hXNm
    obtain ⟨ix, hix, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
    obtain ⟨i5, hi5, hAt5⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hF5)
    by_cases hEq : ix = i5
    · subst hEq; exact hAt5
    · have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hM5FnNd)
      rcases Nat.lt_or_gt_of_ne hEq with hLt | hGt
      · have hNe := hPw ix i5 (by simpa using hix) (by simpa using hi5) hLt
        simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
        exact absurd (hXNm.trans (hAt5 ▸ hN5).symm) hNe
      · have hNe := hPw i5 ix (by simpa using hi5) (by simpa using hix) hGt
        simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
        exact absurd ((hAt5 ▸ hN5).trans hXNm.symm) hNe
  have hEqOfMem : ∀ g ∈ pruned.functions.toList, g.name = f0.name → g = fPr := by
    intro g hg hGNm
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hg)
    have h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size := hPrFnsSz ▸ hi
    have hAt := hPrFnsAt i h1 hi
    have hOrig5 : (m5.functions.filter (fun f => kept.contains f.name))[i] ∈ m5.functions.toList := by
      have hM := Array.getElem_mem_toList h1
      rw [Array.toList_filter, List.mem_filter] at hM; exact hM.1
    have hOrigEq : (m5.functions.filter (fun f => kept.contains f.name))[i] = f5 :=
      hUniqM5 _ hOrig5 (hAt.1.symm.trans hGNm)
    have hRemap := hAt.2.2.2.2
    have hOP := hAt.2.1; have hOR := hAt.2.2.1; have hOL := hAt.2.2.2.1
    rw [hOrigEq] at hRemap hOP hOR hOL
    have hBodyEq : fPr.body = pruned.functions[i].body :=
      hBP.trans (body_eq_of_remap_mapGlobals (hB5 ▸ hRemap) (by rw [← hPrCKEq]; exact hSh))
    generalize hG : pruned.functions[i] = g0 at hGNm hOP hOR hOL hBodyEq ⊢
    cases g0; cases fPr; dsimp only at hGNm hNP hOP hP5 hPP hOR hR5 hRP hOL hL5 hLP hBodyEq
    congr 1
    · exact hGNm.trans hNP.symm
    · exact hOP.trans (hP5.trans hPP.symm)
    · exact hOR.trans (hR5.trans hRP.symm)
    · exact hOL.trans (hL5.trans hLP.symm)
    · exact hBodyEq.symm
  refine ⟨fun g hg => ?_, fun hK => ?_⟩
  · rw [← Array.find?_toList] at hg
    exact hEqOfMem g (List.mem_of_find?_eq_some hg) (beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == f0.name) hg))
  · have hInFilt : f5 ∈ (m5.functions.filter (fun f => kept.contains f.name)).toList := by
      rw [Array.toList_filter, List.mem_filter]; exact ⟨hF5, by rw [hN5]; exact Std.HashSet.contains_iff_mem.mpr hK⟩
    obtain ⟨idx, hIdx, hAtF⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInFilt)
    have hIdxP : idx < pruned.functions.size := hPrFnsSz.symm ▸ hIdx
    have hAtP := hPrFnsAt idx hIdx hIdxP
    have hGEq : pruned.functions[idx] = fPr := hEqOfMem pruned.functions[idx] (Array.getElem_mem_toList hIdxP) (by rw [hAtP.1, hAtF, hN5])
    rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hNP], idx, by simpa using hIdxP, by simp [hGEq], fun j hj => ?_⟩
    have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hPrFnNd)
    have hNe := hPw j idx (by simpa using (Nat.lt_trans hj (by simpa using hIdxP))) (by simpa using hIdxP) hj
    simp only [Array.toList_map, List.getElem_map, Array.getElem_toList] at hNe
    rw [hGEq, hNP] at hNe; simp [beq_false_of_ne hNe]

def RewindInM5 (m5 pruned : Fir.Wasm.Module) (frontPos : Nat) : Option Nat → Prop
  | none => ResidentAllocator.rewindFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList
  | some floorPos =>
      floorPos < pruned.globals.size ∧ floorPos ≠ frontPos ∧
      pruned.globals[floorPos]? = some rprHeapStartGlobal ∧
      ResidentAllocator.cacheAwareRewindFunction (m5.cacheGlobalCount + frontPos)
        (m5.cacheGlobalCount + floorPos) ∈ m5.functions.toList

theorem reserveRange_of_pruned_core
    (routed m5 pruned : Fir.Wasm.Module) (kept : Std.HashSet Name)
    (newMap : Std.HashMap Name Nat)
    (frontPos : Nat) (floorPos? : Option Nat)
    (hPrVal : validateModule pruned = .ok ())
    (hPrNoRt : pruned.runtimeOperations = #[])
    (hPrMem : pruned.memory = some ResidentRuntime.residentMemory)
    (hPrDS : pruned.dataSegments = #[])
    (hResetExp : ResidentPanicReport.resetName ∈ pruned.exports.toList)
    (hPrFnNd : (pruned.functions.map (·.name)).toList.Nodup)
    (hM5FnNd : (m5.functions.map (·.name)).toList.Nodup)
    (hPrCKEq : pruned.cacheGlobalKinds.size = 2 * (m5.initializers.filter kept.contains).size)
    (hPrFnsSz : pruned.functions.size = (m5.functions.filter (fun f => kept.contains f.name)).size)
    (hPrFnsAt : ∀ i (h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size) (h2 : i < pruned.functions.size),
      pruned.functions[i].name = (m5.functions.filter (fun f => kept.contains f.name))[i].name ∧
      pruned.functions[i].params = (m5.functions.filter (fun f => kept.contains f.name))[i].params ∧
      pruned.functions[i].results = (m5.functions.filter (fun f => kept.contains f.name))[i].results ∧
      pruned.functions[i].locals = (m5.functions.filter (fun f => kept.contains f.name))[i].locals ∧
      (m5.functions.filter (fun f => kept.contains f.name))[i].body.mapM
        (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok pruned.functions[i].body)
    (hM5FnOrigin : ∀ fn ∈ m5.functions.toList,
      (∃ (i : Nat) (h1 : i < routed.functions.size), fn.name = routed.functions[i].name ∧
        ((∀ x ∈ routed.functions[i].body, NoRuntimeOpInstr x) →
          (TailCall.rewriteFunction routed.functions[i]).1 = routed.functions[i] →
          routed.functions[i].name ≠ ResidentAllocator.rewindName →
          fn = routed.functions[i])) ∨
      1 ≤ coreFamilyOfName fn.name)
    (hRepFns : ∀ f ∈ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toList,
      ∀ c ∈ routed.functions.toList, c.name = f.name → c = f)
    (hNoFallback : ∀ fn ∈ routed.functions.toList, fn.name ∉ ResidentFallback.helperNames.toList)
    (hNoBounds : ∀ fn ∈ routed.functions.toList,
      (∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn.name ≠ b.name) ∧
      (∀ b ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList, fn.name ≠ b.name))
    (hFrontLt : frontPos < pruned.globals.size)
    (hFrontGlob : pruned.globals[frontPos]? = some rprHeapStartGlobal)
    (hAllocKept : ResidentAllocator.allocateName ∈ kept)
    (hAlloc5 : ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hFront5 : ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hSetFront5 : ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos) ∈ m5.functions.toList)
    (hRew5 : RewindInM5 m5 pruned frontPos floorPos?) :
    ∃ final : Fir.Wasm.Module,
      ResidentPanicReport.reserveRange floorReportDescriptor pruned = .ok final := by
  have hPrFnMem : ∀ fn ∈ pruned.functions.toList,
      ∃ orig ∈ (m5.functions.filter (fun f => kept.contains f.name)).toList,
        fn.name = orig.name ∧
        orig.body.mapM (remapInstruction m5.initializers newMap m5.cacheGlobalCount
          (2 * (m5.initializers.filter kept.contains).size)) = .ok fn.body ∧
        fn.params = orig.params ∧ fn.results = orig.results ∧ fn.locals = orig.locals := by
    intro fn hfn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h1 : i < (m5.functions.filter (fun f => kept.contains f.name)).size := hPrFnsSz ▸ hi
    have hAt := hPrFnsAt i h1 hi
    exact ⟨(m5.functions.filter (fun f => kept.contains f.name))[i],
      Array.getElem_mem_toList h1, hAt.1, hAt.2.2.2.2, hAt.2.1, hAt.2.2.1, hAt.2.2.2.1⟩
  have hFindAlloc := (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.allocateFunction 0)
    (ResidentAllocator.allocateFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.allocateFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hAlloc5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).2 hAllocKept
  have hFindFront := (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.frontierFunction 0)
    (ResidentAllocator.frontierFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.frontierFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hFront5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
  have hFindSetFront := (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
    (ResidentAllocator.setFrontierFunction 0)
    (ResidentAllocator.setFrontierFunction (m5.cacheGlobalCount + frontPos))
    (ResidentAllocator.setFrontierFunction (pruned.cacheGlobalKinds.size + frontPos))
    (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
    hSetFront5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
  have hRewindSpec :
      (∀ f, pruned.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
          f = ResidentAllocator.rewindFunction (pruned.cacheGlobalKinds.size + frontPos)) ∨
        (∃ floorPos, floorPos < pruned.globals.size ∧ floorPos ≠ frontPos ∧
          pruned.globals[floorPos]? = some rprHeapStartGlobal ∧
          (∀ f, pruned.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
            f = ResidentAllocator.cacheAwareRewindFunction
              (pruned.cacheGlobalKinds.size + frontPos) (pruned.cacheGlobalKinds.size + floorPos))) := by
    cases floorPos? with
    | none =>
        left
        exact (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
          (ResidentAllocator.rewindFunction 0)
          (ResidentAllocator.rewindFunction (m5.cacheGlobalCount + frontPos))
          (ResidentAllocator.rewindFunction (pruned.cacheGlobalKinds.size + frontPos))
          (fun _ => m5.cacheGlobalCount + frontPos) (fun _ => pruned.cacheGlobalKinds.size + frontPos)
          hRew5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => ⟨Nat.le_add_right _ _, by omega⟩)).1
    | some floorPos =>
        right
        obtain ⟨hFlLt, hFlNe, hFlGlob, hCARew5⟩ := hRew5
        refine ⟨floorPos, hFlLt, hFlNe, hFlGlob, ?_⟩
        exact (remapAllocFind_of_pruned m5 pruned kept newMap hPrFnsSz hPrFnsAt hPrFnNd hM5FnNd hPrCKEq
          (ResidentAllocator.cacheAwareRewindFunction 0 1)
          (ResidentAllocator.cacheAwareRewindFunction (m5.cacheGlobalCount + frontPos) (m5.cacheGlobalCount + floorPos))
          (ResidentAllocator.cacheAwareRewindFunction (pruned.cacheGlobalKinds.size + frontPos) (pruned.cacheGlobalKinds.size + floorPos))
          (fun k => if k == 0 then m5.cacheGlobalCount + frontPos else m5.cacheGlobalCount + floorPos)
          (fun k => if k == 0 then pruned.cacheGlobalKinds.size + frontPos else pruned.cacheGlobalKinds.size + floorPos)
          hCARew5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (fun k => by split <;> exact ⟨Nat.le_add_right _ _, by omega⟩)).1
  have hRepFacts := panicReport_floor_helpers_facts
  obtain ⟨final, hResOk, _⟩ := reserveRange_ok_of_general_linked floorReportDescriptor pruned
    hPrVal hPrNoRt hPrMem hPrDS hRepFacts.1 hResetExp
    (fun f hf c hc hEqNm => by
      obtain ⟨orig, hOrigF, hONm, hRemap, hOP, hOR, hOL⟩ := hPrFnMem c hc
      have hOrig5 : orig ∈ m5.functions.toList := by rw [Array.toList_filter, List.mem_filter] at hOrigF; exact hOrigF.1
      rcases hM5FnOrigin orig hOrig5 with ⟨i, hR, hOrigNm, hExact⟩ | hGe1
      · have hMatch := hRepFns f hf routed.functions[i] (Array.getElem_mem_toList hR) (by rw [← hOrigNm, ← hONm, hEqNm])
        have hFNR : ∀ x ∈ f.body, NoRuntimeOpInstr x := by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hRepFacts.2.1 x hx)
          · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hRepFacts.2.2.1 x hx)
          · exact fun x hx => noRuntimeOp_of_bool x (List.all_eq_true.mp hRepFacts.2.2.2.1 x hx)
        have hFTC : (TailCall.rewriteFunction f).1 = f := by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact (panicReport_tailCall_eq_self floorReportDescriptor).1
          · exact hRepFacts.2.2.2.2.1
          · exact (panicReport_tailCall_eq_self floorReportDescriptor).2
        have hFNotRew : f.name ≠ ResidentAllocator.rewindName := by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact hRepFacts.2.2.2.2.2.2.1
          · exact hRepFacts.2.2.2.2.2.2.2.1
          · exact hRepFacts.2.2.2.2.2.2.2.2
        have hOrigEqF : orig = f := (hExact (hMatch ▸ hFNR) (hMatch ▸ hFTC) (hMatch ▸ hFNotRew)).trans hMatch
        have hFNoG : f.body.all noGlobalAccessBool = true := by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact panicReport_noGlobalAccess.1
          · exact hRepFacts.2.2.2.2.2.1
          · exact panicReport_noGlobalAccess.2
        rw [hOrigEqF] at hRemap hOP hOR hOL
        have hBEq : f.body = c.body := body_eq_of_remap_noGlobal hRemap hFNoG
        cases c; cases f; dsimp only at hEqNm hOP hOR hOL hBEq
        congr 1; exact hBEq.symm
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · rw [← hONm, hEqNm] at hGe1; have := coreFamilyOfName_zero_specials.2.1; dsimp [ResidentPanicReport.appendFunction] at hGe1; omega
        · rw [← hONm, hEqNm] at hGe1; have := coreFamilyOfName_zero_specials.2.2.1; dsimp [ResidentPanicReport.appendBoundsFunction] at hGe1; omega
        · rw [← hONm, hEqNm] at hGe1; have := coreFamilyOfName_zero_specials.2.2.2.1; dsimp [ResidentPanicReport.resetFunction] at hGe1; omega)
    (fun nm hnm c hc hEqNm => by
      obtain ⟨orig, hOrigF, hONm, _, _, _, _⟩ := hPrFnMem c hc
      have hOrig5 : orig ∈ m5.functions.toList := by rw [Array.toList_filter, List.mem_filter] at hOrigF; exact hOrigF.1
      rcases hM5FnOrigin orig hOrig5 with ⟨i, hR, hOrigNm, _⟩ | hGe1
      · exact hNoFallback routed.functions[i] (Array.getElem_mem_toList hR) (by rw [← hOrigNm, ← hONm, hEqNm]; exact hnm)
      · have h0 := beq_iff_eq.mp (List.all_eq_true.mp coreFamilyOfName_zero_specials.2.2.2.2.1 nm hnm)
        rw [← hONm, hEqNm, h0] at hGe1; omega)
    (fun c hc r hr hEqNm => by
      obtain ⟨orig, hOrigF, hONm, _, _, _, _⟩ := hPrFnMem c hc
      have hOrig5 : orig ∈ m5.functions.toList := by rw [Array.toList_filter, List.mem_filter] at hOrigF; exact hOrigF.1
      rcases hM5FnOrigin orig hOrig5 with ⟨i, hR, hOrigNm, _⟩ | hGe1
      · exact False.elim ((hNoBounds routed.functions[i] (Array.getElem_mem_toList hR)).2 r hr (by rw [← hOrigNm, ← hONm, hEqNm]))
      · have h0 := beq_iff_eq.mp (List.all_eq_true.mp coreFamilyOfName_zero_specials.2.2.2.2.2.2 r hr)
        rw [← hONm, hEqNm, h0] at hGe1; omega)
    ⟨frontPos, hFrontLt, hFrontGlob, hFindAlloc, hFindFront, hFindSetFront, hRewindSpec⟩
  exact ⟨final, hResOk⟩

end Fir.Compiler.LinkCoverageGeneral
