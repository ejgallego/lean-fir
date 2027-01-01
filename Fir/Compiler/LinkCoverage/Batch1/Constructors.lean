import Fir.Compiler.LinkCoverage.Batch1.Eligible
import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.Checks

/-! The linking step for constructors. -/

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

/-! ### Part 5.3a: Core Linkable Operation Surface & Family Partition -/

/-- Stage 6 → 7: `.constructors`. -/
theorem plan1_step_constructors_checked
    (m pm6 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (eligible : Eligible m)
    (hSt6 : Plan1State m pm6 6) :
    ∃ pm7,
      rlApplyStep false .constructors pm6 = .ok pm7 ∧
      Plan1State m pm7 7 := by
  unfold rlApplyStep rlTransform ResidentConstructor.internalizeConstructors
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  obtain ⟨_, _, ⟨allocFn, hAllocIn, hAllocNm, hAllocSig⟩, _, _, _, _⟩ := hSt6.allocatorPresent (by omega)
  have hHasAlloc : pm6.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [← Array.any_toList, List.any_eq_true]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hAllocIn
    have hkLt : m.functions.size + 1 + k < pm6.functions.size := by simp at hk; omega
    exact ⟨pm6.functions[m.functions.size + 1 + k], Array.getElem_mem_toList hkLt, by have hEq := hAllocNm; rw [Array.getElem_toList, Array.getElem_extract] at hEq; rw [hEq]; exact beq_self_eq_true _⟩
  have hMem6 : pm6.memory = some ResidentRuntime.residentMemory := hSt6.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm6.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem6]; decide
  let ops := pm6.runtimeOperations.filter ResidentConstructor.isConstructor
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm6.runtimeOperations _ (plan1State_rtOpsNodup hSt6)
  let buildFn : RuntimeOp × Nat → Except ResidentConstructor.LinkError rctorBinding := fun (operation, ordinal) => do
    let name := ResidentConstructor.constructorName ordinal
    if pm6.imports.any (·.declaration? == some name) ||
        pm6.functions.any (·.name == name) || pm6.exports.contains name then
      throw (.reservedDeclaration name)
    let function ← ResidentConstructor.constructorFunction ordinal operation
    return rctorBindingMk operation name function
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rctorBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentConstructor.constructorName p.2 ∧
          ResidentConstructor.constructorFunction p.2 p.1 = .ok fn ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_ne_inc hSt6 op hOpIn.1
        (by intro hEq; subst hEq; simp [ResidentConstructor.isConstructor] at hOpIn)
      have hC := eligible op (Array.mem_toList_iff.mp hInM)
      have h0Ok : (ResidentConstructor.constructorFunction 0 op).isOk = true := by
        cases op <;> simp [ResidentConstructor.isConstructor] at hOpIn; exact hC
      obtain ⟨fn, hFn, hFNm, hFSig⟩ := constructorFunction_ordinal_inv ord op h0Ok
      have hFr := plan1State_name_fresh hSt6 hVal hSrcZero (ResidentConstructor.constructorName ord)
        (by rw [coreFamilyOfName_ctor ord]; omega)
      refine ⟨rctorBindingMk op (ResidentConstructor.constructorName ord) fn, ?_, rfl, rfl, hFn, hFNm, hFSig⟩
      dsimp only [buildFn]; rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])
  let bindings : Array rctorBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rctorBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentConstructor.constructorName i ∧
          ResidentConstructor.constructorFunction i ops[i] = .ok fn ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rctorBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_alloc_ctor_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rctorBindingMk op _ _ => op) (match b with | rctorBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rctorBindingMk op _ _ => op)
    (fun b => match b with | rctorBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rctorRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  let baseFns := pm6.functions.map (rctorRewriteFn names)
  let added := bindings.map fun b => match b with | rctorBindingMk _ _ fn => fn
  have hFoldInst : bindings.foldlM rctorInstallBinding baseFns = .ok (baseFns ++ added) := by
    rw [← Array.foldlM_toList]
    have hR := foldlM_push_distinct_ok bindings.toList
      (fun b => match b with | rctorBindingMk _ nm _ => nm)
      (fun b => match b with | rctorBindingMk _ _ fn => fn)
      rctorInstallBinding
      (fun fns b hF => by unfold rctorInstallBinding; rcases b with ⟨o, n, f⟩; simp [hF, pure, Except.pure])
      baseFns
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1)
      hNmNd
      (fun b hb => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        have hFr := plan1State_name_fresh hSt6 hVal hSrcZero n (by rw [hP.2.1, coreFamilyOfName_ctor i]; omega)
        rw [← Array.any_toList]
        cases hA : baseFns.toList.any (·.name == n) with
        | false => rfl
        | true =>
            obtain ⟨fn, hfn, hEq⟩ := List.any_eq_true.mp hA
            rw [show baseFns.toList = pm6.functions.toList.map (rctorRewriteFn names) from Array.toList_map] at hfn
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
            have hT : pm6.functions.any (·.name == n) = true := by
              rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, by simpa [rctorRewriteFn] using hEq⟩
            rw [hT] at hFr; cases hFr.2.1)
    have hEqA : (bindings.toList.map fun b => match b with | rctorBindingMk _ _ fn => fn).toArray = added :=
      Array.toList_inj.mp (by simp [added])
    rw [← hEqA]; exact hR
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
    exact noCacheGlobal_and_noRt_rctor m.cacheGlobalCount i ops[i] f hP.2.2.1
  have hRtEq : Fir.Wasm.updateRuntimeOps pm6.runtimeOperations ops added =
      pm6.runtimeOperations.filter (fun op => (names.get? op).isNone) := by
    rw [updateRuntimeOps_of_noRuntimeOp pm6.runtimeOperations ops added (fun af haf => (hAddNoRt af haf).2)]
    congr 1; funext op
    cases hC : ops.contains op with
    | true =>
        have hIn := (array_contains_iff_mem ops op).mp hC
        obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hIn
        have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
        have hG := hNamesSpec.1 i h1 h2
        rw [show ops[i] = op from hEq] at hG; rw [hG]; rfl
    | false =>
        have hNot : op ∉ ops.toList := fun h => by rw [(array_contains_iff_mem ops op).mpr h] at hC; cases hC
        rw [hNamesSpec.2 op hNot]; rfl
  have hExtEmp : pm6.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt6.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rctorBindingMk _ nm _ => nm)
    pm6.exports hSt6.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rctorBindingMk _ nm _ => nm)) pm6.exports =
      (bindings.toList.map fun b => match b with | rctorBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm6.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt7 := pm6.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm7 : Fir.Wasm.Module := {
    pm6 with
    imports := rt7.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rctorBindingMk _ nm _ => nm)) pm6.exports
    runtimeOperations := rt7 }
  refine ⟨pm7, ?_, ?_⟩
  · rw [hHasAlloc, hMemEq]; simp only [↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, hFn, _⟩ := hP
      have hFr := plan1State_name_fresh hSt6 hVal hSrcZero (ResidentConstructor.constructorName i)
        (by rw [coreFamilyOfName_ctor i]; omega)
      rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    rw [hFoldInst]
    have hAddedEq2 : ∀ (g : rctorBinding → Function),
        (∀ o n f, g (rctorBindingMk o n f) = f) → bindings.map g = added := by
      intro g hg
      apply Array.ext (by simp [added])
      intro i h1 h2
      have h1' : i < bindings.size := by simpa using h1
      simp only [added, Array.getElem_map]
      rcases bindings[i]'h1' with ⟨o, n, f⟩
      exact hg o n f
    rw [hAddedEq2 _ (fun _ _ _ => rfl), hRtEq, hExtEmp, Array.append_empty]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hEq : (added.map (·.name)).toList = bindings.toList.map (fun b => match b with | rctorBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      rw [hEq]; exact hNmNd
    exact plan1State_step_runtimeMap hVal hNoExt hSt6 (by omega) (by omega) (fun h => by omega) names.get?
      (rctorRewriteInstr names) hMapRW added
      (by simp only [pm7, baseFns]; rfl) hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
        exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_ctor i], hNoC,
          fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩
          rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun h => by omega)
      (fun _ _ => hNamesSpec.2 (.inc 1 true) (by simp [ops, Array.toList_filter, ResidentConstructor.isConstructor]))
      rfl
      (fun op hOpM => by
        by_cases hK6 : plan1Keep 6 op = true
        · have hIn6 : op ∈ pm6.runtimeOperations.toList := by
            rw [hSt6.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨hOpM, hK6⟩
          cases hCtor : ResidentConstructor.isConstructor op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn6, hCtor⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK6, hG]; simp [plan1Keep, hCtor]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hCtor]
              rw [hK6, hNamesSpec.2 op hNot]; simp only [plan1Keep, hCtor] at hK6 ⊢; simpa [plan1Keep] using hK6
        · have hK6F : plan1Keep 6 op = false := Bool.eq_false_iff.mpr hK6
          rw [hK6F, Bool.false_and]
          simp only [plan1Keep] at hK6F ⊢
          cases h1 : (op != .getTag) <;> cases h2 : (op != .isShared) <;>
            cases h3 : (!ResidentRuntime.supportsReadProjection op) <;>
            cases h4 : (!ResidentRuntime.supportsClosureProjection op) <;>
            cases h5 : (!ResidentRuntime.isClosureMatch op) <;>
            simp [h1, h2, h3, h4, h5] at hK6F ⊢)
      rfl (by simp only [pm7, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm7, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm7], fun _ h => by simp at h⟩
      ⟨Or.inr hMem6, fun _ => hMem6⟩
      (fun res hNewS _ _ hMemR _ af haf => by
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        have hAllocInNew7 : { allocFn with body := allocFn.body.map (rctorRewriteInstr names) } ∈
            (pm7.functions.extract (m.functions.size + 1) pm7.functions.size).toList := by
          obtain ⟨k, hk, hAEq⟩ := List.mem_iff_getElem.mp hAllocIn
          have hkLt : m.functions.size + 1 + k < pm6.functions.size := by simp at hk; omega
          rw [Array.mem_toList_iff, Array.mem_iff_getElem]
          refine ⟨k, by simp [pm7, baseFns]; omega, ?_⟩
          dsimp only [pm7]; rw [Array.getElem_extract, Array.getElem_append_left (by simp [baseFns]; exact hkLt)]
          dsimp only [baseFns]; rw [Array.getElem_map]
          have hGet := hAEq.symm; rw [Array.getElem_toList, Array.getElem_extract] at hGet; rw [← hGet]; rfl
        exact validateFunction_constructor res i ops[i] f (hMemR (by simp [pm7, hMem6]))
          (by
            have hCS := hNewS _ hAllocInNew7
            have hAllocSigEq : (ResidentAllocator.allocateFunction 0).signature = { params := #[.uint32], results := #[.uint32] } := by
              simp [Function.signature, ResidentAllocator.allocateFunction]
            rw [hAllocSigEq, ← hAllocNm]
            exact hCS.trans (congrArg some hAllocSig))
          hP.2.2.1)
      (fun h => by omega) (fun h => by omega)

theorem plan1_step_constructors
    (m pm6 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt6 : Plan1State m pm6 6) :
    ∃ pm7,
      rlApplyStep false .constructors pm6 = .ok pm7 ∧
      Plan1State m pm7 7 :=
  plan1_step_constructors_checked m pm6 hVal hNoExt hSrcZero hCore.eligible hSt6

end Fir.Compiler.LinkCoverageGeneral
