import Fir.Compiler.LinkCoverage.Batch1.Eligible
import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.AfterMap

/-! The linking steps for field and tag writes. -/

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

/-- Helper: `noCacheGlobal` and `noRt` for `ResidentMutation.setterFunction` and `tagSetterFunction`. -/
theorem noCacheGlobal_and_noRt_rmut_setter (c ord : Nat) (op : RuntimeOp) (fn : Function)
    (hFn : ResidentMutation.setterFunction ord op = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  unfold ResidentMutation.setterFunction at hFn
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
  split at hFn
  · cases op with
    | objectSet idx fld =>
        simp only [RuntimeOp.constructorAccess] at hFn
        unfold rmutObjectSetFn at hFn; simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
        cases hOff : rmutCheckedOffset (ConstructorField.slotOffset idx) with
        | error _ => rw [hOff] at hFn; cases hFn
        | ok off =>
            rw [hOff] at hFn; dsimp only at hFn
            cases hIdxW : rmutCheckedOffset idx with
            | error _ => rw [hIdxW] at hFn; cases hFn
            | ok idxW =>
                rw [hIdxW] at hFn; simp only [Except.ok.injEq] at hFn
                have hNorm : ∃ ref : Function, rmutObjectSetFn 0 0 fld = .ok ref ∧
                    normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                    ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                  have hStep : (match rmutObjectSetFn 0 0 fld with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true →
                      ∃ ref : Function, rmutObjectSetFn 0 0 fld = .ok ref ∧
                        normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                        ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                    intro hD; cases h0 : rmutObjectSetFn 0 0 fld with
                    | error _ => rw [h0] at hD; cases hD
                    | ok ref =>
                        rw [h0] at hD; rw [Bool.and_eq_true] at hD; refine ⟨ref, rfl, ?_, hD.1, hD.2⟩
                        unfold rmutObjectSetFn at h0
                        have h0Off : rmutCheckedOffset (ConstructorField.slotOffset 0) = .ok (UInt32.ofNat 32) := by
                          unfold rmutCheckedOffset ConstructorField.slotOffset; rfl
                        have h0Idx : rmutCheckedOffset 0 = .ok (UInt32.ofNat 0) := by
                          unfold rmutCheckedOffset; rfl
                        simp only [h0Off, h0Idx, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                        rw [← hFn, ← h0]; cases fld <;> rfl
                  cases fld <;> exact hStep (by decide +kernel)
                obtain ⟨ref, _, hN, hG, hR⟩ := hNorm
                exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hG),
                  fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hR) i hi)⟩
    | usizeSet idx =>
        simp only [RuntimeOp.constructorAccess] at hFn
        unfold rmutUsizeSetFn at hFn; simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
        cases hOff : rmutCheckedOffset (ConstructorField.slotOffset idx) with
        | error _ => rw [hOff] at hFn; cases hFn
        | ok off =>
            rw [hOff] at hFn; dsimp only at hFn
            cases hIdxW : rmutCheckedOffset idx with
            | error _ => rw [hIdxW] at hFn; cases hFn
            | ok idxW =>
                rw [hIdxW] at hFn; simp only [Except.ok.injEq] at hFn
                have hDec : (match rmutUsizeSetFn 0 0 with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true := by
                  decide +kernel
                cases h0 : rmutUsizeSetFn 0 0 with
                | error _ => rw [h0] at hDec; cases hDec
                | ok ref =>
                    rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
                    have hN : normRemapInstrs id fn.body = normRemapInstrs id ref.body := by
                      unfold rmutUsizeSetFn at h0
                      have h0Off : rmutCheckedOffset (ConstructorField.slotOffset 0) = .ok (UInt32.ofNat 32) := by
                        unfold rmutCheckedOffset ConstructorField.slotOffset; rfl
                      have h0Idx : rmutCheckedOffset 0 = .ok (UInt32.ofNat 0) := by
                        unfold rmutCheckedOffset; rfl
                      simp only [h0Off, h0Idx, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h0
                      rw [← hFn, ← h0]; rfl
                    exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hDec.1),
                      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hDec.2) i hi)⟩
    | scalarSet w b fld =>
        simp only [RuntimeOp.constructorAccess] at hFn
        unfold rmutScalarSetFn at hFn; simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
        cases hB : rmutScalarBytes fld with
        | none => simp [hB] at hFn
        | some sz =>
            simp only [hB] at hFn
            cases hOff : rmutCheckedOffset (ConstructorField.scalarOffset w b) with
            | error _ => rw [hOff] at hFn; cases hFn
            | ok off =>
                rw [hOff] at hFn; dsimp only at hFn
                cases hWW : rmutCheckedOffset w with
                | error _ => rw [hWW] at hFn; cases hFn
                | ok ww =>
                    rw [hWW] at hFn; dsimp only at hFn
                    cases hRW : rmutCheckedOffset (b + sz) with
                    | error _ => rw [hRW] at hFn; cases hFn
                    | ok rw_ =>
                        rw [hRW] at hFn; dsimp only at hFn
                        cases hSt : rmutScalarStore fld off with
                        | error _ => rw [hSt] at hFn; cases hFn
                        | ok st =>
                            rw [hSt] at hFn; simp only [Except.ok.injEq] at hFn
                            have hNorm : ∃ ref : Function, rmutScalarSetFn 0 0 0 fld = .ok ref ∧
                                normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                                ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                              have hStep : (match rmutScalarSetFn 0 0 0 fld with | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true →
                                  ∃ ref : Function, rmutScalarSetFn 0 0 0 fld = .ok ref ∧
                                    normRemapInstrs id fn.body = normRemapInstrs id ref.body ∧
                                    ref.body.all noGlobalAccessBool = true ∧ ref.body.all noRuntimeOpBool = true := by
                                intro hD; cases h0 : rmutScalarSetFn 0 0 0 fld with
                                | error _ => rw [h0] at hD; cases hD
                                | ok ref =>
                                    rw [h0] at hD; rw [Bool.and_eq_true] at hD; refine ⟨ref, rfl, ?_, hD.1, hD.2⟩
                                    unfold rmutScalarSetFn at h0
                                    have h0Off : rmutCheckedOffset (ConstructorField.scalarOffset 0 0) = .ok (UInt32.ofNat 32) := by
                                      unfold rmutCheckedOffset ConstructorField.scalarOffset; rfl
                                    have h0W : rmutCheckedOffset 0 = .ok (UInt32.ofNat 0) := by
                                      unfold rmutCheckedOffset; rfl
                                    have h0R : rmutCheckedOffset (0 + sz) = .ok (UInt32.ofNat sz) := by
                                      cases fld <;> simp [rmutScalarBytes] at hB <;> subst hB <;> rfl
                                    simp only [hB, h0Off, h0W, h0R, Bind.bind, Except.bind, pure, Except.pure] at h0
                                    cases fld <;> simp [rmutScalarBytes] at hB <;>
                                      (unfold rmutScalarStore at hSt h0; simp [pure, Except.pure, Bind.bind, Except.bind] at hSt h0; subst hSt; rw [← hFn, ← h0]; rfl)
                              cases fld <;> simp [rmutScalarBytes] at hB <;> exact hStep (by decide +kernel)
                            obtain ⟨ref, _, hN, hG, hR⟩ := hNorm
                            exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hG),
                              fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hR) i hi)⟩
    | _ => simp [RuntimeOp.constructorAccess] at hFn
  · cases hFn

theorem noCacheGlobal_and_noRt_rmut_tagSetter (c ord tag : Nat) (fn : Function)
    (hFn : ResidentMutation.tagSetterFunction ord (.setTag tag) = .ok fn) :
    NoCacheGlobalAccessInInstrs c fn.body ∧ ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
  unfold ResidentMutation.tagSetterFunction at hFn
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hFn
  split at hFn
  · split at hFn
    · cases hFn
    · simp only [Except.ok.injEq] at hFn
      have hDec : (match ResidentMutation.tagSetterFunction 0 (.setTag 0) with
          | .ok r => r.body.all noGlobalAccessBool && r.body.all noRuntimeOpBool | .error _ => false) = true := by decide +kernel
      cases h0 : ResidentMutation.tagSetterFunction 0 (.setTag 0) with
      | error _ => rw [h0] at hDec; cases hDec
      | ok ref =>
          rw [h0] at hDec; rw [Bool.and_eq_true] at hDec
          have hN : normRemapInstrs id fn.body = normRemapInstrs id ref.body := by
            unfold ResidentMutation.tagSetterFunction at h0
            have hNotGe0 : ¬ (0 ≥ UInt32.size) := by decide
            simp only [RuntimeOp.abiWellFormed, hNotGe0, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at h0
            subst hFn; subst h0; rfl
          exact ⟨noCacheGlobal_of_noGlobalAccess c _ (noGlobalAccess_of_normRemap_eq id _ _ hN hDec.1),
            fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (noRuntimeOp_of_normRemap_eq id _ _ hN hDec.2) i hi)⟩
  · cases hFn

/-- Stage 9 → 10: `.setters`. -/
theorem plan1_step_setters_checked
    (m pm9 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (eligible : Eligible m)
    (hSt9 : Plan1State m pm9 9) :
    ∃ pm10,
      rlApplyStep false .setters pm9 = .ok pm10 ∧
      Plan1State m pm10 10 := by
  unfold rlApplyStep rlTransform ResidentMutation.internalizeSetters
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hMem9 : pm9.memory = some ResidentRuntime.residentMemory := hSt9.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm9.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem9]; decide
  let ops := pm9.runtimeOperations.filter ResidentMutation.isSetter
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm9.runtimeOperations _ (plan1State_rtOpsNodup hSt9)
  let buildFn : RuntimeOp × Nat → Except ResidentMutation.LinkError rmutBinding := fun (operation, ordinal) => do
    let name := ResidentMutation.setterName ordinal
    if pm9.imports.any (·.declaration? == some name) ||
        pm9.functions.any (·.name == name) || pm9.exports.contains name then
      throw (.reservedDeclaration name)
    return rmutBindingMk operation name (← ResidentMutation.setterFunction ordinal operation)
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rmutBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentMutation.setterName p.2 ∧
          ResidentMutation.setterFunction p.2 p.1 = .ok fn ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_ne_inc hSt9 op hOpIn.1
        (by intro hEq; subst hEq; simp [ResidentMutation.isSetter, RuntimeOp.constructorAccess] at hOpIn)
      have hC := eligible op (Array.mem_toList_iff.mp hInM)
      have h0Ok : (ResidentMutation.setterFunction 0 op).isOk = true := by
        cases op <;> simp [ResidentMutation.isSetter, RuntimeOp.constructorAccess] at hOpIn <;> exact hC
      obtain ⟨fn, hFn, hFNm, hFSig⟩ := setterFunction_ordinal_inv ord op h0Ok
      have hFr := plan1State_name_fresh hSt9 hVal hSrcZero (ResidentMutation.setterName ord)
        (by rw [coreFamilyOfName_setter ord]; omega)
      refine ⟨rmutBindingMk op (ResidentMutation.setterName ord) fn, ?_, rfl, rfl, hFn, hFNm, hFSig⟩
      dsimp only [buildFn]; rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])
  let bindings : Array rmutBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rmutBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentMutation.setterName i ∧
          ResidentMutation.setterFunction i ops[i] = .ok fn ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_setter_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rmutBindingMk op _ _ => op) (match b with | rmutBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rmutBindingMk op _ _ => op)
    (fun b => match b with | rmutBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rmutRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  let baseFns := pm9.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr names) }
  let added := bindings.map fun b => match b with | rmutBindingMk _ _ fn => fn
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
    exact noCacheGlobal_and_noRt_rmut_setter m.cacheGlobalCount i ops[i] f hP.2.2.1
  have hRtEq : Fir.Wasm.collectRuntimeOps (baseFns ++ added) = pm9.runtimeOperations.filter (fun op => (names.get? op).isNone) :=
    collectRuntimeOps_plan1_after_map hSt9 names.get? (rmutRewriteInstr names) hMapRW added (fun af haf => (hAddNoRt af haf).2)
  have hExtEmp : pm9.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt9.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm)
    pm9.exports hSt9.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rmutBindingMk _ nm _ => nm)) pm9.exports =
      (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm9.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt10 := pm9.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm10 : Fir.Wasm.Module := {
    pm9 with
    imports := rt10.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rmutBindingMk _ nm _ => nm)) pm9.exports
    runtimeOperations := rt10 }
  have hIntOk : rmutInternalizeBindings bindings pm9 = .ok pm10 := by
    have hRun : ∃ out, rmutInternalizeBindings bindings pm9 = .ok out ∧ out = pm10 := by
      unfold rmutInternalizeBindings
      have hNamesEq10 : ∀ (g : Std.HashMap RuntimeOp Name → rmutBinding → Std.HashMap RuntimeOp Name),
          (∀ acc o n f, g acc (rmutBindingMk o n f) = acc.insert o n) →
          bindings.foldl g (Std.HashMap.emptyWithCapacity bindings.size) = names := by
        intro g hg; dsimp only [names]; congr 1; funext acc b; rcases b with ⟨o, n, f⟩; exact hg acc o n f
      rw [hNamesEq10 _ (fun _ _ _ _ => rfl)]
      simp only [Bind.bind]
      apply exists_except_forIn_bind (P := fun pre fns => fns = baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray)
      · simp [baseFns]
      · intro pre b suf fns hEq hP
        subst hP
        have hbIn : b ∈ bindings.toList := by rw [hEq]; simp
        obtain ⟨i, hi, hBEq⟩ := List.mem_iff_getElem.mp hbIn
        have hPi := hBIdx i (by rw [← hBsSz]; simpa using hi) hi
        simp only [Array.getElem_toList] at hBEq
        rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hPi hBEq; subst hBEq
        have hNotAny : (baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray).any (·.name == n) = false := by
          rw [← Array.any_toList, Array.toList_append, List.any_append, Bool.or_eq_false_iff]
          constructor
          · cases hA : baseFns.toList.any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                rw [show baseFns.toList = pm9.functions.toList.map (fun g => { g with body := g.body.map (rmutRewriteInstr names) }) from Array.toList_map] at hfn
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
                have hFr := plan1State_name_fresh hSt9 hVal hSrcZero n (by rw [hPi.2.1, coreFamilyOfName_setter i]; omega)
                have hT : pm9.functions.any (·.name == n) = true := by rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, hEqN⟩
                rw [hT] at hFr; cases hFr.2.1
          · cases hA : (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hfn
                have hNdEq := hNmNd; rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hNdEq
                have hMemPre : b0 ∈ bindings.toList := by rw [hEq]; exact List.mem_append_left _ hb0
                obtain ⟨j, hj, hJEq⟩ := List.mem_iff_getElem.mp hMemPre
                have hPj := hBIdx j (by rw [← hBsSz]; simpa using hj) hj
                simp only [Array.getElem_toList] at hJEq
                rcases hBj : bindings[j] with ⟨oj, nj, fj⟩; rw [hBj] at hPj hJEq; subst hJEq
                have hNmEq : nj = n := by rw [← hPj.2.2.2.1]; exact beq_iff_eq.mp hEqN
                exact absurd (hNmEq ▸ List.mem_map.mpr ⟨rmutBindingMk oj nj fj, hb0, rfl⟩)
                  (fun hM => hNdEq.2.2 n hM n List.mem_cons_self rfl)
        refine ⟨(baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray).push f,
          by simp only [hNotAny, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure],
          by apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc]⟩
      · intro res hRes
        have hResEq : res = baseFns ++ added := by rw [hRes]; congr 1; apply Array.toList_inj.mp; simp [added]
        rw [hResEq]
        exact ⟨pm10, by simp [pm10, rt10, hRtEq, hExtEmp, pure, Except.pure], rfl⟩
    obtain ⟨out, hOut, rfl⟩ := hRun; exact hOut
  refine ⟨pm10, ?_, ?_⟩
  · rw [hMemEq]; simp only [↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, hFn, _⟩ := hP
      have hFr := plan1State_name_fresh hSt9 hVal hSrcZero (ResidentMutation.setterName i)
        (by rw [coreFamilyOfName_setter i]; omega)
      rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    rw [hIntOk]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hEq : (added.map (·.name)).toList = bindings.toList.map (fun b => match b with | rmutBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      rw [hEq]; exact hNmNd
    exact plan1State_step_runtimeMap hVal hNoExt hSt9 (by omega) (by omega) (fun h => by omega) names.get?
      (rmutRewriteInstr names) hMapRW added rfl hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
        exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_setter i], hNoC,
          fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩; rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun h => by omega)
      (fun _ _ => hNamesSpec.2 (.inc 1 true) (by simp [ops, Array.toList_filter, ResidentMutation.isSetter, RuntimeOp.constructorAccess]))
      rfl
      (fun op hOpM => by
        by_cases hK9 : plan1Keep 9 op = true
        · have hIn9 : op ∈ pm9.runtimeOperations.toList := by
            rw [hSt9.rtOpsEq, mem_plan1RtOps_iff]; exact Or.inl ⟨hOpM, hK9⟩
          cases hSet : ResidentMutation.isSetter op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn9, hSet⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK9, hG]; simp [plan1Keep, hSet]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hSet]
              rw [hK9, hNamesSpec.2 op hNot]; simp only [plan1Keep, hSet] at hK9 ⊢; simpa [plan1Keep] using hK9
        · have hK9F : plan1Keep 9 op = false := Bool.eq_false_iff.mpr hK9
          rw [hK9F, Bool.false_and]
          have hStep10 : plan1Keep 10 op = (plan1Keep 9 op && !ResidentMutation.isSetter op) := by
            simp only [plan1Keep, Nat.reduceLeDiff, ↓reduceIte, Bool.and_true]
          rw [hStep10, hK9F, Bool.false_and])
      rfl (by simp only [pm10, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm10, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm10], fun _ h => by simp at h⟩
      ⟨Or.inr hMem9, fun _ => hMem9⟩
      (fun res _ _ _ hMemR _ af haf => by
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        exact validateFunction_setter res i ops[i] f (hMemR (by simp [pm10, hMem9])) hP.2.2.1)
      (fun h => by omega) (fun h => by omega)

/-- Stage 12 → 13: `.tagSetters`. -/
theorem plan1_step_tagSetters_checked
    (m pm12 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (eligible : Eligible m)
    (hSt12 : Plan1State m pm12 12) :
    ∃ pm13,
      rlApplyStep false .tagSetters pm12 = .ok pm13 ∧
      Plan1State m pm13 13 := by
  unfold rlApplyStep rlTransform ResidentMutation.internalizeTagSetters
  simp only [Bool.false_eq_true, ↓reduceIte, Except.mapError, Except.bind, pure, Except.pure]
  have hMem12 : pm12.memory = some ResidentRuntime.residentMemory := hSt12.memoryShape.2.2.2 (by omega)
  have hMemEq : (pm12.memory == some ResidentRuntime.residentMemory) = true := by rw [hMem12]; decide
  let ops := pm12.runtimeOperations.filter ResidentMutation.isTagSetter
  have hOpsNd : ops.toList.Nodup := runtimeOps_filter_nodup pm12.runtimeOperations _ (plan1State_rtOpsNodup hSt12)
  let buildFn : RuntimeOp × Nat → Except ResidentMutation.LinkError rmutBinding := fun (operation, ordinal) => do
    let name := ResidentMutation.tagSetterName ordinal
    if pm12.imports.any (·.declaration? == some name) ||
        pm12.functions.any (·.name == name) || pm12.exports.contains name then
      throw (.reservedDeclaration name)
    return rmutBindingMk operation name (← ResidentMutation.tagSetterFunction ordinal operation)
  obtain ⟨bsList, hMapML, hBsLen, hBsIdx⟩ := list_mapM_ok_of_forall buildFn
    (fun p b => match b with
      | rmutBindingMk op0 nm fn =>
          op0 = p.1 ∧ nm = ResidentMutation.tagSetterName p.2 ∧
          (∃ tag, p.1 = .setTag tag ∧ ResidentMutation.tagSetterFunction p.2 (.setTag tag) = .ok fn) ∧
          fn.name = nm ∧ fn.signature = p.1.signature)
    ops.toList.zipIdx (fun p hp => by
      rcases p with ⟨op, ord⟩
      have hOpIn : op ∈ ops.toList := mem_fst_of_mem_zipIdx hp
      simp only [ops, Array.toList_filter, List.mem_filter] at hOpIn
      have hInM := plan1State_rtOpsSub_of_noExtra hSt12 (plan1ExtraInc_false_of_ge11 m (by omega)) op hOpIn.1
      have hC := eligible op (Array.mem_toList_iff.mp hInM)
      cases op with
      | setTag tag =>
          have hTagLt : tag < UInt32.size := hC
          have hTagNotGe : ¬ tag ≥ UInt32.size := by omega
          have hFnOk : ∃ fn, ResidentMutation.tagSetterFunction ord (.setTag tag) = .ok fn ∧
              fn.name = ResidentMutation.tagSetterName ord ∧ fn.signature = (RuntimeOp.setTag tag).signature := by
            unfold ResidentMutation.tagSetterFunction
            simp only [RuntimeOp.abiWellFormed, hTagNotGe, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
            exact ⟨_, rfl, rfl, by simp [Function.signature, RuntimeOp.signature]⟩
          obtain ⟨fn, hFn, hFNm, hFSig⟩ := hFnOk
          have hFr := plan1State_name_fresh hSt12 hVal hSrcZero (ResidentMutation.tagSetterName ord)
            (by rw [coreFamilyOfName_tagSetter ord]; omega)
          refine ⟨rmutBindingMk (.setTag tag) (ResidentMutation.tagSetterName ord) fn, ?_, rfl, rfl, ⟨tag, rfl, hFn⟩, hFNm, hFSig⟩
          dsimp only [buildFn]; rw [hFr.1, hFr.2.1, hFr.2.2]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure]
      | _ => simp [ResidentMutation.isTagSetter] at hOpIn)
  let bindings : Array rmutBinding := bsList.toArray
  have hMapMArr : ops.toList.zipIdx.toArray.mapM buildFn = .ok bindings := by
    rw [Array.mapM_eq_mapM_toList]; simp only [List.toList_toArray, hMapML]; rfl
  have hBsSz : bindings.size = ops.size := by simp [bindings, hBsLen]
  have hBIdx : ∀ (i : Nat) (h1 : i < ops.size) (h2 : i < bindings.size),
      match bindings[i] with
      | rmutBindingMk op0 nm fn =>
          op0 = ops[i] ∧ nm = ResidentMutation.tagSetterName i ∧
          (∃ tag, ops[i] = .setTag tag ∧ ResidentMutation.tagSetterFunction i (.setTag tag) = .ok fn) ∧
          fn.name = nm ∧ fn.signature = ops[i].signature := by
    intro i h1 h2
    have hZLen : i < ops.toList.zipIdx.length := by simpa using h1
    have hP := hBsIdx i hZLen (by simpa [bindings] using h2)
    have hAtZ : ops.toList.zipIdx[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
    rw [hAtZ] at hP; simpa [bindings] using hP
  have hNmNd : (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm).Nodup := by
    rw [list_nodup_iff_getElem_inj]
    intro i j hi hj hEq
    have h1 : i < ops.size := by simp at hi; omega
    have h2 : j < ops.size := by simp at hj; omega
    simp only [List.getElem_map, Array.getElem_toList] at hEq
    have hPi := hBIdx i h1 (by omega); have hPj := hBIdx j h2 (by omega)
    rcases hiB : bindings[i] with ⟨oi, ni, fi⟩; rcases hjB : bindings[j] with ⟨oj, nj, fj⟩
    rw [hiB] at hPi hEq; rw [hjB] at hPj hEq
    rw [hPi.2.1, hPj.2.1] at hEq
    exact mkSimple_prefix_ord_inj "fir_set_tag_" i j hEq
  let names := bindings.foldl (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun m b => m.insert (match b with | rmutBindingMk op _ _ => op) (match b with | rmutBindingMk _ nm _ => nm)
  have hNamesSpec := plan1_step_zipIdx_names_spec ops bindings
    (fun b => match b with | rmutBindingMk op _ _ => op)
    (fun b => match b with | rmutBindingMk _ nm _ => nm)
    hBsSz (fun i h1 h2 => by have hP := hBIdx i h1 h2; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.1) hOpsNd
  have hMapRW : IsRuntimeCallMap names.get? (rmutRewriteInstr names) :=
    instruction_mapCalls_isRuntimeCallMap names.get?
  let baseFns := pm12.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr names) }
  let added := bindings.map fun b => match b with | rmutBindingMk _ _ fn => fn
  have hAddNoRt : ∀ af ∈ added.toList, NoCacheGlobalAccessInInstrs m.cacheGlobalCount af.body ∧ ∀ i ∈ af.body, NoRuntimeOpInstr i := by
    intro af haf; rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
    obtain ⟨tag, _, hFn⟩ := hP.2.2.1
    exact noCacheGlobal_and_noRt_rmut_tagSetter m.cacheGlobalCount i tag f hFn
  have hRtEq : Fir.Wasm.collectRuntimeOps (baseFns ++ added) = pm12.runtimeOperations.filter (fun op => (names.get? op).isNone) :=
    collectRuntimeOps_plan1_after_map hSt12 names.get? (rmutRewriteInstr names) hMapRW added (fun af haf => (hAddNoRt af haf).2)
  have hExtEmp : pm12.imports.filter (·.operation?.isNone) = #[] := by
    rw [hSt12.importsEq]; exact runtimeImports_filter_none _
  have hExpProps := foldl_addUnique_props (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm)
    pm12.exports hSt12.exportsOk.1
  have hExpEq : bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rmutBindingMk _ nm _ => nm)) pm12.exports =
      (bindings.toList.map fun b => match b with | rmutBindingMk _ nm _ => nm).foldl Fir.Wasm.addUnique pm12.exports := by
    rw [← Array.foldl_toList, List.foldl_map]
  let rt13 := pm12.runtimeOperations.filter (fun op => (names.get? op).isNone)
  let pm13 : Fir.Wasm.Module := {
    pm12 with
    imports := rt13.mapIdx runtimeImport
    functions := baseFns ++ added
    exports := bindings.foldl (fun exports b => Fir.Wasm.addUnique exports (match b with | rmutBindingMk _ nm _ => nm)) pm12.exports
    runtimeOperations := rt13 }
  have hIntOk : rmutInternalizeBindings bindings pm12 = .ok pm13 := by
    have hRun : ∃ out, rmutInternalizeBindings bindings pm12 = .ok out ∧ out = pm13 := by
      unfold rmutInternalizeBindings
      have hNamesEq13 : ∀ (g : Std.HashMap RuntimeOp Name → rmutBinding → Std.HashMap RuntimeOp Name),
          (∀ acc o n f, g acc (rmutBindingMk o n f) = acc.insert o n) →
          bindings.foldl g (Std.HashMap.emptyWithCapacity bindings.size) = names := by
        intro g hg; dsimp only [names]; congr 1; funext acc b; rcases b with ⟨o, n, f⟩; exact hg acc o n f
      rw [hNamesEq13 _ (fun _ _ _ _ => rfl)]
      simp only [Bind.bind]
      apply exists_except_forIn_bind (P := fun pre fns => fns = baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray)
      · simp [baseFns]
      · intro pre b suf fns hEq hP
        subst hP
        have hbIn : b ∈ bindings.toList := by rw [hEq]; simp
        obtain ⟨i, hi, hBEq⟩ := List.mem_iff_getElem.mp hbIn
        have hPi := hBIdx i (by rw [← hBsSz]; simpa using hi) hi
        simp only [Array.getElem_toList] at hBEq
        rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hPi hBEq; subst hBEq
        have hNotAny : (baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray).any (·.name == n) = false := by
          rw [← Array.any_toList, Array.toList_append, List.any_append, Bool.or_eq_false_iff]
          constructor
          · cases hA : baseFns.toList.any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                rw [show baseFns.toList = pm12.functions.toList.map (fun g => { g with body := g.body.map (rmutRewriteInstr names) }) from Array.toList_map] at hfn
                obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
                have hFr := plan1State_name_fresh hSt12 hVal hSrcZero n (by rw [hPi.2.1, coreFamilyOfName_tagSetter i]; omega)
                have hT : pm12.functions.any (·.name == n) = true := by rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, hEqN⟩
                rw [hT] at hFr; cases hFr.2.1
          · cases hA : (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).any (·.name == n) with
            | false => rfl
            | true =>
                obtain ⟨fn, hfn, hEqN⟩ := List.any_eq_true.mp hA
                obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hfn
                have hNdEq := hNmNd; rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hNdEq
                have hMemPre : b0 ∈ bindings.toList := by rw [hEq]; exact List.mem_append_left _ hb0
                obtain ⟨j, hj, hJEq⟩ := List.mem_iff_getElem.mp hMemPre
                have hPj := hBIdx j (by rw [← hBsSz]; simpa using hj) hj
                simp only [Array.getElem_toList] at hJEq
                rcases hBj : bindings[j] with ⟨oj, nj, fj⟩; rw [hBj] at hPj hJEq; subst hJEq
                have hNmEq : nj = n := by rw [← hPj.2.2.2.1]; exact beq_iff_eq.mp hEqN
                exact absurd (hNmEq ▸ List.mem_map.mpr ⟨rmutBindingMk oj nj fj, hb0, rfl⟩)
                  (fun hM => hNdEq.2.2 n hM n List.mem_cons_self rfl)
        refine ⟨(baseFns ++ (pre.map fun b => match b with | rmutBindingMk _ _ fn => fn).toArray).push f,
          by simp only [hNotAny, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure],
          by apply Array.toList_inj.mp; simp [Array.toList_push, List.append_assoc]⟩
      · intro res hRes
        have hResEq : res = baseFns ++ added := by rw [hRes]; congr 1; apply Array.toList_inj.mp; simp [added]
        rw [hResEq]
        exact ⟨pm13, by simp [pm13, rt13, hRtEq, hExtEmp, pure, Except.pure], rfl⟩
    obtain ⟨out, hOut, rfl⟩ := hRun; exact hOut
  refine ⟨pm13, ?_, ?_⟩
  · rw [hMemEq]; simp only [↓reduceIte]
    rw [array_mapM_eq_ok_of_forall ops.toList.zipIdx.toArray bindings _ (by simp [hBsSz]) (fun i h1 h2 => by
      have h1' : i < ops.size := by simpa using h1
      have hAt : ops.toList.zipIdx.toArray[i] = (ops[i], i) := by simp [List.getElem_zipIdx]
      rw [hAt]; dsimp only
      have hP := hBIdx i h1' h2; rcases hB : bindings[i] with ⟨o, n, f⟩; rw [hB] at hP
      obtain ⟨rfl, rfl, ⟨tag, hTagEq, hFn⟩, _⟩ := hP
      have hFr := plan1State_name_fresh hSt12 hVal hSrcZero (ResidentMutation.tagSetterName i)
        (by rw [coreFamilyOfName_tagSetter i]; omega)
      rw [hFr.1, hFr.2.1, hFr.2.2, hTagEq]; simp [hFn, Bind.bind, Except.bind, pure, Except.pure])]
    simp only [Bind.bind, Except.bind]
    rw [hIntOk]
  · have hAddNd : (added.map (·.name)).toList.Nodup := by
      have hEq : (added.map (·.name)).toList = bindings.toList.map (fun b => match b with | rmutBindingMk _ nm _ => nm) := by
        rw [Array.toList_map, Array.toList_map, List.map_map]
        apply List.map_congr_left; intro b hb
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢; exact hP.2.2.2.1
      rw [hEq]; exact hNmNd
    exact plan1State_step_runtimeMap hVal hNoExt hSt12 (by omega) (by omega) (fun h => by omega) names.get?
      (rmutRewriteInstr names) hMapRW added rfl hAddNd
      (fun af haf => by
        have ⟨hNoC, hNoRt⟩ := hAddNoRt af haf
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP hNoC hNoRt ⊢
        exact ⟨by rw [hP.2.2.2.1, hP.2.1, coreFamilyOfName_tagSetter i], hNoC,
          fun op ⟨x, hx, hX⟩ => absurd hX (noRuntimeOp_not_hasRuntimeOp x (hNoRt x hx) op)⟩)
      (fun op nm hL _ => by
        by_cases hInO : op ∈ ops.toList
        · obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
          have h1 : i < ops.size := hi; have h2 : i < bindings.size := by rw [hBsSz]; exact hi
          have hG := hNamesSpec.1 i h1 h2; rw [show ops[i] = op from hEqO] at hG
          have hP := hBIdx i h1 h2; rcases hB : bindings[i] with ⟨o0, n0, f0⟩; rw [hB] at hG hP
          have hNmEq : n0 = nm := Option.some.inj (hG.symm.trans hL); subst hNmEq
          refine ⟨f0, ?_, hP.2.2.2.1, by rw [← hEqO]; exact hP.2.2.2.2⟩
          rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList h2, by rw [hB]⟩
        · rw [hNamesSpec.2 op hInO] at hL; cases hL)
      (fun _ h => by omega) (fun _ h => by omega) rfl
      (fun op hOpM => by
        by_cases hK12 : plan1Keep 12 op = true
        · have hIn12 : op ∈ pm12.runtimeOperations.toList := by
            rw [hSt12.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_ge11 m (by omega)), Array.toList_filter, List.mem_filter]; exact ⟨hOpM, hK12⟩
          cases hTS : ResidentMutation.isTagSetter op with
          | true =>
              have hInO : op ∈ ops.toList := by simp only [ops, Array.toList_filter, List.mem_filter]; exact ⟨hIn12, hTS⟩
              obtain ⟨i, hi, hEqO⟩ := List.mem_iff_getElem.mp hInO
              have hG := hNamesSpec.1 i hi (by rw [hBsSz]; exact hi); rw [show ops[i] = op from hEqO] at hG
              rw [hK12, hG]; simp [plan1Keep, hTS]
          | false =>
              have hNot : op ∉ ops.toList := by simp [ops, Array.toList_filter, hTS]
              rw [hK12, hNamesSpec.2 op hNot]; simp only [plan1Keep, hTS] at hK12 ⊢; simpa [plan1Keep] using hK12
        · have hK12F : plan1Keep 12 op = false := Bool.eq_false_iff.mpr hK12
          rw [hK12F, Bool.false_and]
          have hStep13 : plan1Keep 13 op = (plan1Keep 12 op && !ResidentMutation.isTagSetter op) := by
            simp only [plan1Keep, Nat.reduceLeDiff, ↓reduceIte, Bool.and_true]
          rw [hStep13, hK12F, Bool.false_and])
      rfl (by simp only [pm13, hExpEq]; exact hExpProps.1)
      (fun e he => by
        simp only [pm13, hExpEq] at he
        rcases (hExpProps.2 e).mp he with hOld | hNew
        · exact Or.inl hOld
        · right; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hNew
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hB : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hB] at hP ⊢
          rw [Array.toList_map]
          exact List.mem_map.mpr ⟨f, by rw [Array.toList_map]; exact List.mem_map.mpr ⟨bindings[i], Array.getElem_mem_toList hi, by rw [hB]⟩, hP.2.2.2.1⟩)
      rfl rfl rfl rfl ⟨#[], by simp [pm13], fun _ h => by simp at h⟩
      ⟨Or.inr hMem12, fun _ => hMem12⟩
      (fun res _ _ _ hMemR _ af haf => by
        rw [Array.toList_map] at haf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp haf
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        have hP := hBIdx i (by rw [← hBsSz]; simpa using hi) hi; rcases hBi : bindings[i] with ⟨o, n, f⟩; simp only [Array.getElem_toList, hBi] at hP ⊢
        obtain ⟨tag, _, hFn⟩ := hP.2.2.1
        exact validateFunction_tagSetter res i tag f (hMemR (by simp [pm13, hMem12])) hFn)
      (fun h => by omega) (fun h => by omega)

theorem plan1_step_setters
    (m pm9 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt9 : Plan1State m pm9 9) :
    ∃ pm10,
      rlApplyStep false .setters pm9 = .ok pm10 ∧
      Plan1State m pm10 10 :=
  plan1_step_setters_checked m pm9 hVal hNoExt hSrcZero hCore.eligible hSt9

theorem plan1_step_tagSetters
    (m pm12 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hCore : CoreLinkableModule m)
    (hSt12 : Plan1State m pm12 12) :
    ∃ pm13,
      rlApplyStep false .tagSetters pm12 = .ok pm13 ∧
      Plan1State m pm13 13 :=
  plan1_step_tagSetters_checked m pm12 hVal hNoExt hSrcZero hCore.eligible hSt12

end Fir.Compiler.LinkCoverageGeneral
