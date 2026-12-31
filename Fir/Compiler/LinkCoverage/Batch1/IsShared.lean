import Fir.Compiler.LinkCoverage.Batch1.RuntimeMap
import Fir.Compiler.LinkCoverage.Batch1.AfterMap

/-! The linking steps for sharing and object tags. -/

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

/-- Stage 1 → 2: `.isShared` (run iff `.isShared ∈ m.runtimeOperations`). -/
theorem plan1_step_isShared
    (m pm1 : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hSrcZero : ∀ fn ∈ m.functions.toList, coreFamilyOfName fn.name = 0)
    (hSt1 : Plan1State m pm1 1) :
    ∃ pm2,
      rlApplySteps false (if m.runtimeOperations.contains .isShared then [.isShared] else []) pm1 = .ok pm2 ∧
      Plan1State m pm2 2 := by
  by_cases hIS : m.runtimeOperations.contains .isShared = true
  · simp only [hIS, ↓reduceIte, rlApplySteps, rlApplyStep, rlTransform, Except.mapError,
      Bind.bind, Except.bind, pure, Except.pure, ResidentRuntime.internalizeIsShared,
      rrInternalizeOp, rrValidateInput, rrValidateOutput]
    have hISInM : RuntimeOp.isShared ∈ m.runtimeOperations.toList :=
      (array_contains_iff_mem m.runtimeOperations .isShared).mp hIS
    have hISIn1 : RuntimeOp.isShared ∈ pm1.runtimeOperations.toList := by
      rw [hSt1.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)), Array.toList_filter, List.mem_filter]
      exact ⟨hISInM, by decide⟩
    have hISCont : pm1.runtimeOperations.contains .isShared = true :=
      (array_contains_iff_mem pm1.runtimeOperations .isShared).mpr hISIn1
    have hFresh := plan1State_name_fresh hSt1 hVal hSrcZero ResidentRuntime.isSharedName
      (by rw [coreFamilyOfName_isShared]; omega)
    let lookup : RuntimeOp → Option Name := fun op =>
      if op == .isShared then some ResidentRuntime.isSharedName else none
    let fMap := rrRewriteRuntimeInstr .isShared ResidentRuntime.isSharedName
    have hfMap : IsRuntimeCallMap lookup fMap :=
      instruction_mapCalls_isRuntimeCallMap lookup
    have hFindNone : (pm1.functions.map (rrRewriteRuntimeFn .isShared ResidentRuntime.isSharedName)).find?
        (·.name == ResidentRuntime.isSharedName) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro fn hfn hEq
      rw [Array.toList_map] at hfn
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfn
      have hT : pm1.functions.any (·.name == ResidentRuntime.isSharedName) = true := by
        rw [← Array.any_toList, List.any_eq_true]; exact ⟨g, hg, by simpa [rrRewriteRuntimeFn] using hEq⟩
      rw [hT] at hFresh; exact absurd hFresh.2.1 (by decide)
    have hISNoRt : ∀ i ∈ ResidentRuntime.isSharedFunction.body, NoRuntimeOpInstr i :=
      fun i hi => noRuntimeOp_of_bool i (List.all_eq_true.mp (by decide +kernel) i hi)
    let fns2 := (pm1.functions.map (rrRewriteRuntimeFn .isShared ResidentRuntime.isSharedName)).push ResidentRuntime.isSharedFunction
    have hFns2Eq : fns2 = (pm1.functions.map fun fn => { fn with body := fn.body.map fMap }) ++ #[ResidentRuntime.isSharedFunction] := by
      apply Array.toList_inj.mp; simp [fns2, fMap, rrRewriteRuntimeFn]
    have hRt2Eq : Fir.Wasm.collectRuntimeOps fns2 = pm1.runtimeOperations.filter (fun op => (lookup op).isNone) := by
      rw [hFns2Eq]
      exact collectRuntimeOps_plan1_after_map hSt1 lookup fMap hfMap #[ResidentRuntime.isSharedFunction]
        (fun af haf => by simp only [List.mem_singleton] at haf; subst haf; exact hISNoRt)
    have hExtEmp : pm1.imports.filter (·.operation?.isNone) = #[] := by
      rw [hSt1.importsEq]; exact runtimeImports_filter_none _
    let rt2 := pm1.runtimeOperations.filter (fun op => (lookup op).isNone)
    let pm2 : Fir.Wasm.Module := {
      pm1 with
      imports := rt2.mapIdx runtimeImport
      functions := fns2
      exports := Fir.Wasm.addUnique pm1.exports ResidentRuntime.isSharedName
      runtimeOperations := rt2
      memory := some ResidentRuntime.residentMemory }
    refine ⟨pm2, ?_, ?_⟩
    · unfold rrInternalizeOpUnchecked
      simp only [hISCont, Bool.false_eq_true, ↓reduceIte, hFresh.1,
        Bind.bind, Except.bind]
      rcases hSt1.memoryShape.1 with hMemN | hMemR
      · simp only [hMemN, pure, Except.pure, hFindNone]
        simp [pm2, fns2, rt2, hRt2Eq, hExtEmp]
      · have hRefl : (ResidentRuntime.residentMemory == ResidentRuntime.residentMemory) = true := by decide
        simp only [hMemR, hRefl, ↓reduceIte, pure, Except.pure, hFindNone]
        simp [pm2, fns2, rt2, hRt2Eq, hExtEmp]
    · exact plan1State_step_runtimeMap hVal hNoExt hSt1 (by omega) (by omega) (fun _ => by omega) lookup fMap hfMap
        #[ResidentRuntime.isSharedFunction] hFns2Eq (by simp)
        (fun af haf => by
          simp only [List.mem_singleton] at haf; subst haf
          exact ⟨by rw [show ResidentRuntime.isSharedFunction.name = ResidentRuntime.isSharedName from rfl, coreFamilyOfName_isShared],
            noCacheGlobal_of_noGlobalAccess _ _ (by decide +kernel),
            fun op ⟨i, hi, hI⟩ => absurd hI (noRuntimeOp_not_hasRuntimeOp i (hISNoRt i hi) op)⟩)
        (fun op nm hL _ => by
          dsimp only [lookup] at hL
          cases hE : (op == .isShared) with
          | false => simp [hE] at hL
          | true =>
              simp only [hE, ↓reduceIte, Option.some.injEq] at hL
              have hOpEq := beq_iff_eq.mp hE; subst hOpEq; subst hL
              exact ⟨ResidentRuntime.isSharedFunction, by simp, rfl, by simp [ResidentRuntime.isSharedFunction, Function.signature, RuntimeOp.signature]⟩)
        (fun h => by omega) (fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h) rfl
        (fun op _ => by simp only [plan1Keep, lookup]; cases hE : (op == .isShared) <;> simp [hE, bne])
        rfl
        (firstDuplicateIndexed?_none_of_nodup_poly _ (addUnique_nodup _ _ (firstDuplicateIndexed?_none_nodup _ hSt1.exportsOk.1)))
        (fun e he => by
          rw [show pm2.exports = Fir.Wasm.addUnique pm1.exports ResidentRuntime.isSharedName from rfl, addUnique_mem_iff] at he
          rcases he with hO | rfl
          · exact Or.inl hO
          · exact Or.inr (by simp [ResidentRuntime.isSharedFunction]))
        rfl rfl rfl rfl ⟨#[], by simp [pm2], fun _ h => by simp at h⟩
        ⟨Or.inr rfl, fun h => by omega⟩
        (fun res _ _ _ hMemR _ af haf => by
          simp only [List.mem_singleton] at haf; subst haf
          exact validateFunction_isShared res (hMemR rfl))
        (fun _ h => by omega) (fun h => by omega)
  · simp only [hIS, Bool.false_eq_true, ↓reduceIte, rlApplySteps, pure, Except.pure]
    refine ⟨pm1, rfl, {
      hSt1 with
      newFnsMeta := fun nf hnf =>
        let ⟨h1, h2, h3, h4⟩ := hSt1.newFnsMeta nf hnf
        ⟨h1, by omega, h3, fun op hHas => let ⟨hA, _, hC⟩ := h4 op hHas; ⟨hA, by omega, hC⟩⟩
      rtOpsEq := by
        rw [hSt1.rtOpsEq, plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega)),
            plan1RtOps_of_noExtra m (plan1ExtraInc_false_of_lt6 m (by omega))]
        apply Array.toList_inj.mp; rw [Array.toList_filter, Array.toList_filter]
        have hGo : ∀ (l : List RuntimeOp), (∀ op ∈ l, op ≠ .isShared) →
            l.filter (plan1Keep 1) = l.filter (plan1Keep 2) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a tl ih =>
              intro hNe
              have hNeA : (a != .isShared) = true := by simp [bne, hNe a List.mem_cons_self]
              simp only [List.filter_cons, plan1Keep, hNeA]
              simp [ih (fun y hy => hNe y (List.mem_cons_of_mem _ hy))]
        exact hGo m.runtimeOperations.toList (fun op hOp hEq => by
          subst hEq; exact hIS ((array_contains_iff_mem m.runtimeOperations .isShared).mpr hOp))
      hasIncInNewFns := fun h => by rw [plan1ExtraInc_false_of_lt6 m (by omega)] at h; cases h
      memoryShape := ⟨hSt1.memoryShape.1, hSt1.memoryShape.2.1, hSt1.memoryShape.2.2.1, fun h => by omega⟩
      allocatorPresent := fun h => by omega
      closureGlobalsPresent := fun h => by omega
    }⟩

/-- Stage 2 → 2: `.getObjTagNatAvailable` is a no-op on closed modules (zero external imports). -/
theorem plan1_step_getObjTagNat
    {m pm : Fir.Wasm.Module} {stage : Nat} (hSt : Plan1State m pm stage) :
    rlApplyStep false .getObjTagNatAvailable pm = .ok pm := by
  unfold rlApplyStep rlTransform ResidentRuntime.internalizeGetObjTagNat rrValidateInput
  have hEmpty : pm.imports.filter (·.declaration? == some ResidentRuntime.getObjTagNatDeclaration) = #[] := by
    rw [hSt.importsEq]
    apply Array.toList_inj.mp; rw [Array.toList_filter]
    have hGo : ∀ (xs : List Fir.Wasm.Import), (∀ x ∈ xs, x.declaration? = none) →
        xs.filter (·.declaration? == some ResidentRuntime.getObjTagNatDeclaration) = [] := by
      intro xs; induction xs with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hAll; rw [List.filter_cons, hAll hd List.mem_cons_self]
          exact ih (fun y hy => hAll y (List.mem_cons_of_mem _ hy))
    exact hGo _ (fun imp hImp => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hImp; simp [runtimeImport, Import.declaration?])
  simp [hEmpty, Except.mapError, Bind.bind, Except.bind, pure, Except.pure]

end Fir.Compiler.LinkCoverageGeneral
