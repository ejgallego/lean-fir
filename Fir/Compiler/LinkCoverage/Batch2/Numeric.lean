import Fir.Compiler.LinkCoverage.Batch2.Operations

/-! The linking steps for numbers. -/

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

theorem plan2_step_numeric_bigNumeric
    (pm1 : Fir.Wasm.Module) (skeletons3 sbFns : Array Function) (probe1 : Function)
    (hFns : pm1.functions = skeletons3 ++ #[probe1] ++ sbFns)
    (hSkelEmpty : ∀ f ∈ skeletons3.toList, f.body = [])
    (hProbeLocs : probe1.locals = #[])
    (hProbeNo16 : ∀ c ∈ functionCalls probe1 [], coreFamilyOfName c ≠ 16)
    (hSbId : ∀ f ∈ sbFns.toList, rcsRewriteFn rbnIntRew f = .ok f ∧ rbnRewriteFn f = f)
    (hMem : pm1.memory = some ResidentRuntime.residentMemory)
    (hNoExt : pm1.imports.filter (·.operation?.isNone) = #[])
    (hFamFns : ∀ f ∈ pm1.functions.toList, coreFamilyOfName f.name ≤ 15)
    (hFamExps : ∀ e ∈ pm1.exports.toList, coreFamilyOfName e ≤ 15)
    (hHasAlloc : pm1.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hHasOom : pm1.functions.any (·.name == ResidentAllocator.oomTrapName) = true)
    (hHasDec : pm1.functions.any (·.name == ResidentRelease.decrementOnceName) = true) :
    ∃ pm2 pm3 : Fir.Wasm.Module,
      rlApplyStep false .numericAvailable pm1 = .ok pm2 ∧
      rlApplyStep false .bigNumeric pm2 = .ok pm3 ∧
      pm3.functions = skeletons3 ++ #[probe1] ++ sbFns ++ plan2BigHelpers ∧
      pm3.runtimeOperations = pm1.runtimeOperations ∧
      pm3.imports = pm1.imports ∧
      pm3.memory = some ResidentRuntime.residentMemory ∧
      pm3.globals = pm1.globals ∧
      pm3.initializers = pm1.initializers ∧
      pm3.closureDispatch = pm1.closureDispatch ∧
      pm3.closureDescriptors = pm1.closureDescriptors ∧
      pm3.dataSegments = pm1.dataSegments ∧
      pm3.exports = ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique
        (ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique pm1.exports) ∧
      (∀ e ∈ pm1.exports.toList, e ∈ pm3.exports.toList) ∧
      (∀ e ∈ pm3.exports.toList, coreFamilyOfName e ≤ 17) := by
  have hImpNoDecl : ∀ imp ∈ pm1.imports.toList, imp.declaration? = none := by
    intro imp himp
    cases hK : imp.key with
    | runtime _ => simp [Import.declaration?, hK]
    | external d =>
        have hIn : imp ∈ (pm1.imports.filter (·.operation?.isNone)).toList := by
          rw [Array.toList_filter, List.mem_filter]; exact ⟨himp, by simp [Import.operation?, hK]⟩
        rw [hNoExt] at hIn; cases hIn
  have hImpAnyFalse : ∀ nm, pm1.imports.any (·.declaration? == some nm) = false := fun nm => by
    cases hA : pm1.imports.any (·.declaration? == some nm) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        rw [hImpNoDecl pm1.imports[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))] at hEq; cases hEq
  have hForInOk : ∀ {α ε : Type} (xs : Array α) (f : α → Except ε (ForInStep PUnit)),
      (∀ x ∈ xs.toList, f x = pure (ForInStep.yield PUnit.unit)) →
      ForIn.forIn (m := Except ε) xs PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
    intro α ε xs f hf
    rw [← Array.forIn_toList]
    have go : ∀ (ls : List α), (∀ x ∈ ls, f x = pure (ForInStep.yield PUnit.unit)) →
        ForIn.forIn (m := Except ε) ls PUnit.unit (fun x _ => f x) = .ok PUnit.unit := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hL; rw [List.forIn_cons, hL hd List.mem_cons_self]
          exact ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    exact go xs.toList hf
  have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := by decide
  -- Step 2: `.numericAvailable`
  have hRnumFam : ∀ nm ∈ lcRnumHelperNamesLit, coreFamilyOfName nm = 16 := by
    have hAll : (lcRnumHelperNamesLit.all fun nm => coreFamilyOfName nm == 16) = true := by decide +kernel
    intro nm hnm; exact beq_iff_eq.mp (List.all_eq_true.mp hAll nm hnm)
  have hRbnFam : ∀ nm ∈ lcRbnHelperNamesLit, coreFamilyOfName nm = 17 := by
    have hAll : (lcRbnHelperNamesLit.all fun nm => coreFamilyOfName nm == 17) = true := by decide +kernel
    intro nm hnm; exact beq_iff_eq.mp (List.all_eq_true.mp hAll nm hnm)
  have hRnumNotIn1 : ∀ nm ∈ ResidentNumeric.helperNames.toList,
      pm1.imports.any (·.declaration? == some nm) = false ∧
      pm1.functions.any (·.name == nm) = false ∧
      pm1.exports.contains nm = false := by
    intro nm hnm
    have hLit : nm ∈ lcRnumHelperNamesLit := by
      rw [← lcRnumHelperNamesEqLit]; exact hnm
    have h16 := hRnumFam nm hLit
    refine ⟨hImpAnyFalse nm, ?_, ?_⟩
    · cases hA : pm1.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have h15 := hFamFns pm1.functions[i] (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
          rw [beq_iff_eq.mp hEq, h16] at h15; omega
    · cases hC : pm1.exports.contains nm with
      | false => rfl
      | true =>
          have h15 := hFamExps nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
          rw [h16] at h15; omega
  have hMapRnumId : pm1.functions.map (rnumRewriteFn #[]) = pm1.functions := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map]; unfold rnumRewriteFn
    have hB : pm1.functions[i].body.map (rnumRewriteInstr #[]) = pm1.functions[i].body := by
      unfold rnumRewriteInstr
      have hId : ∀ (xs : List Instruction),
          xs.map (Instruction.mapCalls (fun n => if (#[] : Array Name).contains n then ResidentNumeric.externalName n else n) (fun _ => none)) = xs := by
        intro xs; induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
        | _ sz ih =>
            subst hSz; cases xs with
            | nil => rfl
            | cons hd tl =>
                rw [List.map_cons, ih (sizeOf tl) (by simp +arith) tl rfl]; congr 1
                cases hd with
                | call t => cases t <;> simp [Instruction.mapCalls]
                | block _ b | loop _ b => simp only [Instruction.mapCalls]; congr 1; exact ih (sizeOf b) (by simp +arith) b rfl
                | ifElse t e =>
                    simp only [Instruction.mapCalls]; congr 1
                    · exact ih (sizeOf t) (by simp +arith) t rfl
                    · exact ih (sizeOf e) (by simp +arith) e rfl
                | _ => simp [Instruction.mapCalls]
      exact hId _
    rw [hB]
  let exps2 := ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique pm1.exports
  let pm2 : Fir.Wasm.Module := {
    pm1 with
    functions := pm1.functions ++ rnumAllFns
    exports := exps2 }
  have hStep2 : rlApplyStep false .numericAvailable pm1 = .ok pm2 := by
    unfold rlApplyStep rlTransform ResidentNumeric.internalizeAvailable
    have hFiltPres : ResidentNumeric.externalDeclarations.filter (fun d => pm1.imports.any (·.declaration? == some d)) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro d _; simp [hImpAnyFalse d]
    have hImpKeep : ∀ (p : Fir.Wasm.Import → Bool), (∀ imp, p imp = true) → pm1.imports.filter p = pm1.imports :=
      fun p hp => Array.filter_eq_self.mpr fun imp _ => hp imp
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hHasDec, hMem, hMemBeq,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hForInOk ResidentNumeric.helperNames _ (fun nm hnm => by
      obtain ⟨h1, h2, h3⟩ := hRnumNotIn1 nm hnm
      simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    dsimp only
    rw [hFiltPres]
    rw [hForInOk (#[] : Array Name) _ (fun _ h => by cases h)]
    simp only [hMapRnumId, Bind.bind, Except.bind, pure, Except.pure]
    rw [hImpKeep _ (fun imp => by cases imp.declaration? <;> simp)]
    simp only [Except.mapError, pm2, exps2, rnumAllFns]
    rw [← hMem, Array.append_assoc]
  -- Step 3: `.bigNumeric`
  have hPm2Fns : pm2.functions = skeletons3 ++ #[probe1] ++ sbFns ++ rnumAllFns := by
    simp [pm2, hFns]
  have hHasIn2 : ∀ nm, pm1.functions.any (·.name == nm) = true → pm2.functions.any (·.name == nm) = true := by
    intro nm hA
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
    exact Array.any_eq_true.mpr ⟨i, by simp [pm2]; omega, by simp [pm2, Array.getElem_append_left hi, hEq]⟩
  have hBigFacts := plan2BigHelpers_facts
  have hHasRnumIn2 : ∀ nm ∈ ResidentNumeric.helperNames.toList, pm2.functions.any (·.name == nm) = true := by
    intro nm hnm
    have hLit : nm ∈ lcRnumHelperNamesLit := by rw [← lcRnumHelperNamesEqLit]; exact hnm
    have hA := List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.1 nm hLit
    obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
    refine Array.any_eq_true.mpr ⟨pm1.functions.size + i, by simp [pm2, rnumAllFns_eq_lit]; omega, ?_⟩
    simp only [pm2, rnumAllFns_eq_lit, Array.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, hEq]
  have hFamExp2 : ∀ e ∈ pm2.exports.toList, coreFamilyOfName e ≤ 16 := by
    have hGo : ∀ (xs : List Name) (acc : Array Name),
        (∀ x ∈ acc.toList, coreFamilyOfName x ≤ 16) →
        (∀ x ∈ xs, coreFamilyOfName x ≤ 16) →
        ∀ x ∈ (xs.foldl Fir.Wasm.addUnique acc).toList, coreFamilyOfName x ≤ 16 := by
      intro xs; induction xs with
      | nil => intro acc hA _ x hx; exact hA x hx
      | cons a tl ih =>
          intro acc hA hX x hx
          apply ih _ _ (fun y hy => hX y (List.mem_cons_of_mem _ hy)) x hx
          intro y hy; unfold Fir.Wasm.addUnique at hy; split at hy
          · exact hA y hy
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hA y hy
            · exact hX y List.mem_cons_self
    intro e he
    rw [show pm2.exports = ResidentNumeric.helperNames.toList.foldl Fir.Wasm.addUnique pm1.exports from by
      simp [pm2, exps2, ← Array.foldl_toList]] at he
    exact hGo ResidentNumeric.helperNames.toList pm1.exports
      (fun x hx => Nat.le_succ_of_le (hFamExps x hx))
      (fun x hx => by
        have hLit : x ∈ lcRnumHelperNamesLit := by rw [← lcRnumHelperNamesEqLit]; exact hx
        rw [hRnumFam x hLit]; exact Nat.le_refl _) e he
  have hRbnNotIn2 : ∀ nm ∈ ResidentBigNumeric.helperNames.toList,
      pm2.imports.any (·.declaration? == some nm) = false ∧
      pm2.functions.any (·.name == nm) = false ∧
      pm2.exports.contains nm = false := by
    intro nm hnm
    have hLit : nm ∈ lcRbnHelperNamesLit := by rw [← lcRbnHelperNamesEqLit]; exact hnm
    have h17 := hRbnFam nm hLit
    refine ⟨hImpAnyFalse nm, ?_, ?_⟩
    · cases hA : pm2.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : pm2.functions[i] ∈ (pm1.functions ++ rnumAllFns).toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
          simp only [Array.toList_append, List.mem_append] at hMem
          rcases hMem with hIn1 | hInR
          · have h15 := hFamFns pm2.functions[i] hIn1
            rw [beq_iff_eq.mp hEq, h17] at h15; omega
          · rw [rnumAllFns_eq_lit] at hInR
            have hNot := List.all_eq_true.mp hBigFacts.2.2.2.2.2.2.2.2.2.2 nm hLit
            obtain ⟨j, hj, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hInR)
            have hAny : rnumAllFnsLit.any (·.name == nm) = true :=
              Array.any_eq_true.mpr ⟨j, hj, by rw [hAt]; exact hEq⟩
            rw [hAny] at hNot; cases hNot
    · cases hC : pm2.exports.contains nm with
      | false => rfl
      | true =>
          have h16 := hFamExp2 nm (Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hC))
          rw [h17] at h16; omega
  -- `validateRewrites rbnIntRew pm2 = .ok ()`
  have hFindRnumIn2 : ∀ g ∈ rnumAllFnsLit.toList, pm2.functions.find? (·.name == g.name) = some g := by
    have hRnumNamesNd : (rnumAllFnsLit.toList.map Function.name).Nodup := of_decide_eq_true (by decide +kernel)
    have hRnumAllFam : ((rnumAllFnsLit.toList.map Function.name).all fun nm => coreFamilyOfName nm == 16) = true := by decide +kernel
    intro g hg
    obtain ⟨k, hk, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hg)
    have hG16 : coreFamilyOfName g.name = 16 :=
      beq_iff_eq.mp (List.all_eq_true.mp hRnumAllFam g.name (List.mem_map_of_mem hg))
    rw [← Array.find?_toList, List.find?_eq_some_iff_getElem]
    refine ⟨by simp, pm1.functions.size + k, by simp [pm2, rnumAllFns_eq_lit]; omega,
      by simp [pm2, rnumAllFns_eq_lit, Array.getElem_append_right (Nat.le_add_right _ _), hAt], fun j hj => ?_⟩
    simp only [pm2, rnumAllFns_eq_lit, Array.getElem_toList]
    by_cases hJ1 : j < pm1.functions.size
    · rw [Array.getElem_append_left hJ1]
      have h15 := hFamFns pm1.functions[j] (Array.mem_toList_iff.mpr (Array.getElem_mem hJ1))
      have hNe : pm1.functions[j].name ≠ g.name := fun hEq => by rw [hEq, hG16] at h15; omega
      simp [beq_false_of_ne hNe]
    · rw [Array.getElem_append_right (Nat.le_of_not_lt hJ1)]
      have hPw := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hRnumNamesNd)
      have hNe := hPw (j - pm1.functions.size) k (by simp; omega) (by simp; omega) (by omega)
      simp only [List.getElem_map, Array.getElem_toList] at hNe
      rw [hAt] at hNe; simp [beq_false_of_ne hNe]
  have hValRew2 : ResidentCallSite.validateRewrites rbnIntRew pm2 = .ok () :=
    validateRewrites_rbnIntRew_ok pm2 hNoExt hFindRnumIn2
  -- Rewriting `pm2.functions` under `rbnIntRew` and `rbnRewriteFn`
  have hPreRcsOk : pm1.functions.mapM (rcsRewriteFn rbnIntRew) = .ok pm1.functions := by
    have hPreOne : ∀ f ∈ pm1.functions.toList, rcsRewriteFn rbnIntRew f = .ok f := by
      intro f hf
      rw [hFns] at hf
      simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
      rcases hf with (hSk | rfl) | hSb
      · exact (rbn_rewrites_id_of_empty_body f (hSkelEmpty f hSk)).1
      · exact (rbn_rewrites_id_of_no_locals_no_fam16 f hProbeLocs hProbeNo16).1
      · exact (hSbId f hSb).1
    rw [Array.mapM_eq_mapM_toList]
    have go : ∀ (ls : List Function), (∀ f ∈ ls, rcsRewriteFn rbnIntRew f = .ok f) → ls.mapM (rcsRewriteFn rbnIntRew) = .ok ls := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro hL; simp only [List.mapM_cons, hL hd List.mem_cons_self,
            ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), Bind.bind, Except.bind, pure, Except.pure]
    rw [go pm1.functions.toList hPreOne]; rfl
  have hPreRbnId : pm1.functions.map rbnRewriteFn = pm1.functions := by
    apply Array.ext (by simp); intro i _ _
    simp only [Array.getElem_map]
    have hf : pm1.functions[i] ∈ (skeletons3 ++ #[probe1] ++ sbFns).toList := by
      rw [← hFns]; exact Array.mem_toList_iff.mpr (Array.getElem_mem _)
    simp only [Array.toList_append, List.toList_toArray, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hSk | hPr) | hSb
    · exact (rbn_rewrites_id_of_empty_body _ (hSkelEmpty _ hSk)).2
    · rw [hPr]; exact (rbn_rewrites_id_of_no_locals_no_fam16 probe1 hProbeLocs hProbeNo16).2
    · exact (hSbId _ hSb).2
  have hRewMod2 : ResidentCallSite.rewriteModuleFunctions rbnIntRew pm2 = .ok (pm1.functions ++ plan2NumRew) := by
    unfold ResidentCallSite.rewriteModuleFunctions
    rw [hValRew2]
    simp only [pm2, Bind.bind, Except.bind]
    rw [Array.mapM_eq_mapM_toList, Array.toList_append, List.mapM_append]
    have hL1 : pm1.functions.toList.mapM (rcsRewriteFn rbnIntRew) = .ok pm1.functions.toList := by
      have := hPreRcsOk; rw [Array.mapM_eq_mapM_toList] at this
      cases hM : pm1.functions.toList.mapM (rcsRewriteFn rbnIntRew) with
      | error _ => rw [hM] at this; cases this
      | ok res => rw [hM] at this; simp only [Functor.map, Except.map, Except.ok.injEq] at this; rw [← this]
    have hL2 : rnumAllFns.toList.mapM (rcsRewriteFn rbnIntRew) = .ok plan2NumRew.toList := by
      have := plan2NumRew_ok; rw [Array.mapM_eq_mapM_toList] at this
      cases hM : rnumAllFns.toList.mapM (rcsRewriteFn rbnIntRew) with
      | error _ => rw [hM] at this; cases this
      | ok res => rw [hM] at this; simp only [Functor.map, Except.map, Except.ok.injEq] at this; rw [← this]
    rw [hL1, hL2]; simp [Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  let exps3 := ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique pm2.exports
  let pm3 : Fir.Wasm.Module := {
    pm2 with
    functions := skeletons3 ++ #[probe1] ++ sbFns ++ plan2BigHelpers
    exports := exps3 }
  have hStep3 : rlApplyStep false .bigNumeric pm2 = .ok pm3 := by
    unfold rlApplyStep rlTransform ResidentBigNumeric.internalize
    have hMem2 : pm2.memory = some ResidentRuntime.residentMemory := hMem
    simp only [Bool.false_eq_true, ↓reduceIte, hMem2, hMemBeq,
      hHasIn2 _ hHasAlloc, hHasIn2 _ hHasOom, hHasIn2 _ hHasDec, Bool.and_self,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hForInOk ResidentNumeric.helperNames _ (fun nm hnm => by
      have hH := hHasRnumIn2 nm hnm
      simp only [hH, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    dsimp only
    rw [hForInOk ResidentBigNumeric.helperNames _ (fun nm hnm => by
      obtain ⟨h1, h2, h3⟩ := hRbnNotIn2 nm hnm
      simp only [h1, h2, h3, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    dsimp only
    rw [hRewMod2]
    simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
    rw [Array.map_append, hPreRbnId]
    have hBigEq : pm1.functions ++ plan2NumRew.map rbnRewriteFn ++
        ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions =
        skeletons3 ++ #[probe1] ++ sbFns ++ plan2BigHelpers := by
      rw [hFns, ← plan2BigHelpers_eq_actual]; simp [Array.append_assoc]
    rw [hBigEq]
    simp only [pm3, pm2, exps3]
    rw [← hMem]
  refine ⟨pm2, pm3, hStep2, hStep3, rfl, rfl, rfl, hMem, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro e he
    exact array_foldl_addUnique_mem_of_mem ResidentBigNumeric.helperNames id pm2.exports e
      (array_foldl_addUnique_mem_of_mem ResidentNumeric.helperNames id pm1.exports e he)
  · intro e he
    have hGo : ∀ (xs : List Name) (acc : Array Name),
        (∀ x ∈ acc.toList, coreFamilyOfName x ≤ 17) →
        (∀ x ∈ xs, coreFamilyOfName x ≤ 17) →
        ∀ x ∈ (xs.foldl Fir.Wasm.addUnique acc).toList, coreFamilyOfName x ≤ 17 := by
      intro xs; induction xs with
      | nil => intro acc hA _ x hx; exact hA x hx
      | cons a tl ih =>
          intro acc hA hX x hx
          apply ih _ _ (fun y hy => hX y (List.mem_cons_of_mem _ hy)) x hx
          intro y hy; unfold Fir.Wasm.addUnique at hy; split at hy
          · exact hA y hy
          · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | rfl
            · exact hA y hy
            · exact hX y List.mem_cons_self
    rw [show pm3.exports = ResidentBigNumeric.helperNames.toList.foldl Fir.Wasm.addUnique pm2.exports from by
      simp [pm3, exps3, ← Array.foldl_toList]] at he
    exact hGo ResidentBigNumeric.helperNames.toList pm2.exports
      (fun x hx => Nat.le_succ_of_le (hFamExp2 x hx))
      (fun x hx => by
        have hLit : x ∈ lcRbnHelperNamesLit := by rw [← lcRbnHelperNamesEqLit]; exact hx
        rw [hRbnFam x hLit]; exact Nat.le_refl _) e he

end Fir.Compiler.LinkCoverageGeneral
