import FirTalos.HostedValidate.Code
import FirTalos.HostedValidate.Apply

namespace FirTalos.HostedValidate

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.CachedExport
open FirTalos FirTalos.HostedSteps

open private bind_success from FirTalos.HostedEntry
open private forIn_list_cons forIn_list_congr forIn_list_except_ok_iff
  checkInstrImmediates step2_body_eq_checkInstrImmediates
  checkBranchDepth_of_function
  from FirTalos.HostedProtocolRoutedAdapt
open private validateModuleShapeWithIndex firstDuplicateIndexed? firstDuplicateIndexed?_none_nodup
  declarationNames_nodup validator_bind_ok shape_throw
  checkUnaryPhysical checkBinaryPhysical checkLoadPhysical checkStorePhysical
  from Fir.Wasm.Validate
open private checkInstructions_unindexed_eq_indexed from FirTalos.TailCallRefinementSim
open private AssignmentFlow AssignmentFlow.fallthrough AssignmentFlow.needsInitialization
  parameterAssignments zeroValue localInitializations localsNeedingInitialization
  restartInstructions freshLoopLabel rewriteInstructions rewriteInstruction
  containsDirectSelfTailCall functionBodyFallsThrough analyzeInstructions analyzeInstruction
  from Fir.Wasm.Emit.TailCall
open private routeOne from Fir.Wasm.Emit.CachedExport
open private hostedLookupExport_exists_of_sourceFunction from FirTalos.HostedBackend

open private physOfImpure fvarId_beq_eq list_lookup_cons_self list_lookup_cons_ne checkedDeclarationParamKind_phys effectiveDeclarationResultKind?_of_nonvoid list_filterMapM_mem_source array_mapM_ok_iff lower_functions_and_imports addDeclarationParams_kinds checkedDeclarationParameterKinds_of_addDeclarationParams binderNamesUnique_nodup from FirTalos.HostedValidate.StackLaws
open private strictFlow_of_compileCode from FirTalos.HostedValidate.Code

private theorem findLocalKind?_reverse_eq_of_nodup {xs : LocalKinds} {x : FVarId}
    (hNd : (xs.map fun r => r.1.name).Nodup) :
    findLocalKind? xs.reverse x = findLocalKind? xs x := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨y, ky⟩
      simp only [List.map_cons, List.nodup_cons] at hNd
      have hApp : ∀ (a b : LocalKinds),
          findLocalKind? (a ++ b) x = (findLocalKind? a x).orElse (fun _ => findLocalKind? b x) := by
        intro a b; induction a with
        | nil => rfl
        | cons r rs ihA =>
            rcases r with ⟨z, kz⟩
            simp only [List.cons_append, findLocalKind?]
            cases hEq : (z.name == x.name) <;> simp [ihA, Option.orElse]
      rw [List.reverse_cons, hApp, ih hNd.2]
      by_cases hEq : y.name = x.name
      · have hNotIn : findLocalKind? tl x = none := by
          have hAux : ∀ (ls : LocalKinds), x.name ∉ ls.map (fun r => r.1.name) → findLocalKind? ls x = none := by
            intro ls; induction ls with
            | nil => intro _; rfl
            | cons r rs ihL =>
                intro hM; simp only [List.map_cons, List.mem_cons, not_or] at hM
                have hNe : (r.1.name == x.name) = false := beq_eq_false_iff_ne.mpr (Ne.symm hM.1)
                simp [findLocalKind?, hNe, ihL hM.2]
          exact hAux tl (hEq ▸ hNd.1)
        simp [findLocalKind?, hEq, hNotIn, Option.orElse]
      · cases hT : findLocalKind? tl x with
        | none =>
            have hNe : (y.name == x.name) = false := beq_eq_false_iff_ne.mpr hEq
            simp [findLocalKind?, hNe, hT, Option.orElse]
        | some kt =>
            have hNe : (y.name == x.name) = false := beq_eq_false_iff_ne.mpr hEq
            simp [findLocalKind?, hNe, hT, Option.orElse]

private theorem findLocalKind?_append_of_disj {a b : LocalKinds} {x : FVarId} :
    findLocalKind? (a ++ b) x =
      match findLocalKind? a x with
      | some k => some k
      | none => findLocalKind? b x := by
  induction a with
  | nil => rfl
  | cons r rs ih =>
      rcases r with ⟨z, kz⟩
      simp only [List.cons_append, findLocalKind?]
      cases hEq : (z.name == x.name) <;> simp [ih]

private theorem findLocalKind?_none_of_not_mem_names {xs : LocalKinds} {x : FVarId}
    (h : x.name ∉ xs.map fun r => r.1.name) : findLocalKind? xs x = none := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hNe : (r.1.name == x.name) = false := beq_eq_false_iff_ne.mpr (Ne.symm h.1)
      simp [findLocalKind?, hNe, ih h.2]

private theorem strictFlow_empty_of_lower {mod : Spec.Module} {raw : Fir.Wasm.Module}
    (checked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lower mod.program = .ok raw)
    (hVal : Fir.Wasm.validateModule raw = .ok ()) :
    ∀ fn ∈ raw.functions.toList, StrictFlow raw fn [] [] fn.body [] := by
  have hWF := Spec.checkModule_sound checked
  intro fn hFnMem
  cases Fir.Compiler.Coverage.lower_success_function_source hLower
      (Array.mem_toList_iff.mp hFnMem) with
    | inr generated =>
        obtain ⟨n, hFnEq, fresh⟩ := generated
        subst fn
        exact strictFlow_applyFunction (n := n + 1) checked hLower hVal (by omega) hFnMem fresh
    | inl source =>
        obtain ⟨d, hDMem, hLowerD⟩ := source
        cases hValD : d.value with
        | extern _ =>
            unfold lowerDeclWithClosureCandidates at hLowerD
            rw [hValD] at hLowerD; cases hLowerD
        | code body =>
            obtain ⟨paramLocals, collected, refined, fnBody, results,
              hAddP, hColl, hRef, hCompBody, hResSel, hFnName, hFnParams, hFnRes, hFnLocals, hFnBody⟩ :=
              Fir.Compiler.Coverage.lowerDecl_code_success_fields hValD hLowerD
            have hTyped := hWF.typed.declarations d hDMem
            obtain ⟨resTy, g0, hOT, hAddG0, hSpecBody⟩ := hTyped
            rw [hValD] at hSpecBody
            have hHygD := Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique
              (Array.all_eq_true_iff_forall_mem.mp hWF.typed.hygiene d hDMem)
            have hHygApp : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
                (Fir.LeanIR.ImpureHygiene.paramIds d.params ++ Fir.LeanIR.ImpureHygiene.codeBinders body) := by
              simpa [Fir.LeanIR.ImpureHygiene.declBinders, hValD] using hHygD
            have hHygSplit := List.pairwise_append.mp hHygApp
            have hParamNd : (d.params.toList.map fun p => p.fvarId.name).Nodup :=
              by simpa [ImpureHygiene.paramIds, List.map_map, Function.comp_def] using binderNamesUnique_nodup hHygSplit.1
            obtain ⟨paramKinds, hPKinds⟩ := checkedDeclarationParameterKinds_of_addDeclarationParams hAddP
            have ⟨hMapSnd, hMapFst⟩ := addDeclarationParams_kinds hParamNd hAddP hPKinds
            -- Unpack collectLocals and refineNamedCallLocalKinds
            unfold collectLocals at hColl
            obtain ⟨ins, hIns, hCollEq⟩ := bind_success hColl
            simp only [pure, Except.pure, Except.ok.injEq] at hCollEq; subst collected
            unfold refineNamedCallLocalKinds at hRef
            obtain ⟨upd, hUpd, hRefEq⟩ := bind_success hRef
            simp only [pure, Except.pure, Except.ok.injEq] at hRefEq; subst refined
            -- Local name uniqueness for paramLocals.reverse and refined.reverse
            have hParamLocNd : (paramLocals.reverse.map fun r => r.1.name).Nodup := by
              have hNames : paramLocals.reverse.map (fun r => r.1.name) = d.params.toList.map (fun p => p.fvarId.name) := by
                have := congrArg (List.map FVarId.name) hMapFst
                simpa [List.map_map, Function.comp_def] using this
              rw [hNames]; exact hParamNd
            have hRefNd : ((applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] ins) upd).map fun r => r.1.name).Nodup := by
              rw [applyEffectiveLocalKindUpdates_names]
              exact applyLocalKindInsertions_names_nodup [] ins List.nodup_nil
            -- Every binder in codeBinders body is absent from paramLocals.reverse
            have hBodyNotInParam : ∀ x ∈ Fir.LeanIR.ImpureHygiene.codeBinders body,
                findLocalKind? paramLocals.reverse x = none := by
              intro x hx
              apply findLocalKind?_none_of_not_mem_names
              have hNames : paramLocals.reverse.map (fun r => r.1.name) = d.params.toList.map (fun p => p.fvarId.name) := by
                have := congrArg (List.map FVarId.name) hMapFst
                simpa [List.map_map, Function.comp_def] using this
              rw [hNames]
              intro hIn
              obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hIn
              exact hHygSplit.2.2 p.fvarId (List.mem_map.mpr ⟨p, hp, rfl⟩) x hx hEq
            have hCtxLoc : paramLocals.reverse ++ (applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] ins) upd).reverse =
                fn.params.toList ++ fn.locals.toList := by
              simp [hFnParams, hFnLocals]
            -- hUpdM: every (x, k) ∈ upd has findLocalKind? = some k
            have hUpdM : ∀ x k, (x, k) ∈ upd →
                findLocalKind? (paramLocals.reverse ++
                  (applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] ins) upd).reverse) x = some k := by
              intro x k hx
              have hInB : x ∈ Fir.LeanIR.ImpureHygiene.codeBinders body :=
                ((collectEffectiveLocalKindUpdates_names_sublist mod.program body ins upd hIns hUpd).trans
                  (collectLocalKindInsertions_names_sublist body ins hIns)).mem
                  (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
              rw [findLocalKind?_append_of_disj, hBodyNotInParam x hInB, findLocalKind?_reverse_eq_of_nodup hRefNd]
              exact findLocalKind?_of_collected_effective_mem mod.program body [] ins upd hIns hUpd
                hHygSplit.2.1 x k hx
            -- hInsJpM: every (x, k) ∈ ins avoiding upd has findLocalKind? = some k
            have hInsJpM : ∀ x k, (x, k) ∈ ins → (∀ u ∈ upd, u.1.name ≠ x.name) →
                findLocalKind? (paramLocals.reverse ++
                  (applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] ins) upd).reverse) x = some k := by
              intro x k hx hAv
              have hInB : x ∈ Fir.LeanIR.ImpureHygiene.codeBinders body :=
                (collectLocalKindInsertions_names_sublist body ins hIns).mem
                  (List.mem_map.mpr ⟨(x, k), hx, rfl⟩)
              rw [findLocalKind?_append_of_disj, hBodyNotInParam x hInB, findLocalKind?_reverse_eq_of_nodup hRefNd,
                findLocalKind?_applyEffectiveLocalKindUpdates_of_avoids _ upd x hAv]
              have hRawUniq : (ins.map Prod.fst).Pairwise fun l r => l.name ≠ r.name :=
                List.Pairwise.sublist (collectLocalKindInsertions_names_sublist body ins hIns) hHygSplit.2.1
              exact findLocalKind?_applyLocalKindInsertions_of_mem [] ins x k hRawUniq hx
            -- g0 fields
            unfold Spec.Check.Context.addParams at hAddG0
            obtain ⟨g0Vars, hG0Fold, hG0Eq⟩ := bind_success hAddG0
            simp only [pure, Except.pure, Except.ok.injEq] at hG0Eq; subst g0
            -- hVars for g0
            have hVars0 : ∀ x tx, g0Vars.lookup x = some tx →
                ∃ kx, findLocalKind? (paramLocals.reverse ++
                  (applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] ins) upd).reverse) x = some kx ∧
                  abiKind kx = physOfImpure tx := by
              have hFoldL : d.params.toList.foldlM (fun vs p => do
                  return (p.fvarId, ← Spec.Check.classify p.type) :: vs) [] = .ok g0Vars := by
                simpa [Array.foldlM_toList] using hG0Fold
              have hStepV : ∀ (ps : List (LCNF.Param .impure)) (ks : List AbiKind)
                  (vs vs' : List (FVarId × ImpureType)),
                  ps.mapM (checkedDeclarationParamKind mod.program d) = .ok ks →
                  ps.foldlM (fun acc p => do return (p.fvarId, ← Spec.Check.classify p.type) :: acc) vs = .ok vs' →
                  (∀ x tx, vs.lookup x = some tx → ∃ kx, findLocalKind? paramLocals.reverse x = some kx ∧
                    abiKind kx = physOfImpure tx) →
                  (∀ (p : LCNF.Param .impure) k, (p.fvarId, k) ∈ (ps.map (·.fvarId)).zip ks →
                    findLocalKind? paramLocals.reverse p.fvarId = some k) →
                  ∀ x tx, vs'.lookup x = some tx →
                    ∃ kx, findLocalKind? paramLocals.reverse x = some kx ∧ abiKind kx = physOfImpure tx := by
                intro ps
                induction ps with
                | nil =>
                    intro ks vs vs' _ hF hAcc _
                    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
                    subst vs'; exact hAcc
                | cons p prest ih =>
                    intro ks vs vs' hKM hF hAcc hInP
                    rw [List.mapM_cons] at hKM
                    obtain ⟨kp, hKP, hKM1⟩ := bind_success hKM
                    obtain ⟨ks', hKs', hKMEq⟩ := bind_success hKM1
                    simp only [pure, Except.pure, Except.ok.injEq] at hKMEq; subst ks
                    rw [List.foldlM_cons] at hF
                    obtain ⟨mid, hMid, hF'⟩ := bind_success hF
                    cases hTP : ImpureType.ofExpr? p.type with
                    | none => simp [Spec.Check.classify, hTP, bind, Except.bind] at hMid
                    | some tp =>
                        simp only [Spec.Check.classify, hTP, bind, Except.bind, pure, Except.pure,
                          Except.ok.injEq] at hMid; subst mid
                        refine ih ks' ((p.fvarId, tp) :: vs) vs' hKs' hF' ?_ ?_
                        · intro x tx hL
                          cases hEq : (p.fvarId == x) with
                          | true =>
                              have hPX : p.fvarId = x := fvarId_beq_eq hEq; subst hPX
                              rw [list_lookup_cons_self] at hL; cases hL
                              have hFP := hInP p kp (by simp)
                              exact ⟨kp, hFP, checkedDeclarationParamKind_phys hTP hKP⟩
                          | false =>
                              rw [list_lookup_cons_ne hEq] at hL
                              exact hAcc x tx hL
                        · intro q kq hq
                          exact hInP q kq (by simp [hq])
              have hMapL : d.params.toList.mapM (checkedDeclarationParamKind mod.program d) =
                  .ok paramKinds.toList := array_mapM_ok_iff.mp hPKinds
              have hPRZip : paramLocals.reverse = (d.params.toList.map (·.fvarId)).zip paramKinds.toList := by
                rw [← hMapFst, ← hMapSnd]
                simpa only [List.unzip_eq_map] using (List.zip_unzip paramLocals.reverse).symm
              have hInP : ∀ (p : LCNF.Param .impure) k, (p.fvarId, k) ∈ (d.params.toList.map (·.fvarId)).zip paramKinds.toList →
                  findLocalKind? paramLocals.reverse p.fvarId = some k := by
                intro p k hMem
                rw [hPRZip] at hParamLocNd ⊢
                have hAux : ∀ (xs : LocalKinds) (x : FVarId) (k : AbiKind),
                    (xs.map fun r => r.1.name).Nodup → (x, k) ∈ xs → findLocalKind? xs x = some k := by
                  intro xs x k hNd hM
                  induction xs with
                  | nil => cases hM
                  | cons r rs ih =>
                      simp only [List.map_cons, List.nodup_cons] at hNd
                      rcases List.mem_cons.mp hM with rfl | hTl
                      · simp [findLocalKind?]
                      · have hNe : r.1.name ≠ x.name := fun hEq =>
                          hNd.1 (hEq ▸ List.mem_map.mpr ⟨(x, k), hTl, rfl⟩)
                        have hB : (r.1.name == x.name) = false := beq_eq_false_iff_ne.mpr hNe
                        simp [findLocalKind?, hB, ih hNd.2 hTl]
                exact hAux _ p.fvarId k hParamLocNd hMem
              intro x tx hL
              obtain ⟨kx, hFX, hKPhys⟩ := hStepV d.params.toList paramKinds.toList [] g0Vars hMapL hFoldL
                (by intro _ _ h; cases h) hInP x tx hL
              refine ⟨kx, ?_, hKPhys⟩
              rw [findLocalKind?_append_of_disj, hFX]
            -- hRes for g0
            have hRes0 : (resTy = .void → fn.results = #[]) ∧
                (resTy ≠ .void → ∃ r, fn.results = #[r] ∧ abiKind r = physOfImpure resTy) := by
              constructor
              · intro hV; subst hV
                have hEffNone : effectiveDeclarationResultKind? d = none := by
                  unfold effectiveDeclarationResultKind?
                  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type .void hOT]
                  rfl
                rw [hEffNone] at hResSel
                have hRK : resultKinds d.type = .ok #[] := by
                  unfold resultKinds
                  rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type .void hOT]
                  rfl
                rw [hFnRes, Except.ok.inj (hResSel.symm.trans hRK)]
              · intro hNV
                obtain ⟨r, hEff, hRPhys⟩ := effectiveDeclarationResultKind?_of_nonvoid hOT hNV
                rw [hEff] at hResSel
                exact ⟨r, hFnRes.trans hResSel, hRPhys⟩
            -- Get checkInstructions from validateModule raw
            have hApps := FirTalos.HostedValidate.generated_of_called hLower hFnMem
              ⟨d, hDMem, hFnName.symm⟩
            have hValFn := validateFunction_ok_of_validateModule raw fn hVal hFnMem
            obtain ⟨flow, hChk⟩ := checkInstructions_ok_of_validateFunction raw fn hValFn
            rw [hFnBody]
            exact strictFlow_of_compileCode hWF hLower hVal body
              rfl rfl rfl hCtxLoc rfl hRes0 hVars0
              (by intro _ _ h; cases h) (by intro _ _ _ h; cases h)
              hIns hUpd hUpdM hInsJpM hHygSplit.2.1 (by intro _ _ _ h; cases h)
              hSpecBody hCompBody (hFnBody ▸ hChk) (hFnBody ▸ hApps)

/-- Every function emitted by `Fir.Wasm.lower` on a `Spec.checkModule`-checked
module satisfies `StrictBody`. -/
theorem strictBody_of_lower {mod : Spec.Module} {raw : Fir.Wasm.Module}
    (checked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lower mod.program = .ok raw)
    (hVal : Fir.Wasm.validateModule raw = .ok ()) :
    ∀ fn ∈ raw.functions.toList, StrictBody raw fn :=
  fun fn hFn => ⟨[], strictFlow_empty_of_lower checked hLower hVal fn hFn⟩

end FirTalos.HostedValidate
