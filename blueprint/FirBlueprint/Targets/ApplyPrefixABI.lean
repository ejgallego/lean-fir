import FirBlueprint.Targets.PapParameterKinds

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem compilePartialArgument_leanCompatible
    {context : Fir.Wasm.Context} {param : LCNF.Param .impure}
    {expected : AbiKind} {arg : LCNF.Arg .impure}
    {argument : List Fir.Wasm.Instruction} {actual : AbiKind}
    (h : compilePartialArgument context param expected arg = .ok (argument, actual)) :
    actual.leanCompatible expected = true := by
  unfold compilePartialArgument at h
  cases hArg : compileDeclarationArgument context param arg with
  | error _ =>
      simp [hArg, Bind.bind, Except.bind] at h
  | ok pair =>
      rcases pair with ⟨_, kind⟩
      rw [hArg] at h
      simp only [Bind.bind, Except.bind] at h
      by_cases hCompat : kind.leanCompatible expected = true
      · simp only [hCompat, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact hCompat
      · have hFalse : kind.leanCompatible expected = false :=
          Bool.eq_false_iff.mpr hCompat
        simp [hFalse, throw, throwThe, MonadExceptOf.throw] at h

private theorem partial_foldlM_list_inv
    (context : Fir.Wasm.Context)
    (rows : List ((LCNF.Param .impure × LCNF.Arg .impure) × AbiKind))
    (initCode : List Fir.Wasm.Instruction)
    (initKinds : Array AbiKind)
    {outCode : List Fir.Wasm.Instruction}
    {outKinds : Array AbiKind}
    (h : rows.foldlM
      (fun (acc : List Fir.Wasm.Instruction × Array AbiKind) pair => do
        let (argument, kind) ← compilePartialArgument context pair.1.1 pair.2 pair.1.2
        return (acc.1 ++ argument, acc.2.push kind))
      (initCode, initKinds) = .ok (outCode, outKinds)) :
    ∃ appended : List AbiKind,
      outKinds = initKinds ++ appended.toArray ∧
      appended.length = rows.length ∧
      (appended.zip (rows.map Prod.snd)).all (fun p => p.1.leanCompatible p.2) = true := by
  induction rows generalizing initCode initKinds with
  | nil =>
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact ⟨[], by simp, rfl, rfl⟩
  | cons row rest ih =>
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
      cases hStep : compilePartialArgument context row.1.1 row.2 row.1.2 with
      | error _ =>
          simp [hStep] at h
      | ok pair =>
          rcases pair with ⟨argument, kind⟩
          have hCompat := compilePartialArgument_leanCompatible hStep
          rw [hStep] at h
          simp only [pure, Except.pure] at h
          obtain ⟨appendedRest, hOut, hLen, hAll⟩ :=
            ih (initCode ++ argument) (initKinds.push kind) h
          refine ⟨kind :: appendedRest, ?_, ?_, ?_⟩
          · rw [hOut]
            exact Array.toList_inj.mp (by simp)
          · simp [hLen]
          · simp [List.zip_cons_cons, List.all_cons, hCompat, hAll]

private theorem list_map_snd_zip_of_length_eq
    {α β : Type} {xs : List α} {ys : List β} (h : xs.length = ys.length) :
    (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at h
  | cons _ xs ih =>
      cases ys with
      | nil => simp at h
      | cons _ _ =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [List.zip_cons_cons, ih h]

private theorem abiKind_refines_of_leanCompatible_tobject
    {actual expected : AbiKind}
    (compat : actual.leanCompatible expected = true)
    (coarse : expected.isObjectLike = true → expected = .tobject) :
    actual.refines expected = true := by
  simp only [AbiKind.leanCompatible, Bool.or_eq_true, Bool.and_eq_true] at compat
  rcases compat with hRef | ⟨hActObj, hExpObj⟩
  · exact hRef
  · have hEq : expected = .tobject := coarse hExpObj
    subst hEq
    cases actual <;> simp_all [AbiKind.isObjectLike, AbiKind.refines]

/-- Successful compilation of partial-application arguments produces one capture
kind per fixed argument (including `void`/erased parameter lanes), each
Lean-compatible with the corresponding prefix of `declarationParameterKinds?`. -/
theorem partial_prefix_compatible
    {context : Fir.Wasm.Context}
    {target : LCNF.Decl .impure}
    {fixed : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    {fields ks : Array AbiKind}
    (h : compilePartialArguments context target fixed = .ok (code, fields))
    (parameters : declarationParameterKinds? context.program target = some ks) :
    fields.size = fixed.size ∧
      kindsLeanCompatible fields (ks.extract 0 fields.size) = true := by
  obtain ⟨_, hChecked, hOpt, hExpSize⟩ := papParameters_of_partial h
  cases hOpt.symm.trans parameters
  unfold compilePartialArguments at h
  by_cases hgt : fixed.size > target.params.size
  · simp [hgt, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
  · simp only [hgt, ↓reduceIte, Bind.bind, Except.bind, hChecked] at h
    rw [← Array.foldlM_toList] at h
    obtain ⟨appended, hFields, hLen, hAll⟩ :=
      partial_foldlM_list_inv context _ [] #[] h
    have hParamsSize : (target.params.extract 0 fixed.size).size = fixed.size := by
      simp [Array.size_extract]
      omega
    have hZip1Size : ((target.params.extract 0 fixed.size).zip fixed).size = fixed.size := by
      simp [Array.size_zip, hParamsSize]
    have hKsExtractSize : (ks.extract 0 fixed.size).size = fixed.size := by
      simp [Array.size_extract, hExpSize]
      omega
    have hRowsSize :
        (((target.params.extract 0 fixed.size).zip fixed).zip (ks.extract 0 fixed.size)).size =
          fixed.size := by
      simp [Array.size_zip, hZip1Size, hKsExtractSize]
    have hFieldsEq : fields = appended.toArray := by
      simpa using hFields
    have hFieldsSize : fields.size = fixed.size := by
      rw [hFieldsEq, List.size_toArray, hLen, Array.length_toList, hRowsSize]
    refine ⟨hFieldsSize, ?_⟩
    rw [hFieldsSize]
    simp only [kindsLeanCompatible, Bool.and_eq_true, beq_iff_eq]
    refine ⟨hFieldsSize.trans hKsExtractSize.symm, ?_⟩
    have hMapSnd :
        ((((target.params.extract 0 fixed.size).zip fixed).zip (ks.extract 0 fixed.size)).toList).map
          Prod.snd = (ks.extract 0 fixed.size).toList := by
      rw [Array.toList_zip]
      apply list_map_snd_zip_of_length_eq
      rw [Array.length_toList, Array.length_toList, hZip1Size, hKsExtractSize]
    rw [hMapSnd] at hAll
    rw [← Array.all_toList, Array.toList_zip]
    simpa [hFieldsEq] using hAll

/-- Directional ABI refinement holds for a compiled partial-application prefix
when every object-like expected parameter kind in that prefix is `.tobject`.
Without this coarseness hypothesis, Lean object-family compatibility does not
automatically imply directional refinement (e.g., `.tobject` vs `.object`). -/
theorem partial_prefix_refines
    {context : Fir.Wasm.Context}
    {target : LCNF.Decl .impure}
    {fixed : Array (LCNF.Arg .impure)}
    {code : List Fir.Wasm.Instruction}
    {fields ks : Array AbiKind}
    (h : compilePartialArguments context target fixed = .ok (code, fields))
    (parameters : declarationParameterKinds? context.program target = some ks)
    (coarseExpected : ∀ k ∈ ks.extract 0 fields.size, k.isObjectLike = true → k = .tobject) :
    kindsRefine fields (ks.extract 0 fields.size) = true := by
  have hCompat := (partial_prefix_compatible h parameters).2
  simp only [kindsLeanCompatible, Bool.and_eq_true] at hCompat
  simp only [kindsRefine, Bool.and_eq_true]
  refine ⟨hCompat.1, ?_⟩
  rw [Array.all_eq_true] at hCompat ⊢
  intro i hi
  have hPair := hCompat.2 i hi
  have hMem : (fields.zip (ks.extract 0 fields.size))[i].2 ∈ ks.extract 0 fields.size :=
    (Array.of_mem_zip (Array.getElem_mem hi)).2
  exact abiKind_refines_of_leanCompatible_tobject hPair (coarseExpected _ hMem)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
