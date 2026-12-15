import FirBlueprint.Targets.PapScanChain
import FirBlueprint.Targets.CallMatcherAdmission
import Fir.Wasm.Lower

/-! Exact target-row membership and per-`fixed` branch uniqueness for
`compileClosureCandidatesForTarget`, covering zero-argument, oversaturated,
saturated, and underapplied closure applications. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem matcher_fixed_eq_of_eq
    {closureId : FVarId} {fn : Name} {arity fixed₁ fixed₂ : Nat}
    (hEq :
      ([Instruction.localGet closureId,
          .call (.runtime (.closureMatches fn arity fixed₁))] : List Instruction) =
        [.localGet closureId, .call (.runtime (.closureMatches fn arity fixed₂))]) :
    fixed₁ = fixed₂ := by
  injection hEq with _ hTail
  injection hTail with hCall _
  injection hCall with hTarget
  injection hTarget with hOp
  injection hOp

private theorem compileClosureCandidateAt_matcher_and_conditions
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {ks : Array AbiKind}
    {fixed : Nat} {row : List Instruction × List Instruction}
    (hAt : compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
      target ks fixed = some row) :
    row.1 = [.localGet closureId,
        .call (.runtime (.closureMatches target.name ks.size fixed))] ∧
      fixed < ks.size ∧
      fixed + argumentKinds.size ≤ ks.size ∧
      kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size)) = true ∧
      (if fixed + argumentKinds.size < ks.size then
        resultKind.isObjectLike = true
      else
        ∃ r, effectiveDeclarationResultKind? target = some r ∧
          r.leanCompatible resultKind = true) := by
  have hNotGe : ¬ ks.size ≤ fixed := by
    intro hGe
    have hBounds : (decide (fixed ≥ ks.size) || decide (fixed + argumentKinds.size > ks.size)) = true := by
      simp [ge_iff_le, hGe]
    simp only [compileClosureCandidateAt, hBounds, ↓reduceIte] at hAt
    contradiction
  have hNotGt : ¬ ks.size < fixed + argumentKinds.size := by
    intro hGt
    have hBounds : (decide (fixed ≥ ks.size) || decide (fixed + argumentKinds.size > ks.size)) = true := by
      simp [gt_iff_lt, hGt]
    simp only [compileClosureCandidateAt, hBounds, ↓reduceIte] at hAt
    contradiction
  have hLt : fixed < ks.size := Nat.lt_of_not_le hNotGe
  have hLe : fixed + argumentKinds.size ≤ ks.size := Nat.le_of_not_lt hNotGt
  by_cases hPartial : fixed + argumentKinds.size < ks.size
  · simp only [compileClosureCandidateAt, ge_iff_le, gt_iff_lt, hNotGe, hNotGt,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hPartial] at hAt
    cases hCompat : kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size)) with
    | false =>
        simp only [hCompat, Bool.not_false, ↓reduceIte] at hAt
        contradiction
    | true =>
        simp only [hCompat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAt
        cases hObj : resultKind.isObjectLike with
        | false =>
            simp only [hObj, Bool.not_false, ↓reduceIte] at hAt
            contradiction
        | true =>
            simp only [hObj, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAt
            have hRow := Option.some.inj hAt
            rw [← hRow]
            refine ⟨rfl, hLt, hLe, rfl, ?_⟩
            simp only [hPartial, ↓reduceIte]
  · have hSat : fixed + argumentKinds.size = ks.size := by omega
    have hSome :
        (compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
          target ks fixed).isSome = true := by
      rw [hAt]
      rfl
    obtain ⟨hCompat, r, hRes, hResCompat⟩ :=
      (saturated_matcher_iff declId closureId resultKind argumentCode argumentKinds
        target ks fixed hLt hSat).mp hSome
    have hExact :=
      saturated_matcher_of_isSome declId closureId resultKind argumentCode argumentKinds
        target ks fixed hLt hSat hSome
    have hRow := Option.some.inj (hExact.symm.trans hAt)
    rw [← hRow]
    refine ⟨rfl, hLt, hLe, ?_, ?_⟩
    · simpa [hSat] using hCompat
    · simp only [hPartial, ↓reduceIte]
      exact ⟨r, hRes, hResCompat⟩

private theorem compileClosureCandidateAt_of_conditions
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {ks : Array AbiKind}
    {fixed : Nat}
    (hLt : fixed < ks.size)
    (hLe : fixed + argumentKinds.size ≤ ks.size)
    (hCompat :
      kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size)) = true)
    (hResCond :
      if fixed + argumentKinds.size < ks.size then
        resultKind.isObjectLike = true
      else
        ∃ r, effectiveDeclarationResultKind? target = some r ∧
          r.leanCompatible resultKind = true) :
    ∃ branch,
      compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
          target ks fixed =
        some
          ([.localGet closureId,
            .call (.runtime (.closureMatches target.name ks.size fixed))], branch) := by
  by_cases hPartial : fixed + argumentKinds.size < ks.size
  · simp only [hPartial, ↓reduceIte] at hResCond
    have hNotGe : ¬ ks.size ≤ fixed := Nat.not_le.mpr hLt
    have hNotGt : ¬ ks.size < fixed + argumentKinds.size := Nat.not_lt.mpr hLe
    refine ⟨compileFixedClosureFields closureId target ks.size fixed ks ++ argumentCode ++ [
        .call (.runtime (.partialApply target.name ks.size (fixed + argumentKinds.size)
          (ks.extract 0 (fixed + argumentKinds.size)) resultKind)),
        .localSet declId], ?_⟩
    simp only [compileClosureCandidateAt, ge_iff_le, gt_iff_lt, hNotGe, hNotGt,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hCompat,
      Bool.not_true, hPartial, hResCond]
  · simp only [hPartial, ↓reduceIte] at hResCond
    obtain ⟨r, hRes, hResCompat⟩ := hResCond
    have hSat : fixed + argumentKinds.size = ks.size := by omega
    have hCompat' : kindsLeanCompatible argumentKinds (ks.extract fixed ks.size) = true := by
      simpa [hSat] using hCompat
    exact ⟨_, saturated_matcher_eq_some declId closureId resultKind argumentCode argumentKinds
      target ks fixed hLt hSat hCompat' r hRes hResCompat⟩

/-- Any row in `compileClosureCandidatesForTarget` whose guard matches
`target.name`, `ks.size`, and `fixed` originates from `compileClosureCandidateAt`
at that exact `fixed` count. -/
theorem compileClosureCandidateAt_eq_some_of_mem_target_matcher
    {p : ImpureProgram} {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat}
    {branch : List Instruction}
    (hParams : declarationParameterKinds? p target = some ks)
    (hMem :
      ([.localGet closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
        branch) ∈
          compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds target) :
    compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
        target ks fixed =
      some
        ([.localGet closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
          branch) := by
  obtain ⟨paramKinds, fixed', hParams', _, _, _, hAt⟩ :=
    (mem_compileClosureCandidatesForTarget_iff p declId closureId resultKind
      argumentCode argumentKinds target _).mp hMem
  have hKsEq : paramKinds = ks := Option.some.inj (hParams'.symm.trans hParams)
  subst hKsEq
  obtain ⟨hMatcher, _, _, _, _⟩ := compileClosureCandidateAt_matcher_and_conditions hAt
  have hFixedEq : fixed = fixed' := matcher_fixed_eq_of_eq hMatcher
  subst hFixedEq
  exact hAt

/-- Exact target-row membership characterization for `compileClosureCandidatesForTarget`,
covering zero-argument, oversaturated, saturated, and underapplied applications. -/
theorem exists_branch_mem_compileClosureCandidatesForTarget_iff
    (p : ImpureProgram) (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (ks : Array AbiKind) (fixed : Nat)
    (hParams : declarationParameterKinds? p target = some ks) :
    (∃ branch,
      ([.localGet closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
        branch) ∈
          compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds target) ↔
      argumentKinds.isEmpty = false ∧
      fixed < ks.size ∧
      fixed + argumentKinds.size ≤ ks.size ∧
      kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size)) = true ∧
      (if fixed + argumentKinds.size < ks.size then
        resultKind.isObjectLike = true
      else
        ∃ r, effectiveDeclarationResultKind? target = some r ∧
          r.leanCompatible resultKind = true) := by
  constructor
  · rintro ⟨branch, hMem⟩
    obtain ⟨paramKinds, fixed', hParams', hNonempty, _, _, hAt⟩ :=
      (mem_compileClosureCandidatesForTarget_iff p declId closureId resultKind
        argumentCode argumentKinds target _).mp hMem
    have hKsEq : paramKinds = ks := Option.some.inj (hParams'.symm.trans hParams)
    subst hKsEq
    obtain ⟨hMatcher, hLt, hLe, hCompat, hResCond⟩ :=
      compileClosureCandidateAt_matcher_and_conditions hAt
    have hFixedEq : fixed = fixed' := matcher_fixed_eq_of_eq hMatcher
    subst hFixedEq
    exact ⟨hNonempty, hLt, hLe, hCompat, hResCond⟩
  · rintro ⟨hNonempty, hLt, hLe, hCompat, hResCond⟩
    obtain ⟨branch, hAt⟩ :=
      compileClosureCandidateAt_of_conditions hLt hLe hCompat hResCond
    refine ⟨branch,
      (mem_compileClosureCandidatesForTarget_iff p declId closureId resultKind
        argumentCode argumentKinds target _).mpr ?_⟩
    exact ⟨ks, fixed, hParams, hNonempty, hLt, hLe, hAt⟩

/-- Exact per-`fixed` branch uniqueness for `compileClosureCandidatesForTarget`:
any two emitted rows for `target` with the same `.closureMatches` guard have
identical branches and both equal `compileClosureCandidateAt ... target ks fixed`. -/
theorem targetRow_branch_unique_of_matcher
    {p : ImpureProgram} {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat}
    {branch₁ branch₂ : List Instruction}
    (hParams : declarationParameterKinds? p target = some ks)
    (hMem₁ :
      ([.localGet closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
        branch₁) ∈
          compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds target)
    (hMem₂ :
      ([.localGet closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
        branch₂) ∈
          compileClosureCandidatesForTarget p declId closureId resultKind
            argumentCode argumentKinds target) :
    branch₁ = branch₂ ∧
      compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
          target ks fixed =
        some
          ([.localGet closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
            branch₁) ∧
      compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
          target ks fixed =
        some
          ([.localGet closureId, .call (.runtime (.closureMatches target.name ks.size fixed))],
            branch₂) := by
  have hAt₁ := compileClosureCandidateAt_eq_some_of_mem_target_matcher hParams hMem₁
  have hAt₂ := compileClosureCandidateAt_eq_some_of_mem_target_matcher hParams hMem₂
  have hRowEq := Option.some.inj (hAt₁.symm.trans hAt₂)
  exact ⟨congrArg Prod.snd hRowEq, hAt₁, hAt₂⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
