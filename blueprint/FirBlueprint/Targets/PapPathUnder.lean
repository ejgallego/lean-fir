import FirBlueprint.Targets.PapScanChain
import Fir.Wasm.Lower

/-! Exact matcher emission and unique branch identification for strictly
underapplied closure-dispatch candidates.

Companion to `CallMatcherMissing.saturated_matcher_mem_iff`: whereas saturated
candidates (`fixed + argumentKinds.size = ks.size`) dispatch directly to
`target.name` and check `effectiveDeclarationResultKind?`, strictly
underapplied candidates (`fixed + argumentKinds.size < ks.size`) emit a
`.partialApply` re-allocation branch guarded solely by argument compatibility
and `resultKind.isObjectLike`. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem compileClosureCandidateAt_matcher_eq
    {declId cid : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {ks : Array AbiKind}
    {fixed : Nat} {matcher branch : List Instruction}
    (hAt : compileClosureCandidateAt declId cid resultKind argumentCode argumentKinds
      target ks fixed = some (matcher, branch)) :
    matcher = [.localGet cid, .call (.runtime (.closureMatches target.name ks.size fixed))] := by
  unfold compileClosureCandidateAt at hAt
  by_cases hBounds : (fixed >= ks.size || fixed + argumentKinds.size > ks.size) = true
  · simp only [hBounds, ↓reduceIte] at hAt
    cases hAt
  · simp only [hBounds, Bool.false_eq_true, ↓reduceIte] at hAt
    by_cases hCompat :
        (!kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size))) = true
    · simp only [hCompat, ↓reduceIte] at hAt
      cases hAt
    · simp only [hCompat, Bool.false_eq_true, ↓reduceIte] at hAt
      by_cases hUnder : fixed + argumentKinds.size < ks.size
      · simp only [hUnder, ↓reduceIte] at hAt
        by_cases hObj : (!resultKind.isObjectLike) = true
        · simp only [hObj, ↓reduceIte] at hAt
          cases hAt
        · simp only [hObj, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hAt
          exact hAt.1.symm
      · simp only [hUnder, ↓reduceIte] at hAt
        cases hRes : effectiveDeclarationResultKind? target with
        | none =>
            simp only [hRes, Bind.bind, Option.bind] at hAt
            cases hAt
        | some targetResult =>
            simp only [hRes, Bind.bind, Option.bind] at hAt
            by_cases hResCompat : (!targetResult.leanCompatible resultKind) = true
            · simp only [hResCompat, ↓reduceIte] at hAt
              cases hAt
            · simp only [hResCompat, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq, Prod.mk.injEq] at hAt
              exact hAt.1.symm

/-- Exact matcher/body pair emitted by `compileClosureCandidateAt` for a
strictly underapplied closure candidate whenever argument compatibility and
object-like result kind hold. -/
private theorem underapplied_candidateAt_eq_some
    (declId cid : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (ks : Array AbiKind) (fixed : Nat)
    (hUnder : fixed + argumentKinds.size < ks.size)
    (hCompat :
      kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size)) = true)
    (hObj : resultKind.isObjectLike = true) :
    compileClosureCandidateAt declId cid resultKind argumentCode argumentKinds target ks fixed =
      some
        ([.localGet cid, .call (.runtime (.closureMatches target.name ks.size fixed))],
         compileFixedClosureFields cid target ks.size fixed ks ++ argumentCode ++
           [.call (.runtime (.partialApply target.name ks.size (fixed + argumentKinds.size)
             (ks.extract 0 (fixed + argumentKinds.size)) resultKind)),
            .localSet declId]) := by
  have hNotGe : ¬ ks.size ≤ fixed := by omega
  have hNotGt : ¬ ks.size < fixed + argumentKinds.size := by omega
  simp only [compileClosureCandidateAt, ge_iff_le, gt_iff_lt, hNotGe, hNotGt,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    hCompat, Bool.not_true, hUnder, hObj]

private theorem underapplied_candidateAt_eq_some_iff
    (declId cid : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (ks : Array AbiKind) (fixed : Nat)
    (row : List Instruction × List Instruction)
    (hUnder : fixed + argumentKinds.size < ks.size) :
    compileClosureCandidateAt declId cid resultKind argumentCode argumentKinds target ks fixed =
        some row ↔
      kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size)) = true ∧
        resultKind.isObjectLike = true ∧
        row =
          ([.localGet cid, .call (.runtime (.closureMatches target.name ks.size fixed))],
           compileFixedClosureFields cid target ks.size fixed ks ++ argumentCode ++
             [.call (.runtime (.partialApply target.name ks.size (fixed + argumentKinds.size)
               (ks.extract 0 (fixed + argumentKinds.size)) resultKind)),
              .localSet declId]) := by
  constructor
  · intro hAt
    have hNotGe : ¬ ks.size ≤ fixed := by omega
    have hNotGt : ¬ ks.size < fixed + argumentKinds.size := by omega
    simp only [compileClosureCandidateAt, ge_iff_le, gt_iff_lt, hNotGe, hNotGt,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hAt
    cases hCompat :
        kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size)) with
    | false =>
        simp only [hCompat, Bool.not_false, ↓reduceIte] at hAt
        cases hAt
    | true =>
        simp only [hCompat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hUnder] at hAt
        cases hObj : resultKind.isObjectLike with
        | false =>
            simp only [hObj, Bool.not_false, ↓reduceIte] at hAt
            cases hAt
        | true =>
            simp only [hObj, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at hAt
            exact ⟨rfl, rfl, hAt.symm⟩
  · rintro ⟨hCompat, hObj, rfl⟩
    exact underapplied_candidateAt_eq_some declId cid resultKind argumentCode argumentKinds
      target ks fixed hUnder hCompat hObj

/-- Exact membership and branch identity for a strictly underapplied candidate
row in `compileClosureCandidatesForTarget`. -/
theorem underapplied_row_mem_iff
    (p : ImpureProgram) (declId cid : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (ks : Array AbiKind) (fixed : Nat)
    (branch : List Instruction)
    (hParams : declarationParameterKinds? p target = some ks)
    (hUnder : fixed + argumentKinds.size < ks.size)
    (hNonempty : argumentKinds.isEmpty = false) :
    ([.localGet cid, .call (.runtime (.closureMatches target.name ks.size fixed))], branch) ∈
        compileClosureCandidatesForTarget p declId cid resultKind
          argumentCode argumentKinds target ↔
      kindsLeanCompatible argumentKinds (ks.extract fixed (fixed + argumentKinds.size)) = true ∧
        resultKind.isObjectLike = true ∧
        branch =
          compileFixedClosureFields cid target ks.size fixed ks ++ argumentCode ++
            [.call (.runtime (.partialApply target.name ks.size (fixed + argumentKinds.size)
              (ks.extract 0 (fixed + argumentKinds.size)) resultKind)),
             .localSet declId] := by
  rw [mem_compileClosureCandidatesForTarget_iff]
  constructor
  · rintro ⟨paramKinds, fixed', hParams', _, _, _, hAt⟩
    have hKs : paramKinds = ks := Option.some.inj (hParams'.symm.trans hParams)
    subst paramKinds
    have hMatcher := compileClosureCandidateAt_matcher_eq hAt
    have hFixed : fixed' = fixed := by
      simp only [List.cons.injEq, Instruction.call.injEq, CallTarget.runtime.injEq,
        RuntimeOp.closureMatches.injEq, true_and, and_true] at hMatcher
      exact hMatcher.symm
    subst fixed'
    obtain ⟨hCompat, hObj, hRow⟩ :=
      (underapplied_candidateAt_eq_some_iff declId cid resultKind argumentCode argumentKinds
        target ks fixed _ hUnder).mp hAt
    exact ⟨hCompat, hObj, (Prod.mk.inj hRow).2⟩
  · rintro ⟨hCompat, hObj, rfl⟩
    refine ⟨ks, fixed, hParams, hNonempty, by omega, by omega, ?_⟩
    exact underapplied_candidateAt_eq_some declId cid resultKind argumentCode argumentKinds
      target ks fixed hUnder hCompat hObj


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
