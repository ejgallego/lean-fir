import FirBlueprint.Targets.CallMatcherAdmission

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean
open Lean.Compiler
open Fir.Wasm

private theorem compileClosureCandidateAt_matcher_and_compatible
    {out id : FVarId} {result : AbiKind}
    {argCode : List Instruction} {argKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {ks : Array AbiKind}
    {fixed' : Nat} {matcher body : List Instruction}
    (hSome :
      compileClosureCandidateAt out id result argCode argKinds target ks fixed' =
        some (matcher, body)) :
    matcher = [.localGet id, .call (.runtime (.closureMatches target.name ks.size fixed'))] ∧
      kindsLeanCompatible argKinds (ks.extract fixed' (fixed' + argKinds.size)) = true := by
  unfold compileClosureCandidateAt at hSome
  by_cases hBounds : (fixed' >= ks.size || fixed' + argKinds.size > ks.size) = true
  · simp [hBounds] at hSome
  · simp only [hBounds] at hSome
    by_cases hCompat :
        kindsLeanCompatible argKinds (ks.extract fixed' (fixed' + argKinds.size)) = true
    · refine ⟨?_, hCompat⟩
      simp only [hCompat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
      by_cases hUnder : fixed' + argKinds.size < ks.size
      · simp only [hUnder, ↓reduceIte] at hSome
        by_cases hObj : result.isObjectLike = true
        · simp only [hObj, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq] at hSome
          exact hSome.1.symm
        · simp [hObj] at hSome
      · simp only [hUnder, ↓reduceIte] at hSome
        cases hRes : effectiveDeclarationResultKind? target with
        | none =>
          simp [hRes] at hSome
        | some targetResult =>
          simp only [hRes, Bind.bind, Option.bind] at hSome
          by_cases hResCompat : targetResult.leanCompatible result = true
          · simp only [hResCompat, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at hSome
            exact hSome.1.symm
          · simp [hResCompat] at hSome
    · have hCompatFalse :
          kindsLeanCompatible argKinds (ks.extract fixed' (fixed' + argKinds.size)) = false :=
        Bool.eq_false_iff.mpr hCompat
      simp [hCompatFalse] at hSome

/-- Presence of the saturated matcher anywhere in the target's
generated list is equivalent to successful compilation at exactly that
capture count. Other counts in the search cannot supply the matcher. -/
theorem saturated_matcher_mem_iff
    {p : Fir.LeanIR.ImpureProgram} (out id : FVarId) (result : AbiKind)
    (argCode : List Instruction) (argKinds : Array AbiKind)
    {target : LCNF.Decl .impure} {ks : Array AbiKind} {fixed : Nat}
    (params : declarationParameterKinds? p target = some ks)
    (strict : fixed < ks.size)
    (sat : fixed + argKinds.size = ks.size) :
    (∃ body, ([.localGet id, .call (.runtime (.closureMatches target.name ks.size fixed))],
        body) ∈ compileClosureCandidatesForTarget p out id result argCode argKinds target) ↔
      (compileClosureCandidateAt out id result argCode argKinds target ks fixed).isSome = true := by
  have enough : ¬ argKinds.size > ks.size := by omega
  have nonempty : argKinds.isEmpty = false := by
    have pos : argKinds.size ≠ 0 := by omega
    simpa [Array.isEmpty] using pos
  simp only [compileClosureCandidatesForTarget, params, nonempty, enough, decide_false,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
  constructor
  · rintro ⟨body, count, _, ok⟩
    have matcher := (compileClosureCandidateAt_matcher_and_compatible ok).1
    have eq : count = fixed := by
      simp only [List.cons.injEq, Instruction.call.injEq, CallTarget.runtime.injEq,
        RuntimeOp.closureMatches.injEq, true_and, and_true] at matcher
      exact matcher.symm
    subst count
    simp [ok]
  · intro ok
    exact ⟨_, fixed, List.mem_range.mpr (by omega),
      saturated_matcher_of_isSome out id result argCode argKinds target ks fixed strict sat ok⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
