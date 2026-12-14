import Fir.Wasm.Lower

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean
open Lean.Compiler
open Fir.Wasm

/-- Exact matcher/body pair emitted by production `compileClosureCandidateAt`
for a saturated closure candidate whenever argument and effective-result
compatibility hold. -/
theorem saturated_matcher_eq_some
    (out id : FVarId) (result : AbiKind)
    (argCode : List Instruction) (argKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (ks : Array AbiKind) (fixed : Nat)
    (hFixed : fixed < ks.size)
    (hSat : fixed + argKinds.size = ks.size)
    (hArgs : kindsLeanCompatible argKinds (ks.extract fixed ks.size) = true)
    (k : AbiKind)
    (hRes : effectiveDeclarationResultKind? target = some k)
    (hCompat : k.leanCompatible result = true) :
    compileClosureCandidateAt out id result argCode argKinds target ks fixed =
      some
        ([.localGet id, .call (.runtime (.closureMatches target.name ks.size fixed))],
         compileFixedClosureFields id target ks.size fixed ks ++ argCode ++
           [.call (.declaration target.name), .localSet out]) := by
  have hNotGe : ¬ ks.size ≤ fixed := Nat.not_le.mpr hFixed
  simp [compileClosureCandidateAt, hNotGe, hSat, hArgs, hRes, hCompat, List.append_assoc]

/-- Exact admission condition for a saturated closure-dispatch candidate in
production `compileClosureCandidateAt` (without any `refines` hypothesis). -/
theorem saturated_matcher_iff
    (out id : FVarId) (result : AbiKind)
    (argCode : List Instruction) (argKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (ks : Array AbiKind) (fixed : Nat)
    (hFixed : fixed < ks.size)
    (hSat : fixed + argKinds.size = ks.size) :
    (compileClosureCandidateAt out id result argCode argKinds target ks fixed).isSome = true ↔
      kindsLeanCompatible argKinds (ks.extract fixed ks.size) = true ∧
        ∃ k, effectiveDeclarationResultKind? target = some k ∧
          k.leanCompatible result = true := by
  have hNotGe : ¬ ks.size ≤ fixed := Nat.not_le.mpr hFixed
  constructor
  · intro hSome
    simp only [compileClosureCandidateAt, ge_iff_le, gt_iff_lt, hNotGe, hSat,
      Nat.lt_irrefl, decide_false, Bool.false_or, ↓reduceIte] at hSome
    cases hArgs : kindsLeanCompatible argKinds (ks.extract fixed ks.size) with
    | false =>
        simp [hArgs] at hSome
    | true =>
        refine ⟨rfl, ?_⟩
        simp only [hArgs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hSome
        cases hRes : effectiveDeclarationResultKind? target with
        | none =>
            simp [hRes] at hSome
        | some k =>
            cases hCompat : k.leanCompatible result with
            | false =>
                simp [hRes, hCompat] at hSome
            | true =>
                exact ⟨k, rfl, hCompat⟩
  · rintro ⟨hArgs, k, hRes, hCompat⟩
    rw [saturated_matcher_eq_some out id result argCode argKinds target ks fixed
      hFixed hSat hArgs k hRes hCompat]
    rfl

/-- On success, a saturated closure-dispatch candidate in production
`compileClosureCandidateAt` produces the exact matcher and saturated direct-call
body pair. -/
theorem saturated_matcher_of_isSome
    (out id : FVarId) (result : AbiKind)
    (argCode : List Instruction) (argKinds : Array AbiKind)
    (target : LCNF.Decl .impure) (ks : Array AbiKind) (fixed : Nat)
    (hFixed : fixed < ks.size)
    (hSat : fixed + argKinds.size = ks.size)
    (hSome :
      (compileClosureCandidateAt out id result argCode argKinds target ks fixed).isSome = true) :
    compileClosureCandidateAt out id result argCode argKinds target ks fixed =
      some
        ([.localGet id, .call (.runtime (.closureMatches target.name ks.size fixed))],
         compileFixedClosureFields id target ks.size fixed ks ++ argCode ++
           [.call (.declaration target.name), .localSet out]) := by
  obtain ⟨hArgs, k, hRes, hCompat⟩ :=
    (saturated_matcher_iff out id result argCode argKinds target ks fixed hFixed hSat).mp hSome
  exact saturated_matcher_eq_some out id result argCode argKinds target ks fixed
    hFixed hSat hArgs k hRes hCompat

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
