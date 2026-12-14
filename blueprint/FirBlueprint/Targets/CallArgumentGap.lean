import Fir.Wasm.ABI
import Fir.Wasm.Lower

/-!
# Call-argument compatibility vs. refinement gap

Characterizes the exact gap between `AbiKind.leanCompatible` and
`AbiKind.refines`, both at a single ABI kind and across argument-kind arrays
(`kindsLeanCompatible` vs. `kindsRefine`).
-/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Fir.Wasm

/-- A single ABI-kind edge is Lean-compatible without directionally refining
exactly when both kinds are distinct object-family kinds and the expected kind
is not `.tobject`. -/
theorem abiKind_leanCompatible_and_not_refines_iff (a b : AbiKind) :
    (a.leanCompatible b = true ∧ a.refines b = false) ↔
      a.isObjectLike = true ∧ b.isObjectLike = true ∧ b ≠ .tobject ∧ a ≠ b := by
  cases a <;> cases b <;>
    simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] <;>
    decide

private theorem exists_false_of_not_forall_true
    {n : Nat} (p : (i : Nat) → i < n → Bool)
    (h : ¬ ∀ i (hi : i < n), p i hi = true) :
    ∃ (i : Nat) (hi : i < n), p i hi = false := by
  induction n with
  | zero =>
      exact False.elim (h fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  | succ k ih =>
      cases hp : p k (Nat.lt_succ_self k) with
      | false => exact ⟨k, Nat.lt_succ_self k, hp⟩
      | true =>
          have hSub : ¬ ∀ i (hi : i < k), p i (Nat.lt_succ_of_lt hi) = true := by
            intro hAll
            apply h
            intro i hi
            cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
            | inl hlt => exact hAll i hlt
            | inr heq => subst heq; exact hp
          obtain ⟨i, hi, hFalse⟩ := ih (fun i hi => p i (Nat.lt_succ_of_lt hi)) hSub
          exact ⟨i, Nat.lt_succ_of_lt hi, hFalse⟩

/-- Given `kindsLeanCompatible a b = true`, directional array refinement fails
if and only if some index witnesses a non-refining object-family pair (distinct
object-like kinds with expected kind not equal to `.tobject`). -/
theorem kindsRefine_eq_false_iff_of_kindsLeanCompatible
    {a b : Array AbiKind}
    (compat : kindsLeanCompatible a b = true) :
    kindsRefine a b = false ↔
      ∃ (i : Nat) (hi : i < a.size) (hj : i < b.size),
        a[i].isObjectLike = true ∧ b[i].isObjectLike = true ∧
          b[i] ≠ .tobject ∧ a[i] ≠ b[i] := by
  simp only [kindsLeanCompatible, Bool.and_eq_true] at compat
  obtain ⟨hSizeBool, hAllCompat⟩ := compat
  have hSize : a.size = b.size := beq_iff_eq.mp hSizeBool
  have hCompatAt : ∀ i (hi : i < a.size) (hj : i < b.size),
      a[i].leanCompatible b[i] = true := by
    intro i hi hj
    have hZipLt : i < (a.zip b).size := by
      rw [Array.size_zip]
      exact Nat.lt_min.mpr ⟨hi, hj⟩
    have hPair := (Array.all_eq_true.mp hAllCompat) i hZipLt
    simpa [Array.getElem_zip] using hPair
  simp only [kindsRefine, hSizeBool, Bool.true_and]
  constructor
  · intro hAllFalse
    have hNotAll : ¬ ((a.zip b).all (fun pair => pair.fst.refines pair.snd) = true) :=
      Bool.eq_false_iff.mp hAllFalse
    rw [Array.all_eq_true] at hNotAll
    obtain ⟨i, hZipLt, hRefZipFalse⟩ :=
      exists_false_of_not_forall_true
        (fun i hZipLt => (a.zip b)[i].fst.refines (a.zip b)[i].snd) hNotAll
    have hi : i < a.size := by
      have hMin : i < min a.size b.size := by simpa [Array.size_zip] using hZipLt
      exact Nat.lt_of_lt_of_le hMin (Nat.min_le_left _ _)
    have hj : i < b.size := hSize ▸ hi
    have hRefFalse : a[i].refines b[i] = false := by
      simpa [Array.getElem_zip] using hRefZipFalse
    have hGap := (abiKind_leanCompatible_and_not_refines_iff a[i] b[i]).mp
      ⟨hCompatAt i hi hj, hRefFalse⟩
    exact ⟨i, hi, hj, hGap⟩
  · rintro ⟨i, hi, hj, hObjA, hObjB, hNeTobj, hNe⟩
    have hRefFalse : a[i].refines b[i] = false :=
      ((abiKind_leanCompatible_and_not_refines_iff a[i] b[i]).mpr
        ⟨hObjA, hObjB, hNeTobj, hNe⟩).2
    apply Bool.eq_false_iff.mpr
    intro hAllTrue
    have hZipLt : i < (a.zip b).size := by
      rw [Array.size_zip]
      exact Nat.lt_min.mpr ⟨hi, hj⟩
    have hPair := (Array.all_eq_true.mp hAllTrue) i hZipLt
    simp [Array.getElem_zip, hRefFalse] at hPair

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
