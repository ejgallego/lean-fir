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

/-- Compatible object representations can disagree directionally when
the consumer demands one precise member of the object family. -/
def ObjectGap (actual expected : AbiKind) : Prop :=
  actual.isObjectLike = true ∧ expected.isObjectLike = true ∧
    expected ≠ .tobject ∧ actual ≠ expected

/-- A source or compiled row disagrees with a precise object receiver
at a position present in both rows. Length and scalar compatibility
are checked separately by the compiler. -/
def ArgumentGap (actual expected : Array AbiKind) : Prop :=
  ∃ (i : Nat) (hi : i < actual.size) (hj : i < expected.size), ObjectGap actual[i] expected[i]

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
  simp only [kindsRefine, hSizeBool, Bool.true_and]
  constructor
  · intro failed
    obtain ⟨i, bound, refused⟩ := Array.all_eq_false.mp failed
    have lt := Nat.lt_min.mp (by simpa only [Array.size_zip] using bound :
      i < min a.size b.size)
    refine ⟨i, lt.1, lt.2, ?_⟩
    apply (abiKind_leanCompatible_and_not_refines_iff _ _).mp
    have ok := Array.all_eq_true.mp hAllCompat i bound
    simpa only [Array.getElem_zip] using And.intro ok (Bool.eq_false_iff.mpr refused)
  · rintro ⟨i, hi, hj, gap⟩
    have failed := ((abiKind_leanCompatible_and_not_refines_iff _ _).mpr gap).2
    have bound : i < (a.zip b).size := by rw [Array.size_zip]; exact Nat.lt_min.mpr ⟨hi, hj⟩
    apply Array.all_eq_false.mpr
    refine ⟨i, bound, ?_⟩
    simpa only [Array.getElem_zip] using Bool.eq_false_iff.mp failed

/-- Once the compiler has checked compatibility, excluding an object
gap is necessary and sufficient for directional refinement. -/
theorem kindsRefine_iff_no_argument_gap {actual expected : Array AbiKind}
    (compatible : kindsLeanCompatible actual expected = true) :
    kindsRefine actual expected = true ↔ ¬ ArgumentGap actual expected := by
  have bad : kindsRefine actual expected = false ↔ ArgumentGap actual expected :=
    kindsRefine_eq_false_iff_of_kindsLeanCompatible compatible
  rw [← bad]
  cases kindsRefine actual expected <;> decide

/-- General object receivers rule out an object gap for every source row. -/
theorem no_argument_gap_of_tobject {actual expected : Array AbiKind}
    (coarse : ∀ k ∈ expected, k.isObjectLike = true → k = .tobject) :
    ¬ ArgumentGap actual expected := by
  rintro ⟨i, _, hj, _, object, precise, _⟩
  exact precise (coarse _ (Array.getElem_mem hj) object)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
