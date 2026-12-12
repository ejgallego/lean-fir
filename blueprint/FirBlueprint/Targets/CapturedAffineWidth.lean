import FirBlueprint.Targets.CapturedAffineDepth
import FirBlueprint.Targets.NatFragmentLimit

/-! Transfer the exact allocation plan of the arithmetic fragment to
the captured Lean function. Their source step counts differ. -/

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.NatFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

theorem plan_eq (a b : Nat) :
    heapBase + totalBytes a b = Multi.plan.required a b := by
  rw [Multi.required, Multi.beforeLast, inputEnd, totalBytes, affineBytes,
    show naturalAllocationBytes 1 = 0 by rfl]
  omega

theorem diagonal (a : Nat) :
    heapBase + totalBytes a a ≤ wordModulus ↔ (naturalLimbs a).length ≤ 107374152 := by
  rw [plan_eq, Multi.diagonal]

theorem fits_of_width {a b : Nat}
    (left : (naturalLimbs a).length ≤ 107374152)
    (right : (naturalLimbs b).length ≤ 107374152) :
    heapBase + totalBytes a b ≤ wordModulus := by
  have largest : (naturalLimbs (max a b)).length ≤ 107374152 := by
    rcases Nat.le_total a b with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  rw [plan_eq]
  have bound := (Multi.diagonal _).mpr largest
  exact Nat.le_trans (Multi.plan.monotone (Nat.le_max_left a b) (Nat.le_max_right a b)) bound

theorem evaluate_width (gas a b : Nat)
    (left : (naturalLimbs a).length ≤ 107374152)
    (right : (naturalLimbs b).length ≤ 107374152) :
    evaluateNat? capturedAffineNat gas a b =
      if gas = 0 then none else some (sourceAffineNat a b) :=
  evaluateNat_eq gas a b (fits_of_width left right)

theorem evaluateUInt64 (gas : Nat) (a b : UInt64) :
    evaluateNat? capturedAffineNat gas a.toNat b.toNat =
      if gas = 0 then none else some (sourceAffineNat a.toNat b.toNat) := by
  apply evaluate_width
  · rw [naturalLimbs, dite_eq_left a.toNat_lt_size]
    exact show 1 ≤ 107374152 by decide
  · rw [naturalLimbs, dite_eq_left b.toNat_lt_size]
    exact show 1 ≤ 107374152 by decide

theorem maximum64 :
    totalBytes 18446744073709551615 18446744073709551615 = 224 := by
  decide +kernel

/-- Two single-limb inputs and three two-limb intermediate results. -/
theorem totalBytes_le64 (a b : UInt64) : totalBytes a.toNat b.toNat ≤ 224 := by
  have max64 (x : UInt64) : x.toNat ≤ 18446744073709551615 :=
    Nat.le_of_lt_succ x.toNat_lt_size
  have h := Multi.plan.monotone (max64 a) (max64 b)
  rw [← plan_eq, ← plan_eq, maximum64] at h
  exact Nat.le_of_add_le_add_left h


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
