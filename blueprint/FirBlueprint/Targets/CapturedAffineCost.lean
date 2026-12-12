import FirBlueprint.Targets.CapturedAffineInputs

/-! Address space for the captured affine function, including input allocation. -/

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

/-- Count the words that need a heap representation on wasm32, in allocation order.
The literal one is always immediate. -/
def promotions (a b : Nat) : Nat :=
  [a, b, a + b, a + 1, (a + b) + (a + 1)].countP (maxImmediatePayload < ·)

/-- Total number of bytes reserved at the initial cursor, before marshalling. -/
def totalBytes (a b : Nat) : Nat :=
  naturalAllocationBytes a + naturalAllocationBytes b + affineBytes a b

private theorem slot {n : Nat} (tagged : n ≤ maxTaggedPayload) :
    naturalAllocationBytes n = if maxImmediatePayload < n then 40 else 0 := by
  rw [naturalAllocationBytes, ite_eq_left tagged]
  split
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]
    decide

theorem totalBytes_eq {a b : Nat} (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    totalBytes a b = 40 * promotions a b := by
  have limit : maxTaggedPayload = 9223372036854775807 := rfl
  have one : naturalAllocationBytes 1 = 0 := by decide
  unfold totalBytes affineBytes promotions
  rw [one, slot (n := a) (by omega), slot (n := b) (by omega),
    slot (n := a + b) (by omega), slot (n := a + 1) (by omega),
    slot (n := (a + b) + (a + 1)) (by omega)]
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, Nat.mul_add]
  have factor (p : Prop) [Decidable p] : 40 * (if p then 1 else 0 : Nat) = if p then 40 else 0 := by
    split <;> rfl
  simp only [factor]
  omega

theorem totalBytes_le {a b : Nat} (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    totalBytes a b ≤ 200 := by
  rw [totalBytes_eq ha hb]
  have bound : promotions a b ≤ 5 := List.countP_le_length
  omega

theorem maximum : totalBytes 4294967295 4294967295 = 200 := by decide +kernel

theorem fits {a b : Nat} (ha : a ≤ 4294967295) (hb : b ≤ 4294967295) :
    heapBase + totalBytes a b ≤ wordModulus := by
  have := totalBytes_le ha hb
  unfold heapBase wordModulus
  omega

end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
