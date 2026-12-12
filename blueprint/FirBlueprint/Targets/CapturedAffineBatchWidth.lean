import FirBlueprint.Targets.CapturedAffineBatchExecution
import FirBlueprint.Targets.CapturedListWidth

/-! Sharp batch sizes for rectangular input domains. The top right
corner maximizes each of the five allocations independently. -/

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.NatFragment
open private same_width from FirBlueprint.Targets.CapturedListWidth

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch

def Completes (gas : Nat) (pairs : List Args) : Prop :=
  evaluate? capturedAffineNat gas pairs =
    some (answers pairs, .done (heapBase + cost pairs) (3 * pairs.length))

theorem completes_iff (gas : Nat) (pairs : List Args) :
    Completes gas pairs ↔ (pairs = [] ∨ 0 < gas) ∧ heapBase + cost pairs ≤ wordModulus := by
  simp [Completes, done_iff]

private theorem bounded {pairs : List Args} {x y : Nat}
    (h : ∀ p ∈ pairs, p.1 ≤ x ∧ p.2 ≤ y) :
    cost pairs ≤ totalBytes x y * pairs.length := by
  induction pairs with
  | nil => simp [cost]
  | cons p pairs ih =>
    obtain ⟨a, b⟩ := p
    have le := h (a, b) (by simp)
    have mono := Multi.plan.monotone le.1 le.2
    rw [← plan_eq, ← plan_eq] at mono
    have tail := ih (fun q mem => h q (by simp [mem]))
    rw [cost, List.length_cons, Nat.mul_succ]
    dsimp only at mono
    omega

theorem repeated_cost (n x y : Nat) : cost (List.replicate n (x, y)) = totalBytes x y * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, cost, ih, Nat.mul_succ, Nat.add_comm]

theorem rectangle_iff (x y n gas : Nat) :
    (∀ pairs : List Args, pairs.length = n → (∀ p ∈ pairs, p.1 ≤ x ∧ p.2 ≤ y) →
      Completes gas pairs) ↔
      (n = 0 ∨ 0 < gas) ∧ heapBase + totalBytes x y * n ≤ wordModulus := by
  constructor
  · intro always
    have ok := (completes_iff ..).mp (always (List.replicate n (x, y)) (by simp)
      (by intro p mem; have := (List.mem_replicate.mp mem).2; subst p; simp))
    rw [repeated_cost, ← List.length_eq_zero_iff, List.length_replicate] at ok
    exact ok
  · rintro ⟨depth, room⟩ pairs rfl small
    rw [completes_iff, ← List.length_eq_zero_iff]
    exact ⟨depth, Nat.le_trans (Nat.add_le_add_left (bounded small) _) room⟩

theorem maximum_width {k : Nat} (positive : 0 < k) :
    totalBytes (UInt64.size ^ k - 1) (UInt64.size ^ k - 1) = 184 + 40 * k := by
  let top := UInt64.size ^ k - 1
  have large : UInt64.size ≤ UInt64.size ^ k := Nat.le_self_pow (by omega) _
  have limb (n : Nat) (lo : UInt64.size ^ k ≤ n) (hi : n ≤ 3 * UInt64.size ^ k) :
      naturalAllocationBytes n = 40 + 8 * k := by
    have below : n < UInt64.size ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_right (by decide)
        (Nat.lt_of_lt_of_le (by decide) large))
    have width := naturalLimbs_length_eq_of_pow_bounds (width := k + 1) (by omega) lo below
    have big := Nat.lt_of_lt_of_le (show maxImmediatePayload < UInt64.size by decide)
      (large.trans lo)
    rw [price_eq, ite_eq_right (Nat.not_le.mpr big), width]
    omega
  change 18446744073709551616 ≤ _ at large
  rw [totalBytes, affineBytes, same_width positive, show naturalAllocationBytes 1 = 0 by rfl,
    limb (top + top) (by unfold top; omega) (by unfold top; omega),
    limb (top + 1) (by unfold top; omega) (by unfold top; omega),
    limb ((top + top) + (top + 1)) (by unfold top; omega) (by unfold top; omega)]
  omega

theorem width_iff {k : Nat} (positive : 0 < k) (n gas : Nat) :
    (∀ pairs : List Args, pairs.length = n →
      (∀ p ∈ pairs, (naturalLimbs p.1).length ≤ k ∧ (naturalLimbs p.2).length ≤ k) →
      Completes gas pairs) ↔
      (n = 0 ∨ 0 < gas) ∧ heapBase + (184 + 40 * k) * n ≤ wordModulus := by
  have pos : 0 < UInt64.size ^ k := Nat.pow_pos (by decide)
  have eq (a : Nat) : (naturalLimbs a).length ≤ k ↔ a ≤ UInt64.size ^ k - 1 := by
    rw [width_bound positive]; omega
  simp only [eq, rectangle_iff, maximum_width positive]

theorem uint32_iff (n gas : Nat) :
    (∀ pairs : List Args, pairs.length = n → (∀ p ∈ pairs, p.1 ≤ 4294967295 ∧ p.2 ≤ 4294967295) →
      Completes gas pairs) ↔ (n = 0 ∨ 0 < gas) ∧ n ≤ 21474831 := by
  rw [rectangle_iff, maximum, heapBase, wordModulus]
  omega

theorem uint64_iff (n gas : Nat) :
    (∀ pairs : List Args, pairs.length = n →
      (∀ p ∈ pairs, p.1 ≤ 18446744073709551615 ∧ p.2 ≤ 18446744073709551615) →
      Completes gas pairs) ↔ (n = 0 ∨ 0 < gas) ∧ n ≤ 19173956 := by
  rw [rectangle_iff, maximum64, heapBase, wordModulus]
  omega

private theorem after_max (n x : Nat) (room : heapBase + totalBytes x x * n ≤ wordModulus) :
    evaluate? capturedAffineNat 1 (List.replicate n (x, x) ++ [(x, x)]) =
      let tail := predict 1 (heapBase + totalBytes x x * n) (3 * n) [(x, x)]
      some (List.replicate n (sourceAffineNat x x) ++ tail.1, tail.2) := by
  rw [evaluate_eq, paid_prefix (by decide) (by rwa [repeated_cost]), repeated_cost,
    List.length_replicate, Nat.zero_add]
  simp [answers]

/-- At the first excluded UInt32 length, the second operand of the
last call fails to marshal, before entering its function body. -/
theorem first_uint32 (n : Nat) (count : n = 21474831) :
    evaluate? capturedAffineNat 1
        (List.replicate (n+1) (4294967295, 4294967295)) =
      some (List.replicate n 12884901886, .input (.target (.addressSpaceExhausted 4294967304))) := by
  rw [List.replicate_succ', after_max _ _ (by rw [maximum, count]; decide), maximum, count]
  have tail : predict 1 4294967224 64424493 [(4294967295, 4294967295)] =
      ([], .input (.target (.addressSpaceExhausted 4294967304))) := rfl
  change predict 1 (heapBase + 200 * 21474831) (3 * 21474831) _ = _ at tail
  simp only [tail, List.append_nil]
  rfl

/-- At the first excluded UInt64 length, the first sum ends exactly
at the address-space limit and the second sum traps. -/
theorem first_uint64 (n : Nat) (count : n = 19173956) :
    evaluate? capturedAffineNat 1
        (List.replicate (n+1) (18446744073709551615, 18446744073709551615)) =
      some (List.replicate n 55340232221128654846, .trap 4294967296 4294967344 57521869) := by
  rw [List.replicate_succ', after_max _ _ (by rw [maximum64, count]; decide), maximum64, count]
  have tail : predict 1 4294967168 57521868 [(18446744073709551615, 18446744073709551615)] =
      ([], .trap 4294967296 4294967344 57521869) := by cbv
  change predict 1 (heapBase + 224 * 19173956) (3 * 19173956) _ = _ at tail
  simp only [tail, List.append_nil]
  rfl


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch
