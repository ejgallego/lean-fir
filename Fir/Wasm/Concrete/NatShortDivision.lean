import Fir.Wasm.Concrete.NatQuotientEstimate
import Fir.Wasm.Concrete.NatQuotientDigits
import Fir.Wasm.Concrete.NaturalAllocationCorrectness

/-!
# Arithmetic of the resident short-quotient path

Prove the estimate, correction loop, measured output width and truncated
write together for every dividend above a multi-limb divisor with bit
length difference below 32. This proof is about arithmetic, independent
of a particular memory or the execution of the emitted instructions.
-/

namespace Fir.Wasm.Concrete.NatShortDivision

open NatQuotientEstimate NatQuotientDigits

/-- Canonical limb count, including the zero representation. -/
theorem limb_count (n : Nat) : (naturalLimbs n).length = n.log2 / 64 + 1 := by
  by_cases zero : n = 0
  · subst n
    rw [naturalLimbs]
    simp [UInt64.size]
  obtain ⟨lo, hi⟩ := naturalLimbs_pow_bounds n (by omega)
  rw [show UInt64.size = 2^64 by rfl, ← Nat.pow_mul] at lo hi
  have := (Nat.le_log2 zero).2 lo
  have := (Nat.log2_lt zero).2 hi
  omega

private def top (n : Nat) := n / UInt64.size ^ ((naturalLimbs n).length - 1)

/-- Normalization uses the top limb and, only for a nonzero shift,
the high bits of the preceding limb. -/
def normalizedTop (n : Nat) : Nat :=
  let skip := (naturalLimbs n).length - 2
  let shift := 64 * (naturalLimbs n).length - (n.log2 + 1)
  if shift = 0 then top n
  else top n * 2 ^ shift + (n / UInt64.size ^ skip % UInt64.size) / 2 ^ (64 - shift)

theorem normalizedTop_eq {n : Nat} (h : 2^64 ≤ n) :
    normalizedTop n = n / 2 ^ (n.log2 - 63) := by
  have big := (Nat.le_log2 (by omega : n ≠ 0)).2 h
  have size := limb_count n
  let k := (naturalLimbs n).length - 2
  let s := 64 * (naturalLimbs n).length - (n.log2 + 1)
  have shifts : s < 64 := by omega
  have before : (naturalLimbs n).length - 1 = k + 1 := by omega
  have cut : n.log2 - 63 = 64 * k + (64 - s) := by omega
  have radix : UInt64.size = 2 ^ 64 := rfl
  change (if s = 0 then top n
    else top n * 2 ^ s + (n / UInt64.size ^ k % UInt64.size) / 2 ^ (64 - s)) = _
  split
  next zero =>
    unfold top
    rw [radix, ← Nat.pow_mul, show 64 * ((naturalLimbs n).length - 1) = n.log2 - 63 by omega]
  next =>
    let z := n / UInt64.size ^ k
    have topEq : top n = z / UInt64.size := by
      unfold top z
      rw [before, Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [topEq, cut, Nat.pow_add, Nat.pow_mul, ← radix, ← Nat.div_div_eq_div_mul]
    have splitZ : z = z % UInt64.size + (z / UInt64.size * 2 ^ s) * 2 ^ (64 - s) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega), ← radix,
        Nat.mul_comm (z / UInt64.size), Nat.mod_add_div]
    exact (calc
      z / 2 ^ (64 - s) =
          (z % UInt64.size + (z / UInt64.size * 2 ^ s) * 2 ^ (64 - s)) / 2 ^ (64 - s) :=
        congrArg (· / 2 ^ (64 - s)) splitZ
      _ = _ := by rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]; exact Nat.add_comm _ _).symm

def estimate (x y : Nat) :=
  (normalizedTop x / 2 ^ (32 - (x.log2 - y.log2))) / (normalizedTop y / 2 ^ 32)

theorem estimate_eq {x y : Nat} (hxy : y ≤ x) (hy : 2^64 ≤ y)
    (short : x.log2 - y.log2 < 32) : estimate x y = quotientEstimate x y := by
  obtain ⟨num, den⟩ := normalized_top_divisions hxy hy short
  unfold estimate
  rw [normalizedTop_eq (Nat.le_trans hy hxy), normalizedTop_eq hy, num, den]
  rfl

/-- The extra high part is either absent or exactly one limb. -/
private def high (x y : Nat) :=
  if (naturalLimbs x).length = (naturalLimbs y).length then 0 else top x

private theorem high_eq {x y : Nat} (hxy : y ≤ x) (hy : 2^64 ≤ y)
    (short : x.log2 - y.log2 < 32) :
    high x y = x / base ^ (2 * (naturalLimbs y).length) := by
  have log := (Nat.le_log2 (by omega : x ≠ 0)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) hxy)
  have := limb_count x
  have := limb_count y
  rw [Nat.pow_mul, show base ^ 2 = UInt64.size by rfl]
  unfold high
  split
  next eq => rw [← eq, Nat.div_eq_of_lt (naturalLimbs_pow_bounds x (by omega)).2]
  next =>
    unfold top
    rw [show (naturalLimbs x).length - 1 = (naturalLimbs y).length by omega]

/-- Every rejected candidate decrements the estimate and retries. Zero
fuel is an explicit failure, which the three-pass theorem rules out. -/
def correct (x y q : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    if (pass x y q (2 * (naturalLimbs y).length)).borrow ≤ high x y
    then some q else correct x y (q-1) n

theorem corrected {x y : Nat} (hxy : y ≤ x) (hy : 2^64 ≤ y)
    (short : x.log2 - y.log2 < 32) :
    correct x y (estimate x y) 3 = some (x / y) ∧ x / y < base := by
  have pos : 0 < y := by omega
  have fits : y < base ^ (2 * (naturalLimbs y).length) := by
    rw [Nat.pow_mul, show base ^ 2 = UInt64.size by rfl]
    exact (naturalLimbs_pow_bounds y pos).2
  obtain ⟨_, _, _, lo, hi, small⟩ := quotient_estimate_bounds hxy hy short
  rw [estimate_eq hxy hy short]
  change quotientEstimate x y < base at small
  refine ⟨?_, by omega⟩
  suffices ∀ n q, q < base → x / y ≤ q → q < x / y + n →
      correct x y q n = some (x / y) from this 3 _ small lo (by omega)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro q bound le lt
    rw [correct, high_eq hxy hy short]
    simp only [pass_final_carry_iff bound fits, ← Nat.le_div_iff_mul_le pos]
    split
    · congr 1; omega
    · have nonneg := Nat.zero_le (x / y)
      exact ih (q - 1) (by omega) (by omega) (by omega)

/-- The last nonzero digit determines a count of whole 64-bit limbs. -/
def measured (x y q : Nat) := ((pass x y q (2 * (naturalLimbs y).length)).used + 1) / 2

theorem measured_eq {x y : Nat} (pos : 0 < y) (small : x / y < base) :
    measured x y (x / y) = if x % y = 0 then 0 else (naturalLimbs (x % y)).length := by
  let k := 2 * (naturalLimbs y).length
  let r := pass x y (x / y) k
  have fits : y < base ^ k := by
    unfold k
    rw [Nat.pow_mul, show base ^ 2 = UInt64.size by rfl]
    exact (naturalLimbs_pow_bounds y pos).2
  have sub : x - x / y * y = x % y := by rw [Nat.mul_comm, ← Nat.mod_eq_sub_mul_div]
  have out : r.value = x % y := by
    rw [← sub]
    exact pass_write_exact small (Nat.div_mul_le_self x y)
      (by rw [sub]; exact Nat.lt_trans (Nat.mod_lt x pos) fits)
  have valid : r.Valid k := pass_valid small
  change (r.used + 1) / 2 = _
  split
  next zero =>
    by_cases h : 0 < r.used
    · have low := valid.lower h
      have hp : 0 < base ^ (r.used - 1) := Nat.pow_pos base_pos
      omega
    · omega
  next nz =>
    have upper := valid.upper
    have low := valid.lower (by
      apply Nat.lt_of_not_ge
      intro h
      rw [show r.used = 0 by omega, Nat.pow_zero] at upper
      omega)
    rw [out, base, ← Nat.pow_mul] at upper low
    have := (Nat.le_log2 nz).2 low
    have := (Nat.log2_lt nz).2 upper
    rw [limb_count]
    omega

/-- Use a single wrapping subtraction for a one-word remainder. Otherwise,
write only the even number of digits that fit in the measured result. -/
def remainder (x y q : Nat) : Nat :=
  let n := measured x y q
  if n < 2 then (UInt64.ofNat x - UInt64.ofNat y * UInt64.ofNat q).toNat
  else (pass x y q (2 * n)).value

theorem remainder_eq {x y : Nat} (pos : 0 < y) (small : x / y < base) :
    remainder x y (x / y) = x % y := by
  have width := measured_eq pos small
  unfold remainder
  dsimp only
  split
  next word =>
    have lt : x % y < UInt64.size := by
      split at width
      · unfold UInt64.size; omega
      next nz => rw [limb_count] at width; exact (Nat.log2_lt nz).1 (by omega : (x % y).log2 < 64)
    have h := congrArg UInt64.ofNat (Nat.mod_add_div x y).symm
    rw [UInt64.ofNat_add, UInt64.ofNat_mul] at h
    rw [h, UInt64.add_sub_cancel, UInt64.toNat_ofNat_of_lt' lt]
  next many =>
    have fits : x % y < base ^ (2 * measured x y (x / y)) := by
      split at width
      · omega
      next nz =>
        rw [width, Nat.pow_mul, show base ^ 2 = UInt64.size by rfl]
        exact (naturalLimbs_pow_bounds _ (by omega)).2
    have sub : x - x / y * y = x % y := by rw [Nat.mul_comm, ← Nat.mod_eq_sub_mul_div]
    rw [pass_write_exact small (Nat.div_mul_le_self x y) (by rw [sub]; exact fits), sub]

/-- The arithmetic result and the single requested extent. The write
branch allocates from the measured count before reconstructing the value. -/
def run (quotient : Bool) (x y : Nat) : Option (Nat × Nat) :=
  (correct x y (estimate x y) 3).map fun q =>
    if quotient then (q, naturalAllocationBytes q) else
      let n := measured x y q
      let r := remainder x y q
      (r, if n < 2 then naturalAllocationBytes r else align8 (headerBytes + naturalLimbBytes * n))

theorem exact_result {x y : Nat} (hxy : y ≤ x) (hy : 2^64 ≤ y)
    (short : x.log2 - y.log2 < 32) :
    run true x y = some (x / y, naturalAllocationBytes (x / y)) ∧
    run false x y = some (x % y, naturalAllocationBytes (x % y)) := by
  obtain ⟨ok, bound⟩ := corrected hxy hy short
  have pos : 0 < y := by omega
  simp only [run, ok, Option.map_some, Bool.false_eq_true, ↓reduceIte, remainder_eq pos bound, true_and]
  split
  · rfl
  next many =>
    have width := measured_eq pos bound
    split at width
    · omega
    next nz =>
      rw [width] at many ⊢
      have large : ¬ x % y ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
        intro small
        have := (Nat.log2_lt nz).2 (by
          unfold Fir.LeanIR.Impure.maxTaggedPayload at small
          omega : x % y < 2^64)
        rw [limb_count] at many
        omega
      rw [naturalAllocationBytes, ite_eq_right large]

/-- Difference of two potentially wrapped counts, when the difference
itself fits in an unsigned register. -/
private theorem word_delta {a b : Nat} (le : b ≤ a) (lt : a - b < UInt32.size) :
    (UInt32.ofNat a - UInt32.ofNat b).toNat = a - b := by
  have h := congrArg UInt32.ofNat (Nat.sub_add_cancel le)
  rw [UInt32.ofNat_add] at h
  rw [← h, UInt32.add_sub_cancel, UInt32.toNat_ofNat_of_lt' lt]

/-- Both unsigned guards accept every immediate quotient on this branch,
even if computing each individual bit length wrapped a register. -/
theorem immediate_quotient {x y : Nat} (hxy : y ≤ x) (hy : 2^64 ≤ y)
    (small : x / y ≤ maxImmediatePayload) :
    (UInt32.ofNat (naturalLimbs x).length - UInt32.ofNat (naturalLimbs y).length).toNat < 2 ∧
    (UInt32.ofNat (x.log2 + 1) - UInt32.ofNat (y.log2 + 1)).toNat < 32 ∧
    run true x y = some (x / y, 0) := by
  have short := quotient_lt_two31_implies_short hxy hy (by unfold maxImmediatePayload at small; omega)
  have := (Nat.le_log2 (by omega : x ≠ 0)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) hxy)
  refine ⟨?_, ?_, ?_⟩
  · rw [limb_count, limb_count, word_delta (by omega) (by unfold UInt32.size; omega)]
    omega
  · rw [word_delta (by omega) (by unfold UInt32.size; omega)]
    omega
  · change x / y ≤ Fir.LeanIR.Impure.maxTaggedPayload at small
    rw [(exact_result hxy hy short).1, naturalAllocationBytes, ite_eq_left small]

end Fir.Wasm.Concrete.NatShortDivision
