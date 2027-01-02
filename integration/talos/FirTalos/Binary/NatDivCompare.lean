module

public import Std

/-! # The high-to-low comparison in the wide remainder loop -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Binary.NatDivCompare

def digit (x i : Nat) := UInt64.ofNat (x / 2^(64*i))

/-- The comparison local starts at one. Only the first unequal digit
can change it. -/
def ge (x y : Nat) : Nat → Bool
  | 0 => true
  | i+1 => if digit x i ≠ digit y i then decide (digit y i < digit x i) else ge x y i

private theorem join (x i : Nat) :
    x % 2^(64*(i+1)) = (digit x i).toNat * 2^(64*i) + x % 2^(64*i) := by
  have h := Nat.mod_add_div (x % (2^(64*i) * 2^64)) (2^(64*i))
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h
  rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (digit x i).toNat, Nat.add_comm]
  exact h.symm

theorem ge_correct (x y n : Nat) :
    ge x y n = true ↔ y % 2^(64*n) ≤ x % 2^(64*n) := by
  induction n with
  | zero => simp [ge, Nat.mod_one]
  | succ i ih =>
    have p : 0 < 2^(64*i) := Nat.pow_pos (by decide)
    have hx := Nat.mod_lt x p
    have hy := Nat.mod_lt y p
    have strict (a b : Nat) (lt : a < b) : a * 2^(64*i) + 2^(64*i) ≤ b * 2^(64*i) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ lt
    rw [ge, join, join]
    split
    next neq =>
      rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
      rcases Nat.lt_or_gt_of_ne (mt UInt64.toNat_inj.mp neq) with lt | gt
      · have := strict _ _ lt
        omega
      · have := strict _ _ gt
        omega
    next eq =>
      have same := Decidable.not_not.mp eq
      rw [same, ih]
      omega

/-- A nonzero carry forces subtraction, since the divisor fits in the
register. Without a carry, the first unequal digit decides. -/
theorem subtract_iff {y n : Nat} (fits : y < 2^(64*n)) (v : Nat) :
    (v / 2^(64*n) ≠ 0 ∨ ge v y n = true) ↔ y ≤ v := by
  rw [ge_correct, Nat.mod_eq_of_lt fits]
  by_cases lt : v < 2^(64*n)
  · rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]; simp
  have pos := Nat.div_pos (Nat.le_of_not_gt lt) (Nat.pow_pos (by decide : 0 < 2))
  omega

/-- The extra high carry can be discarded after conditional subtraction.
Even if the left shift overflowed the register, modular subtraction on
the low words gives the exact next remainder. -/
theorem wrapped_step {y n r bit : Nat} (fits : y < 2^(64*n))
    (valid : r < y) (small : bit ≤ 1) :
    let m := 2^(64*n)
    let v := 2*r + bit
    let take := v / m ≠ 0 ∨ ge v y n = true
    let out := if take then (v % m + m - y) % m else v % m
    out = v % y ∧ out < y ∧
      (if take then 1 else 0) = v / y ∧
      out + (if take then y else 0) = v := by
  intro m v take out
  have bound : v < 2*y := by unfold v; omega
  have pos : 0 < y := by omega
  have splitAt : take ↔ y ≤ v := subtract_iff fits v
  by_cases h : take
  · have le := splitAt.mp h
    have div : v / y = 1 := Nat.div_eq_of_lt_le (by simpa using le) (by simpa [Nat.mul_comm] using bound)
    have rem := Nat.mod_add_div v y
    rw [div, Nat.mul_one] at rem
    have crossed : out = v - y := by
      unfold out
      rw [ite_eq_left h]
      by_cases over : v < m
      · rw [Nat.mod_eq_of_lt over, show v + m - y = v - y + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by unfold m; omega)]
      · have wrap : v % m = v - m := by
          have eq : v = v - m + m := by omega
          conv => lhs; rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold m; omega)]
        rw [wrap, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by unfold m; omega)]
    rw [div, ite_eq_left h, ite_eq_left h]
    omega
  · have lt := Nat.lt_of_not_ge (mt splitAt.mpr h)
    unfold out
    rw [ite_eq_right h, Nat.mod_eq_of_lt (Nat.lt_trans lt fits), Nat.mod_eq_of_lt lt,
      Nat.div_eq_of_lt lt, ite_eq_right h, ite_eq_right h]
    exact ⟨rfl, lt, rfl, rfl⟩

end FirTalos.Binary.NatDivCompare
