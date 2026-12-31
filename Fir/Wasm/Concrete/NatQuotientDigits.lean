module

public import Init
public import Lean.Elab.Tactic.Omega

/-!
# Subtraction in the short-quotient division loop

The resident helper scans the input words from low to high. For each
32-bit digit it complements the minuend, adds the product and incoming
borrow, and complements the low half of the sum. The high half is the
outgoing borrow. `Scan.value` records the resulting digits for the proof.
Only the borrow and the index of the last nonzero digit are needed to
check the quotient and measure the output.
-/

@[expose] public section

namespace Fir.Wasm.Concrete.NatQuotientDigits

def base : Nat := 2 ^ 32

theorem base_pos : 0 < base := by decide

def digitIntermediate (x y q c : Nat) : Nat := y * q + c + (base - 1 - x)

def digitStep (x y q c : Nat) : Nat × Nat :=
  let v := digitIntermediate x y q c
  (base - 1 - v % base, v / base)

/-- The product and both additions fit in the unsigned 64-bit local. -/
theorem digitStep_bounds {x y q c : Nat} (hy : y < base) (hq : q < base) (hc : c < base) :
    (digitStep x y q c).1 < base ∧ (digitStep x y q c).2 < base ∧
    digitIntermediate x y q c < 2 ^ 64 := by
  have hp := Nat.mul_le_mul (show y ≤ base - 1 by omega) (show q ≤ base - 1 by omega)
  have hv : digitIntermediate x y q c < base * base := by
    have : (base - 1) * (base - 1) + (base - 1) + (base - 1) < base * base := by decide
    unfold digitIntermediate
    omega
  exact ⟨by unfold digitStep; dsimp; omega, (Nat.div_lt_iff_lt_mul base_pos).2 hv, hv⟩

theorem digitStep_balance {x y q c : Nat} (hx : x < base) :
    (digitStep x y q c).1 + q * y + c = x + base * (digitStep x y q c).2 := by
  let v := digitIntermediate x y q c
  change base - 1 - v % base + q * y + c = x + base * (v / base)
  have hb : v = q * y + c + (base - 1 - x) := by simp [v, digitIntermediate, Nat.mul_comm]
  have := Nat.mod_add_div v base
  have := Nat.mod_lt v base_pos
  omega

structure Scan where
  value : Nat
  borrow : Nat
  used : Nat

/-- Prepending one low digit increases the last nonzero index by one
unless all higher digits are zero. -/
private def prepend (d : Nat) (r : Scan) : Scan :=
  ⟨d + base * r.value, r.borrow, if r.used = 0 ∧ d = 0 then 0 else r.used + 1⟩

@[no_expose] def passAux (x y q : Nat) : Nat → Nat → Scan
  | 0, c => ⟨0, c, 0⟩
  | k + 1, c =>
    let step := digitStep (x % base) (y % base) q c
    prepend step.1 (passAux (x / base) (y / base) q k step.2)

def pass (x y q k : Nat) : Scan := passAux x y q k 0

/-- The scan counts significant digits, including any internal zeros. -/
structure Scan.Valid (r : Scan) (k : Nat) : Prop where
  borrow : r.borrow < base
  width : r.used ≤ k
  upper : r.value < base ^ r.used
  lower : 0 < r.used → base ^ (r.used - 1) ≤ r.value

private theorem valid_prepend {r : Scan} {k d : Nat} (tail : r.Valid k) (hd : d < base) :
    (prepend d r).Valid (k+1) := by
  have bound := tail.upper
  have width := tail.width
  refine ⟨tail.borrow, ?_, ?_, ?_⟩
  · simp only [prepend]; split <;> omega
  · simp only [prepend]
    split
    next h =>
      rw [h.1, Nat.pow_zero] at bound
      simp [h.2, show r.value = 0 by omega]
    next =>
      rw [Nat.pow_succ']
      have := Nat.mul_le_mul_left base bound
      rw [Nat.mul_succ] at this
      omega
  · simp only [prepend]
    split
    · omega
    next h =>
      intro _
      rw [Nat.add_sub_cancel]
      by_cases zero : r.used = 0
      · rw [zero, Nat.pow_zero]; omega
      · have := Nat.mul_le_mul_left base (tail.lower (by omega))
        rw [← Nat.pow_succ', show (r.used - 1).succ = r.used by omega] at this
        omega

/-- The high parts account for both partial scans and the write pass,
which can stop before it reaches the top of the divisor. -/
theorem passAux_invariant {x y q k c : Nat} (hq : q < base) (hc : c < base) :
    let r := passAux x y q k c
    r.Valid k ∧ r.value + q * y + c + base ^ k * (x / base ^ k) =
      x + base ^ k * (q * (y / base ^ k) + r.borrow) := by
  induction k generalizing x y c with
  | zero =>
    exact ⟨⟨hc, Nat.le_refl _, by simp [passAux], by simp [passAux]⟩,
      by simp [passAux, Nat.add_comm]⟩
  | succ k ih =>
    let step := digitStep (x % base) (y % base) q c
    let r := passAux (x / base) (y / base) q k step.2
    have h := digitStep_bounds (x := x % base) (Nat.mod_lt y base_pos) hq hc
    obtain ⟨valid, balance⟩ := ih (x := x / base) (y := y / base) h.2.1
    refine ⟨valid_prepend valid h.1, ?_⟩
    have splitX := Nat.mod_add_div x base
    have splitY : q * y = q * (y % base) + base * (q * (y / base)) := by
      calc
        q * y = q * (y % base + base * (y / base)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [Nat.mul_add]; ac_rfl
    have digit : step.1 + q * (y % base) + c = x % base + base * step.2 :=
      digitStep_balance (Nat.mod_lt x base_pos)
    change step.1 + base * r.value + q * y + c + base ^ (k+1) * (x / base ^ (k+1)) =
      x + base ^ (k+1) * (q * (y / base ^ (k+1)) + r.borrow)
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, splitY]
    calc
      _ = (step.1 + q * (y % base) + c) + base *
          (r.value + q * (y / base) + base ^ k * (x / base / base ^ k)) := by
        simp only [Nat.mul_add]; ac_rfl
      _ = x % base + base * (r.value + q * (y / base) + step.2 +
          base ^ k * (x / base / base ^ k)) := by rw [digit]; simp only [Nat.mul_add]; ac_rfl
      _ = x % base + base * (x / base + base ^ k * (q * (y / base / base ^ k) + r.borrow)) :=
        congrArg (fun z => x % base + base * z) balance
      _ = _ := by rw [Nat.mul_add, ← Nat.add_assoc, splitX, Nat.mul_assoc base (base ^ k)]

theorem pass_valid {x y q k : Nat} (hq : q < base) : (pass x y q k).Valid k :=
  (passAux_invariant hq base_pos).1

/-- The final borrow accepts exactly the candidate quotients below or
equal to the true quotient when all divisor digits have been visited. -/
theorem pass_final_carry_iff {x y q k : Nat} (hq : q < base) (hy : y < base ^ k) :
    (pass x y q k).borrow ≤ x / base ^ k ↔ q * y ≤ x := by
  obtain ⟨valid, eq⟩ := passAux_invariant (x := x) (y := y) (k := k) hq base_pos
  simp only [Nat.div_eq_of_lt hy, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at eq
  have bound := Nat.lt_of_lt_of_le valid.upper (Nat.pow_le_pow_right base_pos valid.width)
  unfold pass
  constructor
  · intro le
    have := Nat.mul_le_mul_left (base ^ k) le
    omega
  · intro le
    apply Nat.le_of_not_gt
    intro gt
    have := Nat.mul_le_mul_left (base ^ k) gt
    rw [Nat.mul_succ] at this
    omega

/-- Replaying only the low output digits reconstructs the whole difference,
even if the divisor is longer than the output. -/
theorem pass_write_exact {x y q k : Nat}
    (hq : q < base) (haccept : q * y ≤ x) (hrem : x - q * y < base ^ k) :
    (pass x y q k).value = x - q * y := by
  obtain ⟨valid, eq⟩ := passAux_invariant (x := x) (y := y) (k := k) hq base_pos
  have bound := Nat.lt_of_lt_of_le valid.upper (Nat.pow_le_pow_right base_pos valid.width)
  have balance : (pass x y q k).value + base ^ k * (x / base ^ k) =
      x - q * y + base ^ k * (q * (y / base ^ k) + (pass x y q k).borrow) := by
    unfold pass
    omega
  change (pass x y q k).value < base ^ k at bound
  have low := congrArg (· % base ^ k) balance
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt hrem] at low
  exact low

end Fir.Wasm.Concrete.NatQuotientDigits
