module

public import Fir.Wasm.Concrete.NatShortDivision

/-!
# Reversibility of wide natural division

The two passes of `ResidentNatArithmetic.divWide` replace each input
word by one quotient word and then undo the replacement. The forward
step consumes the high bit of the register, while the backward step
consumes the low bit. Neither needs a log of the subtraction decisions.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.NatDivReversible

abbrev radix : Nat := 2^64
abbrev half : Nat := 2^63

/-- Remainder and the digit in the rotating register. -/
abbrev State := Nat × Nat

def Valid (y : Nat) (s : State) := s.1 < y ∧ s.2 < radix

def forward (y : Nat) (s : State) : State :=
  let v := 2 * s.1 + s.2 / half
  if y ≤ v then (v - y, 2 * (s.2 % half) + 1) else (v, 2 * (s.2 % half))

def backward (y : Nat) (s : State) : State :=
  let v := s.1 + (if s.2 % 2 = 1 then y else 0)
  (v / 2, (v % 2) * half + s.2 / 2)

theorem oneBit {y : Nat} {s : State} (h : Valid y s) :
    Valid y (forward y s) ∧ backward y (forward y s) = s ∧
    ∃ b < 2, (forward y s).1 * radix + (forward y s).2 + (y * b) * radix =
      2 * (s.1 * radix + s.2) + b := by
  rcases s with ⟨r,d⟩
  simp only [Valid, forward, backward, radix, half] at *
  split
  · refine ⟨⟨by omega, by omega⟩, ?_, 1, by decide, ?_⟩
    · simp only [ite_eq_left (show (2 * (d % 2^63) + 1) % 2 = 1 by omega)]
      apply Prod.ext <;> simp only <;> omega
    · rw [Nat.mul_one]; omega
  · refine ⟨⟨by omega, by omega⟩, ?_, 0, by decide, ?_⟩
    · simp only [ite_eq_right (show (2 * (d % 2^63)) % 2 ≠ 1 by omega)]
      apply Prod.ext <;> simp only <;> omega
    · rw [Nat.mul_zero]; omega

def steps (f : State → State) : Nat → State → State
  | 0, s => s
  | k+1, s => f (steps f k s)

theorem undo {y : Nat} {s : State} (h : Valid y s) (k : Nat) :
    Valid y (steps (forward y) k s) ∧
    steps (backward y) k (steps (forward y) k s) = s := by
  have move (f : State → State) (a : State) (n : Nat) :
      steps f (n+1) a = steps f n (f a) := by
    induction n with
    | zero => rfl
    | succ i ih => exact congrArg f ih
  induction k with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    obtain ⟨ok, inv, _⟩ := oneBit ih.1
    exact ⟨ok, by rw [move, steps, inv, ih.2]⟩

private theorem combine (y q b z r d r' d' : Nat)
    (ih : r * radix + d + y * q * radix = z + q)
    (bit : r' * radix + d' + y * b * radix = 2 * (r * radix + d) + b) :
    r' * radix + d' + y * (q * 2 + b) * radix = z * 2 + (q * 2 + b) := by
  calc
    _ = r' * radix + d' + y * b * radix + (y * q * radix) * 2 := by grind
    _ = (r * radix + d + y * q * radix) * 2 + b := by rw [bit]; grind
    _ = _ := by rw [ih]; grind

/-- The extra low term is the quotient prefix occupying the consumed bits
of the register. After 64 steps it is the entire register. -/
theorem scanInvariant {y : Nat} {s : State} (h : Valid y s) (k : Nat) :
    let t := steps (forward y) k s
    ∃ q < 2^k, t.1 * radix + t.2 + (y * q) * radix =
      (s.1 * radix + s.2) * 2^k + q := by
  induction k with
  | zero => exact ⟨0, by decide, by simp [steps]⟩
  | succ k ih =>
    obtain ⟨q, lt, eq⟩ := ih
    obtain ⟨_, _, b, hb, bit⟩ := oneBit (undo h k).1
    refine ⟨q * 2 + b, by rw [Nat.pow_succ]; omega, ?_⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc (s.1 * radix + s.2)]
    exact combine y q b _ _ _ _ _ eq bit

theorem word {y : Nat} {s : State} (h : Valid y s) :
    let u := s.1 * radix + s.2
    steps (forward y) 64 s = (u % y, u / y) ∧
    steps (backward y) 64 (u % y, u / y) = s := by
  intro u
  obtain ⟨q, hq, eq⟩ := scanInvariant h 64
  obtain ⟨⟨hr, hd⟩, restore⟩ := undo h 64
  let t := steps (forward y) 64 s
  have id : t.2 = q ∧ t.1 + y * q = u := by
    unfold t u
    simp only [radix] at eq hd ⊢
    omega
  have div : u / y = q := by
    rw [← id.2, Nat.add_mul_div_left _ _ (by omega : 0 < y), Nat.div_eq_of_lt hr, Nat.zero_add]
  have result : t = (u % y, u / y) := by
    have := Nat.mod_add_div u y
    rw [div] at this
    exact Prod.ext (by omega) (id.1.trans div.symm)
  exact ⟨result, by rw [← result]; exact restore⟩

/-- The scan uses the leading b-1 words as the initial remainder. Reading
the remaining n digits high to low amounts to visiting the higher prefix
first, then bringing down the low word. -/
def scan (y : Nat) : Nat → Nat → State
  | 0, x => (x, 0)
  | n+1, x =>
    let p := scan y n (x / radix)
    let digit := steps (forward y) 64 (p.1, x % radix)
    (digit.1, p.2 * radix + digit.2)

/-- The reverse scan starts at the least significant quotient digit. -/
def restore (y : Nat) : Nat → State → Nat
  | 0, p => p.1
  | n+1, p =>
    let digit := steps (backward y) 64 (p.1, p.2 % radix)
    restore y n (digit.1, p.2 / radix) * radix + digit.2

private theorem join {x y : Nat} (hy : 0 < y) :
    let a := x / radix
    let u := (a % y) * radix + x % radix
    u % y = x % y ∧ a / y * radix + u / y = x / y := by
  intro a u
  have eq : x = u + y * (a / y * radix) := by
    calc
      x = a * radix + x % radix := by unfold a radix; omega
      _ = (a % y + y * (a / y)) * radix + x % radix := by rw [Nat.mod_add_div]
      _ = _ := by unfold u; grind
  have rem : x % y = u % y := by
    conv => lhs; rw [eq, Nat.add_mul_mod_self_left]
  have div : x / y = u / y + a / y * radix := by
    conv => lhs; rw [eq, Nat.add_mul_div_left _ _ hy]
  exact ⟨rem.symm, by rw [div, Nat.add_comm]⟩

/-- Exact answer and recovery of every original digit. This includes
leading zero quotient words and a zero remainder. -/
theorem scan_restore {x y n : Nat} (small : x / radix^n < y) :
    scan y n x = (x % y, x / y) ∧ restore y n (scan y n x) = x := by
  have hy : 0 < y := Nat.zero_lt_of_lt small
  induction n generalizing x with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at small
    exact ⟨Prod.ext (Nat.mod_eq_of_lt small).symm (Nat.div_eq_of_lt small).symm, rfl⟩
  | succ n ih =>
    have prev : x / radix / radix^n < y := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
      exact small
    obtain ⟨ans, undoHigh⟩ := ih prev
    let a := x / radix
    let u := (a % y) * radix + x % radix
    have h : Valid y (a % y, x % radix) := ⟨Nat.mod_lt _ hy, Nat.mod_lt _ (by decide)⟩
    obtain ⟨next, undoLow⟩ := word h
    change steps (forward y) 64 (a % y, x % radix) = (u % y, u / y) at next
    have fits : u / y < radix := by
      have ok := (undo h 64).1
      rw [next] at ok
      exact ok.2
    have step : scan y (n+1) x = (u % y, (a / y) * radix + u / y) := by
      simp only [scan, ans, a, u] at *
      rw [next]
    refine ⟨step.trans (Prod.ext (join (x := x) hy).1 (join (x := x) hy).2), ?_⟩
    rw [step, restore]
    have low : (a / y * radix + u / y) % radix = u / y := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fits]
    have high : (a / y * radix + u / y) / radix = a / y := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt fits, Nat.zero_add]
    change steps (backward y) 64 (u % y, u / y) = (a % y, x % radix) at undoLow
    simp only [low, high, undoLow]
    rw [ans] at undoHigh
    rw [undoHigh]
    unfold radix
    omega

/-- For canonical operands the emission loop starts at word a-b, with a
and b the positive word counts. The top b-1 words fit below the divisor. -/
private theorem prefix_lt {x y : Nat} (large : 2^64 ≤ y) (order : y < x) :
    x / radix^(x.log2/64 - y.log2/64 + 1) < y := by
  let n := x.log2/64 - y.log2/64 + 1
  have bound : x < 2^(x.log2+1) := Nat.lt_log2_self
  have low := Nat.log2_self_le (by omega : y ≠ 0)
  have mono : y.log2 ≤ x.log2 := (Nat.le_log2 (by omega : x ≠ 0)).mpr (by omega)
  apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < radix))).mpr
  apply Nat.lt_of_lt_of_le bound
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (radix^n) low)
  unfold radix
  rw [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

open Fir.Wasm.Concrete

/-- Count down from the last possible limb. The leaf at index zero tests
the immediate threshold. All other nonzero limbs force allocation. -/
def measure (z : Nat) : Nat → Nat
  | 0 => if z % radix < 2^31 then 0 else 40
  | i+1 => if z / radix^(i+1) % radix = 0 then measure z i else 32 + 8 * (i+2)

theorem measure_exact {z i : Nat} (fits : z < radix^(i+1)) :
    measure z i = naturalAllocationBytes z := by
  have limit : Fir.LeanIR.Impure.maxTaggedPayload = 2^31-1 := rfl
  induction i with
  | zero =>
    rw [Nat.pow_one] at fits
    have count : (naturalLimbs z).length = 1 := by
      rw [NatShortDivision.limb_count]
      by_cases zero : z = 0
      · subst z; decide
      have low := Nat.log2_self_le zero
      have : z.log2 < 64 := Nat.lt_of_not_ge fun ge =>
        (Nat.not_le_of_lt fits) (Nat.le_trans (Nat.pow_le_pow_right (by decide) ge) low)
      omega
    rw [measure, Nat.mod_eq_of_lt fits, naturalAllocationBytes, limit, count]
    change (if z < 2^31 then 0 else 40) = (if z ≤ 2^31-1 then 0 else 40)
    split <;> split <;> omega
  | succ i ih =>
    have pos : 0 < radix^(i+1) := Nat.pow_pos (by decide)
    have digit : z / radix^(i+1) < radix := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rwa [Nat.mul_comm, ← Nat.pow_succ]
    rw [measure, Nat.mod_eq_of_lt digit]
    split
    · exact ih ((Nat.div_eq_zero_iff_lt pos).mp ‹_›)
    · have low : radix^(i+1) ≤ z := Nat.le_of_not_gt fun lt => by
        exact ‹z / radix^(i+1) ≠ 0› (Nat.div_eq_of_lt lt)
      have count := naturalLimbs_length_eq_of_pow_bounds (width := i+2)
        (by omega) low fits
      have big : 2^31 ≤ z := Nat.le_trans (by decide : 2^31 ≤ radix)
        (Nat.le_trans (Nat.le_self_pow (by omega : i+1 ≠ 0) radix) low)
      rw [naturalAllocationBytes, limit, ite_eq_right (by omega), count]
      unfold align8 headerBytes naturalLimbBytes
      omega

/-- The arithmetic of both passes, including exact public allocation.
The indices are those used by divScan and divMeasure. This does not
assert execution of the emitted instructions. -/
theorem wide_result {x y : Nat} (large : 2^64 ≤ y) (order : y < x) :
    let a := (naturalLimbs x).length
    let b := (naturalLimbs y).length
    let p := scan y (a-b+1) x
    p = (x % y, x / y) ∧ restore y (a-b+1) p = x ∧
      measure p.2 (a-b) = naturalAllocationBytes (x / y) ∧
      measure p.1 (b-1) = naturalAllocationBytes (x % y) := by
  intro a b p
  have n : a-b = x.log2/64 - y.log2/64 := by
    unfold a b
    rw [NatShortDivision.limb_count, NatShortDivision.limb_count]; omega
  have small : x / radix^(a-b+1) < y := by
    rw [n]
    exact prefix_lt large order
  obtain ⟨ans, undoAll⟩ := scan_restore small
  refine ⟨ans, undoAll, ?_⟩
  change p = (x % y, x / y) at ans
  rw [ans]
  have lt : x / y < radix^(a-b+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < y)).mpr
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < radix))).mp small
  have rem : x % y < radix^(b-1+1) := by
    have pos : 0 < b := by unfold b; rw [NatShortDivision.limb_count]; omega
    rw [Nat.sub_add_cancel pos]
    exact Nat.lt_trans (Nat.mod_lt _ (by omega))
      (naturalLimbs_pow_bounds y (by omega)).2
  exact ⟨measure_exact lt, measure_exact rem⟩

end FirTalos.Binary.NatDivReversible
