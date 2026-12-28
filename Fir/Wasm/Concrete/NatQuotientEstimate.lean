import Init
import Lean.Elab.Tactic.Omega

namespace Fir.Wasm.Concrete.NatQuotientEstimate

/-- Both operands lose the same number of low bits. The shifted divisor
still has its highest bit at position 31. -/
def divisorScale (y : Nat) : Nat := 2 ^ (Nat.log2 y - 31)

def quotientEstimate (x y : Nat) : Nat :=
  (x / divisorScale y) / (y / divisorScale y)

/-- The register quotient estimate has a 32-bit divisor, a 63-bit numerator,
and differs from the exact natural quotient by at most two. -/
theorem quotient_estimate_bounds {x y : Nat}
    (hxy : y ≤ x) (hy64 : 2 ^ 64 ≤ y)
    (hshort : Nat.log2 x - Nat.log2 y < 32) :
    let d := divisorScale y
    2 ^ 31 ≤ y / d ∧ y / d < 2 ^ 32 ∧ x / d < 2 ^ 63 ∧
      x / y ≤ quotientEstimate x y ∧
      quotientEstimate x y ≤ x / y + 2 ∧
      quotientEstimate x y < 2 ^ 32 := by
  dsimp only
  let a := Nat.log2 x
  let b := Nat.log2 y
  let s := a - b
  let d := 2 ^ (b - 31)
  have hypos : 0 < y := by omega
  have hba : b ≤ a :=
    (Nat.le_log2 (by omega : x ≠ 0)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) hxy)
  have hs : s < 32 := by omega
  have hb64 : 64 ≤ b := (Nat.le_log2 (by omega)).2 hy64
  have hpowYlo : 2 ^ b ≤ y := Nat.log2_self_le (by omega)
  have hpowYhi : y < 2 ^ (b + 1) := Nat.lt_log2_self (n := y)
  have hpowXhi : x < 2 ^ (a + 1) := Nat.lt_log2_self (n := x)
  have hdpos : 0 < d := by dsimp [d]; exact Nat.pow_pos (by decide)
  have hscale31 : 2 ^ b = d * 2 ^ 31 := by
    calc
      2 ^ b = 2 ^ ((b - 31) + 31) := by congr 1 <;> omega
      _ = 2 ^ (b - 31) * 2 ^ 31 := Nat.pow_add 2 (b - 31) 31
      _ = d * 2 ^ 31 := rfl
  have hscale32 : 2 ^ (b + 1) = 2 ^ 32 * d := by
    calc
      2 ^ (b + 1) = 2 ^ ((b - 31) + 32) := by congr 1 <;> omega
      _ = 2 ^ (b - 31) * 2 ^ 32 := Nat.pow_add 2 (b - 31) 32
      _ = 2 ^ 32 * d := by simp [d, Nat.mul_comm]
  have hdivLow : 2 ^ 31 ≤ y / d := by
    apply (Nat.le_div_iff_mul_le hdpos).2
    rw [Nat.mul_comm (2 ^ 31) d, ← hscale31]
    exact hpowYlo
  have hdivHigh : y / d < 2 ^ 32 := by
    apply (Nat.div_lt_iff_lt_mul hdpos).2
    calc
      y < 2 ^ (b + 1) := hpowYhi
      _ = 2 ^ 32 * d := hscale32
  have hscaleX : 2 ^ (a + 1) = d * 2 ^ (s + 32) := by
    dsimp [d]
    rw [show a + 1 = (b - 31) + (s + 32) by omega, Nat.pow_add]
  have hnumHigh : x / d < 2 ^ (s + 32) := by
    apply (Nat.div_lt_iff_lt_mul hdpos).2
    rw [Nat.mul_comm, ← hscaleX]
    exact hpowXhi
  have hnum63 : x / d < 2 ^ 63 := by
    exact Nat.lt_of_lt_of_le hnumHigh
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  let q := x / y
  let A := x / d
  let B := y / d
  have hBpos : 0 < B := by omega
  have hqmul : q * y ≤ x := by
    dsimp [q]
    exact (Nat.le_div_iff_mul_le hypos).1 (Nat.le_refl _)
  have hqA : q * B ≤ A := by
    apply (Nat.le_div_iff_mul_le hdpos).2
    calc
      q * B * d = q * (B * d) := Nat.mul_assoc q B d
      _ ≤ q * y := Nat.mul_le_mul_left q (Nat.div_mul_le_self y d)
      _ ≤ x := hqmul
  have hquotLow : q ≤ A / B := (Nat.le_div_iff_mul_le hBpos).2 hqA
  have hq_lt_pow : q < 2 ^ (s + 1) := by
    apply (Nat.div_lt_iff_lt_mul hypos).2
    have hscaleRatio : 2 ^ (a + 1) = 2 ^ b * 2 ^ (s + 1) := by
      rw [show a + 1 = b + (s + 1) by omega, Nat.pow_add]
    calc
      x < 2 ^ (a + 1) := hpowXhi
      _ = 2 ^ b * 2 ^ (s + 1) := hscaleRatio
      _ ≤ y * 2 ^ (s + 1) := Nat.mul_le_mul_right _ hpowYlo
      _ = 2 ^ (s + 1) * y := Nat.mul_comm _ _
  have hqPlus : q + 1 ≤ 2 ^ 32 := by
    exact Nat.le_trans (Nat.succ_le_of_lt hq_lt_pow)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hq2B : q + 1 ≤ 2 * B := by
    calc
      q + 1 ≤ 2 ^ 32 := hqPlus
      _ = 2 * 2 ^ 31 := rfl
      _ ≤ 2 * B := Nat.mul_le_mul_left 2 hdivLow
  have hydivUpper : y < (B + 1) * d := by
    dsimp [B]
    exact (Nat.div_lt_iff_lt_mul hdpos).1 (Nat.lt_succ_self _)
  have hqY : x < (q + 1) * y := by
    have hqsucc : q < q + 1 := Nat.lt_succ_self q
    dsimp [q] at hqsucc
    exact (Nat.div_lt_iff_lt_mul hypos).1 hqsucc
  have hAupper : A < (q + 3) * B := by
    have hdivA : A < (q + 1) * (B + 1) := by
      apply (Nat.div_lt_iff_lt_mul hdpos).2
      calc
        x < (q + 1) * y := hqY
        _ < (q + 1) * ((B + 1) * d) :=
          Nat.mul_lt_mul_of_pos_left hydivUpper (Nat.succ_pos q)
        _ = ((q + 1) * (B + 1)) * d := (Nat.mul_assoc _ _ _).symm
    have hfactor : (q + 1) * (B + 1) ≤ (q + 3) * B := by
      calc
        (q + 1) * (B + 1) = (q + 1) * B + (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ (q + 1) * B + 2 * B := Nat.add_le_add_left hq2B _
        _ = ((q + 1) + 2) * B := (Nat.add_mul _ _ _).symm
        _ = (q + 3) * B := by congr 1 <;> omega
    exact Nat.lt_of_lt_of_le hdivA hfactor
  have hquotHigh : A / B ≤ q + 2 := by
    have hlt : A / B < q + 3 := (Nat.div_lt_iff_lt_mul hBpos).2 hAupper
    omega
  have hquot32 : A / B < 2 ^ 32 := by
    apply (Nat.div_lt_iff_lt_mul hBpos).2
    calc
      A < 2 ^ 63 := hnum63
      _ = 2 ^ 32 * 2 ^ 31 := by decide
      _ ≤ 2 ^ 32 * B := Nat.mul_le_mul_left _ hdivLow
  change 2 ^ 31 ≤ B ∧ B < 2 ^ 32 ∧ A < 2 ^ 63 ∧
    q ≤ A / B ∧ A / B ≤ q + 2 ∧ A / B < 2 ^ 32
  exact ⟨hdivLow, hdivHigh, hnum63, hquotLow, hquotHigh, hquot32⟩

theorem quotient_lt_two31_implies_short {x y : Nat}
    (hxy : y ≤ x) (hy64 : 2 ^ 64 ≤ y) (hquot : x / y < 2 ^ 31) :
    Nat.log2 x - Nat.log2 y < 32 := by
  have hx : x < 2 ^ 31 * y := (Nat.div_lt_iff_lt_mul (by omega : 0 < y)).1 hquot
  have bound : x < 2 ^ (Nat.log2 y + 32) := by
    apply Nat.lt_trans hx
    rw [show Nat.log2 y + 32 = 31 + (Nat.log2 y + 1) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide)
  have := (Nat.log2_lt (by omega : x ≠ 0)).2 bound
  omega

theorem normalized_top_divisions {x y : Nat}
    (hxy : y ≤ x) (hy64 : 2 ^ 64 ≤ y)
    (hshort : Nat.log2 x - Nat.log2 y < 32) :
    let s := Nat.log2 x - Nat.log2 y
    let d := divisorScale y
    (x / 2 ^ (Nat.log2 x - 63)) / 2 ^ (32 - s) = x / d ∧
      (y / 2 ^ (Nat.log2 y - 63)) / 2 ^ 32 = y / d := by
  dsimp only
  let a := Nat.log2 x
  let b := Nat.log2 y
  let s := a - b
  let d := 2 ^ (b - 31)
  have hba : b ≤ a :=
    (Nat.le_log2 (by omega : x ≠ 0)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) hxy)
  have hb64 : 64 ≤ b := (Nat.le_log2 (by omega)).2 hy64
  have hs : s < 32 := by omega
  have hDenX : 2 ^ (a - 63) * 2 ^ (32 - s) = d := by
    change 2 ^ (a - 63) * 2 ^ (32 - s) = 2 ^ (b - 31)
    rw [show b - 31 = (a - 63) + (32 - s) by omega]
    exact (Nat.pow_add 2 (a - 63) (32 - s)).symm
  have hDenY : 2 ^ (b - 63) * 2 ^ 32 = d := by
    change 2 ^ (b - 63) * 2 ^ 32 = 2 ^ (b - 31)
    rw [show b - 31 = (b - 63) + 32 by omega]
    exact (Nat.pow_add 2 (b - 63) 32).symm
  constructor
  · rw [Nat.div_div_eq_div_mul, hDenX]
    rfl
  · rw [Nat.div_div_eq_div_mul, hDenY]
    rfl

end Fir.Wasm.Concrete.NatQuotientEstimate
