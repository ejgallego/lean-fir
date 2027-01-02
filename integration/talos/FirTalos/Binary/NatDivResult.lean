module

public import Fir.Wasm.Concrete.NatShortDivision

/-! # Exact result and allocation on the short branch of multi-limb division -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.NatDivResult

open Fir.Wasm.Concrete NatShortDivision NatQuotientDigits

theorem short_result {x y : Nat} (large : 2^64 ≤ y) (order : y < x)
    (short : x.log2 - y.log2 < 32) (quotient : Bool) :
    let z := if quotient then x / y else x % y
    NatShortDivision.run quotient x y = some (z, naturalAllocationBytes z) := by
  obtain ⟨eq, small⟩ := corrected (Nat.le_of_lt order) large short
  intro z
  rw [NatShortDivision.run, eq, Option.map_some]
  cases quotient
  case true => rfl
  case false =>
    let k := measured x y (x/y)
    have count : k = if x % y = 0 then 0 else (naturalLimbs (x % y)).length :=
      measured_eq (by omega) small
    have sub : x - x / y * y = x % y := by rw [Nat.mul_comm, ← Nat.mod_eq_sub_mul_div]
    have fits : x % y < UInt64.size ^ k := by
      rw [count]
      split
      · rw [‹x % y = 0›, Nat.pow_zero]; decide
      exact (naturalLimbs_pow_bounds _ (by omega)).2
    have rem : remainder x y (x / y) = x % y := by
      simp only [remainder]
      split
      · have lt : x % y < UInt64.size := Nat.lt_of_lt_of_le fits
          (by
            have hk : k ≤ 1 := by unfold k; omega
            simpa using Nat.pow_le_pow_right (by decide : 0 < UInt64.size) hk)
        rw [← UInt64.ofNat_mul, Nat.mul_comm y, ← UInt64.ofNat_sub (Nat.div_mul_le_self x y),
          sub, UInt64.toNat_ofNat_of_lt' lt]
      · rw [pass_write_exact small (Nat.div_mul_le_self x y), sub]
        rw [sub, Nat.pow_mul, show base ^ 2 = UInt64.size by rfl]
        exact fits
    simp only [Bool.false_eq_true, ↓reduceIte, rem, z]
    split
    · rfl
    · have ge : 2 ≤ k := by unfold k; omega
      have nz : x % y ≠ 0 := by intro zero; rw [zero, ite_eq_left rfl] at count; omega
      rw [ite_eq_right nz] at count
      have low := (naturalLimbs_pow_bounds (x % y) (by omega)).1
      have big := Nat.le_trans
        (Nat.le_self_pow (by omega : (naturalLimbs (x % y)).length - 1 ≠ 0) UInt64.size) low
      have high : Fir.LeanIR.Impure.maxTaggedPayload < x % y :=
        Nat.lt_of_lt_of_le (by decide) big
      rw [naturalAllocationBytes, ite_eq_right (Nat.not_le_of_lt high), ← count]

/-- The extra word-count test prevents a wrapped bit count from
selecting the short path. No restriction on the operand bit widths. -/
theorem short_guard {x y : Nat} (large : 2^64 ≤ y) (order : y < x)
    (fits : (naturalLimbs x).length < UInt32.size) :
    let a := UInt32.ofNat (naturalLimbs x).length
    let b := UInt32.ofNat (naturalLimbs y).length
    let gap := UInt32.ofNat (x.log2+1) - UInt32.ofNat (y.log2+1)
    (a-b < 2 ∧ gap < 32) ↔ x.log2 - y.log2 < 32 := by
  intro a b gap
  have mono : y.log2 ≤ x.log2 := (Nat.le_log2 (by omega : x ≠ 0)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega : y ≠ 0)) (Nat.le_of_lt order))
  have counts : (naturalLimbs y).length ≤ (naturalLimbs x).length := by
    rw [limb_count, limb_count]; omega
  unfold a b gap
  rw [← UInt32.ofNat_sub counts, ← UInt32.ofNat_sub (by omega)]
  simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat, limb_count, UInt32.size] at *
  change ((_ % 4294967296 < 2 ∧ _ % 4294967296 < 32) ↔ _)
  omega

end FirTalos.Binary.NatDivResult
