import FirTalos.Binary.NatDivRetry

/-! # The short path's normalized leading limb -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivShort

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan (index)
open FirTalos.Binary.NatDivOutput (limbs fill)
open FirTalos.Binary.NatDivHalf (part addr write)
open FirTalos.Binary.NatDivPrefix
open Fir.Wasm.Concrete.NatQuotientDigits
open FirTalos.Binary.NatDivTransfer (worker)


open Fir.Wasm.Concrete.NatShortDivision
open FirTalos.Binary.NatDivMulti (last)
open FirTalos.Binary.NatDivUpdate (digit)
open private top from Fir.Wasm.Concrete.NatShortDivision

def skip (x : Nat) := limbs x - 2
def shift (x : Nat) := 64*limbs x - (x.log2+1)
def upper (x : Nat) := NatDivMulti.top x <<< UInt64.ofNat (shift x)
def lower (x : Nat) := digit x (skip x) >>> ((64:UInt64) - UInt64.ofNat (shift x))

variable {x : Nat}

theorem size_shift (x : Nat) : shift x < 64 := by
  rw [shift,limbs,limb_count]; omega

theorem shift_eq (nz : x ≠ 0) : clz64 64 (NatDivMulti.top x) = shift x := by
  have b : 64*last x + (64-clz64 64 (NatDivMulti.top x)) = x.log2 + 1 := NatDivClz.bits nz
  unfold last at b
  unfold shift
  have l : limbs x = x.log2/64 + 1 := limb_count _
  omega

theorem top_eq (nz : x ≠ 0) : (NatDivMulti.top x).toNat = top x := by
  have fit : top x < UInt64.size := by
    have pos : 0 < limbs x := by rw [limbs,limb_count]; omega
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < UInt64.size))).mpr
    change x < UInt64.size * UInt64.size ^ (limbs x - 1)
    rw [← Nat.pow_succ',show (limbs x - 1).succ = limbs x by omega]
    exact (naturalLimbs_pow_bounds x (by omega)).2
  exact UInt64.toNat_ofNat_of_lt' fit

theorem norm_lt (big : 2^64 ≤ x) : normalizedTop x < UInt64.size := by
  rw [normalizedTop_eq big, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
  change _ < 2^64 * _
  have nz : x ≠ 0 := by omega
  have lo := (Nat.le_log2 nz).mpr big
  rw [← Nat.pow_add,show 64 + (x.log2 - 63) = x.log2 + 1 by omega]
  exact Nat.lt_log2_self

theorem upper_eq (nz : x ≠ 0) :
    (upper x).toNat = top x * 2^shift x % 2^64 := by
  have sz := size_shift x
  rw [upper,UInt64.toNat_shiftLeft,top_eq nz,UInt64.toNat_ofNat_of_lt'
    (by unfold UInt64.size; omega),Nat.mod_eq_of_lt sz,Nat.shiftLeft_eq]

theorem no_shift (big : 2^64 ≤ x) (zero : shift x = 0) :
    upper x = UInt64.ofNat (normalizedTop x) := by
  apply UInt64.toNat_inj.mp
  rw [upper_eq (by omega),zero,Nat.pow_zero,Nat.mul_one,normalizedTop]
  unfold shift limbs at zero
  simp only [zero, ite_true]; rfl

theorem join_eq (big : 2^64 ≤ x) (nz : shift x ≠ 0) :
    upper x ||| lower x = UInt64.ofNat (normalizedTop x) := by
  let d := x / UInt64.size ^ skip x % UInt64.size
  let r := d / 2^(64-shift x)
  have sz := size_shift x
  have lt : r < 2^shift x := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 2))).mpr
    rw [← Nat.pow_add,Nat.add_sub_cancel' (Nat.le_of_lt sz)]
    exact Nat.mod_lt _ (by decide : 0 < UInt64.size)
  have low : (lower x).toNat = r := by
    rw [lower,UInt64.toNat_shiftRight,show (64:UInt64) - UInt64.ofNat (shift x) =
        UInt64.ofNat (64-shift x) from (UInt64.ofNat_sub (Nat.le_of_lt sz)).symm,
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt (by omega : 64-shift x < 64),Nat.shiftRight_eq_div_pow]
    rfl
  have eq : normalizedTop x = top x * 2^shift x + r := by
    unfold shift limbs at nz
    simp only [normalizedTop, ite_eq_right nz]; rfl
  have cap := norm_lt big
  rw [eq] at cap
  have cap' : top x * 2^shift x < 2^64 := by change _ < UInt64.size; omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or,upper_eq (by omega),low,Nat.mod_eq_of_lt cap',
    UInt64.toNat_ofNat_of_lt' (norm_lt big),eq,Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt lt]

end FirTalos.Binary.NatDivShort
