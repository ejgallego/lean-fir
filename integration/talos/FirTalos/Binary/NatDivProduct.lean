import FirTalos.Binary.NatDivHalf
import FirTalos.Binary.NatDivPrefix

/-! # Machine arithmetic of one multiply-subtract step -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivShort

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivHalf (part addr write)
open FirTalos.Binary.NatDivPrefix
open Fir.Wasm.Concrete.NatQuotientDigits
open FirTalos.Binary.NatDivTransfer (worker)


def product (x y q i : Nat) :=
  digitIntermediate (nth x i) (nth y i) q (pass x y q i).borrow

def wrap (v : UInt64) := UInt32.ofNat (v.toNat % 2^32)

variable {x y q i : Nat}

theorem bound (hq : q < base) : product x y q i < UInt64.size :=
  (digitStep_bounds (nth_lt y i) hq (pass_valid hq).borrow).2.2

theorem flip (a : UInt32) : (a ^^^ 4294967295).toNat = base - 1 - a.toNat := by
  change (a.toBitVec ^^^ BitVec.allOnes 32).toNat = 2^32 - 1 - a.toBitVec.toNat
  rw [BitVec.xor_allOnes, BitVec.toNat_not]

theorem eval (x y q i : Nat) :
    UInt64.ofNat (part y i).toNat * UInt64.ofNat q + UInt64.ofNat (pass x y q i).borrow +
      UInt64.ofNat ((part x i ^^^ 4294967295).toNat) =
      UInt64.ofNat (product x y q i) := by
  rw [flip, ← UInt64.ofNat_mul, ← UInt64.ofNat_add, ← UInt64.ofNat_add]
  unfold product digitIntermediate
  rw [show (part x i).toNat = nth x i by rfl, show (part y i).toNat = nth y i by rfl]

theorem carry (hq : q < base) (x y i : Nat) :
    UInt64.ofNat (product x y q i) >>> ((32:UInt64) % 64) =
      UInt64.ofNat (pass x y q (i+1)).borrow := by
  have small : (pass x y q (i+1)).borrow < UInt64.size := Nat.lt_trans (pass_valid hq).borrow (by decide)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' (bound hq), Nat.shiftRight_eq_div_pow,
    UInt64.toNat_ofNat_of_lt' small,(extend x y q i).1]
  rfl

theorem nonzero (hq : q < base) (x y i : Nat) :
    wrap (UInt64.ofNat (product x y q i)) ≠ 4294967295 ↔ (update x y q i).1 ≠ 0 := by
  have eq : (wrap (UInt64.ofNat (product x y q i))).toNat = product x y q i % base := by
    unfold wrap
    rw [UInt64.toNat_ofNat_of_lt' (bound hq),UInt32.toNat_ofNat_of_lt' (show product x y q i % 2^32 < UInt32.size from Nat.mod_lt _ (by decide))]
    rfl
  change _ ↔ base-1-product x y q i % base ≠ 0
  rw [Ne,← UInt32.toNat_inj,eq]
  have lt := Nat.mod_lt (product x y q i) base_pos
  change ¬ _ = 4294967295 ↔ _
  unfold base at *
  omega

theorem complement (hq : q < base) (ok : q*y ≤ x) (i : Nat) :
    (wrap (UInt64.ofNat (product x y q i)) ^^^ 4294967295) = part (x-q*y) i := by
  apply UInt32.toNat_inj.mp
  rw [flip]
  change _ = nth (x-q*y) i
  rw [← written hq ok]
  unfold wrap
  rw [UInt64.toNat_ofNat_of_lt' (bound hq),UInt32.toNat_ofNat_of_lt' (show product x y q i % 2^32 < UInt32.size from Nat.mod_lt _ (by decide))]
  rfl

end FirTalos.Binary.NatDivShort
