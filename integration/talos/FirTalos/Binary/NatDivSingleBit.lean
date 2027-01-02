import FirTalos.Binary.NatDivEuclid
import FirTalos.Binary.NatDivShortRun

/-! # The 65-bit decision for a single-limb divisor -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivSingle

open Wasm Fir.Wasm.Concrete FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivLinked
open FirTalos.Binary.NatDivScan (index)
open FirTalos.Binary.NatDivOutput (limbs fill)
open FirTalos.Binary.NatDivTransfer (worker)
open FirTalos.Binary.NatDivEuclid
open FirTalos.Linking
open FirTalos.Binary.LinkerNatArith (NaturalRep)

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {st next : Store Unit} {m : Mem}
  {a b : Word32} {x y i j k z : Nat} {div : Bool} {out : UInt32}
  {Q : Assertion Unit} {rest : Program} {start g : Nat} {host : Store Host} {t : MemoryState}

def flag (x y i j : Nat) : UInt32 :=
  (if carry x y i j ≠ 0 then 1 else 0) |||
  (if shifted x y i j ≥ UInt64.ofNat y then 1 else 0)

theorem shifted_eq (pos : 0 < y) (small : y < 2^64) (lt : j < 64) :
    (shifted x y i j).toNat + 2^64 * (carry x y i j).toNat = current x y (i+j) 1 := by
  have b := read_eq (x := x) (i := i) lt
  have bit := group_lt x (i+j) 1
  have eq := NatDivDigits.shift (r x y (i+(j+1))) (readBit x i j) (by omega)
  rw [b,r,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (residue_lt pos) small),Nat.mul_comm 2 (residue _ _ _)] at eq
  rw [current,Nat.add_assoc]
  exact eq

theorem flag_iff (pos : 0 < y) (small : y < 2^64) (lt : j < 64) :
    flag x y i j ≠ 0 ↔ current x y (i+j) 1 ≥ y := by
  have h := shifted_eq (x := x) (i := i) pos small lt
  have nz : carry x y i j ≠ 0 ↔ (carry x y i j).toNat ≠ 0 := by
    rw [ne_eq,← UInt64.toNat_inj]; rfl
  have cmp : shifted x y i j ≥ UInt64.ofNat y ↔ y ≤ (shifted x y i j).toNat := by
    rw [ge_iff_le,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' small]
  simp only [flag,nz,cmp]
  split <;> split <;> first
    | exact iff_of_true (by decide) (by omega)
    | exact iff_of_false (by decide) (by omega)

theorem reduce (pos : 0 < y) (small : y < 2^64) (lt : j < 64)
    (yes : current x y (i+j) 1 ≥ y) :
    shifted x y i j - UInt64.ofNat y = r x y (i+j) ∧ group (x/y) (i+j) 1 = 1 := by
  have h := shifted_eq (x := x) (i := i) pos small lt
  obtain ⟨eq,b⟩ := bit (x := x) (i := i+j) pos
  rw [ite_eq_left yes] at eq b
  refine ⟨UInt64.toNat_inj.mp ?_,b⟩
  have cap := (shifted x y i j).toNat_lt
  have lo : residue x y (i+j) < 2^64 := Nat.lt_trans (residue_lt pos) small
  rw [UInt64.toNat_sub,UInt64.toNat_ofNat_of_lt' small,r,UInt64.toNat_ofNat_of_lt' lo]
  omega

theorem keep (pos : 0 < y) (small : y < 2^64) (lt : j < 64)
    (no : ¬ current x y (i+j) 1 ≥ y) :
    shifted x y i j = r x y (i+j) ∧ group (x/y) (i+j) 1 = 0 := by
  have h := shifted_eq (x := x) (i := i) pos small lt
  obtain ⟨eq,b⟩ := bit (x := x) (i := i+j) pos
  rw [ite_eq_right no] at eq b
  refine ⟨UInt64.toNat_inj.mp ?_,b⟩
  rw [r,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (residue_lt pos) small)]
  omega

end FirTalos.Binary.NatDivSingle
