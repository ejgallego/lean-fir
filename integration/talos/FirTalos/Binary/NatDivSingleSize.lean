import FirTalos.Binary.NatDivSingleBit

/-! # Exact limb count and leading digit of the single-divisor quotient -/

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

open FirTalos.Binary.NatDivUpdate (digit)
open FirTalos.Binary.NatDivMulti (last top)
open FirTalos.Binary.NatDivHalf (part)
open FirTalos.Binary.NatDivReversible (radix)

theorem pos_limbs (x : Nat) : 0 < limbs x := by
  rw [limbs,NatShortDivision.limb_count]; omega

theorem upper (x : Nat) : x < UInt64.size ^ limbs x := by
  by_cases zero : x = 0
  · rw [zero]; exact Nat.pow_pos (by decide)
  exact (naturalLimbs_pow_bounds x (by omega)).2

theorem cut (x i : Nat) : x < UInt64.size ^ i ↔ limbs x ≤ i ∨ x = 0 := by
  constructor
  · intro lt
    by_cases zero : x = 0
    · exact Or.inr zero
    left
    by_contra gt
    have low : UInt64.size ^ (limbs x-1) ≤ x := (naturalLimbs_pow_bounds x (by omega)).1
    exact Nat.not_le_of_lt lt ((Nat.pow_le_pow_right (by decide) (by omega : i ≤ limbs x-1)).trans low)
  · rintro (le | rfl)
    · exact (upper x).trans_le (Nat.pow_le_pow_right (by decide) le)
    exact Nat.pow_pos (by decide)

theorem top_test (pos : 0 < y) (le : y ≤ x) (small : y < 2^64) :
    (if top x < UInt64.ofNat y then limbs x - 1 else limbs x) = limbs (x/y) := by
  have px := pos_limbs x
  have nz : 0 < x/y := Nat.div_pos le pos
  have hi := count_mono (Nat.div_le_self x y)
  have succ : limbs x ≤ limbs (x/y) + 1 := by
    have lt := (Nat.div_lt_iff_lt_mul pos).mp (upper (x/y))
    have less : x < UInt64.size ^ (limbs (x/y)+1) := by
      rw [Nat.pow_succ]
      exact lt.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_lt small))
    exact ((cut _ _).mp less).resolve_right (by omega)
  have bound : x / UInt64.size ^ last x < UInt64.size := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),← Nat.pow_succ',last,
      show (limbs x-1).succ = limbs x by omega]
    exact upper x
  have eq : top x < UInt64.ofNat y ↔ limbs (x/y) ≤ limbs x - 1 := by
    rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' small,top,digit,
      UInt64.toNat_ofNat_of_lt' bound,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),
      Nat.mul_comm,← Nat.div_lt_iff_lt_mul pos,cut,last]
    omega
  simp only [eq]
  split <;> omega

theorem digit_eq (x i : Nat) : w x (64*i) = digit x i := by
  rw [w, group,takeHigh,Nat.pow_mul]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]
  rfl

theorem part_eq (x i : Nat) : UInt32.ofNat (takeHigh x (32*i)) = part x i := by
  rw [takeHigh,Nat.pow_mul]
  rfl

theorem initial64 (x y : Nat) : r x y (64*limbs x) = 0 := by
  rw [r,residue,takeHigh,Nat.pow_mul,Nat.div_eq_of_lt (upper x),Nat.zero_mod]
  rfl

theorem initial32 (x y : Nat) : r x y (32*(2*limbs x)) = 0 := by
  rw [← Nat.mul_assoc]
  exact initial64 x y

theorem final_rem (x y : Nat) : r x y 0 = UInt64.ofNat (x%y) := by
  simp [r,residue,takeHigh]

end FirTalos.Binary.NatDivSingle
