import FirTalos.Binary.NatDivBuffer
import FirTalos.ResidentUnbox

/-! # Half-word views of canonical operands and fresh result buffers -/

set_option autoImplicit false
namespace FirTalos.Binary.NatDivHalf

open Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Concrete.ResidentMemoryRel
open FirTalos.Binary.NatDivLinked FirTalos.Binary.NatDivOutput FirTalos.Binary.NatDivScan
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivUpdate (digit)
open FirTalos.Binary.NatDivReversible (radix)
open Fir.Wasm.Concrete.NatQuotientDigits (base)
open private read64_low_high_words from FirTalos.ResidentUnbox

variable {m : Mem} {a : Word32} {x i j z : Nat} {out : UInt32}

def part (x i : Nat) := UInt32.ofNat (x / base^i)
def addr (p i : Nat) := UInt32.ofNat (p + 32 + 4*i)

theorem low (x j : Nat) : (digit x j).toUInt32 = part x (2*j) := by
  unfold part digit
  rw [Nat.pow_mul,show base ^ 2 = radix by rfl]
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_toUInt32]
  exact Nat.mod_mod_of_dvd _ (by decide)

theorem high (x j : Nat) : (digit x j >>> 32).toUInt32 = part x (2*j+1) := by
  unfold part digit
  rw [Nat.pow_succ,Nat.pow_mul,show base ^ 2 = radix by rfl,← Nat.div_div_eq_div_mul]
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  generalize x / radix ^ j = v
  change v % 18446744073709551616 / 4294967296 % 4294967296 = v / 4294967296 % 4294967296
  omega

theorem read (op : Operand m a x) (lt : i < 2 * limbs x) :
    m.read32 (addr a.value i) = part x i := by
  let j := i/2
  have hj : j < limbs x := by unfold j; omega
  have sz := op.size
  have small : a.value+32+8*j+4 < UInt32.size := by omega
  have noWrap : (UInt32.ofNat (a.value+32+8*j)).toNat + 4 < UInt32.size := by
    rwa [UInt32.toNat_ofNat_of_lt' (by omega)]
  have ⟨lo,hi⟩ := read64_low_high_words noWrap (op.words j hj)
  have parity : i = 2*j ∨ i = 2*j+1 := by unfold j; omega
  rcases parity with even | odd
  · have eq : addr a.value i = UInt32.ofNat (a.value+32+8*j) := by
      unfold addr; congr 1; omega
    rw [eq,lo,even]; exact low x j
  · have eq : addr a.value i = UInt32.ofNat (a.value+32+8*j) + 4 := by
      unfold addr
      rw [show a.value+32+4*i = a.value+32+8*j+4 by omega, UInt32.ofNat_add]
      rfl
    rw [eq,hi,odd]; exact high x j

def write (m : Mem) (out : UInt32) (z : Nat) : Nat → Mem
  | 0 => m
  | i+1 => (write m out z i).write32 (addr out.toNat i) (part z i)

theorem paired (buf : Buffer m out z) (le : j ≤ limbs z) :
    write m out z (2*j) = fill out z m j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,write,write,ih (by omega),fill,← low,← high]
    have eq : addr out.toNat (2*j) = ptr out j := by unfold addr ptr; congr 1; omega
    rw [eq]
    apply Eq.symm
    apply write64_eq_write32_pair
    have := buf.size
    unfold addr ptr
    rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

theorem during (buf : Buffer m out z) (keep : Preserved m out z a x) (big : 2^31 ≤ x)
    (lt : i < 2 * limbs x) (le : j ≤ 2 * limbs z) :
    (write m out z j).read32 (addr a.value i) = part x i := by
  obtain ⟨op, sep⟩ := keep big
  induction j with
  | zero => exact read op lt
  | succ j ih =>
    rw [write,read32_write32_disjoint,ih (by omega)]
    unfold Apart at sep
    rw [UInt32.toNat_ofNat_of_lt' a.isLt] at sep
    have := buf.size
    have := op.size
    unfold addr
    rw [UInt32.toNat_ofNat_of_lt' (by omega),UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

end FirTalos.Binary.NatDivHalf
