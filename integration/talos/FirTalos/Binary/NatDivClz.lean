module

public import Interpreter.Wasm.Semantics
public import Fir.Wasm.Concrete.NatShortDivision

/-! # Leading zeros and the wrapped bit length of a validated natural -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Binary.NatDivClz
open Wasm Fir.Wasm.Concrete

private theorem top (w : UInt64) :
    w &&& 0x8000000000000000 ≠ 0 ↔ 2^63 ≤ w.toNat := by
  rw [Ne, ← UInt64.toNat_inj, UInt64.toNat_and]
  change ¬ (w.toNat &&& 2^63 = 0) ↔ _
  have bound := w.toNat_lt
  constructor
  · intro nonzero
    apply Nat.le_of_not_gt
    intro small
    apply nonzero
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : 63 = i
    · subst i
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp [Nat.div_eq_of_lt small]
    · simp [h]
  · intro large eq
    have e := congrArg (fun v => Nat.testBit v 63) eq
    change Nat.testBit (w.toNat &&& 2^63) 63 = Nat.testBit 0 63 at e
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true,
      Nat.testBit_eq_decide_div_mod_eq] at e
    simp at e
    omega

private theorem clz_eq (w : UInt64) (k : Nat) (nz : w.toNat ≠ 0)
    (lo : 64 ≤ w.toNat.log2 + k) (hi : k ≤ 64) :
    clz64 k w + w.toNat.log2 = 127 - k := by
  have bound : w.toNat.log2 < 64 := (Nat.log2_lt nz).mpr w.toNat_lt
  induction k generalizing w with
  | zero => omega
  | succ k ih =>
    rw [clz64]
    simp only [top, ← Nat.le_log2 nz]
    split
    · omega
    next small =>
      have lt := (Nat.log2_lt nz).mp (Nat.lt_of_not_ge small)
      have val : (w <<< 1).toNat = w.toNat*2 := by
        rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
        change w.toNat*2 % 2^64 = w.toNat*2
        omega
      have nz' : (w <<< 1).toNat ≠ 0 := by omega
      have add : (w <<< 1).toNat.log2 = w.toNat.log2 + 1 := by
        rw [val, Nat.log2_def (w.toNat*2), ite_eq_left (by omega), Nat.mul_div_cancel _ (by decide)]
      have := ih (w <<< 1) nz' (by omega) (by omega) (by omega)
      omega

theorem leading (w : UInt64) (nz : w.toNat ≠ 0) :
    clz64 64 w + w.toNat.log2 = 63 :=
  clz_eq w 64 nz (by omega) (by omega)

theorem bits {x : Nat} (nz : x ≠ 0) :
    let i := (naturalLimbs x).length - 1
    let w := UInt64.ofNat (x / (2^64)^i)
    64*i + (64 - clz64 64 w) = x.log2 + 1 := by
  intro i w
  have low : 64*i ≤ x.log2 := by unfold i; rw [NatShortDivision.limb_count]; omega
  have high : x.log2 < 64*i+64 := by unfold i; rw [NatShortDivision.limb_count]; omega
  have quot : x / 2^(64*i) < 2^64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← Nat.pow_add]
    exact (Nat.log2_lt nz).mp high
  have val : w.toNat = x / 2^(64*i) := by
    unfold w
    rw [← Nat.pow_mul, UInt64.toNat_ofNat_of_lt' quot]
  have pos : w.toNat ≠ 0 := by
    rw [val]
    exact Nat.ne_of_gt (Nat.div_pos ((Nat.le_log2 nz).mp low) (Nat.two_pow_pos _))
  have eq : w.toNat.log2 = x.log2 - 64*i := by
    rw [Nat.log2_eq_iff pos, val, Nat.le_div_iff_mul_le (Nat.two_pow_pos _),
      Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.pow_add,
      ← Nat.le_log2 nz, ← Nat.log2_lt nz]
    omega
  have := leading w pos
  omega

end FirTalos.Binary.NatDivClz
