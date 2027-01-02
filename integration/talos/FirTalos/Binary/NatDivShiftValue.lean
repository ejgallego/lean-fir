import FirTalos.Binary.NatDivLeftLoop
import FirTalos.Binary.NatDivUnload
import FirTalos.Binary.NatDivCompare
import FirTalos.Binary.NatDivMemory

/-! # Numeric interpretation of the shifted Talos memory -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivShiftValue

open Wasm FirTalos.Binary.NatDivLeftLoop
open FirTalos.Binary.NatDivPreload (ptr)
open FirTalos.Binary.NatDivReversible (radix)
open FirTalos.Binary.NatDivMemory (Digits)
open FirTalos.Concrete.ResidentMemoryRel
open private read_other from FirTalos.Binary.NatDivUnload

private theorem next_word {r v k : Nat} {c : UInt64} (small : c.toNat ≤ 1)
    (value : v / radix^k = 2 * (r / radix^k) + c.toNat) :
    let a := UInt64.ofNat (r / radix^k)
    let d := (a <<< 1) ||| c
    let carry := a >>> 63
    carry.toNat ≤ 1 ∧ v / radix^(k+1) = 2 * (r / radix^(k+1)) + carry.toNat ∧
      d = UInt64.ofNat (v / radix^k) := by
  intro a d carry
  have bal : d.toNat + radix * carry.toNat = 2 * a.toNat + c.toNat := NatDivDigits.shift a c small
  have ha : a.toNat = r / radix^k % radix := rfl
  have bound : d.toNat < radix := d.toNat_lt
  have hv : (UInt64.ofNat (v / radix^k)).toNat = v / radix^k % radix := rfl
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  refine ⟨?_, ?_, UInt64.toNat_inj.mp ?_⟩ <;> unfold radix at * <;> omega

private theorem different {raw : UInt32} {n i j : Nat} {m : Mem} {d : UInt64}
    (size : raw.toNat + 32 + 8*n ≤ UInt32.size) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    (m.write64 (ptr raw i) d).read64 (ptr raw j) = m.read64 (ptr raw j) := by
  apply read_other
  unfold ptr
  rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)]
  omega

private theorem partial_shift {m : Mem} {raw : UInt32} {n r : Nat} {c : UInt64}
    (size : raw.toNat + 32 + 8*n ≤ UInt32.size)
    (digits : Digits m (raw.toNat + 32) n r)
    (bit : c.toNat ≤ 1) (k : Nat) (le : k ≤ n) :
    let v := 2*r + c.toNat
    let t := shift raw m c k
    t.2.toNat ≤ 1 ∧ v / radix^k = 2 * (r / radix^k) + t.2.toNat ∧
    ∀ j < n, t.1.read64 (ptr raw j) =
      if j < k then UInt64.ofNat (v / radix^j) else m.read64 (ptr raw j) := by
  induction k with
  | zero =>
    simp only [shift, Nat.pow_zero, Nat.div_one, Nat.not_lt_zero, ↓reduceIte]
    exact ⟨bit, trivial, fun _ _ => trivial⟩
  | succ k ih =>
    obtain ⟨small, value, old⟩ := ih (by omega)
    have here := old k le
    rw [ite_eq_right (Nat.lt_irrefl _), show m.read64 (ptr raw k) = _ from digits k le] at here
    obtain ⟨bit', value', word⟩ := next_word small value
    simp only [shift, here]
    refine ⟨bit', value', ?_⟩
    intro j hj
    by_cases same : k = j
    · subst j
      rw [read64_write64_self, ite_eq_left (Nat.lt_succ_self _)]
      exact word
    rw [different size le hj same, old j hj]
    split <;> split <;> first | rfl | omega

/-- After all n writes the register represents the low n words and the
carry is the exact excess. This identifies the emitted comparison branch. -/
theorem shift_value {m : Mem} {raw : UInt32} {n r y : Nat} {c : UInt64}
    (size : raw.toNat + 32 + 8*n ≤ UInt32.size)
    (digits : Digits m (raw.toNat + 32) n r)
    (valid : r < y) (fits : y < radix^n) (bit : c.toNat ≤ 1) :
    let v := 2*r + c.toNat
    let t := shift raw m c n
    Digits t.1 (raw.toNat + 32) n v ∧ t.2.toNat = v / radix^n ∧
      (t.2 ≠ 0 ∨ NatDivCompare.ge v y n = true ↔ y ≤ v) := by
  intro v t
  obtain ⟨_, value, words⟩ := partial_shift size digits bit n (Nat.le_refl _)
  rw [Nat.div_eq_of_lt (Nat.lt_trans valid fits), Nat.mul_zero, Nat.zero_add] at value
  refine ⟨fun i hi => (words i hi).trans (ite_eq_left hi), value.symm, ?_⟩
  have pow : radix^n = 2^(64*n) := (Nat.pow_mul _ _ _).symm
  have nz : t.2 ≠ 0 ↔ v / 2^(64*n) ≠ 0 := by
    rw [← pow, show v / radix^n = t.2.toNat from value]
    exact not_congr (UInt64.toNat_inj (a := t.2) (b := 0)).symm
  rw [nz]
  exact NatDivCompare.subtract_iff (pow ▸ fits) v

/-- Pass the result of the entire emitted shift block, including its
numeric interpretation, to the comparison. -/
theorem shift_wp {H : Type} {n : Wasm.Module} {st : Store H} {env : HostEnv H}
    {rest : Program} {Q : Assertion H} {raw : UInt32} {b r y : Nat} {s : Saved}
    {c : UInt64} {ad last : Value}
    (locals : s.other.length = 7)
    (size : raw.toNat + 32 + 8*b ≤ UInt32.size)
    (room : raw.toNat + 32 + 8*b ≤ st.mem.pages * 65536)
    (digits : Digits st.mem (raw.toNat + 32) b r)
    (valid : r < y) (fits : y < radix^b) (bit : c.toNat ≤ 1) :
    let v := 2*r + c.toNat
    let t := shift raw st.mem c b
    (∀ a w, Digits t.1 (raw.toNat + 32) b v → t.2.toNat = v / radix^b →
      (t.2 ≠ 0 ∨ NatDivCompare.ge v y b = true ↔ y ≤ v) →
      wp n rest Q {st with mem := t.1} (s.loc raw b b t.2 a w) env) →
    wp n (.block 0 0 [.loop 0 0 body] :: rest) Q st (s.loc raw b 0 c ad last) env := by
  intro v t k
  obtain ⟨words, high, cmp⟩ := shift_value size digits valid fits bit
  exact loop_wp locals size room (fun a w => k a w words high cmp)

end FirTalos.Binary.NatDivShiftValue
