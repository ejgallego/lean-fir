module

public import Fir.Wasm.Concrete.NatQuotientDigits
import all Fir.Wasm.Concrete.NatQuotientDigits

/-! # Extending the low-to-high quotient digit pass by one digit -/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.NatDivPrefix

open Fir.Wasm.Concrete.NatQuotientDigits

def nth (x i : Nat) := x / base ^ i % base
def next (x y q c i : Nat) := digitStep (nth x i) (nth y i) q c

theorem nth_lt (x i : Nat) : nth x i < base := Nat.mod_lt _ base_pos

private theorem aux (x y q c i : Nat) :
    let a := passAux x y q i c
    let d := next x y q a.borrow i
    let b := passAux x y q (i+1) c
    b.borrow = d.2 ∧ b.value = a.value + base ^ i * d.1 ∧
    b.used = if d.1 = 0 then a.used else i+1 := by
  induction i generalizing x y c with
  | zero =>
    simp [passAux, next, nth, prepend]
  | succ i ih =>
    let step := digitStep (x % base) (y % base) q c
    let prev := passAux (x / base) (y / base) q i step.2
    let last := next (x/base) (y/base) q prev.borrow i
    let tail := passAux (x/base) (y/base) q (i+1) step.2
    have eq (z : Nat) : nth z (i+1) = nth (z/base) i := by
      unfold nth
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
    have same : next x y q (prepend step.1 prev).borrow (i+1) = last := by
      unfold last next
      rw [eq,eq]; rfl
    have ⟨hb,hv,hu⟩ := ih (x/base) (y/base) step.2
    change tail.borrow = last.2 at hb
    change tail.value = prev.value + base ^ i * last.1 at hv
    change tail.used = if last.1 = 0 then prev.used else i+1 at hu
    change (prepend step.1 tail).borrow = (next x y q (prepend step.1 prev).borrow (i+1)).2 ∧
      (prepend step.1 tail).value = (prepend step.1 prev).value + base ^ (i+1) *
        (next x y q (prepend step.1 prev).borrow (i+1)).1 ∧
      (prepend step.1 tail).used = if (next x y q (prepend step.1 prev).borrow (i+1)).1 = 0
        then (prepend step.1 prev).used else i+1+1
    rw [same]
    refine ⟨hb,?_,?_⟩
    · simp only [prepend,hv,Nat.mul_add,Nat.pow_succ',Nat.mul_assoc,Nat.add_assoc]
    · simp only [prepend,hu]
      split <;> simp_all only [↓reduceIte, Nat.succ_ne_zero, false_and]

def update (x y q i : Nat) := next x y q (pass x y q i).borrow i

theorem extend (x y q i : Nat) :
    let a := pass x y q i
    let d := update x y q i
    let b := pass x y q (i+1)
    b.borrow = d.2 ∧ b.value = a.value + base ^ i * d.1 ∧
    b.used = if d.1 = 0 then a.used else i+1 :=
  aux x y q 0 i

theorem width {x y q i : Nat} (hq : q < base) :
    (pass x y q i).value < base ^ i := by
  have v := pass_valid (x := x) (y := y) (k := i) hq
  exact Nat.lt_of_lt_of_le v.upper (Nat.pow_le_pow_right base_pos v.width)

theorem low_prefix {x y q : Nat} (hq : q < base) (accept : q*y ≤ x) (i : Nat) :
    (pass x y q i).value = (x - q*y) % base ^ i := by
  have eq := (passAux_invariant (x := x) (y := y) (k := i) hq base_pos).2
  have balance : (pass x y q i).value + base ^ i * (x / base ^ i) =
      x - q*y + base ^ i * (q * (y / base ^ i) + (pass x y q i).borrow) := by
    unfold pass
    omega
  have low := congrArg (· % base ^ i) balance
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (width hq)] at low
  exact low

theorem written {x y q : Nat} (hq : q < base) (accept : q*y ≤ x) (i : Nat) :
    (update x y q i).1 = nth (x - q*y) i := by
  have eq := (extend x y q i).2.1
  have small := width (x := x) (y := y) (i := i) hq
  have div := congrArg (· / base ^ i) eq
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos), Nat.div_eq_of_lt small,
    Nat.zero_add, low_prefix hq accept, Nat.pow_succ, Nat.mod_mul_right_div_self] at div
  exact div.symm

theorem measure (x y q i : Nat) :
    ((pass x y q (i+1)).used + 1) / 2 =
      if (update x y q i).1 = 0 then ((pass x y q i).used + 1) / 2 else i / 2 + 1 := by
  rw [(extend x y q i).2.2]
  split <;> omega

end FirTalos.Binary.NatDivPrefix
