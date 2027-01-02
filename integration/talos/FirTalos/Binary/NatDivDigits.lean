module

public import Std

/-! # Machine arithmetic of the remainder loops -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.NatDivDigits

/-- Two wrapping additions and the disjunction of the two carry bits. -/
theorem addBack (a b c : UInt64) (bit : c.toNat ≤ 1) :
    let t := b + a
    let u := t + c
    let out := if t < a ∨ u < t then 1 else 0
    u.toNat + 2^64 * out = a.toNat + b.toNat + c.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  split <;> omega

/-- The comparison producing the second borrow uses the intermediate
difference, before subtracting the incoming borrow. -/
theorem subtract (a b c : UInt64) (bit : c.toNat ≤ 1) :
    let t := a - b
    let u := t - c
    let out := if a < b ∨ t < c then 1 else 0
    u.toNat + b.toNat + c.toNat = a.toNat + 2^64 * out := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  split <;> omega

theorem shift (a c : UInt64) (bit : c.toNat ≤ 1) :
    ((a <<< 1) ||| c).toNat + 2^64 * (a >>> 63).toNat = 2 * a.toNat + c.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
  change ((a.toNat <<< 1) % 2^64 ||| c.toNat) + 2^64 * (a.toNat >>> 63) = _
  have eq : (a.toNat <<< 1) % 2^64 = (a.toNat % 2^63) <<< 1 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : c.toNat < 2^1),
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- The undo loop keeps the entire preceding limb as carry. Only its low
bit survives the shift by 63, even for an arbitrary preceding limb. -/
theorem shiftBack (a c : UInt64) :
    ((a >>> 1) ||| (c <<< 63)).toNat = (c.toNat % 2) * 2^63 + a.toNat / 2 := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
  change (a.toNat >>> 1 ||| (c.toNat <<< 63) % 2^64) = _
  have eq : (c.toNat <<< 63) % 2^64 = (c.toNat % 2) <<< 63 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  have ha := a.toNat_lt
  rw [eq, Nat.or_comm, Nat.shiftRight_eq_div_pow,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : a.toNat / 2^1 < 2^63), Nat.shiftLeft_eq]

/-- The add-back loop starts with the same incoming bit as subtraction
(zero on the first limb). It recovers the old word and reproduces the
borrow as the outgoing carry, so the equality persists to the next limb. -/
theorem inverse_limb (a b c : UInt64) (bit : c.toNat ≤ 1) :
    let t := a - b
    let u := t - c
    let v := b + u
    v + c = a ∧ (v < u ∨ v + c < v ↔ a < b ∨ t < c) := by
  intro t u v
  have sub := subtract a b c bit
  have add := addBack u b c bit
  change u.toNat + b.toNat + c.toNat =
    a.toNat + 2^64 * (if a < b ∨ t < c then 1 else 0) at sub
  change (v+c).toNat + 2^64 * (if v < u ∨ v + c < v then 1 else 0) =
    u.toNat + b.toNat + c.toNat at add
  have lo := (v+c).toNat_lt
  have hi := a.toNat_lt
  constructor
  · apply UInt64.toNat_inj.mp
    split at sub <;> split at add <;> omega
  · constructor
    · intro yes
      rw [ite_eq_left yes] at add
      apply Decidable.byContradiction
      intro no
      rw [ite_eq_right no] at sub
      omega
    · intro yes
      rw [ite_eq_left yes] at sub
      apply Decidable.byContradiction
      intro no
      rw [ite_eq_right no] at add
      omega

/-- At the next reverse step the adjacent shifted word supplies the
outgoing bit. Only its low bit is required. -/
theorem inverse_shift (a c next : UInt64) (bit : c.toNat ≤ 1)
    (link : next.toNat % 2 = (a >>> 63).toNat) :
    let u := (a <<< 1) ||| c
    (u >>> 1) ||| (next <<< 63) = a ∧ u.toNat % 2 = c.toNat := by
  intro u
  have eq := shift a c bit
  change u.toNat + 2^64 * (a >>> 63).toNat = 2 * a.toNat + c.toNat at eq
  constructor
  · apply UInt64.toNat_inj.mp
    rw [shiftBack, link]
    omega
  · omega

/-- The same carry describes forward subtraction and backward addition.
The high parts of the three numbers still obey the input equation. -/
theorem next_digit {v y z i : Nat} {c : UInt64} (small : c.toNat ≤ 1)
    (value : v / (2^64)^i = y / (2^64)^i + z / (2^64)^i + c.toNat) :
    let a := UInt64.ofNat (v / (2^64)^i)
    let d := UInt64.ofNat (y / (2^64)^i)
    let out : UInt64 := if a < d ∨ a - d < c then 1 else 0
    a - d - c = UInt64.ofNat (z / (2^64)^i) ∧ out.toNat ≤ 1 ∧
      v / (2^64)^(i+1) = y / (2^64)^(i+1) + z / (2^64)^(i+1) + out.toNat := by
  intro a d out
  have eq := subtract a d c small
  dsimp only at eq
  have eq' : (a - d - c).toNat + y / (2^64)^i % 2^64 + c.toNat =
      v / (2^64)^i % 2^64 + 2^64 * out.toNat := by
    unfold out
    split <;> rename_i h
    · rw [ite_eq_left h] at eq
      exact eq
    · rw [ite_eq_right h] at eq
      exact eq
  have bound : out.toNat ≤ 1 := by unfold out; split <;> decide
  simp only [Nat.pow_succ (2^64) i, ← Nat.div_div_eq_div_mul]
  refine ⟨UInt64.toNat_inj.mp ?_, bound, ?_⟩
  · change (a - d - c).toNat = z / (2^64)^i % 2^64
    have lo : (a - d - c).toNat < 2^64 := (a - d - c).toNat_lt
    omega
  · have lo : (a - d - c).toNat < 2^64 := (a - d - c).toNat_lt
    omega

end FirTalos.Binary.NatDivDigits
