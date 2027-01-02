module

public import Fir.Wasm.Concrete.NaturalAllocationCorrectness

/-!
# Pure arithmetic foundations for in-place `Nat.pow`

This module proves the two mathematical engines used by
`Fir.Wasm.Emit.ResidentNatArithmetic.powGeneric`:

1. **64-bit normalized interval binary exponentiation:**
   For every base `a ≥ 2` and exponent `2 ≤ e < 2^35`, tracking a normalized
   dyadic interval `(mLo, bLo) ≤ a^e ≤ (mHi, bHi)` (with `2^63 ≤ mLo, mHi < 2^64`)
   through MSB-first exponentiation yields limb bounds
   `L_lo ≤ (naturalLimbs (a^e)).length ≤ L_hi ≤ L_lo + 1`.
   The sharpness proof uses only natural-number polynomial algebra (no reals or
   logarithms), via the subadditivity of `(M + u) / (M - u)`.
   Any early or final OOM cutoff (`bLo > 2^35` or `L_lo ≥ 536870907`) proves
   `heapBase + naturalAllocationBytes (a^e) ≥ 2^32`.

2. **MSB-first in-place Comba squaring and multiply-by-base:**
   Exact base-`2^32` column accumulation with a 128-bit register accumulator
   `(accLo, accHi)`, strict zero-overlap in a single `capWords`-word buffer,
   exact normalized word count, early/carry promotion lower bounds
   (`≥ 2^(64 * capLimbs)`), and MSB-first exponentiation correctness.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.NatPowMath

open Fir.Wasm.Concrete

/-! ## Section 1: Natural-limb length and bit-length bridges -/

theorem naturalLimbs_length_pos (x : Nat) : 1 ≤ (naturalLimbs x).length := by
  induction x using naturalLimbs.induct with
  | case1 v hv =>
    rw [naturalLimbs]; simp [hv]
  | case2 v hv ih =>
    rw [naturalLimbs]; simp [hv]

theorem naturalLimbs_lt_pow (x : Nat) :
    x < 2 ^ (64 * (naturalLimbs x).length) := by
  induction x using naturalLimbs.induct with
  | case1 v hv =>
    rw [naturalLimbs]; simp only [hv, ↓reduceDIte, List.length_singleton, Nat.mul_one]
  | case2 v hv ih =>
    rw [naturalLimbs]; simp only [hv, ↓reduceDIte, List.length_cons]
    have hSz : UInt64.size = 2 ^ 64 := by decide
    have hPow : 2 ^ (64 * ((naturalLimbs (v / UInt64.size)).length + 1)) =
        2 ^ (64 * (naturalLimbs (v / UInt64.size)).length) * 2 ^ 64 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hPow]
    have hDiv := Nat.div_add_mod v UInt64.size
    have hMod := Nat.mod_lt v (by decide : 0 < UInt64.size)
    have h1 : (v / UInt64.size + 1) * 2 ^ 64 ≤
        2 ^ (64 * (naturalLimbs (v / UInt64.size)).length) * 2 ^ 64 :=
      Nat.mul_le_mul_right _ ih
    have h2 : v < (v / UInt64.size + 1) * 2 ^ 64 := by
      rw [Nat.add_mul, Nat.one_mul, ← hSz, Nat.mul_comm (v / UInt64.size)]; omega
    exact Nat.lt_of_lt_of_le h2 h1

theorem naturalLimbs_ge_pow (x : Nat) (h : 2 ≤ (naturalLimbs x).length) :
    2 ^ (64 * ((naturalLimbs x).length - 1)) ≤ x := by
  induction x using naturalLimbs.induct with
  | case1 v hv =>
    rw [naturalLimbs] at h; simp [hv] at h
  | case2 v hv ih =>
    rw [naturalLimbs] at h ⊢; simp only [hv, ↓reduceDIte] at h ⊢
    simp only [List.length_cons, Nat.add_sub_cancel] at h ⊢
    have hSz : UInt64.size = 2 ^ 64 := by decide
    by_cases h1 : (naturalLimbs (v / UInt64.size)).length = 1
    · rw [h1, Nat.mul_one]
      omega
    · have hPos := naturalLimbs_length_pos (v / UInt64.size)
      have hGe2 : 2 ≤ (naturalLimbs (v / UInt64.size)).length := by omega
      have hRec := ih hGe2
      have hMul : 2 ^ (64 * ((naturalLimbs (v / UInt64.size)).length - 1)) * 2 ^ 64 =
          2 ^ (64 * (naturalLimbs (v / UInt64.size)).length) := by
        rw [← Nat.pow_add, ← Nat.mul_add_one]
        congr 1; omega
      have hDiv : (v / UInt64.size) * UInt64.size ≤ v := Nat.div_mul_le_self v UInt64.size
      rw [← hMul, ← hSz]
      exact Nat.le_trans (Nat.mul_le_mul_right UInt64.size hRec) hDiv

private theorem lt_of_two_pow_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  cases Nat.lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge =>
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hge
    omega

theorem limbs_ge_of_pow_le {x b : Nat} (_hb : 1 ≤ b) (h : 2 ^ (b - 1) ≤ x) :
    (b - 1) / 64 + 1 ≤ (naturalLimbs x).length := by
  have hExpLt : b - 1 < 64 * (naturalLimbs x).length :=
    lt_of_two_pow_lt (Nat.lt_of_le_of_lt h (naturalLimbs_lt_pow x))
  omega

theorem limbs_le_of_lt_pow {x b : Nat} (hb : 1 ≤ b) (h : x < 2 ^ b) :
    (naturalLimbs x).length ≤ (b - 1) / 64 + 1 := by
  by_cases hLen : (naturalLimbs x).length = 1
  · omega
  · have hPos := naturalLimbs_length_pos x
    have hGe := naturalLimbs_ge_pow x (by omega)
    have hExpLt : 64 * ((naturalLimbs x).length - 1) < b :=
      lt_of_two_pow_lt (Nat.lt_of_le_of_lt hGe h)
    omega

/-! ## Section 2: Exact 64×64 → 128-bit multiplication -/

/-- Exact 64×64 → 128-bit multiplication `(hi64, lo64)` matching `powIntervalMul`
in `Fir.Wasm.Emit.ResidentNatArithmetic`. -/
def mul128Parts (u v : UInt64) : UInt64 × UInt64 :=
  let u0 := u &&& (0xffffffff : UInt64)
  let u1 := u >>> (32 : UInt64)
  let v0 := v &&& (0xffffffff : UInt64)
  let v1 := v >>> (32 : UInt64)
  let p00 := u0 * v0
  let p01 := u0 * v1
  let p10 := u1 * v0
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& (0xffffffff : UInt64)) + (p10 &&& (0xffffffff : UInt64))
  let lo64 := (p00 &&& (0xffffffff : UInt64)) ||| (mid <<< (32 : UInt64))
  let hi64 := (u1 * v1) + (p01 >>> (32 : UInt64)) + (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))
  (hi64, lo64)

private theorem u64_and_mask32 (x : UInt64) :
    (x &&& (0xffffffff : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  have hNat : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
  rw [hNat, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_shr32 (x : UInt64) :
    (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h32, Nat.shiftRight_eq_div_pow]

private theorem nat_or_eq_add_of_pow_split {a b k : Nat} (ha : a < 2 ^ k) :
    (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul]
  rw [Nat.add_comm a (2 ^ k * b), Nat.testBit_two_pow_mul_add _ ha]
  by_cases hi : k ≤ i
  · have haBit : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hi))
    simp [hi, haBit]
  · simp [hi]

private theorem u64_shl32_or_low32 (a b : UInt64) (ha : a.toNat < 2 ^ 32) :
    (a ||| (b <<< (32 : UInt64))).toNat = a.toNat + (b.toNat % 2 ^ 32) * 2 ^ 32 := by
  have hShl : (b <<< (32 : UInt64)).toNat = (b.toNat % 2 ^ 32) * 2 ^ 32 := by
    rw [UInt64.toNat_shiftLeft]
    have hMod : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [hMod, Nat.shiftLeft_eq]
    have hMulMod : (b.toNat * 2 ^ 32) % (2 ^ 32 * 2 ^ 32) = (b.toNat % 2 ^ 32) * 2 ^ 32 := by
      rw [Nat.mul_mod_mul_right]
    simpa [show (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 by decide] using hMulMod
  rw [UInt64.toNat_or, hShl]
  exact nat_or_eq_add_of_pow_split ha

theorem mul128Parts_spec (u v : UInt64) :
    (mul128Parts u v).1.toNat * 2 ^ 64 + (mul128Parts u v).2.toNat = u.toNat * v.toNat := by
  unfold mul128Parts
  dsimp only
  let u0 : Nat := u.toNat % 2 ^ 32
  let u1 : Nat := u.toNat / 2 ^ 32
  let v0 : Nat := v.toNat % 2 ^ 32
  let v1 : Nat := v.toNat / 2 ^ 32
  have hu0 : (u &&& (0xffffffff : UInt64)).toNat = u0 := u64_and_mask32 u
  have hu1 : (u >>> (32 : UInt64)).toNat = u1 := u64_shr32 u
  have hv0 : (v &&& (0xffffffff : UInt64)).toNat = v0 := u64_and_mask32 v
  have hv1 : (v >>> (32 : UInt64)).toNat = v1 := u64_shr32 v
  have hu0Lt : u0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hv0Lt : v0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hu1Lt : u1 < 2 ^ 32 := by have := u.toNat_lt; change u.toNat < 2 ^ 64 at this; omega
  have hv1Lt : v1 < 2 ^ 32 := by have := v.toNat_lt; change v.toNat < 2 ^ 64 at this; omega
  have mulLt {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b < 2 ^ 64 := by
    have : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hP00 : ((u &&& (0xffffffff : UInt64)) * (v &&& (0xffffffff : UInt64))).toNat = u0 * v0 := by
    rw [UInt64.toNat_mul, hu0, hv0]; exact Nat.mod_eq_of_lt (mulLt hu0Lt hv0Lt)
  have hP01 : ((u &&& (0xffffffff : UInt64)) * (v >>> (32 : UInt64))).toNat = u0 * v1 := by
    rw [UInt64.toNat_mul, hu0, hv1]; exact Nat.mod_eq_of_lt (mulLt hu0Lt hv1Lt)
  have hP10 : ((u >>> (32 : UInt64)) * (v &&& (0xffffffff : UInt64))).toNat = u1 * v0 := by
    rw [UInt64.toNat_mul, hu1, hv0]; exact Nat.mod_eq_of_lt (mulLt hu1Lt hv0Lt)
  have hP11 : ((u >>> (32 : UInt64)) * (v >>> (32 : UInt64))).toNat = u1 * v1 := by
    rw [UInt64.toNat_mul, hu1, hv1]; exact Nat.mod_eq_of_lt (mulLt hu1Lt hv1Lt)
  let p00 := (u &&& (0xffffffff : UInt64)) * (v &&& (0xffffffff : UInt64))
  let p01 := (u &&& (0xffffffff : UInt64)) * (v >>> (32 : UInt64))
  let p10 := (u >>> (32 : UInt64)) * (v &&& (0xffffffff : UInt64))
  let mid := (p00 >>> (32 : UInt64)) + (p01 &&& (0xffffffff : UInt64)) + (p10 &&& (0xffffffff : UInt64))
  have mulLe {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hP00Div : (u0 * v0) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by have := mulLe hu0Lt hv0Lt; omega
  have hP01Div : (u0 * v1) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by have := mulLe hu0Lt hv1Lt; omega
  have hP10Div : (u1 * v0) / 2 ^ 32 ≤ 2 ^ 32 - 2 := by have := mulLe hu1Lt hv0Lt; omega
  have hMidNat : mid.toNat = (u0 * v0) / 2 ^ 32 + (u0 * v1) % 2 ^ 32 + (u1 * v0) % 2 ^ 32 := by
    have h1 : (p00 >>> (32 : UInt64)).toNat = (u0 * v0) / 2 ^ 32 := by rw [u64_shr32]; exact congrArg (· / 2 ^ 32) hP00
    have h2 : (p01 &&& (0xffffffff : UInt64)).toNat = (u0 * v1) % 2 ^ 32 := by rw [u64_and_mask32]; exact congrArg (· % 2 ^ 32) hP01
    have h3 : (p10 &&& (0xffffffff : UInt64)).toNat = (u1 * v0) % 2 ^ 32 := by rw [u64_and_mask32]; exact congrArg (· % 2 ^ 32) hP10
    have hB2 : (u0 * v1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hB3 : (u1 * v0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    show (((p00 >>> (32 : UInt64)) + (p01 &&& (0xffffffff : UInt64))) + (p10 &&& (0xffffffff : UInt64))).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_add, h1, h2, h3]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hLoNat : ((p00 &&& (0xffffffff : UInt64)) ||| (mid <<< (32 : UInt64))).toNat =
      (u0 * v0) % 2 ^ 32 + (mid.toNat % 2 ^ 32) * 2 ^ 32 := by
    have hP00Lo : (p00 &&& (0xffffffff : UInt64)).toNat = (u0 * v0) % 2 ^ 32 := by
      rw [u64_and_mask32]; exact congrArg (· % 2 ^ 32) hP00
    have hLt : (p00 &&& (0xffffffff : UInt64)).toNat < 2 ^ 32 := by rw [hP00Lo]; exact Nat.mod_lt _ (by decide)
    rw [u64_shl32_or_low32 _ _ hLt, hP00Lo]
  have hHiNat : (((u >>> (32 : UInt64)) * (v >>> (32 : UInt64))) + (p01 >>> (32 : UInt64)) +
      (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))).toNat =
      u1 * v1 + (u0 * v1) / 2 ^ 32 + (u1 * v0) / 2 ^ 32 + mid.toNat / 2 ^ 32 := by
    have h2 : (p01 >>> (32 : UInt64)).toNat = (u0 * v1) / 2 ^ 32 := by rw [u64_shr32]; exact congrArg (· / 2 ^ 32) hP01
    have h3 : (p10 >>> (32 : UInt64)).toNat = (u1 * v0) / 2 ^ 32 := by rw [u64_shr32]; exact congrArg (· / 2 ^ 32) hP10
    have h4 : (mid >>> (32 : UInt64)).toNat = mid.toNat / 2 ^ 32 := u64_shr32 mid
    have hMidLt : mid.toNat / 2 ^ 32 < 3 := by
      have : (u0 * v1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      have : (u1 * v0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      omega
    have hB1 : u1 * v1 ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    have hSum1 : u1 * v1 + (u0 * v1) / 2 ^ 32 < 2 ^ 64 := by omega
    have hSum2 : u1 * v1 + (u0 * v1) / 2 ^ 32 + (u1 * v0) / 2 ^ 32 < 2 ^ 64 := by omega
    have hSum3 : u1 * v1 + (u0 * v1) / 2 ^ 32 + (u1 * v0) / 2 ^ 32 + mid.toNat / 2 ^ 32 < 2 ^ 64 := by omega
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, hP11, h2, h3, h4]
    rw [Nat.mod_eq_of_lt hSum1, Nat.mod_eq_of_lt hSum2, Nat.mod_eq_of_lt hSum3]
  change (((u >>> (32 : UInt64)) * (v >>> (32 : UInt64))) + (p01 >>> (32 : UInt64)) +
      (p10 >>> (32 : UInt64)) + (mid >>> (32 : UInt64))).toNat * 2 ^ 64 +
      ((p00 &&& (0xffffffff : UInt64)) ||| (mid <<< (32 : UInt64))).toNat = u.toNat * v.toNat
  rw [hHiNat, hLoNat]
  have huEq : u.toNat = u0 + u1 * 2 ^ 32 := by omega
  have hvEq : v.toNat = v0 + v1 * 2 ^ 32 := by omega
  have hDiv00 : u0 * v0 = (u0 * v0) % 2 ^ 32 + ((u0 * v0) / 2 ^ 32) * 2 ^ 32 := by omega
  have hDiv01 : u0 * v1 = (u0 * v1) % 2 ^ 32 + ((u0 * v1) / 2 ^ 32) * 2 ^ 32 := by omega
  have hDiv10 : u1 * v0 = (u1 * v0) % 2 ^ 32 + ((u1 * v0) / 2 ^ 32) * 2 ^ 32 := by omega
  have hDivMid : mid.toNat = mid.toNat % 2 ^ 32 + (mid.toNat / 2 ^ 32) * 2 ^ 32 := by omega
  rw [huEq, hvEq]
  grind

/-! ## Section 3: 64-bit normalized interval arithmetic & sharp gap theorem -/

/-- Dyadic lower bound: `m * 2^(b - 64) ≤ x`, written without subtraction as
`m * 2^b ≤ x * 2^64`. -/
def LoBound (m b x : Nat) : Prop :=
  m * 2 ^ b ≤ x * 2 ^ 64

/-- Dyadic upper bound: `x ≤ m * 2^(b - 64)`, written without subtraction as
`x * 2^64 ≤ m * 2^b`. -/
def HiBound (m b x : Nat) : Prop :=
  x * 2 ^ 64 ≤ m * 2 ^ b

/-- Exact round-down normalized product matching `powIntervalMul (roundUp := false)`. -/
def intervalMulLo (m1 : UInt64) (b1 : Nat) (m2 : UInt64) (b2 : Nat) : UInt64 × Nat :=
  let (hi64, lo64) := mul128Parts m1 m2
  if hi64 ≥ (0x8000000000000000 : UInt64) then
    (hi64, b1 + b2)
  else
    ((hi64 <<< (1 : UInt64)) ||| (lo64 >>> (63 : UInt64)), b1 + b2 - 1)

/-- Exact round-up normalized product matching `powIntervalMul (roundUp := true)`. -/
def intervalMulHi (m1 : UInt64) (b1 : Nat) (m2 : UInt64) (b2 : Nat) : UInt64 × Nat :=
  let (hi64, lo64) := mul128Parts m1 m2
  let (mRaw, bRaw, rem) :=
    if hi64 ≥ (0x8000000000000000 : UInt64) then
      (hi64, b1 + b2, lo64)
    else
      ((hi64 <<< (1 : UInt64)) ||| (lo64 >>> (63 : UInt64)), b1 + b2 - 1, lo64 <<< (1 : UInt64))
  if rem ≠ (0 : UInt64) then
    if mRaw == (0xffffffffffffffff : UInt64) then
      ((0x8000000000000000 : UInt64), bRaw + 1)
    else
      (mRaw + (1 : UInt64), bRaw)
  else
    (mRaw, bRaw)

private theorem u64_shl1_or_shr63 (hi lo : UInt64) (hHi : hi.toNat < 2 ^ 63) :
    ((hi <<< (1 : UInt64)) ||| (lo >>> (63 : UInt64))).toNat = hi.toNat * 2 + lo.toNat / 2 ^ 63 := by
  have hShl : (hi <<< (1 : UInt64)).toNat = hi.toNat * 2 := by
    rw [UInt64.toNat_shiftLeft]
    have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
    rw [h1, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hShr : (lo >>> (63 : UInt64)).toNat = lo.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  have hBitLt : lo.toNat / 2 ^ 63 < 2 ^ 1 := by
    have := lo.toNat_lt; change lo.toNat < 2 ^ 64 at this; omega
  rw [UInt64.toNat_or, hShl, hShr, Nat.or_comm]
  have hOr := nat_or_eq_add_of_pow_split (b := hi.toNat) hBitLt
  rw [hOr]; omega

private theorem u64_shl1_ne_zero_iff (lo : UInt64) :
    (lo <<< (1 : UInt64) ≠ (0 : UInt64)) ↔ lo.toNat % 2 ^ 63 ≠ 0 := by
  have h1 : (1 : UInt64).toNat % 64 = 1 := by decide
  have hShl : (lo <<< (1 : UInt64)).toNat = (lo.toNat * 2) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, h1, Nat.shiftLeft_eq]
  have hLt := lo.toNat_lt
  change lo.toNat < 2 ^ 64 at hLt
  constructor <;> intro h
  · intro hZero
    apply h
    apply UInt64.toNat_inj.mp
    rw [hShl, UInt64.toNat_zero]
    omega
  · intro hEq
    have hNat := congrArg UInt64.toNat hEq
    rw [hShl, UInt64.toNat_zero] at hNat
    omega

/-- Core exactness lemma for `intervalMulLo`: normalized mantissa, valid bitlen,
and tight bracket around `m1 * m2 * 2^(b1 + b2 - 64)`. -/
theorem intervalMulLo_facts {m1 m2 : UInt64} {b1 b2 : Nat}
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) :
    let r := intervalMulLo m1 b1 m2 b2
    2 ^ 63 ≤ r.1.toNat ∧ 1 ≤ r.2 ∧
    r.1.toNat * 2 ^ r.2 * 2 ^ 64 ≤ m1.toNat * m2.toNat * 2 ^ (b1 + b2) ∧
    m1.toNat * m2.toNat * 2 ^ (b1 + b2) < (r.1.toNat + 1) * 2 ^ r.2 * 2 ^ 64 := by
  have hSpec := mul128Parts_spec m1 m2
  unfold intervalMulLo
  match hP : mul128Parts m1 m2 with
  | (hi, lo) =>
    rw [hP] at hSpec
    dsimp only at hSpec ⊢
    have hLoLt : lo.toNat < 2 ^ 64 := lo.toNat_lt
    have hProdGe : 2 ^ 126 ≤ m1.toNat * m2.toNat := by
      have : 2 ^ 63 * 2 ^ 63 ≤ m1.toNat * m2.toNat := Nat.mul_le_mul hm1 hm2
      simpa [show (2 ^ 63 : Nat) * 2 ^ 63 = 2 ^ 126 by decide] using this
    have hHiGe : 2 ^ 62 ≤ hi.toNat := by omega
    split
    · rename_i hGe
      have hHiGe63 : 2 ^ 63 ≤ hi.toNat := by
        have : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
        have h' : (0x8000000000000000 : UInt64).toNat ≤ hi.toNat := hGe
        omega
      refine ⟨hHiGe63, by omega, ?_, ?_⟩
      · rw [← hSpec]
        have h1 : hi.toNat * 2 ^ 64 ≤ hi.toNat * 2 ^ 64 + lo.toNat := Nat.le_add_right _ _
        have h2 := Nat.mul_le_mul_right (2 ^ (b1 + b2)) h1
        rw [Nat.mul_right_comm hi.toNat (2 ^ (b1 + b2)) (2 ^ 64)]
        exact h2
      · rw [← hSpec]
        have hPowPos : 0 < 2 ^ (b1 + b2) := Nat.pow_pos (by omega)
        have hStrict : hi.toNat * 2 ^ 64 + lo.toNat < (hi.toNat + 1) * 2 ^ 64 := by omega
        have h2 := Nat.mul_lt_mul_of_pos_right hStrict hPowPos
        rw [Nat.mul_right_comm (hi.toNat + 1) (2 ^ (b1 + b2)) (2 ^ 64)]
        exact h2
    · rename_i hLt
      have hHiLt63 : hi.toNat < 2 ^ 63 := by
        have : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
        have h' : ¬ ((0x8000000000000000 : UInt64).toNat ≤ hi.toNat) := hLt
        omega
      have hM := u64_shl1_or_shr63 hi lo hHiLt63
      have hPowEq : 2 ^ (b1 + b2) = 2 ^ (b1 + b2 - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      have hPowPos : 0 < 2 ^ (b1 + b2 - 1) := Nat.pow_pos (by omega)
      dsimp only
      refine ⟨by rw [hM]; omega, by omega, ?_, ?_⟩
      · rw [hM, hPowEq, ← hSpec]
        have h1 : (hi.toNat * 2 + lo.toNat / 2 ^ 63) * 2 ^ 63 ≤ hi.toNat * 2 ^ 64 + lo.toNat := by omega
        have h2 := Nat.mul_le_mul_right (2 ^ (b1 + b2 - 1) * 2) h1
        have h3 : (hi.toNat * 2 + lo.toNat / 2 ^ 63) * 2 ^ (b1 + b2 - 1) * 2 ^ 64 =
            (hi.toNat * 2 + lo.toNat / 2 ^ 63) * 2 ^ 63 * (2 ^ (b1 + b2 - 1) * 2) := by
          rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]
          simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm (2 ^ (b1 + b2 - 1)) (2 ^ 63) 2]
        rw [h3]; exact h2
      · rw [hM, hPowEq, ← hSpec]
        have h1 : hi.toNat * 2 ^ 64 + lo.toNat < (hi.toNat * 2 + lo.toNat / 2 ^ 63 + 1) * 2 ^ 63 := by omega
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hPowPos (by omega : 0 < 2))
        have h3 : (hi.toNat * 2 + lo.toNat / 2 ^ 63 + 1) * 2 ^ (b1 + b2 - 1) * 2 ^ 64 =
            (hi.toNat * 2 + lo.toNat / 2 ^ 63 + 1) * 2 ^ 63 * (2 ^ (b1 + b2 - 1) * 2) := by
          rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]
          simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm (2 ^ (b1 + b2 - 1)) (2 ^ 63) 2]
        rw [h3]; exact h2

/-- Core exactness lemma for `intervalMulHi`: normalized mantissa, valid bitlen,
and tight upper bracket around `m1 * m2 * 2^(b1 + b2 - 64)`. -/
theorem intervalMulHi_facts {m1 m2 : UInt64} {b1 b2 : Nat}
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) :
    let r := intervalMulHi m1 b1 m2 b2
    2 ^ 63 ≤ r.1.toNat ∧ 1 ≤ r.2 ∧
    m1.toNat * m2.toNat * 2 ^ (b1 + b2) ≤ r.1.toNat * 2 ^ r.2 * 2 ^ 64 ∧
    r.1.toNat * 2 ^ r.2 * 2 ^ 64 < m1.toNat * m2.toNat * 2 ^ (b1 + b2) + 2 ^ r.2 * 2 ^ 64 := by
  have hSpec := mul128Parts_spec m1 m2
  unfold intervalMulHi
  match hP : mul128Parts m1 m2 with
  | (hi, lo) =>
    rw [hP] at hSpec
    dsimp only at hSpec ⊢
    have hLoLt : lo.toNat < 2 ^ 64 := lo.toNat_lt
    have hProdGe : 2 ^ 126 ≤ m1.toNat * m2.toNat := by
      have : 2 ^ 63 * 2 ^ 63 ≤ m1.toNat * m2.toNat := Nat.mul_le_mul hm1 hm2
      simpa [show (2 ^ 63 : Nat) * 2 ^ 63 = 2 ^ 126 by decide] using this
    have hHiGe : 2 ^ 62 ≤ hi.toNat := by omega
    have hPowPos0 : 0 < 2 ^ (b1 + b2) := Nat.pow_pos (by omega)
    have hPowPos1 : 0 < 2 ^ (b1 + b2 - 1) := Nat.pow_pos (by omega)
    have hMax : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
    have hTop : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
    by_cases hGe : hi ≥ (0x8000000000000000 : UInt64)
    · simp only [hGe, ↓reduceIte]
      have hHiGe63 : 2 ^ 63 ≤ hi.toNat := by
        have h' : (0x8000000000000000 : UInt64).toNat ≤ hi.toNat := hGe; omega
      by_cases hRemNe : lo ≠ (0 : UInt64)
      · simp only [hRemNe, ↓reduceIte, ne_eq, not_false_eq_true]
        have hLoPos : 0 < lo.toNat := by
          cases Nat.eq_zero_or_pos lo.toNat with
          | inl hZ => exact False.elim (hRemNe (UInt64.toNat_inj.mp (by simpa using hZ)))
          | inr hP => exact hP
        by_cases hEqMax : hi == (0xffffffffffffffff : UInt64)
        · simp only [hEqMax, ↓reduceIte]
          have hHiEq : hi.toNat = 2 ^ 64 - 1 := by rw [beq_iff_eq.mp hEqMax, hMax]
          have hPowSucc : 2 ^ (b1 + b2 + 1) = 2 ^ (b1 + b2) * 2 := Nat.pow_succ _ _
          refine ⟨by rw [hTop]; omega, by omega, ?_, ?_⟩
          · rw [hTop, hPowSucc, ← hSpec, hHiEq]
            have h1 : (2 ^ 64 - 1) * 2 ^ 64 + lo.toNat ≤ 2 ^ 63 * 2 * 2 ^ 64 := by omega
            have h2 := Nat.mul_le_mul_right (2 ^ (b1 + b2)) h1
            have h3 : 2 ^ 63 * (2 ^ (b1 + b2) * 2) * 2 ^ 64 = 2 ^ 63 * 2 * 2 ^ 64 * 2 ^ (b1 + b2) := by ac_rfl
            rw [h3]; exact h2
          · rw [hTop, hPowSucc, ← hSpec, hHiEq]
            have h1 : 2 ^ 63 * 2 * 2 ^ 64 < (2 ^ 64 - 1) * 2 ^ 64 + lo.toNat + 2 * 2 ^ 64 := by omega
            have h2 := Nat.mul_lt_mul_of_pos_right h1 hPowPos0
            have h3 : 2 ^ 63 * (2 ^ (b1 + b2) * 2) * 2 ^ 64 = 2 ^ 63 * 2 * 2 ^ 64 * 2 ^ (b1 + b2) := by ac_rfl
            have h4 : ((2 ^ 64 - 1) * 2 ^ 64 + lo.toNat + 2 * 2 ^ 64) * 2 ^ (b1 + b2) =
                ((2 ^ 64 - 1) * 2 ^ 64 + lo.toNat) * 2 ^ (b1 + b2) + 2 ^ (b1 + b2) * 2 * 2 ^ 64 := by
              rw [Nat.add_mul]; congr 1; ac_rfl
            rw [h3, ← h4]; exact h2
        · simp only [hEqMax, Bool.false_eq_true, ↓reduceIte]
          have hHiLtMax : hi.toNat < 2 ^ 64 - 1 := by
            have hHiLt := hi.toNat_lt
            have hNe : hi ≠ (0xffffffffffffffff : UInt64) := fun heq => hEqMax (beq_iff_eq.mpr heq)
            have hNeNat : hi.toNat ≠ 2 ^ 64 - 1 := fun h => hNe (UInt64.toNat_inj.mp (by omega))
            omega
          have hAdd1 : (hi + (1 : UInt64)).toNat = hi.toNat + 1 := by
            rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨by rw [hAdd1]; omega, by omega, ?_, ?_⟩
          · rw [hAdd1, ← hSpec]
            have h1 : hi.toNat * 2 ^ 64 + lo.toNat ≤ (hi.toNat + 1) * 2 ^ 64 := by omega
            have h2 := Nat.mul_le_mul_right (2 ^ (b1 + b2)) h1
            have h3 : (hi.toNat + 1) * 2 ^ (b1 + b2) * 2 ^ 64 = (hi.toNat + 1) * 2 ^ 64 * 2 ^ (b1 + b2) := by ac_rfl
            rw [h3]; exact h2
          · rw [hAdd1, ← hSpec]
            have h1 : (hi.toNat + 1) * 2 ^ 64 < hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 64 := by omega
            have h2 := Nat.mul_lt_mul_of_pos_right h1 hPowPos0
            have h3 : (hi.toNat + 1) * 2 ^ (b1 + b2) * 2 ^ 64 = (hi.toNat + 1) * 2 ^ 64 * 2 ^ (b1 + b2) := by ac_rfl
            have h4 : (hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 64) * 2 ^ (b1 + b2) =
                (hi.toNat * 2 ^ 64 + lo.toNat) * 2 ^ (b1 + b2) + 2 ^ (b1 + b2) * 2 ^ 64 := by
              rw [Nat.add_mul, Nat.mul_comm (2 ^ 64)]
            rw [h3, ← h4]; exact h2
      · simp only [hRemNe, ↓reduceIte]
        have hLoZ : lo.toNat = 0 := by
          have : lo = 0 := Classical.byContradiction hRemNe
          rw [this]; rfl
        refine ⟨hHiGe63, by omega, ?_, ?_⟩
        · rw [← hSpec, hLoZ, Nat.add_zero, Nat.mul_right_comm]
          exact Nat.le_refl _
        · rw [← hSpec, hLoZ, Nat.add_zero, Nat.mul_right_comm]
          exact Nat.lt_add_of_pos_right (Nat.mul_pos hPowPos0 (by decide))
    · simp only [hGe, ↓reduceIte]
      have hHiLt63 : hi.toNat < 2 ^ 63 := by
        have h' : ¬ ((0x8000000000000000 : UInt64).toNat ≤ hi.toNat) := hGe; omega
      have hM := u64_shl1_or_shr63 hi lo hHiLt63
      generalize hmRaw : (hi <<< (1 : UInt64)) ||| (lo >>> (63 : UInt64)) = mRaw at hM ⊢
      have hPowEq : 2 ^ (b1 + b2) = 2 ^ (b1 + b2 - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      have hPow2Pos : 0 < 2 ^ (b1 + b2 - 1) * 2 := Nat.mul_pos hPowPos1 (by omega)
      by_cases hRemNe : lo <<< (1 : UInt64) ≠ (0 : UInt64)
      · simp only [hRemNe, ↓reduceIte, ne_eq, not_false_eq_true]
        have hModPos : 0 < lo.toNat % 2 ^ 63 := by
          have := (u64_shl1_ne_zero_iff lo).mp hRemNe; omega
        by_cases hEqMax : mRaw == (0xffffffffffffffff : UInt64)
        · simp only [hEqMax, ↓reduceIte]
          have hMEq : mRaw.toNat = 2 ^ 64 - 1 := by rw [beq_iff_eq.mp hEqMax, hMax]
          have hPowB : 2 ^ (b1 + b2 - 1 + 1) = 2 ^ (b1 + b2 - 1) * 2 := Nat.pow_succ _ _
          refine ⟨by rw [hTop]; omega, by omega, ?_, ?_⟩
          · rw [hTop, hPowB, hPowEq, ← hSpec]
            have h1 : hi.toNat * 2 ^ 64 + lo.toNat ≤ 2 ^ 63 * 2 ^ 64 := by omega
            have h2 := Nat.mul_le_mul_right (2 ^ (b1 + b2 - 1) * 2) h1
            have h3 : 2 ^ 63 * (2 ^ (b1 + b2 - 1) * 2) * 2 ^ 64 = 2 ^ 63 * 2 ^ 64 * (2 ^ (b1 + b2 - 1) * 2) := by ac_rfl
            rw [h3]; exact h2
          · rw [hTop, hPowB, hPowEq, ← hSpec]
            have h1 : 2 ^ 63 * 2 ^ 64 < hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 64 := by omega
            have h2 := Nat.mul_lt_mul_of_pos_right h1 hPow2Pos
            have h3 : 2 ^ 63 * (2 ^ (b1 + b2 - 1) * 2) * 2 ^ 64 = 2 ^ 63 * 2 ^ 64 * (2 ^ (b1 + b2 - 1) * 2) := by ac_rfl
            have h4 : (hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 64) * (2 ^ (b1 + b2 - 1) * 2) =
                (hi.toNat * 2 ^ 64 + lo.toNat) * (2 ^ (b1 + b2 - 1) * 2) + 2 ^ (b1 + b2 - 1) * 2 * 2 ^ 64 := by
              rw [Nat.add_mul]; congr 1; ac_rfl
            rw [h3, ← h4]; exact h2
        · simp only [hEqMax, Bool.false_eq_true, ↓reduceIte]
          have hMLtMax : mRaw.toNat < 2 ^ 64 - 1 := by
            have hMLt := mRaw.toNat_lt
            have hNe : mRaw ≠ (0xffffffffffffffff : UInt64) := fun heq => hEqMax (beq_iff_eq.mpr heq)
            have hNeNat : mRaw.toNat ≠ 2 ^ 64 - 1 := fun h => hNe (UInt64.toNat_inj.mp (by omega))
            omega
          have hAdd1 : (mRaw + (1 : UInt64)).toNat = mRaw.toNat + 1 := by
            rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
          refine ⟨by rw [hAdd1]; omega, by omega, ?_, ?_⟩
          · rw [hAdd1, hPowEq, ← hSpec]
            have h1 : hi.toNat * 2 ^ 64 + lo.toNat ≤ (mRaw.toNat + 1) * 2 ^ 63 := by omega
            have h2 := Nat.mul_le_mul_right (2 ^ (b1 + b2 - 1) * 2) h1
            have h3 : (mRaw.toNat + 1) * 2 ^ (b1 + b2 - 1) * 2 ^ 64 =
                (mRaw.toNat + 1) * 2 ^ 63 * (2 ^ (b1 + b2 - 1) * 2) := by
              rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]; ac_rfl
            rw [h3]; exact h2
          · rw [hAdd1, hPowEq, ← hSpec]
            have h1 : (mRaw.toNat + 1) * 2 ^ 63 < hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 63 := by omega
            have h2 := Nat.mul_lt_mul_of_pos_right h1 hPow2Pos
            have h3 : (mRaw.toNat + 1) * 2 ^ (b1 + b2 - 1) * 2 ^ 64 =
                (mRaw.toNat + 1) * 2 ^ 63 * (2 ^ (b1 + b2 - 1) * 2) := by
              rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]; ac_rfl
            have h4 : (hi.toNat * 2 ^ 64 + lo.toNat + 2 ^ 63) * (2 ^ (b1 + b2 - 1) * 2) =
                (hi.toNat * 2 ^ 64 + lo.toNat) * (2 ^ (b1 + b2 - 1) * 2) + 2 ^ (b1 + b2 - 1) * 2 ^ 64 := by
              rw [Nat.add_mul]; congr 1
              rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]; ac_rfl
            rw [h3, ← h4]; exact h2
      · simp only [hRemNe, ↓reduceIte]
        have hModZ : lo.toNat % 2 ^ 63 = 0 :=
          Classical.byContradiction fun hNe => hRemNe ((u64_shl1_ne_zero_iff lo).mpr hNe)
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [hPowEq, ← hSpec]
          have h1 : hi.toNat * 2 ^ 64 + lo.toNat = mRaw.toNat * 2 ^ 63 := by omega
          rw [h1]
          have h3 : mRaw.toNat * 2 ^ (b1 + b2 - 1) * 2 ^ 64 =
              mRaw.toNat * 2 ^ 63 * (2 ^ (b1 + b2 - 1) * 2) := by
            rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]; ac_rfl
          rw [h3]; exact Nat.le_refl _
        · rw [hPowEq, ← hSpec]
          have h1 : hi.toNat * 2 ^ 64 + lo.toNat = mRaw.toNat * 2 ^ 63 := by omega
          rw [h1]
          have h3 : mRaw.toNat * 2 ^ (b1 + b2 - 1) * 2 ^ 64 =
              mRaw.toNat * 2 ^ 63 * (2 ^ (b1 + b2 - 1) * 2) := by
            rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]; ac_rfl
          rw [h3]
          exact Nat.lt_add_of_pos_right (Nat.mul_pos hPowPos1 (by decide))

theorem intervalMulLo_sound {m1 m2 : UInt64} {b1 b2 x y : Nat}
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hx : LoBound m1.toNat b1 x) (hy : LoBound m2.toNat b2 y) :
    let r := intervalMulLo m1 b1 m2 b2
    LoBound r.1.toNat r.2 (x * y) := by
  have ⟨_, _, hLe, _⟩ := intervalMulLo_facts hm1 hm2 hb1 hb2
  unfold LoBound at hx hy ⊢
  have hMul : (m1.toNat * 2 ^ b1) * (m2.toNat * 2 ^ b2) ≤ (x * 2 ^ 64) * (y * 2 ^ 64) :=
    Nat.mul_le_mul hx hy
  have hLhs : m1.toNat * m2.toNat * 2 ^ (b1 + b2) = (m1.toNat * 2 ^ b1) * (m2.toNat * 2 ^ b2) := by
    rw [Nat.pow_add]; simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm m2.toNat (2 ^ b1) (2 ^ b2)]
  have hRhs : (x * y * 2 ^ 64) * 2 ^ 64 = (x * 2 ^ 64) * (y * 2 ^ 64) := by
    simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm y (2 ^ 64) (2 ^ 64)]
  have hTrans : (intervalMulLo m1 b1 m2 b2).1.toNat * 2 ^ (intervalMulLo m1 b1 m2 b2).2 * 2 ^ 64 ≤
      (x * y * 2 ^ 64) * 2 ^ 64 := by
    rw [hRhs]; exact Nat.le_trans hLe (hLhs ▸ hMul)
  exact Nat.le_of_mul_le_mul_right hTrans (by decide : 0 < 2 ^ 64)

theorem intervalMulHi_sound {m1 m2 : UInt64} {b1 b2 x y : Nat}
    (hm1 : 2 ^ 63 ≤ m1.toNat) (hm2 : 2 ^ 63 ≤ m2.toNat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (hx : HiBound m1.toNat b1 x) (hy : HiBound m2.toNat b2 y) :
    let r := intervalMulHi m1 b1 m2 b2
    HiBound r.1.toNat r.2 (x * y) := by
  have ⟨_, _, hGe, _⟩ := intervalMulHi_facts hm1 hm2 hb1 hb2
  unfold HiBound at hx hy ⊢
  have hMul : (x * 2 ^ 64) * (y * 2 ^ 64) ≤ (m1.toNat * 2 ^ b1) * (m2.toNat * 2 ^ b2) :=
    Nat.mul_le_mul hx hy
  have hLhs : m1.toNat * m2.toNat * 2 ^ (b1 + b2) = (m1.toNat * 2 ^ b1) * (m2.toNat * 2 ^ b2) := by
    rw [Nat.pow_add]; simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm m2.toNat (2 ^ b1) (2 ^ b2)]
  have hRhs : (x * y * 2 ^ 64) * 2 ^ 64 = (x * 2 ^ 64) * (y * 2 ^ 64) := by
    simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm y (2 ^ 64) (2 ^ 64)]
  have hTrans : (x * y * 2 ^ 64) * 2 ^ 64 ≤
      (intervalMulHi m1 b1 m2 b2).1.toNat * 2 ^ (intervalMulHi m1 b1 m2 b2).2 * 2 ^ 64 := by
    rw [hRhs]; exact Nat.le_trans hMul (hLhs ▸ hGe)
  exact Nat.le_of_mul_le_mul_right hTrans (by decide : 0 < 2 ^ 64)

/-! ### Subadditive error-budget algebra (pure `Nat`, zero reals) -/

/-- Relative-width scale `M = 2^60`. -/
abbrev errScale : Nat := 2 ^ 60

/-- Dyadic tightness predicate: `V_hi / V_lo ≤ (M + u) / (M - u)` without division. -/
def RatioBound (u Vlo Vhi : Nat) : Prop :=
  u < errScale ∧ Vhi * (errScale - u) ≤ Vlo * (errScale + u)

/-- Exact polynomial identity in `Nat`: for `u + v ≤ M`,
`(M + u)(M + v)(M - u - v) + 2uv(u + v) = (M - u)(M - v)(M + u + v)`. -/
private theorem subadd_poly_nat {M u v : Nat} (h : u + v ≤ M) :
    (M + u) * (M + v) * (M - (u + v)) ≤ (M - u) * (M - v) * (M + (u + v)) := by
  generalize hd : M - (u + v) = d
  have hM : M = d + u + v := by omega
  have hMu : M - u = d + v := by omega
  have hMv : M - v = d + u := by omega
  rw [hMu, hMv, hM]
  have hId : (d + v) * (d + u) * (d + u + v + (u + v)) =
      (d + u + v + u) * (d + u + v + v) * d + 2 * u * v * (u + v) := by grind
  omega

/-- Exact polynomial subadditivity of `(M + u) / (M - u)` in `Nat`. -/
theorem ratioBound_mul {u v Vlo1 Vhi1 Vlo2 Vhi2 : Nat}
    (h1 : RatioBound u Vlo1 Vhi1) (h2 : RatioBound v Vlo2 Vhi2)
    (hSum : u + v < errScale) :
    RatioBound (u + v) (Vlo1 * Vlo2) (Vhi1 * Vhi2) := by
  refine ⟨hSum, ?_⟩
  have hProd : (Vhi1 * (errScale - u)) * (Vhi2 * (errScale - v)) ≤
      (Vlo1 * (errScale + u)) * (Vlo2 * (errScale + v)) :=
    Nat.mul_le_mul h1.2 h2.2
  have hPoly := subadd_poly_nat (M := errScale) (Nat.le_of_lt hSum)
  have hPos : 0 < (errScale - u) * (errScale - v) :=
    Nat.mul_pos (Nat.sub_pos_of_lt h1.1) (Nat.sub_pos_of_lt h2.1)
  have hScaled :
      (Vhi1 * Vhi2 * (errScale - (u + v))) * ((errScale - u) * (errScale - v)) ≤
      (Vlo1 * Vlo2 * (errScale + (u + v))) * ((errScale - u) * (errScale - v)) := by
    have hL : (Vhi1 * Vhi2 * (errScale - (u + v))) * ((errScale - u) * (errScale - v)) =
        (Vhi1 * (errScale - u)) * (Vhi2 * (errScale - v)) * (errScale - (u + v)) := by ac_rfl
    have hR : (Vlo1 * Vlo2 * (errScale + (u + v))) * ((errScale - u) * (errScale - v)) =
        Vlo1 * Vlo2 * ((errScale - u) * (errScale - v) * (errScale + (u + v))) := by ac_rfl
    have hMid : (Vlo1 * (errScale + u)) * (Vlo2 * (errScale + v)) * (errScale - (u + v)) =
        Vlo1 * Vlo2 * ((errScale + u) * (errScale + v) * (errScale - (u + v))) := by ac_rfl
    calc
      (Vhi1 * Vhi2 * (errScale - (u + v))) * ((errScale - u) * (errScale - v))
          = (Vhi1 * (errScale - u)) * (Vhi2 * (errScale - v)) * (errScale - (u + v)) := hL
      _ ≤ (Vlo1 * (errScale + u)) * (Vlo2 * (errScale + v)) * (errScale - (u + v)) :=
            Nat.mul_le_mul_right _ hProd
      _ = Vlo1 * Vlo2 * ((errScale + u) * (errScale + v) * (errScale - (u + v))) := hMid
      _ ≤ Vlo1 * Vlo2 * ((errScale - u) * (errScale - v) * (errScale + (u + v))) :=
            Nat.mul_le_mul_left _ hPoly
      _ = (Vlo1 * Vlo2 * (errScale + (u + v))) * ((errScale - u) * (errScale - v)) := hR.symm
  exact Nat.le_of_mul_le_mul_right hScaled hPos

theorem ratioBound_mono {u v Vlo Vhi : Nat} (h : RatioBound u Vlo Vhi) (hle : u ≤ v) (hv : v < errScale) :
    RatioBound v Vlo Vhi := by
  refine ⟨hv, ?_⟩
  calc
    Vhi * (errScale - v) ≤ Vhi * (errScale - u) := Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hle _)
    _ ≤ Vlo * (errScale + u) := h.2
    _ ≤ Vlo * (errScale + v) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hle _)

/-- One rounded interval multiplication adds at most `1` unit to the error budget `u + v`. -/
theorem intervalMul_ratioBound {u v : Nat}
    {mLo1 mHi1 mLo2 mHi2 : UInt64} {bLo1 bHi1 bLo2 bHi2 : Nat}
    (hLo1 : 2 ^ 63 ≤ mLo1.toNat) (hHi1 : 2 ^ 63 ≤ mHi1.toNat)
    (hLo2 : 2 ^ 63 ≤ mLo2.toNat) (hHi2 : 2 ^ 63 ≤ mHi2.toNat)
    (hbLo1 : 1 ≤ bLo1) (hbHi1 : 1 ≤ bHi1) (hbLo2 : 1 ≤ bLo2) (hbHi2 : 1 ≤ bHi2)
    (h1 : RatioBound u (mLo1.toNat * 2 ^ bLo1) (mHi1.toNat * 2 ^ bHi1))
    (h2 : RatioBound v (mLo2.toNat * 2 ^ bLo2) (mHi2.toNat * 2 ^ bHi2))
    (hBudget : u + v + 1 < errScale) :
    let rLo := intervalMulLo mLo1 bLo1 mLo2 bLo2
    let rHi := intervalMulHi mHi1 bHi1 mHi2 bHi2
    RatioBound (u + v + 1) (rLo.1.toNat * 2 ^ rLo.2) (rHi.1.toNat * 2 ^ rHi.2) := by
  have hExact := ratioBound_mul h1 h2 (by omega)
  have ⟨hRLoM, _, _, hLoUpper⟩ := intervalMulLo_facts hLo1 hLo2 hbLo1 hbLo2
  have ⟨hRHiM, _, _, hHiUpper⟩ := intervalMulHi_facts hHi1 hHi2 hbHi1 hbHi2
  dsimp only at hLoUpper hHiUpper ⊢
  generalize hrLo : intervalMulLo mLo1 bLo1 mLo2 bLo2 = rLo at hRLoM hLoUpper ⊢
  generalize hrHi : intervalMulHi mHi1 bHi1 mHi2 bHi2 = rHi at hRHiM hHiUpper ⊢
  have hPloEq : mLo1.toNat * mLo2.toNat * 2 ^ (bLo1 + bLo2) =
      (mLo1.toNat * 2 ^ bLo1) * (mLo2.toNat * 2 ^ bLo2) := by
    rw [Nat.pow_add]; simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm mLo2.toNat (2 ^ bLo1)]
  have hPhiEq : mHi1.toNat * mHi2.toNat * 2 ^ (bHi1 + bHi2) =
      (mHi1.toNat * 2 ^ bHi1) * (mHi2.toNat * 2 ^ bHi2) := by
    rw [Nat.pow_add]; simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm mHi2.toNat (2 ^ bHi1)]
  rw [hPloEq] at hLoUpper
  rw [hPhiEq] at hHiUpper
  generalize hPlo : (mLo1.toNat * 2 ^ bLo1) * (mLo2.toNat * 2 ^ bLo2) = Plo at hExact hLoUpper
  generalize hPhi : (mHi1.toNat * 2 ^ bHi1) * (mHi2.toNat * 2 ^ bHi2) = Phi at hExact hHiUpper
  have hPloPos : 0 < Plo := by
    rw [← hPlo]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hPhiPos : 0 < Phi := by
    rw [← hPhi]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hLoRel : Plo * 2 ^ 63 ≤ rLo.1.toNat * 2 ^ rLo.2 * (2 ^ 63 + 1) * 2 ^ 64 := by
    have hB : 2 ^ rLo.2 * 2 ^ 63 ≤ rLo.1.toNat * 2 ^ rLo.2 := by
      rw [Nat.mul_comm (2 ^ rLo.2)]; exact Nat.mul_le_mul_right _ hRLoM
    have hC : (rLo.1.toNat + 1) * 2 ^ rLo.2 * 2 ^ 63 ≤ rLo.1.toNat * 2 ^ rLo.2 * (2 ^ 63 + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left hB _
    have hD : Plo * 2 ^ 63 ≤ (rLo.1.toNat + 1) * 2 ^ rLo.2 * 2 ^ 64 * 2 ^ 63 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hLoUpper)
    rw [Nat.mul_right_comm ((rLo.1.toNat + 1) * 2 ^ rLo.2) (2 ^ 64) (2 ^ 63)] at hD
    exact Nat.le_trans hD (Nat.mul_le_mul_right _ hC)
  have hHiRel : rHi.1.toNat * 2 ^ rHi.2 * (2 ^ 63 - 1) * 2 ^ 64 ≤ Phi * 2 ^ 63 := by
    have hB : 2 ^ rHi.2 * 2 ^ 63 ≤ rHi.1.toNat * 2 ^ rHi.2 := by
      rw [Nat.mul_comm (2 ^ rHi.2)]; exact Nat.mul_le_mul_right _ hRHiM
    have hC : rHi.1.toNat * 2 ^ rHi.2 * 2 ^ 64 * 2 ^ 63 ≤ (Phi + 2 ^ rHi.2 * 2 ^ 64) * 2 ^ 63 :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hHiUpper)
    have hD : (2 ^ rHi.2 * 2 ^ 64) * 2 ^ 63 ≤ rHi.1.toNat * 2 ^ rHi.2 * 2 ^ 64 := by
      rw [Nat.mul_right_comm (2 ^ rHi.2) (2 ^ 64) (2 ^ 63)]
      exact Nat.mul_le_mul_right _ hB
    have hE : rHi.1.toNat * 2 ^ rHi.2 * (2 ^ 63 - 1) * 2 ^ 64 + rHi.1.toNat * 2 ^ rHi.2 * 2 ^ 64 =
        rHi.1.toNat * 2 ^ rHi.2 * 2 ^ 64 * 2 ^ 63 := by
      rw [Nat.mul_right_comm (rHi.1.toNat * 2 ^ rHi.2) (2 ^ 63 - 1) (2 ^ 64)]
      rw [← Nat.mul_add_one, show (2 ^ 63 - 1 : Nat) + 1 = 2 ^ 63 by decide]
    rw [Nat.add_mul] at hC
    have hF : rHi.1.toNat * 2 ^ rHi.2 * (2 ^ 63 - 1) * 2 ^ 64 + rHi.1.toNat * 2 ^ rHi.2 * 2 ^ 64 ≤
        Phi * 2 ^ 63 + rHi.1.toNat * 2 ^ rHi.2 * 2 ^ 64 := by
      rw [hE]; exact Nat.le_trans hC (Nat.add_le_add_left hD _)
    exact Nat.le_of_add_le_add_right hF
  generalize hVlo : rLo.1.toNat * 2 ^ rLo.2 = Vlo at hLoRel ⊢
  generalize hVhi : rHi.1.toNat * 2 ^ rHi.2 = Vhi at hHiRel ⊢
  have hRound : RatioBound 1 (Vlo * 2 ^ 64 * Phi) (Vhi * 2 ^ 64 * Plo) := by
    refine ⟨by decide, ?_⟩
    have hComb : (Vhi * (2 ^ 63 - 1) * 2 ^ 64) * (Plo * 2 ^ 63) ≤
        (Phi * 2 ^ 63) * (Vlo * (2 ^ 63 + 1) * 2 ^ 64) :=
      Nat.mul_le_mul hHiRel hLoRel
    have hCancel : Vhi * Plo * (2 ^ 63 - 1) ≤ Vlo * Phi * (2 ^ 63 + 1) := by
      have hL : (Vhi * (2 ^ 63 - 1) * 2 ^ 64) * (Plo * 2 ^ 63) =
          (Vhi * Plo * (2 ^ 63 - 1)) * (2 ^ 64 * 2 ^ 63) := by ac_rfl
      have hR : (Phi * 2 ^ 63) * (Vlo * (2 ^ 63 + 1) * 2 ^ 64) =
          (Vlo * Phi * (2 ^ 63 + 1)) * (2 ^ 64 * 2 ^ 63) := by ac_rfl
      rw [hL, hR] at hComb
      exact Nat.le_of_mul_le_mul_right hComb (by decide : 0 < 2 ^ 64 * 2 ^ 63)
    have hCoeff : (2 ^ 63 + 1 : Nat) * (errScale - 1) ≤ (2 ^ 63 - 1) * (errScale + 1) := by decide
    have hStep1 : (Vhi * Plo * (errScale - 1)) * (2 ^ 63 - 1) ≤
        (Vlo * Phi * (errScale + 1)) * (2 ^ 63 - 1) := by
      calc
        (Vhi * Plo * (errScale - 1)) * (2 ^ 63 - 1)
            = (Vhi * Plo * (2 ^ 63 - 1)) * (errScale - 1) := by ac_rfl
        _ ≤ (Vlo * Phi * (2 ^ 63 + 1)) * (errScale - 1) := Nat.mul_le_mul_right _ hCancel
        _ = Vlo * Phi * ((2 ^ 63 + 1) * (errScale - 1)) := by ac_rfl
        _ ≤ Vlo * Phi * ((2 ^ 63 - 1) * (errScale + 1)) := Nat.mul_le_mul_left _ hCoeff
        _ = (Vlo * Phi * (errScale + 1)) * (2 ^ 63 - 1) := by ac_rfl
    have hStep2 : Vhi * Plo * (errScale - 1) ≤ Vlo * Phi * (errScale + 1) :=
      Nat.le_of_mul_le_mul_right hStep1 (by decide : 0 < 2 ^ 63 - 1)
    have hStep3 := Nat.mul_le_mul_right (2 ^ 64) hStep2
    have hL3 : Vhi * 2 ^ 64 * Plo * (errScale - 1) = Vhi * Plo * (errScale - 1) * 2 ^ 64 := by ac_rfl
    have hR3 : Vlo * 2 ^ 64 * Phi * (errScale + 1) = Vlo * Phi * (errScale + 1) * 2 ^ 64 := by ac_rfl
    rw [hL3, hR3]; exact hStep3
  have hFinal := ratioBound_mul hExact hRound hBudget
  refine ⟨hBudget, ?_⟩
  have hFactorPos : 0 < Plo * Phi * 2 ^ 64 :=
    Nat.mul_pos (Nat.mul_pos hPloPos hPhiPos) (by decide)
  have hL : (Vhi * (errScale - (u + v + 1))) * (Plo * Phi * 2 ^ 64) =
      (Phi * (Vhi * 2 ^ 64 * Plo)) * (errScale - (u + v + 1)) := by ac_rfl
  have hR : (Vlo * (errScale + (u + v + 1))) * (Plo * Phi * 2 ^ 64) =
      (Plo * (Vlo * 2 ^ 64 * Phi)) * (errScale + (u + v + 1)) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right (by rw [hL, hR]; exact hFinal.2) hFactorPos

/-- When `RatioBound u Vlo Vhi` holds with `3 * u < errScale`, we have `Vhi < 2 * Vlo`,
which forces `bHi ≤ bLo + 1` for normalized 64-bit mantissas. -/
theorem bitlen_gap_le_one {u : Nat} {mLo mHi : UInt64} {bLo bHi : Nat}
    (hmLo : 2 ^ 63 ≤ mLo.toNat) (hmHi : 2 ^ 63 ≤ mHi.toNat)
    (hRat : RatioBound u (mLo.toNat * 2 ^ bLo) (mHi.toNat * 2 ^ bHi))
    (hSmall : 3 * u < errScale) :
    bHi ≤ bLo + 1 := by
  have hLt2 : mHi.toNat * 2 ^ bHi < 2 * (mLo.toNat * 2 ^ bLo) := by
    have hPos : 0 < mLo.toNat * 2 ^ bLo :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have h1 : errScale + u < 2 * (errScale - u) := by omega
    have h2 : (mHi.toNat * 2 ^ bHi) * (errScale - u) < (2 * (mLo.toNat * 2 ^ bLo)) * (errScale - u) := by
      calc
        (mHi.toNat * 2 ^ bHi) * (errScale - u)
            ≤ (mLo.toNat * 2 ^ bLo) * (errScale + u) := hRat.2
        _ < (mLo.toNat * 2 ^ bLo) * (2 * (errScale - u)) := Nat.mul_lt_mul_of_pos_left h1 hPos
        _ = (2 * (mLo.toNat * 2 ^ bLo)) * (errScale - u) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right h2
  have hLoLt : mLo.toNat < 2 ^ 64 := mLo.toNat_lt
  have hPowLt : 2 ^ 63 * 2 ^ bHi < 2 ^ 63 * 2 ^ (bLo + 2) := by
    have h1 : 2 ^ 63 * 2 ^ bHi ≤ mHi.toNat * 2 ^ bHi := Nat.mul_le_mul_right _ hmHi
    have h2 : 2 * (mLo.toNat * 2 ^ bLo) < 2 * (2 ^ 64 * 2 ^ bLo) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hLoLt (Nat.pow_pos (by omega))) (by omega)
    have h3 : 2 * (2 ^ 64 * 2 ^ bLo) = 2 ^ 63 * 2 ^ (bLo + 2) := by
      rw [Nat.pow_add, show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide, show (2 ^ 2 : Nat) = 2 * 2 by decide]
      ac_rfl
    omega
  have hExp := lt_of_two_pow_lt (Nat.lt_of_mul_lt_mul_left hPowLt)
  omega

/-! ### MSB-first interval exponentiation loop -/

/-- One step of the MSB-first interval exponentiation loop (`bit` descending). -/
def intervalStep (baseLoM : UInt64) (baseLoB : Nat) (baseHiM : UInt64) (baseHiB : Nat)
    (e : Nat) (bit : Nat)
    (accLoM : UInt64) (accLoB : Nat) (accHiM : UInt64) (accHiB : Nat) :
    UInt64 × Nat × UInt64 × Nat :=
  let (sLoM, sLoB) := intervalMulLo accLoM accLoB accLoM accLoB
  let (sHiM, sHiB) := intervalMulHi accHiM accHiB accHiM accHiB
  if e.testBit bit then
    let (mLoM, mLoB) := intervalMulLo sLoM sLoB baseLoM baseLoB
    let (mHiM, mHiB) := intervalMulHi sHiM sHiB baseHiM baseHiB
    (mLoM, mLoB, mHiM, mHiB)
  else
    (sLoM, sLoB, sHiM, sHiB)

/-- Run `bit` from `k` down to `0` (`k` steps: `k-1, k-2, ..., 0`), matching
`powComputeLimbBounds`. -/
def intervalLoop (baseLoM : UInt64) (baseLoB : Nat) (baseHiM : UInt64) (baseHiB : Nat)
    (e : Nat) : Nat → UInt64 → Nat → UInt64 → Nat → UInt64 × Nat × UInt64 × Nat
  | 0, loM, loB, hiM, hiB => (loM, loB, hiM, hiB)
  | k + 1, loM, loB, hiM, hiB =>
      let (loM', loB', hiM', hiB') := intervalStep baseLoM baseLoB baseHiM baseHiB e k loM loB hiM hiB
      intervalLoop baseLoM baseLoB baseHiM baseHiB e k loM' loB' hiM' hiB'

/-- Partial exponent built by MSB-first binary exponentiation after consuming all
bits strictly above `k`. -/
def partialExp (e k : Nat) : Nat := e / 2 ^ k

theorem partialExp_step (e k : Nat) :
    partialExp e k = 2 * partialExp e (k + 1) + (if e.testBit k then 1 else 0) := by
  unfold partialExp
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  have hBit : e.testBit k = decide ((e / 2 ^ k) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    cases h : (e / 2 ^ k) % 2 with
    | zero => simp [h]
    | succ r =>
      have hr : r = 0 := by have := Nat.mod_lt (e / 2 ^ k) (by decide : 0 < 2); omega
      subst hr
      simp [h]
  rw [hBit]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem partialExp_top {e : Nat} (he : 1 ≤ e) : partialExp e e.log2 = 1 := by
  unfold partialExp
  have hLo : 2 ^ e.log2 ≤ e := Nat.log2_self_le (by omega)
  have hHi : e < 2 ^ (e.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hHi
  have hPos : 0 < 2 ^ e.log2 := Nat.pow_pos (by omega)
  have hGe : 1 ≤ e / 2 ^ e.log2 := (Nat.le_div_iff_mul_le hPos).mpr (by omega)
  have hLt : e / 2 ^ e.log2 < 2 := (Nat.div_lt_iff_lt_mul hPos).mpr (by omega)
  omega

/-- Full soundness and sharpness of `intervalLoop` for all `a ≥ 2` and `1 ≤ e < 2^35`. -/
theorem intervalLoop_sound {a e k : Nat}
    {baseLoM baseHiM accLoM accHiM : UInt64} {baseLoB baseHiB accLoB accHiB : Nat}
    (heLt : e < 2 ^ 35)
    (hB : 2 ^ 63 ≤ baseLoM.toNat ∧ 2 ^ 63 ≤ baseHiM.toNat ∧ 1 ≤ baseLoB ∧ 1 ≤ baseHiB ∧
          LoBound baseLoM.toNat baseLoB a ∧ HiBound baseHiM.toNat baseHiB a ∧
          RatioBound 4 (baseLoM.toNat * 2 ^ baseLoB) (baseHiM.toNat * 2 ^ baseHiB))
    (hE : 1 ≤ partialExp e k)
    (hAcc : 2 ^ 63 ≤ accLoM.toNat ∧ 2 ^ 63 ≤ accHiM.toNat ∧ 1 ≤ accLoB ∧ 1 ≤ accHiB ∧
            LoBound accLoM.toNat accLoB (a ^ partialExp e k) ∧
            HiBound accHiM.toNat accHiB (a ^ partialExp e k) ∧
            RatioBound (8 * partialExp e k - 4) (accLoM.toNat * 2 ^ accLoB) (accHiM.toNat * 2 ^ accHiB)) :
    let (rLoM, rLoB, rHiM, rHiB) := intervalLoop baseLoM baseLoB baseHiM baseHiB e k accLoM accLoB accHiM accHiB
    2 ^ 63 ≤ rLoM.toNat ∧ 2 ^ 63 ≤ rHiM.toNat ∧ 1 ≤ rLoB ∧ 1 ≤ rHiB ∧
    LoBound rLoM.toNat rLoB (a ^ e) ∧ HiBound rHiM.toNat rHiB (a ^ e) ∧
    RatioBound (8 * e - 4) (rLoM.toNat * 2 ^ rLoB) (rHiM.toNat * 2 ^ rHiB) := by
  induction k generalizing accLoM accLoB accHiM accHiB with
  | zero =>
    simpa [intervalLoop, partialExp] using hAcc
  | succ k ih =>
    dsimp only [intervalLoop, intervalStep]
    obtain ⟨hBLoM, hBHiM, hBLoB, hBHiB, hBLo, hBHi, hBRat⟩ := hB
    obtain ⟨hALoM, hAHiM, hALoB, hAHiB, hALo, hAHi, hARat⟩ := hAcc
    have hELe : partialExp e (k + 1) ≤ e := Nat.div_le_self e _
    have hE' := partialExp_step e k
    have hE'Le : partialExp e k ≤ e := Nat.div_le_self e _
    have hSqLoF := intervalMulLo_facts hALoM hALoM hALoB hALoB
    have hSqHiF := intervalMulHi_facts hAHiM hAHiM hAHiB hAHiB
    have hSqLoBnd : LoBound (intervalMulLo accLoM accLoB accLoM accLoB).1.toNat
        (intervalMulLo accLoM accLoB accLoM accLoB).2 (a ^ (2 * partialExp e (k + 1))) := by
      have := intervalMulLo_sound hALoM hALoM hALoB hALoB hALo hALo
      simpa [← Nat.pow_add, Nat.two_mul] using this
    have hSqHiBnd : HiBound (intervalMulHi accHiM accHiB accHiM accHiB).1.toNat
        (intervalMulHi accHiM accHiB accHiM accHiB).2 (a ^ (2 * partialExp e (k + 1))) := by
      have := intervalMulHi_sound hAHiM hAHiM hAHiB hAHiB hAHi hAHi
      simpa [← Nat.pow_add, Nat.two_mul] using this
    have hSqBudget : (8 * partialExp e (k + 1) - 4) + (8 * partialExp e (k + 1) - 4) + 1 < errScale := by
      have : errScale = 2 ^ 60 := rfl; omega
    have hSqRat0 := intervalMul_ratioBound hALoM hAHiM hALoM hAHiM hALoB hAHiB hALoB hAHiB
      hARat hARat hSqBudget
    have hSqRat : RatioBound (8 * (2 * partialExp e (k + 1)) - 4)
        ((intervalMulLo accLoM accLoB accLoM accLoB).1.toNat * 2 ^ (intervalMulLo accLoM accLoB accLoM accLoB).2)
        ((intervalMulHi accHiM accHiB accHiM accHiB).1.toNat * 2 ^ (intervalMulHi accHiM accHiB accHiM accHiB).2) :=
      ratioBound_mono hSqRat0 (by omega) (by have : errScale = 2 ^ 60 := rfl; omega)
    cases hBit : e.testBit k with
    | true =>
      simp only [↓reduceIte]
      have hExpEq : partialExp e k = 2 * partialExp e (k + 1) + 1 := by rw [hE', hBit]; simp
      have hMLoF := intervalMulLo_facts hSqLoF.1 hBLoM hSqLoF.2.1 hBLoB
      have hMHiF := intervalMulHi_facts hSqHiF.1 hBHiM hSqHiF.2.1 hBHiB
      have hMLoBnd : LoBound (intervalMulLo (intervalMulLo accLoM accLoB accLoM accLoB).1
            (intervalMulLo accLoM accLoB accLoM accLoB).2 baseLoM baseLoB).1.toNat
          (intervalMulLo (intervalMulLo accLoM accLoB accLoM accLoB).1
            (intervalMulLo accLoM accLoB accLoM accLoB).2 baseLoM baseLoB).2 (a ^ partialExp e k) := by
        rw [hExpEq, Nat.pow_succ]
        exact intervalMulLo_sound hSqLoF.1 hBLoM hSqLoF.2.1 hBLoB hSqLoBnd hBLo
      have hMHiBnd : HiBound (intervalMulHi (intervalMulHi accHiM accHiB accHiM accHiB).1
            (intervalMulHi accHiM accHiB accHiM accHiB).2 baseHiM baseHiB).1.toNat
          (intervalMulHi (intervalMulHi accHiM accHiB accHiM accHiB).1
            (intervalMulHi accHiM accHiB accHiM accHiB).2 baseHiM baseHiB).2 (a ^ partialExp e k) := by
        rw [hExpEq, Nat.pow_succ]
        exact intervalMulHi_sound hSqHiF.1 hBHiM hSqHiF.2.1 hBHiB hSqHiBnd hBHi
      have hMBudget : (8 * (2 * partialExp e (k + 1)) - 4) + 4 + 1 < errScale := by
        have : errScale = 2 ^ 60 := rfl; omega
      have hMRat0 := intervalMul_ratioBound hSqLoF.1 hSqHiF.1 hBLoM hBHiM hSqLoF.2.1 hSqHiF.2.1 hBLoB hBHiB
        hSqRat hBRat hMBudget
      have hMRat : RatioBound (8 * partialExp e k - 4)
          ((intervalMulLo (intervalMulLo accLoM accLoB accLoM accLoB).1
            (intervalMulLo accLoM accLoB accLoM accLoB).2 baseLoM baseLoB).1.toNat *
            2 ^ (intervalMulLo (intervalMulLo accLoM accLoB accLoM accLoB).1
            (intervalMulLo accLoM accLoB accLoM accLoB).2 baseLoM baseLoB).2)
          ((intervalMulHi (intervalMulHi accHiM accHiB accHiM accHiB).1
            (intervalMulHi accHiM accHiB accHiM accHiB).2 baseHiM baseHiB).1.toNat *
            2 ^ (intervalMulHi (intervalMulHi accHiM accHiB accHiM accHiB).1
            (intervalMulHi accHiM accHiB accHiM accHiB).2 baseHiM baseHiB).2) :=
        ratioBound_mono hMRat0 (by omega) (by have : errScale = 2 ^ 60 := rfl; omega)
      exact ih (by omega) ⟨hMLoF.1, hMHiF.1, hMLoF.2.1, hMHiF.2.1, hMLoBnd, hMHiBnd, hMRat⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hExpEq : partialExp e k = 2 * partialExp e (k + 1) := by rw [hE', hBit]; simp
      exact ih (by omega) ⟨hSqLoF.1, hSqHiF.1, hSqLoF.2.1, hSqHiF.2.1,
        hExpEq ▸ hSqLoBnd, hExpEq ▸ hSqHiBnd, hExpEq ▸ hSqRat⟩

/-- Top-level limb-bound theorem: from valid normalized base bounds for `a` and
`2 ≤ e < 2^35`, `intervalLoop` produces `(L_lo, L_hi)` satisfying
`L_lo ≤ (naturalLimbs (a ^ e)).length ≤ L_hi ≤ L_lo + 1`. -/
theorem intervalPow_limb_bounds {a e : Nat}
    {baseLoM baseHiM : UInt64} {baseLoB baseHiB : Nat}
    (heGe : 2 ≤ e) (heLt : e < 2 ^ 35)
    (hB : 2 ^ 63 ≤ baseLoM.toNat ∧ 2 ^ 63 ≤ baseHiM.toNat ∧ 1 ≤ baseLoB ∧ 1 ≤ baseHiB ∧
          LoBound baseLoM.toNat baseLoB a ∧ HiBound baseHiM.toNat baseHiB a ∧
          RatioBound 4 (baseLoM.toNat * 2 ^ baseLoB) (baseHiM.toNat * 2 ^ baseHiB)) :
    let (_, rLoB, _, rHiB) := intervalLoop baseLoM baseLoB baseHiM baseHiB e e.log2
      baseLoM baseLoB baseHiM baseHiB
    let L_lo := (rLoB - 1) / 64 + 1
    let L_hi := (rHiB - 1) / 64 + 1
    L_lo ≤ (naturalLimbs (a ^ e)).length ∧
    (naturalLimbs (a ^ e)).length ≤ L_hi ∧
    L_hi ≤ L_lo + 1 := by
  have hTop := partialExp_top (by omega : 1 ≤ e)
  have hStart : 2 ^ 63 ≤ baseLoM.toNat ∧ 2 ^ 63 ≤ baseHiM.toNat ∧ 1 ≤ baseLoB ∧ 1 ≤ baseHiB ∧
      LoBound baseLoM.toNat baseLoB (a ^ partialExp e e.log2) ∧
      HiBound baseHiM.toNat baseHiB (a ^ partialExp e e.log2) ∧
      RatioBound (8 * partialExp e e.log2 - 4) (baseLoM.toNat * 2 ^ baseLoB) (baseHiM.toNat * 2 ^ baseHiB) := by
    rw [hTop, Nat.pow_one]
    exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2⟩
  have hLoop := intervalLoop_sound heLt hB (by omega) hStart
  match hRes : intervalLoop baseLoM baseLoB baseHiM baseHiB e e.log2 baseLoM baseLoB baseHiM baseHiB with
  | (rLoM, rLoB, rHiM, rHiB) =>
    rw [hRes] at hLoop
    dsimp only at hLoop ⊢
    obtain ⟨hLoM, hHiM, hLoB, hHiB, hLoBnd, hHiBnd, hRat⟩ := hLoop
    have hGePow : 2 ^ (rLoB - 1) ≤ a ^ e := by
      unfold LoBound at hLoBnd
      have hPowEq : 2 ^ 63 * 2 ^ rLoB = 2 ^ (rLoB - 1) * 2 ^ 64 := by
        have h1 : 2 ^ rLoB = 2 ^ (rLoB - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
        rw [h1, show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide]; ac_rfl
      have h1 : 2 ^ 63 * 2 ^ rLoB ≤ (a ^ e) * 2 ^ 64 :=
        Nat.le_trans (Nat.mul_le_mul_right _ hLoM) hLoBnd
      rw [hPowEq] at h1
      exact Nat.le_of_mul_le_mul_right h1 (by decide : 0 < 2 ^ 64)
    have hLtPow : a ^ e < 2 ^ rHiB := by
      unfold HiBound at hHiBnd
      have hHiLt : rHiM.toNat < 2 ^ 64 := rHiM.toNat_lt
      have hPos : 0 < 2 ^ rHiB := Nat.pow_pos (by omega)
      have h1 : (a ^ e) * 2 ^ 64 < 2 ^ 64 * 2 ^ rHiB :=
        Nat.lt_of_le_of_lt hHiBnd (Nat.mul_lt_mul_of_pos_right hHiLt hPos)
      rw [Nat.mul_comm (2 ^ 64) (2 ^ rHiB)] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    have hGap := bitlen_gap_le_one hLoM hHiM hRat (by have : errScale = 2 ^ 60 := rfl; omega)
    refine ⟨limbs_ge_of_pow_le hLoB hGePow, limbs_le_of_lt_pow hHiB hLtPow, by omega⟩

/-- OOM cutoff soundness: if `L_lo ≥ 536870907` (or `bLo > 2^35`, which implies
`L_lo ≥ 536870913`), then `naturalAllocationBytes (a ^ e)` exceeds `2^32 - 1024`,
so any valid heap (`heapCursor ≥ 1024`) genuinely exhausts Wasm32 memory. -/
theorem oom_cutoff_sound {x L_lo : Nat} (hLimbs : L_lo ≤ (naturalLimbs x).length)
    (hBig : 536870907 ≤ L_lo) :
    2 ^ 32 ≤ heapBase + naturalAllocationBytes x := by
  have hLenGe2 : 2 ≤ (naturalLimbs x).length := by omega
  have hXBig : Fir.LeanIR.Impure.maxTaggedPayload < x := by
    have hGe := naturalLimbs_ge_pow x hLenGe2
    have h1 : 2 ^ 64 ≤ 2 ^ (64 * ((naturalLimbs x).length - 1)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : Fir.LeanIR.Impure.maxTaggedPayload < 2 ^ 64 := by decide
    omega
  unfold naturalAllocationBytes
  simp only [Nat.not_le.mpr hXBig, ↓reduceIte]
  have hAlign : headerBytes + naturalLimbBytes * (naturalLimbs x).length ≤
      align8 (headerBytes + naturalLimbBytes * (naturalLimbs x).length) := by
    unfold align8; omega
  have hVals : heapBase = 1024 ∧ headerBytes = 32 ∧ naturalLimbBytes = 8 := by decide
  rw [hVals.2.1, hVals.2.2] at hAlign
  rw [hVals.1, hVals.2.1, hVals.2.2]
  omega

/-! ## Section 4: Base initialization (`powInitBounds`) soundness -/

/-- Exact base-interval initialization for `a ≥ 2` given its top 64-bit bits
`baseLoM` (`2^63 ≤ baseLoM`), bit-length `baseLoB ≥ 2`, and `hasTail` flag. -/
def initBaseHi (baseLoM : UInt64) (baseLoB : Nat) (hasTail : Bool) : UInt64 × Nat :=
  if !hasTail then
    (baseLoM, baseLoB)
  else if baseLoM == (0xffffffffffffffff : UInt64) then
    ((0x8000000000000000 : UInt64), baseLoB + 1)
  else
    (baseLoM + (1 : UInt64), baseLoB)

theorem initBase_sound {a : Nat} {baseLoM : UInt64} {baseLoB : Nat} {hasTail : Bool}
    (hM : 2 ^ 63 ≤ baseLoM.toNat) (hB : 2 ≤ baseLoB)
    (hLo : LoBound baseLoM.toNat baseLoB a)
    (hHi : if !hasTail then a * 2 ^ 64 = baseLoM.toNat * 2 ^ baseLoB
           else a * 2 ^ 64 < (baseLoM.toNat + 1) * 2 ^ baseLoB) :
    let (baseHiM, baseHiB) := initBaseHi baseLoM baseLoB hasTail
    2 ^ 63 ≤ baseLoM.toNat ∧ 2 ^ 63 ≤ baseHiM.toNat ∧ 1 ≤ baseLoB ∧ 1 ≤ baseHiB ∧
    LoBound baseLoM.toNat baseLoB a ∧ HiBound baseHiM.toNat baseHiB a ∧
    RatioBound 4 (baseLoM.toNat * 2 ^ baseLoB) (baseHiM.toNat * 2 ^ baseHiB) := by
  unfold initBaseHi
  have hMax : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hTop : (0x8000000000000000 : UInt64).toNat = 2 ^ 63 := by decide
  cases hasTail with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hHi ⊢
    refine ⟨hM, hM, by omega, by omega, hLo, by unfold HiBound; omega, ⟨by decide, ?_⟩⟩
    exact Nat.mul_le_mul_left _ (by decide)
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHi ⊢
    by_cases hEqMax : baseLoM == (0xffffffffffffffff : UInt64)
    · simp only [hEqMax, ↓reduceIte]
      have hMEq : baseLoM.toNat = 2 ^ 64 - 1 := by rw [beq_iff_eq.mp hEqMax, hMax]
      have hPowSucc : 2 ^ (baseLoB + 1) = 2 ^ baseLoB * 2 := Nat.pow_succ _ _
      refine ⟨hM, by rw [hTop]; omega, by omega, by omega, hLo, ?_, ⟨by decide, ?_⟩⟩
      · unfold HiBound; rw [hTop, hPowSucc]
        have hEq : (baseLoM.toNat + 1) * 2 ^ baseLoB = 2 ^ 63 * (2 ^ baseLoB * 2) := by
          rw [hMEq, show (2 ^ 64 - 1 : Nat) + 1 = 2 ^ 63 * 2 by decide]; ac_rfl
        omega
      · rw [hTop, hPowSucc, hMEq]
        have hCoeff : 2 ^ 63 * 2 * (errScale - 4) ≤ (2 ^ 64 - 1) * (errScale + 4) := by decide
        have h1 := Nat.mul_le_mul_right (2 ^ baseLoB) hCoeff
        have hL : 2 ^ 63 * (2 ^ baseLoB * 2) * (errScale - 4) =
            2 ^ 63 * 2 * (errScale - 4) * 2 ^ baseLoB := by ac_rfl
        have hR : (2 ^ 64 - 1) * 2 ^ baseLoB * (errScale + 4) =
            (2 ^ 64 - 1) * (errScale + 4) * 2 ^ baseLoB := by ac_rfl
        rw [hL, hR]; exact h1
    · simp only [hEqMax, Bool.false_eq_true, ↓reduceIte]
      have hMLtMax : baseLoM.toNat < 2 ^ 64 - 1 := by
        have hLt := baseLoM.toNat_lt
        have hNe : baseLoM ≠ (0xffffffffffffffff : UInt64) := fun h => hEqMax (beq_iff_eq.mpr h)
        have hNeNat : baseLoM.toNat ≠ 2 ^ 64 - 1 := fun h => hNe (UInt64.toNat_inj.mp (by omega))
        omega
      have hAdd1 : (baseLoM + (1 : UInt64)).toNat = baseLoM.toNat + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_eq_of_lt (by omega)
      refine ⟨hM, by rw [hAdd1]; omega, by omega, by omega, hLo, ?_, ⟨by decide, ?_⟩⟩
      · unfold HiBound; rw [hAdd1]; omega
      · rw [hAdd1]
        have hStep : (baseLoM.toNat + 1) * (errScale - 4) ≤ baseLoM.toNat * (errScale + 4) := by
          rw [Nat.add_mul, Nat.one_mul]
          have hDiff : baseLoM.toNat * (errScale + 4) = baseLoM.toNat * (errScale - 4) + baseLoM.toNat * 8 := by
            rw [← Nat.mul_add]; congr 1
          have hGe : errScale - 4 ≤ baseLoM.toNat * 8 := by
            have : errScale = 2 ^ 60 := rfl; omega
          omega
        have h1 := Nat.mul_le_mul_right (2 ^ baseLoB) hStep
        rw [Nat.mul_right_comm (baseLoM.toNat + 1) (2 ^ baseLoB) (errScale - 4),
          Nat.mul_right_comm baseLoM.toNat (2 ^ baseLoB) (errScale + 4)]
        exact h1

/-! ## Section 5: In-place Comba squaring, multiply-by-base & MSB-first exponentiation -/

/-- Base-`2^32` value of `w[0 .. n - 1]`. -/
def wordsValue (w : Nat → UInt32) : Nat → Nat
  | 0 => 0
  | n + 1 => wordsValue w n + (w n).toNat * 2 ^ (32 * n)

theorem wordsValue_congr {w1 w2 : Nat → UInt32} {n : Nat}
    (h : ∀ i < n, w1 i = w2 i) : wordsValue w1 n = wordsValue w2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsValue, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem wordsValue_lt (w : Nat → UInt32) (n : Nat) :
    wordsValue w n < 2 ^ (32 * n) := by
  induction n with
  | zero => simp [wordsValue]
  | succ n ih =>
    simp only [wordsValue]
    have hW : (w n).toNat < 2 ^ 32 := (w n).toNat_lt
    have hPow : 2 ^ (32 * (n + 1)) = 2 ^ (32 * n) * 2 ^ 32 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hPow, Nat.mul_comm (2 ^ (32 * n)) (2 ^ 32)]
    have h1 : ((w n).toNat + 1) * 2 ^ (32 * n) ≤ 2 ^ 32 * 2 ^ (32 * n) :=
      Nat.mul_le_mul_right _ hW
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega

theorem wordsValue_ge_of_top_ne_zero {w : Nat → UInt32} {n : Nat} (hn : 1 ≤ n)
    (hTop : w (n - 1) ≠ 0) : 2 ^ (32 * (n - 1)) ≤ wordsValue w n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [wordsValue, Nat.add_sub_cancel]
    have hPos : 1 ≤ (w k).toNat := by
      cases Nat.eq_zero_or_pos (w k).toNat with
      | inl hZ => exact False.elim (hTop (UInt32.toNat_inj.mp (by simpa using hZ)))
      | inr hP => exact hP
    have : 2 ^ (32 * k) ≤ (w k).toNat * 2 ^ (32 * k) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (32 * k)) hPos
    omega

/-- Exact column sum `∑_{i ∈ [iStart .. iEnd]} u(i) * v(c - i)` for column `c`. -/
def colSum (u v : Nat → UInt32) (m n c : Nat) : Nat :=
  let iStart := if c < n then 0 else c - n + 1
  let iEnd := if c < m then c else m - 1
  (List.range (iEnd + 1 - iStart)).foldl
    (fun acc k =>
      let i := iStart + k
      acc + (u i).toNat * (v (c - i)).toNat) 0

private theorem list_range_sum_eq_sum_filter (m n c : Nat) (u v : Nat → UInt32)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hc : c < m + n - 1) :
    colSum u v m n c =
      (List.range m).foldl
        (fun acc i => acc + if i ≤ c ∧ c - i < n then (u i).toNat * (v (c - i)).toNat else 0) 0 := by
  unfold colSum
  dsimp only
  generalize hiS : (if c < n then 0 else c - n + 1) = iStart
  generalize hiE : (if c < m then c else m - 1) = iEnd
  have hiS_iff : ∀ x, iStart ≤ x ↔ c - x < n := by
    intro x; rw [← hiS]; split <;> omega
  have hiE_iff : ∀ x, x < m → (x ≤ iEnd ↔ x ≤ c) := by
    intro x hx; rw [← hiE]; split <;> omega
  have hSLeE : iStart ≤ iEnd := by rw [← hiS, ← hiE]; split <;> split <;> omega
  have hELtM : iEnd < m := by rw [← hiE]; split <;> omega
  have hRange : ∀ k ≤ m, (List.range k).foldl
      (fun acc i => acc + if i ≤ c ∧ c - i < n then (u i).toNat * (v (c - i)).toNat else 0) 0 =
      (List.range (if k ≤ iStart then 0 else min k (iEnd + 1) - iStart)).foldl
        (fun acc t => acc + (u (iStart + t)).toNat * (v (c - (iStart + t))).toNat) 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      by_cases hIn : k ≤ c ∧ c - k < n
      · have hGe : iStart ≤ k := (hiS_iff k).mpr hIn.2
        have hLe : k ≤ iEnd := (hiE_iff k (by omega)).mpr hIn.1
        have hMin1 : min (k + 1) (iEnd + 1) - iStart = (k - iStart) + 1 := by omega
        have hMin0 : (if k ≤ iStart then 0 else min k (iEnd + 1) - iStart) = k - iStart := by
          split <;> omega
        have hNotLe : ¬ (k + 1 ≤ iStart) := by omega
        simp only [hIn, hNotLe, and_self, ↓reduceIte, hMin1, hMin0, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        have : iStart + (k - iStart) = k := by omega
        rw [this]
      · simp only [hIn, ↓reduceIte, Nat.add_zero]
        by_cases hK : k < iStart
        · have h1 : k ≤ iStart := by omega
          have h2 : k + 1 ≤ iStart := by omega
          simp [h1, h2]
        · have h1 : iEnd < k := by
            have hS : c - k < n := (hiS_iff k).mp (by omega)
            have hNotLe : ¬ (k ≤ c) := fun h => hIn ⟨h, hS⟩
            have hNotE : ¬ (k ≤ iEnd) := fun h => hNotLe ((hiE_iff k (by omega)).mp h)
            omega
          have hNot1 : ¬ (k ≤ iStart) := by omega
          have hNot2 : ¬ (k + 1 ≤ iStart) := by omega
          have hEq : min (k + 1) (iEnd + 1) = min k (iEnd + 1) := by omega
          simp [hNot1, hNot2, hEq]
  have hAtM := hRange m (Nat.le_refl _)
  have hNotLe : ¬ (m ≤ iStart) := by omega
  have hMin : min m (iEnd + 1) = iEnd + 1 := by omega
  rw [hAtM]; simp only [hNotLe, ↓reduceIte, hMin]

/-- Exact polynomial identity: summing `colSum u v m n c * 2^(32 * c)` over
`c = 0 .. m + n - 2` equals `wordsValue u m * wordsValue v n`. -/
theorem sum_colSum_eq_mul (u v : Nat → UInt32) {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (List.range (m + n - 1)).foldl (fun acc c => acc + colSum u v m n c * 2 ^ (32 * c)) 0 =
      wordsValue u m * wordsValue v n := by
  have hStep : ∀ k, (List.range k).foldl
      (fun acc c => acc +
        ((List.range m).foldl (fun a i => a + if i ≤ c ∧ c - i < n then (u i).toNat * (v (c - i)).toNat else 0) 0)
        * 2 ^ (32 * c)) 0 =
      (List.range m).foldl (fun acc i => acc +
        (u i).toNat * 2 ^ (32 * i) *
          ((List.range n).foldl (fun b j => b + if i + j < k then (v j).toNat * 2 ^ (32 * j) else 0) 0)) 0 := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      have hZero : ∀ r, (List.range r).foldl (fun acc i => acc +
          (u i).toNat * 2 ^ (32 * i) *
            ((List.range n).foldl (fun b j => b + if i + j < 0 then (v j).toNat * 2 ^ (32 * j) else 0) 0)) 0 = 0 := by
        intro r; induction r with
        | zero => rfl
        | succ r ihr =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihr]
          have hInner : ∀ s, (List.range s).foldl (fun b j => b + if r + j < 0 then (v j).toNat * 2 ^ (32 * j) else 0) 0 = 0 := by
            intro s; induction s with
            | zero => rfl
            | succ s ihs => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihs]; simp
          rw [hInner n]; simp
      exact (hZero m).symm
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      have hAdd : ∀ r,
          (List.range r).foldl (fun acc i => acc +
            (u i).toNat * 2 ^ (32 * i) *
              ((List.range n).foldl (fun b j => b + if i + j < k then (v j).toNat * 2 ^ (32 * j) else 0) 0)) 0 +
          ((List.range r).foldl (fun a i => a + if i ≤ k ∧ k - i < n then (u i).toNat * (v (k - i)).toNat else 0) 0) * 2 ^ (32 * k) =
          (List.range r).foldl (fun acc i => acc +
            (u i).toNat * 2 ^ (32 * i) *
              ((List.range n).foldl (fun b j => b + if i + j < k + 1 then (v j).toNat * 2 ^ (32 * j) else 0) 0)) 0 := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hInnerStep : ∀ s,
              (List.range s).foldl (fun b j => b + if r + j < k then (v j).toNat * 2 ^ (32 * j) else 0) 0 +
              (if r ≤ k ∧ k - r < s then (v (k - r)).toNat * 2 ^ (32 * (k - r)) else 0) =
              (List.range s).foldl (fun b j => b + if r + j < k + 1 then (v j).toNat * 2 ^ (32 * j) else 0) 0 := by
            intro s
            induction s with
            | zero => simp
            | succ s ihs =>
              simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              by_cases hEq : r + s = k
              · have h1 : ¬ (r + s < k) := by omega
                have h2 : r + s < k + 1 := by omega
                have h3 : ¬ (r ≤ k ∧ k - r < s) := by omega
                have h4 : r ≤ k ∧ k - r < s + 1 := by omega
                have hSub : k - r = s := by omega
                simp only [h3, ↓reduceIte, Nat.add_zero] at ihs
                simp only [h1, h2, h4, ↓reduceIte, hSub]
                have hSLt : s < s + 1 := by omega
                simp only [hSLt, and_self, ↓reduceIte]
                omega
              · have hIff1 : (r + s < k) ↔ (r + s < k + 1) := by omega
                have hIff2 : (r ≤ k ∧ k - r < s) ↔ (r ≤ k ∧ k - r < s + 1) := by omega
                by_cases hA : r + s < k
                · have hA' := hIff1.mp hA
                  simp only [hA, hA', ↓reduceIte]
                  by_cases hB : r ≤ k ∧ k - r < s
                  · have hB' := hIff2.mp hB; simp only [hB, hB', and_self, ↓reduceIte] at ihs ⊢; omega
                  · have hB' := mt hIff2.mpr hB; simp only [hB, hB', ↓reduceIte] at ihs ⊢; omega
                · have hA' := mt hIff1.mpr hA
                  simp only [hA, hA', ↓reduceIte]
                  by_cases hB : r ≤ k ∧ k - r < s
                  · have hB' := hIff2.mp hB; simp only [hB, hB', and_self, ↓reduceIte] at ihs ⊢; omega
                  · have hB' := mt hIff2.mpr hB; simp only [hB, hB', ↓reduceIte] at ihs ⊢; omega
          have hIS := hInnerStep n
          by_cases hIn : r ≤ k ∧ k - r < n
          · simp only [hIn, and_self, ↓reduceIte] at hIS ⊢
            have hPow : 2 ^ (32 * r) * 2 ^ (32 * (k - r)) = 2 ^ (32 * k) := by
              rw [← Nat.pow_add, ← Nat.mul_add]; congr 1; omega
            have hTerm : (u r).toNat * (v (k - r)).toNat * 2 ^ (32 * k) =
                (u r).toNat * 2 ^ (32 * r) * ((v (k - r)).toNat * 2 ^ (32 * (k - r))) := by
              rw [← hPow]; ac_rfl
            rw [Nat.add_mul, hTerm, ← hIS, Nat.mul_add]
            omega
          · simp only [hIn, ↓reduceIte, Nat.add_zero] at hIS ⊢
            rw [← hIS]
            omega
      exact hAdd m
  have hColEq : ∀ k ≤ m + n - 1,
      (List.range k).foldl (fun acc c => acc + colSum u v m n c * 2 ^ (32 * c)) 0 =
      (List.range k).foldl (fun acc c => acc +
        ((List.range m).foldl (fun a i => a + if i ≤ c ∧ c - i < n then (u i).toNat * (v (c - i)).toNat else 0) 0)
        * 2 ^ (32 * c)) 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega), list_range_sum_eq_sum_filter m n k u v hm hn (by omega)]
  rw [hColEq (m + n - 1) (Nat.le_refl _), hStep (m + n - 1)]
  have hFactor : ∀ r ≤ m,
      (List.range r).foldl (fun acc i => acc +
        (u i).toNat * 2 ^ (32 * i) *
          ((List.range n).foldl (fun b j => b + if i + j < m + n - 1 then (v j).toNat * 2 ^ (32 * j) else 0) 0)) 0 =
      wordsValue u r * wordsValue v n := by
    intro r hr
    induction r with
    | zero => simp [wordsValue]
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), wordsValue]
      have hInner : ∀ s ≤ n,
          (List.range s).foldl (fun b j => b + if r + j < m + n - 1 then (v j).toNat * 2 ^ (32 * j) else 0) 0 =
          wordsValue v s := by
        intro s hs; induction s with
        | zero => rfl
        | succ s ihs =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ihs (by omega), wordsValue]
          have hLt : r + s < m + n - 1 := by omega
          simp only [hLt, ↓reduceIte]
      rw [hInner n (Nat.le_refl _), Nat.add_mul]
  exact hFactor m (Nat.le_refl _)

/-- **Zero-overlap theorem (multiply-by-base):**
When `m + n - 1 ≤ capWords` and `shift = capWords - m`, writing column `c` at
index `c` AFTER reading column `c` never overwrites any `shift + i` read in
any column `c' > c`. -/
theorem comba_mul_zero_overlap {m n capWords c c' i : Nat}
    (hFit : m + n - 1 ≤ capWords) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hLt : c < c') (hi : (if c' < n then 0 else c' - n + 1) ≤ i) :
    c < (capWords - m) + i := by
  split at hi <;> omega

/-- **Zero-overlap theorem (squaring):**
When `m ≤ capLimbs` and `capWords = 2 * capLimbs` (so `2 * m ≤ capWords`) and
`shift = capWords - m`, writing column `c` never overwrites any `shift + i` or
`shift + (c' - i)` read in any column `c' ≥ c` (strict `<` even for `c' = c`!). -/
theorem comba_sq_zero_overlap {m capLimbs c c' i : Nat}
    (hFit : m ≤ capLimbs) (hm : 1 ≤ m) (hLe : c ≤ c')
    (hiLo : (if c' < m then 0 else c' - m + 1) ≤ i)
    (hiHi : i ≤ (if c' < m then c' else m - 1)) :
    c < (2 * capLimbs - m) + i ∧ c < (2 * capLimbs - m) + (c' - i) := by
  split at hiLo <;> split at hiHi <;> omega

/-- **128-bit accumulator no-overflow theorem:**
For `m ≤ 2^30`, any column sum plus incoming carry `< 2^64` fits in `< 2^31 * 2^64`
(so `accHi < 2^31 < 2^64`), and `(accLo, accHi)` never wraps `UInt64`. -/
theorem comba_acc_no_overflow {u v : Nat → UInt32} {m n c carryIn : Nat}
    (hmPos : 1 ≤ m) (hm : m ≤ 2 ^ 30) (hCarry : carryIn < 2 ^ 64) :
    carryIn + colSum u v m n c < 2 ^ 31 * 2 ^ 64 := by
  unfold colSum
  dsimp only
  generalize hiS : (if c < n then 0 else c - n + 1) = iStart
  generalize hiE : (if c < m then c else m - 1) = iEnd
  have hCount : iEnd + 1 - iStart ≤ m := by
    have : iEnd < m := by subst hiE; split <;> omega
    omega
  have hSum : ∀ k, (List.range k).foldl
      (fun acc t => acc + (u (iStart + t)).toNat * (v (c - (iStart + t))).toNat) 0 ≤ k * 2 ^ 64 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 : (u (iStart + k)).toNat < 2 ^ 32 := (u _).toNat_lt
      have h2 : (v (c - (iStart + k))).toNat < 2 ^ 32 := (v _).toNat_lt
      have hProd : (u (iStart + k)).toNat * (v (c - (iStart + k))).toNat ≤ 2 ^ 64 := by
        have := Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h2)
        simpa [show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide] using this
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hBound := hSum (iEnd + 1 - iStart)
  have hLe : (iEnd + 1 - iStart) * 2 ^ 64 ≤ m * 2 ^ 64 := Nat.mul_le_mul_right _ hCount
  have hM : m * 2 ^ 64 ≤ 2 ^ 30 * 2 ^ 64 := Nat.mul_le_mul_right _ hm
  have hTot : 2 ^ 64 + 2 ^ 30 * 2 ^ 64 ≤ 2 ^ 31 * 2 ^ 64 := by decide
  omega

/-- Column-by-column Comba recurrence with exact base-`2^32` carry propagation. -/
def combaRec (u v : Nat → UInt32) (m n : Nat) : Nat → (Nat → UInt32) × Nat
  | 0 => (fun _ => 0, 0)
  | c + 1 =>
      let (out, carry) := combaRec u v m n c
      let total := carry + colSum u v m n c
      (fun idx => if idx == c then UInt32.ofNat (total % 2 ^ 32) else out idx, total / 2 ^ 32)

theorem combaRec_invariant (u v : Nat → UInt32) (m n k : Nat) :
    let (out, carry) := combaRec u v m n k
    wordsValue out k + carry * 2 ^ (32 * k) =
      (List.range k).foldl (fun acc c => acc + colSum u v m n c * 2 ^ (32 * c)) 0 := by
  induction k with
  | zero => simp [combaRec, wordsValue]
  | succ k ih =>
    unfold combaRec
    match hR : combaRec u v m n k with
    | (out, carry) =>
      rw [hR] at ih
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [wordsValue, beq_self_eq_true, ↓reduceIte]
      have hCongr : wordsValue (fun idx => if idx == k then UInt32.ofNat ((carry + colSum u v m n k) % 2 ^ 32) else out idx) k =
          wordsValue out k :=
        wordsValue_congr fun i hi => by simp [Nat.ne_of_lt hi]
      rw [hCongr]
      have hMod : (UInt32.ofNat ((carry + colSum u v m n k) % 2 ^ 32)).toNat = (carry + colSum u v m n k) % 2 ^ 32 := by
        simp only [UInt32.toNat_ofNat']
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      rw [hMod]
      have hPow : 2 ^ (32 * (k + 1)) = 2 ^ (32 * k) * 2 ^ 32 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hPow]
      have hDiv : carry + colSum u v m n k =
          (carry + colSum u v m n k) % 2 ^ 32 + ((carry + colSum u v m n k) / 2 ^ 32) * 2 ^ 32 := by omega
      have hMul : ((carry + colSum u v m n k) % 2 ^ 32) * 2 ^ (32 * k) +
          ((carry + colSum u v m n k) / 2 ^ 32) * (2 ^ (32 * k) * 2 ^ 32) =
          (carry + colSum u v m n k) * 2 ^ (32 * k) := by
        rw [Nat.mul_left_comm ((carry + colSum u v m n k) / 2 ^ 32) (2 ^ (32 * k)) (2 ^ 32)]
        rw [Nat.mul_comm (2 ^ (32 * k)) ((carry + colSum u v m n k) / 2 ^ 32 * 2 ^ 32)]
        rw [← Nat.add_mul, ← hDiv]
      rw [Nat.add_assoc, hMul, Nat.add_mul, ← Nat.add_assoc, ih]

/-- **Full Comba correctness theorem:**
After `m + n - 1` columns, `out[0 .. m + n - 2]` plus `carry * 2^(32 * (m + n - 1))`
equals `wordsValue u m * wordsValue v n`, with `carry < 2^32`, and exact
normalized word count `m' = if carry ≠ 0 then m + n else m + n - 1`. -/
theorem combaRec_exact (u v : Nat → UInt32) {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (huTop : u (m - 1) ≠ 0) (hvTop : v (n - 1) ≠ 0) :
    let (out, carry) := combaRec u v m n (m + n - 1)
    let out' := fun idx => if idx == m + n - 1 then UInt32.ofNat carry else out idx
    let len' := if carry ≠ 0 then m + n else m + n - 1
    carry < 2 ^ 32 ∧
    wordsValue out' len' = wordsValue u m * wordsValue v n ∧
    1 ≤ len' ∧ out' (len' - 1) ≠ 0 := by
  have hInv0 := (combaRec_invariant u v m n (m + n - 1)).trans (sum_colSum_eq_mul u v hm hn)
  match hR : combaRec u v m n (m + n - 1) with
  | (out, carry) =>
    rw [hR] at hInv0
    dsimp only at hInv0 ⊢
    have hProdLt : wordsValue u m * wordsValue v n < 2 ^ (32 * (m + n)) := by
      have h1 := wordsValue_lt u m
      have h2 := wordsValue_lt v n
      have hPow : 2 ^ (32 * m) * 2 ^ (32 * n) = 2 ^ (32 * (m + n)) := by
        rw [← Nat.pow_add, ← Nat.mul_add]
      rw [← hPow]; exact Nat.mul_lt_mul'' h1 h2
    have hCarryLt : carry < 2 ^ 32 := by
      have hPow : 2 ^ (32 * (m + n)) = 2 ^ (32 * (m + n - 1)) * 2 ^ 32 := by
        rw [← Nat.pow_add]; congr 1; omega
      have h1 : carry * 2 ^ (32 * (m + n - 1)) < 2 ^ 32 * 2 ^ (32 * (m + n - 1)) := by
        rw [Nat.mul_comm (2 ^ 32), ← hPow]; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hProdGe : 2 ^ (32 * (m + n - 2)) ≤ wordsValue u m * wordsValue v n := by
      have h1 := wordsValue_ge_of_top_ne_zero hm huTop
      have h2 := wordsValue_ge_of_top_ne_zero hn hvTop
      have hPow : 2 ^ (32 * (m - 1)) * 2 ^ (32 * (n - 1)) = 2 ^ (32 * (m + n - 2)) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [← hPow]; exact Nat.mul_le_mul h1 h2
    have hCongr : wordsValue (fun idx => if idx == m + n - 1 then UInt32.ofNat carry else out idx) (m + n - 1) =
        wordsValue out (m + n - 1) :=
      wordsValue_congr fun i hi => by simp [Nat.ne_of_lt hi]
    refine ⟨hCarryLt, ?_, ?_, ?_⟩
    · by_cases hNe : carry ≠ 0
      · simp only [ne_eq, hNe, not_false_eq_true, ↓reduceIte]
        have hEq : m + n = (m + n - 1) + 1 := by omega
        rw [hEq, wordsValue, Nat.add_sub_cancel, hCongr]
        have hAt : (if (m + n - 1 == m + n - 1) = true then UInt32.ofNat carry else out (m + n - 1)) =
            UInt32.ofNat carry := by simp
        rw [hAt, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hCarryLt, hInv0]
      · simp only [hNe, ↓reduceIte, hCongr]
        have hC0 : carry = 0 := Classical.byContradiction hNe
        rw [hC0, Nat.zero_mul, Nat.add_zero] at hInv0
        exact hInv0
    · by_cases hNe : carry ≠ 0 <;> simp [hNe] <;> omega
    · by_cases hNe : carry ≠ 0
      · simp only [ne_eq, hNe, not_false_eq_true, ↓reduceIte, beq_self_eq_true]
        intro hZ
        have hN := congrArg UInt32.toNat hZ
        rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hCarryLt, UInt32.toNat_zero] at hN
        exact hNe hN
      · simp only [ne_eq, hNe, ↓reduceIte]
        have hC0 : carry = 0 := Classical.byContradiction hNe
        have hNeIdx : (m + n - 1 - 1 == m + n - 1) = false := by
          simp [show m + n - 1 - 1 ≠ m + n - 1 by omega]
        simp only [hNeIdx, Bool.false_eq_true, ↓reduceIte]
        intro hOutZ
        have hStep : m + n - 1 = (m + n - 2) + 1 := by omega
        have hVal : wordsValue out (m + n - 1) = wordsValue out (m + n - 2) := by
          rw [hStep, wordsValue]
          have hIdx : m + n - 2 = m + n - 1 - 1 := by omega
          rw [hIdx, hOutZ, UInt32.toNat_zero, Nat.zero_mul, Nat.add_zero]
        have hLt := wordsValue_lt out (m + n - 2)
        rw [hC0, Nat.zero_mul, Nat.add_zero, hVal] at hInv0
        omega

/-- **Early-promote soundness (squaring):**
If `m > capLimbs` and `w[m - 1] ≠ 0`, then `(wordsValue w m)^2 ≥ 2^(64 * capLimbs)`. -/
theorem promote_sq_lower_bound {w : Nat → UInt32} {m capLimbs : Nat}
    (hGt : capLimbs < m) (hTop : w (m - 1) ≠ 0) :
    2 ^ (64 * capLimbs) ≤ (wordsValue w m) * (wordsValue w m) := by
  have h1 := wordsValue_ge_of_top_ne_zero (by omega) hTop
  have hPow : 2 ^ (64 * capLimbs) ≤ 2 ^ (32 * (m - 1)) * 2 ^ (32 * (m - 1)) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_trans hPow (Nat.mul_le_mul h1 h1)

/-- **Early-promote soundness (multiply-by-base):**
If `m + n - 1 > 2 * capLimbs` and top words are nonzero, then
`wordsValue w m * wordsValue a n ≥ 2^(64 * capLimbs)`. -/
theorem promote_mul_lower_bound {w a : Nat → UInt32} {m n capLimbs : Nat}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hGt : 2 * capLimbs < m + n - 1)
    (hwTop : w (m - 1) ≠ 0) (haTop : a (n - 1) ≠ 0) :
    2 ^ (64 * capLimbs) ≤ wordsValue w m * wordsValue a n := by
  have h1 := wordsValue_ge_of_top_ne_zero hm hwTop
  have h2 := wordsValue_ge_of_top_ne_zero hn haTop
  have hPow : 2 ^ (64 * capLimbs) ≤ 2 ^ (32 * (m - 1)) * 2 ^ (32 * (n - 1)) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.le_trans hPow (Nat.mul_le_mul h1 h2)

/-- **Late-carry promote soundness (multiply-by-base):**
If `m + n - 1 = 2 * capLimbs` and the final carry is nonzero, then
`wordsValue w m * wordsValue a n ≥ 2^(64 * capLimbs)`. -/
theorem promote_carry_lower_bound {u v : Nat → UInt32} {m n capLimbs : Nat}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hEq : m + n - 1 = 2 * capLimbs)
    (hCarry : (combaRec u v m n (m + n - 1)).2 ≠ 0) :
    2 ^ (64 * capLimbs) ≤ wordsValue u m * wordsValue v n := by
  have hInv : wordsValue (combaRec u v m n (m + n - 1)).1 (m + n - 1) +
      (combaRec u v m n (m + n - 1)).2 * 2 ^ (32 * (m + n - 1)) =
      wordsValue u m * wordsValue v n :=
    (combaRec_invariant u v m n (m + n - 1)).trans (sum_colSum_eq_mul u v hm hn)
  have hPos : 1 ≤ (combaRec u v m n (m + n - 1)).2 := by omega
  have hPow : 32 * (m + n - 1) = 64 * capLimbs := by omega
  have hGe : 2 ^ (64 * capLimbs) ≤ (combaRec u v m n (m + n - 1)).2 * 2 ^ (32 * (m + n - 1)) := by
    rw [hPow]
    simpa [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ (64 * capLimbs)) hPos
  omega

/-- **MSB-first binary exponentiation correctness:**
Iterating `bit` from `e.log2 - 1` down to `0` (`x ← x * x`, then `if e.testBit bit then x ← x * a`)
starting from `x = a` computes `a ^ e` for every `e ≥ 1`. -/
def msbPowLoop (a e : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x =>
      let x2 := x * x
      let x' := if e.testBit k then x2 * a else x2
      msbPowLoop a e k x'

theorem msbPowLoop_eq (a e k : Nat) :
    msbPowLoop a e k (a ^ partialExp e k) = a ^ e := by
  induction k with
  | zero => simp [msbPowLoop, partialExp]
  | succ k ih =>
    dsimp only [msbPowLoop]
    have hStep := partialExp_step e k
    cases hBit : e.testBit k with
    | true =>
      simp only [↓reduceIte]
      have hExp : partialExp e k = 2 * partialExp e (k + 1) + 1 := by rw [hStep, hBit]; simp
      have hEq : a ^ partialExp e (k + 1) * a ^ partialExp e (k + 1) * a = a ^ partialExp e k := by
        rw [hExp, Nat.pow_succ, ← Nat.pow_add, Nat.two_mul]
      rw [hEq]; exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hExp : partialExp e k = 2 * partialExp e (k + 1) := by rw [hStep, hBit]; simp
      have hEq : a ^ partialExp e (k + 1) * a ^ partialExp e (k + 1) = a ^ partialExp e k := by
        rw [hExp, ← Nat.pow_add, Nat.two_mul]
      rw [hEq]; exact ih

theorem msbPow_correct (a : Nat) {e : Nat} (he : 1 ≤ e) :
    msbPowLoop a e e.log2 a = a ^ e := by
  have hTop := partialExp_top he
  simpa [hTop, Nat.pow_one] using msbPowLoop_eq a e e.log2

/-! ## 3. Word-to-Limb Bridges, Single-Bit Power, and OOM Cutoffs -/

/-- Pack two little-endian 32-bit words into a 64-bit limb. -/
def packLimb (lo hi : UInt32) : UInt64 :=
  UInt64.ofNat (lo.toNat + 2 ^ 32 * hi.toNat)

theorem packLimb_toNat (lo hi : UInt32) :
    (packLimb lo hi).toNat = lo.toNat + 2 ^ 32 * hi.toNat := by
  unfold packLimb
  have hLo : lo.toNat < 2 ^ 32 := lo.toNat_lt
  have hHi : hi.toNat < 2 ^ 32 := hi.toNat_lt
  exact UInt64.toNat_ofNat_of_lt' (by change _ < 2 ^ 64; omega)

/-- Build the `L`-limb list packed from `2 * L` little-endian 32-bit words. -/
def wordsToLimbs (f : Nat → UInt32) : Nat → List UInt64
  | 0 => []
  | L + 1 => wordsToLimbs f L ++ [packLimb (f (2 * L)) (f (2 * L + 1))]

theorem wordsToLimbs_length (f : Nat → UInt32) (L : Nat) :
    (wordsToLimbs f L).length = L := by
  induction L with
  | zero => rfl
  | succ L ih => simp [wordsToLimbs, ih]

theorem wordsToLimbs_getElem (f : Nat → UInt32) {L i : Nat} (hi : i < L) :
    (wordsToLimbs f L)[i]'(by rw [wordsToLimbs_length]; exact hi) =
      packLimb (f (2 * i)) (f (2 * i + 1)) := by
  induction L with
  | zero => omega
  | succ L ih =>
    simp only [wordsToLimbs]
    by_cases hLt : i < L
    · rw [List.getElem_append_left (by rw [wordsToLimbs_length]; exact hLt)]
      exact ih hLt
    · have hEq : i = L := by omega
      subst hEq
      rw [List.getElem_append_right (by rw [wordsToLimbs_length]; exact Nat.le_refl _)]
      simp [wordsToLimbs_length]

private theorem naturalLimbsValue_append_singleton (xs : List UInt64) (u : UInt64) :
    naturalLimbsValue (xs ++ [u]) = naturalLimbsValue xs + u.toNat * (2 ^ 64) ^ xs.length := by
  induction xs with
  | nil => simp [naturalLimbsValue]
  | cons a rest ih =>
    simp only [List.cons_append, naturalLimbsValue, List.length_cons, ih]
    change a.toNat + 2 ^ 64 * (naturalLimbsValue rest + u.toNat * (2 ^ 64) ^ rest.length) =
      a.toNat + 2 ^ 64 * naturalLimbsValue rest + u.toNat * (2 ^ 64) ^ (rest.length + 1)
    rw [Nat.mul_add, ← Nat.add_assoc]
    congr 1
    rw [Nat.pow_succ]
    exact (Nat.mul_left_comm _ _ _).trans (congrArg (u.toNat * ·) (Nat.mul_comm _ _))

theorem wordsToLimbs_value (f : Nat → UInt32) (L : Nat) :
    naturalLimbsValue (wordsToLimbs f L) = wordsValue f (2 * L) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [wordsToLimbs, naturalLimbsValue_append_singleton, wordsToLimbs_length, ih,
      packLimb_toNat, show 2 * (L + 1) = (2 * L + 1) + 1 by omega]
    simp only [wordsValue]
    have hPow1 : (2 ^ 64 : Nat) ^ L = 2 ^ (32 * (2 * L)) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have hPow2 : 2 ^ (32 * (2 * L + 1)) = 2 ^ 32 * (2 ^ 64) ^ L := by
      rw [hPow1, ← Nat.pow_add]; congr 1; omega
    rw [hPow1, hPow2, Nat.add_mul]
    have hT : 2 ^ 32 * (f (2 * L + 1)).toNat * 2 ^ (32 * (2 * L)) =
        (f (2 * L + 1)).toNat * (2 ^ 32 * 2 ^ (32 * (2 * L))) := by ac_rfl
    rw [← hPow1] at hT ⊢
    omega

theorem wordsValue_odd_pad {f : Nat → UInt32} {m : Nat} (hZ : f m = 0) :
    wordsValue f (m + 1) = wordsValue f m := by
  simp [wordsValue, hZ]

private theorem naturalLimbs_of_limbsValue_ne_zero (ls : List UInt64)
    (hNe : ls ≠ []) (hLast : ls.getLast hNe ≠ 0) :
    naturalLimbs (naturalLimbsValue ls) = ls := by
  induction ls with
  | nil => contradiction
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [naturalLimbsValue, Nat.mul_zero, Nat.add_zero]
      unfold naturalLimbs
      rw [dite_eq_left u.toNat_lt, UInt64.ofNat_toNat]
    | cons v rest' =>
      have hNeRest : v :: rest' ≠ [] := List.cons_ne_nil _ _
      have hLastRest : (v :: rest').getLast hNeRest ≠ 0 := by
        simpa [List.getLast_cons hNeRest] using hLast
      have hRestPos : 0 < naturalLimbsValue (v :: rest') := by
        apply Classical.byContradiction
        intro hZ
        have h0 : naturalLimbsValue (v :: rest') = 0 := by omega
        have hEq := ih hNeRest hLastRest
        rw [h0] at hEq
        have hNat0 : naturalLimbs 0 = [0] := by
          unfold naturalLimbs; rw [dite_eq_left (by decide)]; rfl
        rw [hNat0] at hEq
        cases hEq
        exact hLastRest rfl
      have hBig : ¬ (naturalLimbsValue (u :: v :: rest') < UInt64.size) := by
        rw [naturalLimbsValue]
        have hGe : UInt64.size ≤ UInt64.size * naturalLimbsValue (v :: rest') :=
          Nat.le_mul_of_pos_right UInt64.size hRestPos
        omega
      have hMod : naturalLimbsValue (u :: v :: rest') % UInt64.size = u.toNat := by
        simp only [naturalLimbsValue]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.toNat_lt]
      have hDiv : naturalLimbsValue (u :: v :: rest') / UInt64.size =
          naturalLimbsValue (v :: rest') := by
        simp only [naturalLimbsValue]
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < UInt64.size),
          Nat.div_eq_of_lt u.toNat_lt, Nat.zero_add]
      unfold naturalLimbs
      rw [dite_eq_right hBig, hMod, UInt64.ofNat_toNat, hDiv, ih hNeRest hLastRest]

theorem naturalLimbs_of_wordsValue {f : Nat → UInt32} {L v : Nat}
    (hL : 1 ≤ L) (hVal : wordsValue f (2 * L) = v)
    (hTop : f (2 * L - 2) ≠ 0 ∨ f (2 * L - 1) ≠ 0) :
    naturalLimbs v = wordsToLimbs f L := by
  have hNe : wordsToLimbs f L ≠ [] := by
    intro hNil
    have := congrArg List.length hNil
    rw [wordsToLimbs_length, List.length_nil] at this; omega
  have hLast : (wordsToLimbs f L).getLast hNe ≠ 0 := by
    cases L with
    | zero => omega
    | succ L' =>
      have hGet : (wordsToLimbs f (L' + 1)).getLast hNe =
          packLimb (f (2 * L')) (f (2 * L' + 1)) := by
        simp only [wordsToLimbs]
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      rw [hGet]
      intro hZ
      have hN := congrArg UInt64.toNat hZ
      rw [packLimb_toNat, UInt64.toNat_zero] at hN
      rcases hTop with hLo | hHi
      · apply hLo
        apply UInt32.toNat_inj.mp
        have : 2 * (L' + 1) - 2 = 2 * L' := by omega
        rw [this]; change _ = 0; omega
      · apply hHi
        apply UInt32.toNat_inj.mp
        have : 2 * (L' + 1) - 1 = 2 * L' + 1 := by omega
        rw [this]; change _ = 0; omega
  rw [← hVal, ← wordsToLimbs_value]
  exact naturalLimbs_of_limbsValue_ne_zero _ hNe hLast

private theorem naturalLimbsValue_replicate_zero (q : Nat) (ls : List UInt64) :
    naturalLimbsValue (List.replicate q 0 ++ ls) = naturalLimbsValue ls * (2 ^ 64) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    simp only [List.replicate_succ, List.cons_append, naturalLimbsValue, UInt64.toNat_zero,
      Nat.zero_add, ih, Nat.pow_succ]
    change 2 ^ 64 * (naturalLimbsValue ls * (2 ^ 64) ^ q) =
      naturalLimbsValue ls * ((2 ^ 64) ^ q * 2 ^ 64)
    ac_rfl

/-- Exact limb list for a power of two `a = 2^(64 * idx + topBit)` raised to `e ≥ 1`. -/
theorem powSingleBit_naturalLimbs (idx topBit e : Nat) :
    let total := (64 * idx + topBit) * e
    let q := idx * e + (topBit * e) / 64
    let r := (topBit * e) % 64
    naturalLimbs ((2 ^ (64 * idx + topBit)) ^ e) =
      List.replicate q 0 ++ [UInt64.ofNat (2 ^ r)] ∧
    (naturalLimbs ((2 ^ (64 * idx + topBit)) ^ e)).length = q + 1 ∧
    total = 64 * q + r := by
  intro total q r
  have hRLt : r < 64 := Nat.mod_lt _ (by decide)
  have hPow2Lt : 2 ^ r < UInt64.size :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hRLt
  have hTotalEq : total = 64 * q + r := by
    dsimp only [total, q, r]
    have hDiv := Nat.div_add_mod (topBit * e) 64
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  let ls : List UInt64 := List.replicate q 0 ++ [UInt64.ofNat (2 ^ r)]
  have hNe : ls ≠ [] := by simp [ls]
  have hLast : ls.getLast hNe ≠ 0 := by
    have hGet : ls.getLast hNe = UInt64.ofNat (2 ^ r) := by
      dsimp only [ls]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    rw [hGet]
    intro hZ
    have hN := congrArg UInt64.toNat hZ
    rw [UInt64.toNat_ofNat_of_lt' hPow2Lt, UInt64.toNat_zero] at hN
    exact Nat.ne_of_gt (Nat.two_pow_pos r) hN
  have hVal : naturalLimbsValue ls = (2 ^ (64 * idx + topBit)) ^ e := by
    dsimp only [ls]
    rw [naturalLimbsValue_replicate_zero, naturalLimbsValue, naturalLimbsValue,
      Nat.mul_zero, Nat.add_zero, UInt64.toNat_ofNat_of_lt' hPow2Lt,
      ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm, ← hTotalEq]
  have hLimbs : naturalLimbs ((2 ^ (64 * idx + topBit)) ^ e) = ls := by
    rw [← hVal]; exact naturalLimbs_of_limbsValue_ne_zero ls hNe hLast
  refine ⟨hLimbs, ?_, hTotalEq⟩
  rw [hLimbs]; simp [ls]

/-- Monotonicity of intermediate MSB-pow products: if `x ≤ a ^ e` and `2 ^ (64 * k) ≤ x`,
then `k + 1 ≤ (naturalLimbs (a ^ e)).length`. -/
theorem limbs_ge_succ_of_intermediate_ge {a e k x : Nat}
    (hxLe : x ≤ a ^ e) (hxGe : 2 ^ (64 * k) ≤ x) :
    k + 1 ≤ (naturalLimbs (a ^ e)).length := by
  have h := limbs_ge_of_pow_le (x := a ^ e) (b := 64 * k + 1) (by omega)
    (by simpa only [Nat.add_sub_cancel] using Nat.le_trans hxGe hxLe)
  have hDiv : (64 * k + 1 - 1) / 64 = k := by
    rw [Nat.add_sub_cancel]; exact Nat.mul_div_right k (by decide)
  rw [hDiv] at h
  exact h

/-- Any base `a ≥ 2` raised to `e ≥ 2^35` exceeds Wasm32 natural capacity (`≥ 536870908` limbs). -/
theorem pow_oom_of_large_exp {a e : Nat} (ha : 2 ≤ a) (he : 34359738368 ≤ e) :
    536870908 ≤ (naturalLimbs (a ^ e)).length := by
  have hK : ∀ k : Nat, 64 * k ≤ e → k + 1 ≤ (naturalLimbs (a ^ e)).length := fun k hk => by
    have hGe : 2 ^ (64 * k) ≤ a ^ e :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) (Nat.pow_le_pow_left ha e)
    exact limbs_ge_succ_of_intermediate_ge (Nat.le_refl _) hGe
  have h := hK 536870908 (by omega)
  omega

/-- Mid-loop `powAccLoBLocal > 2^35` OOM cutoff soundness: if the lower bound on
`a ^ partialExp e j` already has bit-length `> 2^35`, then `a ^ e` has `≥ 536870908` limbs. -/
theorem pow_oom_of_bitlen_gt {a e j m b : Nat} (ha : 2 ≤ a) (hm : 2 ^ 63 ≤ m)
    (hb : 34359738368 < b) (hLo : LoBound m b (a ^ partialExp e j)) :
    536870908 ≤ (naturalLimbs (a ^ e)).length := by
  have hPartLe : partialExp e j ≤ e := Nat.div_le_self e (2 ^ j)
  have hPowMono : a ^ partialExp e j ≤ a ^ e := Nat.pow_le_pow_right (by omega) hPartLe
  have hPowGe : 2 ^ (b - 1) ≤ a ^ partialExp e j := by
    unfold LoBound at hLo
    have h1 : 2 ^ 63 * 2 ^ b ≤ a ^ partialExp e j * 2 ^ 64 :=
      Nat.le_trans (Nat.mul_le_mul_right (2 ^ b) hm) hLo
    have hExpEq : b - 1 + 64 = 63 + b := by omega
    have h2 : 2 ^ (b - 1) * 2 ^ 64 = 2 ^ 63 * 2 ^ b := by
      rw [← Nat.pow_add, ← Nat.pow_add, hExpEq]
    rw [← h2] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos 64)
  have hK : ∀ k : Nat, 64 * k ≤ b - 1 → k + 1 ≤ (naturalLimbs (a ^ e)).length := fun k hk =>
    limbs_ge_succ_of_intermediate_ge hPowMono
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) hk) hPowGe)
  have h := hK 536870908 (by omega)
  omega

/-- Whenever `2 ≤ a`, `2 ≤ e`, `2^64 ≤ a^e`, and `L_hi ≤ L_lo + 1`, the base limb count
`(naturalLimbs a).length` never exceeds `L_lo` (so initial base words always fit in `2 * L_lo`). -/
theorem base_limbs_le_lo {a e Llo Lhi : Nat} (ha : 2 ≤ a) (he : 2 ≤ e)
    (hGe64 : 2 ^ 64 ≤ a ^ e)
    (hHi : (naturalLimbs (a ^ e)).length ≤ Lhi) (hGap : Lhi ≤ Llo + 1) :
    (naturalLimbs a).length ≤ Llo := by
  by_cases hCx1 : (naturalLimbs a).length ≤ 1
  · have hL2 : 2 ≤ (naturalLimbs (a ^ e)).length := by
      have h := limbs_ge_succ_of_intermediate_ge (a := a) (e := e) (k := 1) (Nat.le_refl _)
        (by simpa using hGe64)
      omega
    omega
  · have hGeA := naturalLimbs_ge_pow a (by omega)
    have hSq : 2 ^ (64 * (naturalLimbs a).length) ≤ a ^ 2 := by
      have hMul := Nat.mul_le_mul hGeA hGeA
      rw [← Nat.pow_add, ← Nat.pow_two] at hMul
      have hExp : 64 * (naturalLimbs a).length ≤
          64 * ((naturalLimbs a).length - 1) + 64 * ((naturalLimbs a).length - 1) := by omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hExp) hMul
    have hAe : 2 ^ (64 * (naturalLimbs a).length) ≤ a ^ e :=
      Nat.le_trans hSq (Nat.pow_le_pow_right (by omega) he)
    have hLGe : (naturalLimbs a).length + 1 ≤ (naturalLimbs (a ^ e)).length :=
      limbs_ge_succ_of_intermediate_ge (Nat.le_refl _) hAe
    omega

end FirTalos.Linking.NatPowMath
