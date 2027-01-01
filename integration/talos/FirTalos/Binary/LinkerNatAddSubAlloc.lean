import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Emit.ResidentNumeric
import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Wasm.Emit.ResidentAllocator
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentNatSub
import FirTalos.Binary.LinkerNatArith
import FirTalos.Binary.LinkerLiteral
import FirTalos.Binary.LinkerStringPosRaw
import FirTalos.Binary.AllocOpsPlaced

/-!
# Full Arbitrary-Precision Allocating `HostedStoreRel` & `RoomStore` Refinement for `Nat.add` and `Nat.sub`

Completes arbitrary-precision (immediate + 1-limb + multi-limb) Wasm execution
refinement, reuse/bump allocation, headroom non-exhaustion, and marked OOM
exhaustion over `StoreView`, `Allocating`, `HostedStoreRel`, and `RoomStore`
for the two highest-demand allocating `Nat` arithmetic externals in
`Fir.Compiler.Primitives.natTable`:

1. **`Nat.add`** (`ResidentBigNumeric.natAddFunction`):
   - Two-immediate fast path: immediate result (`x + y ≤ maxImmediatePayload`,
     zero allocation) AND 1-limb overflow (`maxImmediatePayload < x + y < 2^32`,
     allocates 40 bytes via `ResidentNumeric.naturalSum` → `makeNatural` → `allocateOneLimb`).
   - Checked arbitrary-precision path (at least one heap `Natural`):
     - `resultCount = 1` (`x + y < 2^64`): allocates 40-byte 1-limb `Natural` via
       `ResidentNumeric.naturalSum` → `makeNatural` → `allocateOneLimb`.
     - `resultCount ≥ 2` (`x + y ≥ 2^64`): allocates `32 + 8 * resultCount` bytes via
       `ResidentBigNumeric.allocate`, writes all limbs via `writeSumFrom` + carry limb.
   - Full reuse (`takeExact = some`), bump (`takeExact = none`), and clean marked OOM
     (`setFrontierStore b g oomFrontierMark` on either `resultCount ≥ 536870908` or
     allocator OOM).

2. **`Nat.sub`** (`ResidentBigNumeric.natSubFunction`):
   - Two-immediate fast path: immediate truncated difference (`x - y ≤ maxImmediatePayload`,
     zero allocation).
   - Checked arbitrary-precision path (at least one heap `Natural`):
     - `x ≤ y` (`compare ≠ 2`): returns immediate `0` via `makeNatural(0, 0)`, zero allocation.
     - `0 < x - y ≤ maxImmediatePayload` (`compare = 2`, `resultCount = 1`): returns immediate
       via `differenceLow`/`differenceHigh` → `makeNatural`, zero allocation.
     - `maxImmediatePayload < x - y < 2^64` (`compare = 2`, `resultCount = 1`): allocates
       40-byte 1-limb `Natural` via `differenceLow`/`differenceHigh` → `makeNatural` → `allocateOneLimb`.
     - `x - y ≥ 2^64` (`compare = 2`, `resultCount ≥ 2`): allocates `32 + 8 * resultCount` bytes via
       `ResidentBigNumeric.allocate`, writes exact canonical limbs via `writeDifferenceFrom`.
   - Full reuse, bump, and clean marked OOM.

Designed as clean, self-contained helper refinement + allocation + headroom/OOM lemmas
ready to plug directly into the joint extensible binary theorem (`Joint.lean`) without a
standalone per-family `MeetsContract` end theorem.
-/

set_option autoImplicit false

namespace FirTalos.Binary.LinkerNatAddSubAlloc

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Concrete.ResidentNat FirTalos.Concrete.ResidentAllocator
open FirTalos.Correctness FirTalos.ExecSteps FirTalos.HostedSteps
open FirTalos.HostedTrace FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.LinkerNatArith
open FirTalos.Binary.LinkerStringPosRaw
  (adapted_body_of_map terminatesWith_of_wp_closed run_trap_of_wp_closed
   oomTrap_traps wp_retypeRaw_append wp_when_eq)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction allocateName oomTrapFunction oomTrapName oomFrontierMark)
open private writeHeader32_rel_eq from FirTalos.Binary.LinkerLiteral

/-! ## Section 1: Pure Multi-Limb Arithmetic & Canonical `writeNaturalBytes` Bridge -/

section PureLimbArithmetic

/-- Low and high 32-bit halves of a 64-bit limb. -/
def limbHalves (limb : UInt64) : LimbWords :=
  (limb.toUInt32, (limb >>> (32 : UInt64)).toUInt32)

/-- The `i`-th canonical base-`2^64` limb of `n`, or `0` past `(naturalLimbs n).length`. -/
def naturalLimbAt (n i : Nat) : UInt64 :=
  (naturalLimbs n).getD i 0

/-- Low and high 32-bit halves of the `i`-th limb of `n` (`(0, 0)` past the end). -/
def naturalLimbWordsAt (n i : Nat) : LimbWords :=
  limbHalves (naturalLimbAt n i)

/-- Zero-padded list of `count` limb word pairs for `n`. -/
def paddedLimbWords (n count : Nat) : List LimbWords :=
  (List.range count).map (naturalLimbWordsAt n)

@[simp] theorem paddedLimbWords_length (n count : Nat) :
    (paddedLimbWords n count).length = count := by
  simp [paddedLimbWords]

theorem paddedLimbWords_getElem (n count i : Nat) (hi : i < count) :
    (paddedLimbWords n count)[i]'(by simpa using hi) = naturalLimbWordsAt n i := by
  simp [paddedLimbWords]

theorem limbUInt64OfWords_limbHalves (u : UInt64) :
    limbUInt64OfWords (limbHalves u) = u := by
  apply UInt64.toNat_inj.mp
  unfold limbUInt64OfWords limbHalves
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
    UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow,
    Nat.reducePow]
  have hu : u.toNat < 2 ^ 64 := u.toNat_lt
  have h1 : (u.toNat / 4294967296) % 4294967296 = u.toNat / 4294967296 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1]
  have hMod : (u.toNat / 4294967296 * 4294967296) % 18446744073709551616 =
      u.toNat / 4294967296 * 4294967296 := Nat.mod_eq_of_lt (by omega)
  have hSum : u.toNat / 4294967296 * 4294967296 + u.toNat % 4294967296 = u.toNat := by omega
  change (u.toNat % 4294967296 + u.toNat / 4294967296 * 4294967296 % 18446744073709551616) % 18446744073709551616 = u.toNat
  rw [hMod, Nat.add_comm, hSum]
  exact Nat.mod_eq_of_lt (by omega)

theorem limbWordsValue_limbHalves (u : UInt64) :
    limbWordsValue (limbHalves u) = u.toNat := by
  unfold limbWordsValue naturalWordsValue limbHalves
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod,
    Nat.shiftRight_eq_div_pow, Nat.reducePow]
  have hu : u.toNat < 2 ^ 64 := u.toNat_lt
  have h1 : (u.toNat / 4294967296) % 4294967296 = u.toNat / 4294967296 :=
    Nat.mod_eq_of_lt (by omega)
  rw [h1]; omega

theorem limbWordsValue_eq_limbUInt64OfWords_toNat (w : LimbWords) :
    limbWordsValue w = (limbUInt64OfWords w).toNat := by
  unfold limbWordsValue naturalWordsValue limbUInt64OfWords
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt64.reduceToNat,
    Nat.reducePow]
  have h1 : w.1.toNat < 4294967296 := w.1.toNat_lt
  have h2 : w.2.toNat < 4294967296 := w.2.toNat_lt
  change w.1.toNat + 4294967296 * w.2.toNat =
    (w.1.toNat + w.2.toNat * 4294967296 % 18446744073709551616) % 18446744073709551616
  have hM : w.2.toNat * 4294967296 % 18446744073709551616 = w.2.toNat * 4294967296 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hM, Nat.mul_comm w.2.toNat 4294967296]
  exact (Nat.mod_eq_of_lt (by omega)).symm

theorem naturalLimbsValue_eq_limbWordsListValue (ws : List LimbWords) :
    naturalLimbsValue (ws.map limbUInt64OfWords) = limbWordsListValue ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, naturalLimbsValue, limbWordsListValue, ih,
      limbWordsValue_eq_limbUInt64OfWords_toNat]
    rfl

theorem naturalLimbsValue_append_zeros (xs : List UInt64) (k : Nat) :
    naturalLimbsValue (xs ++ List.replicate k 0) = naturalLimbsValue xs := by
  induction xs with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, naturalLimbsValue, ih, UInt64.toNat_zero, Nat.mul_zero,
        Nat.add_zero]
  | cons x xs ih =>
    simp [naturalLimbsValue, ih]

theorem paddedLimbWords_map_eq (n count : Nat) (hGe : (naturalLimbs n).length ≤ count) :
    (paddedLimbWords n count).map limbUInt64OfWords =
      naturalLimbs n ++ List.replicate (count - (naturalLimbs n).length) 0 := by
  apply List.ext_getElem
  · simp [paddedLimbWords]; omega
  · intro i h1 h2
    simp only [paddedLimbWords, List.getElem_map, List.getElem_range, naturalLimbWordsAt,
      limbUInt64OfWords_limbHalves, naturalLimbAt, List.getD_eq_getElem?_getD]
    by_cases hLt : i < (naturalLimbs n).length
    · rw [List.getElem?_eq_getElem hLt, Option.getD_some, List.getElem_append_left hLt]
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hLt), Option.getD_none,
        List.getElem_append_right (Nat.le_of_not_lt hLt), List.getElem_replicate]

theorem limbWordsListValue_paddedLimbWords (n count : Nat)
    (hGe : (naturalLimbs n).length ≤ count) :
    limbWordsListValue (paddedLimbWords n count) = n := by
  rw [← naturalLimbsValue_eq_limbWordsListValue, paddedLimbWords_map_eq n count hGe,
    naturalLimbsValue_append_zeros, naturalLimbs_value]

/-- Exact base-`2^64` addition invariant for `addLimbWords` on any equal-length lists. -/
theorem addLimbWords_value :
    ∀ (xs ys : List LimbWords) (carry : UInt32),
      xs.length = ys.length → (carry = 0 ∨ carry = 1) →
      let res := addLimbWords xs ys carry
      res.1.length = xs.length ∧
      (res.2 = 0 ∨ res.2 = 1) ∧
      limbWordsListValue res.1 + UInt64.size ^ xs.length * res.2.toNat =
        limbWordsListValue xs + limbWordsListValue ys + carry.toNat
  | [], [], carry, _, hC => by
    simp [addLimbWords, limbWordsListValue, hC]
  | x :: xs, y :: ys, carry, hLen, hC => by
    have hLen' : xs.length = ys.length := by simpa using hLen
    have hStep := limbSum_spec x.1 x.2 y.1 y.2 carry hC
    have ih := addLimbWords_value xs ys (limbSumCarryOut x.1 x.2 y.1 y.2 carry) hLen' hStep.2
    dsimp only at ih ⊢
    unfold addLimbWords
    dsimp only
    refine ⟨by simpa using ih.1, ih.2.1, ?_⟩
    simp only [limbWordsListValue, limbWordsValue, List.length_cons, Nat.pow_succ]
    have hEq := hStep.1
    have hIH := ih.2.2
    have hU64 : (2 ^ 64 : Nat) = UInt64.size := rfl
    rw [hU64] at hEq
    change naturalWordsValue (limbSumLow x.1 y.1 carry) (limbSumHigh x.1 x.2 y.1 y.2 carry) +
        UInt64.size * limbWordsListValue (addLimbWords xs ys (limbSumCarryOut x.1 x.2 y.1 y.2 carry)).1 +
        UInt64.size ^ xs.length * UInt64.size *
          (addLimbWords xs ys (limbSumCarryOut x.1 x.2 y.1 y.2 carry)).2.toNat =
      naturalWordsValue x.1 x.2 + UInt64.size * limbWordsListValue xs +
        (naturalWordsValue y.1 y.2 + UInt64.size * limbWordsListValue ys) + carry.toNat
    calc
      naturalWordsValue (limbSumLow x.1 y.1 carry) (limbSumHigh x.1 x.2 y.1 y.2 carry) +
          UInt64.size * limbWordsListValue (addLimbWords xs ys (limbSumCarryOut x.1 x.2 y.1 y.2 carry)).1 +
          UInt64.size ^ xs.length * UInt64.size *
            (addLimbWords xs ys (limbSumCarryOut x.1 x.2 y.1 y.2 carry)).2.toNat
        = naturalWordsValue (limbSumLow x.1 y.1 carry) (limbSumHigh x.1 x.2 y.1 y.2 carry) +
          UInt64.size * (limbWordsListValue (addLimbWords xs ys (limbSumCarryOut x.1 x.2 y.1 y.2 carry)).1 +
            UInt64.size ^ xs.length * (addLimbWords xs ys (limbSumCarryOut x.1 x.2 y.1 y.2 carry)).2.toNat) := by
          ring
      _ = naturalWordsValue (limbSumLow x.1 y.1 carry) (limbSumHigh x.1 x.2 y.1 y.2 carry) +
          UInt64.size * (limbWordsListValue xs + limbWordsListValue ys +
            (limbSumCarryOut x.1 x.2 y.1 y.2 carry).toNat) := by
          rw [hIH]
      _ = (naturalWordsValue (limbSumLow x.1 y.1 carry) (limbSumHigh x.1 x.2 y.1 y.2 carry) +
            UInt64.size * (limbSumCarryOut x.1 x.2 y.1 y.2 carry).toNat) +
          UInt64.size * limbWordsListValue xs + UInt64.size * limbWordsListValue ys := by
          ring
      _ = naturalWordsValue x.1 x.2 + UInt64.size * limbWordsListValue xs +
          (naturalWordsValue y.1 y.2 + UInt64.size * limbWordsListValue ys) + carry.toNat := by
          rw [hEq]; ring

theorem naturalLimbs_length_pos (n : Nat) : 0 < (naturalLimbs n).length := by
  cases h : naturalLimbs n with
  | nil => exact absurd h (naturalLimbs_ne_nil n)
  | cons _ _ => simp

theorem naturalLimbs_length_eq_one_iff (n : Nat) :
    (naturalLimbs n).length = 1 ↔ n < UInt64.size := by
  rw [naturalLimbs]
  split
  · next hLt => simp [hLt]
  · next hGe =>
    have hPos := naturalLimbs_length_pos (n / UInt64.size)
    simp only [List.length_cons]
    constructor
    · intro h; omega
    · intro h; exact absurd h hGe

theorem naturalLimbs_ge_pow_pred (n : Nat) (hGe : 2 ≤ (naturalLimbs n).length) :
    UInt64.size ^ ((naturalLimbs n).length - 1) ≤ n := by
  have hPos : 0 < n := by
    by_contra h0
    have hn : n = 0 := by omega
    subst hn
    have : (naturalLimbs 0).length = 1 := (naturalLimbs_length_eq_one_iff 0).mpr (by decide)
    omega
  have hLastNe : ∀ l, (naturalLimbs n).getLast? = some l → l ≠ 0 :=
    naturalLimbs_getLast_ne_zero n hPos
  have hSplit : ∀ (xs : List UInt64), xs ≠ [] →
      (∀ l, xs.getLast? = some l → l ≠ 0) →
      UInt64.size ^ (xs.length - 1) ≤ naturalLimbsValue xs := by
    intro xs hNe hNz
    induction xs with
    | nil => exact absurd rfl hNe
    | cons a as ih =>
      cases as with
      | nil =>
        have ha : a ≠ 0 := hNz a rfl
        have haPos : 0 < a.toNat := by
          by_contra h0; exact ha (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega))
        simp [naturalLimbsValue]; omega
      | cons b bs =>
        have hNz' : ∀ l, (b :: bs).getLast? = some l → l ≠ 0 := by
          intro l hl; exact hNz l (by simpa using hl)
        have hIH := ih (by simp) hNz'
        simp only [List.length_cons, Nat.add_sub_cancel] at hIH ⊢
        have hPow : UInt64.size ^ (bs.length + 1) = UInt64.size * UInt64.size ^ bs.length := by
          rw [Nat.pow_succ, Nat.mul_comm]
        have hStep : UInt64.size * UInt64.size ^ bs.length ≤ UInt64.size * naturalLimbsValue (b :: bs) :=
          Nat.mul_le_mul_left _ hIH
        calc UInt64.size ^ (bs.length + 1)
            = UInt64.size * UInt64.size ^ bs.length := hPow
          _ ≤ UInt64.size * naturalLimbsValue (b :: bs) := hStep
          _ ≤ a.toNat + UInt64.size * naturalLimbsValue (b :: bs) := Nat.le_add_left ..
  simpa only [naturalLimbs_value] using hSplit (naturalLimbs n) (naturalLimbs_ne_nil n) hLastNe

theorem naturalLimbs_lt_pow (n : Nat) : n < UInt64.size ^ (naturalLimbs n).length := by
  simpa only [naturalLimbs_value] using naturalLimbsValue_lt_pow_length (naturalLimbs n)

/-- Exact canonical-length and canonical-limbs theorem for multi-limb addition:
with `count = max (naturalLimbs x).length (naturalLimbs y).length`,
`addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0` produces the exact
canonical `naturalLimbs (x + y)` when the carry limb is appended! -/
theorem addLimbWords_padded_canonical (x y : Nat) :
    let count := max (naturalLimbs x).length (naturalLimbs y).length
    let res := addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0
    (res.2 = 0 ∨ res.2 = 1) ∧
    (naturalLimbs (x + y)).length = count + res.2.toNat ∧
    (completedAddLimbWords res.1 res.2).map limbUInt64OfWords = naturalLimbs (x + y) := by
  dsimp only
  set count := max (naturalLimbs x).length (naturalLimbs y).length
  set res := addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0
  have hL : (naturalLimbs x).length ≤ count := Nat.le_max_left ..
  have hR : (naturalLimbs y).length ≤ count := Nat.le_max_right ..
  have hVal := addLimbWords_value (paddedLimbWords x count) (paddedLimbWords y count) 0
    (by simp) (.inl rfl)
  dsimp only at hVal
  have hSum : limbWordsListValue res.1 + UInt64.size ^ count * res.2.toNat = x + y := by
    have h1 := hVal.2.2
    rw [paddedLimbWords_length, limbWordsListValue_paddedLimbWords x count hL,
      limbWordsListValue_paddedLimbWords y count hR] at h1
    simpa using h1
  have hResLen : res.1.length = count := by simpa using hVal.1
  have hCarry : res.2 = 0 ∨ res.2 = 1 := hVal.2.1
  have hCompLen : (completedAddLimbWords res.1 res.2).length = count + res.2.toNat := by
    rcases hCarry with h0 | h1
    · simp [completedAddLimbWords, h0, hResLen]
    · simp [completedAddLimbWords, h1, hResLen]
  have hCompVal : naturalLimbsValue ((completedAddLimbWords res.1 res.2).map limbUInt64OfWords) = x + y := by
    rw [naturalLimbsValue_eq_limbWordsListValue]
    have hAppend : ∀ (ws : List LimbWords) (w : LimbWords),
        limbWordsListValue (ws ++ [w]) = limbWordsListValue ws + UInt64.size ^ ws.length * limbWordsValue w := by
      intro ws w
      induction ws with
      | nil => simp [limbWordsListValue]
      | cons a as ih =>
        simp only [List.cons_append, limbWordsListValue, List.length_cons, Nat.pow_succ, ih]
        ring
    rcases hCarry with h0 | h1
    · simp only [completedAddLimbWords, h0, ↓reduceIte]
      simpa [h0] using hSum
    · simp only [completedAddLimbWords, h1, show ¬ ((1 : UInt32) = 0) by decide, ↓reduceIte]
      rw [hAppend, hResLen]
      have hOne : limbWordsValue ((1 : UInt32), (0 : UInt32)) = 1 := by
        simp [limbWordsValue, naturalWordsValue]
      rw [hOne]
      simpa [h1] using hSum
  have hNatLen : (naturalLimbs (x + y)).length = count + res.2.toNat := by
    have hLtComp : x + y < UInt64.size ^ (count + res.2.toNat) := by
      rw [← hCompVal]
      have := naturalLimbsValue_lt_pow_length ((completedAddLimbWords res.1 res.2).map limbUInt64OfWords)
      simpa [hCompLen] using this
    have hLeLen : (naturalLimbs (x + y)).length ≤ count + res.2.toNat := by
      by_contra hGt
      have hGe2 : 2 ≤ (naturalLimbs (x + y)).length := by
        have hPos : 1 ≤ count := Nat.le_trans (naturalLimbs_length_pos x) hL
        omega
      have hPowGe := naturalLimbs_ge_pow_pred (x + y) hGe2
      have hMono : UInt64.size ^ (count + res.2.toNat) ≤ UInt64.size ^ ((naturalLimbs (x + y)).length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hGeLen : count + res.2.toNat ≤ (naturalLimbs (x + y)).length := by
      rcases hCarry with h0 | h1
      · simp only [h0, UInt32.toNat_zero, Nat.add_zero]
        by_contra hLt
        have hGe2 : 2 ≤ count := by
          have := naturalLimbs_length_pos (x + y); omega
        have hPow : UInt64.size ^ (count - 1) ≤ x + y := by
          have hMax : (naturalLimbs x).length = count ∨ (naturalLimbs y).length = count := by
            dsimp only [count]; omega
          rcases hMax with hx | hy
          · have := naturalLimbs_ge_pow_pred x (by omega); rw [hx] at this; omega
          · have := naturalLimbs_ge_pow_pred y (by omega); rw [hy] at this; omega
        have hLtN := naturalLimbs_lt_pow (x + y)
        have hMono : UInt64.size ^ (naturalLimbs (x + y)).length ≤ UInt64.size ^ (count - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · simp only [h1, show (1 : UInt32).toNat = 1 from rfl]
        by_contra hLt
        have hGePow : UInt64.size ^ count ≤ x + y := by
          rw [← hSum, h1]; simp
        have hLtN := naturalLimbs_lt_pow (x + y)
        have hMono : UInt64.size ^ (naturalLimbs (x + y)).length ≤ UInt64.size ^ count :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
    omega
  refine ⟨hCarry, hNatLen, ?_⟩
  apply naturalLimbsValue_injective_of_length_eq
  · simp [hCompLen, hNatLen]
  · rw [hCompVal, naturalLimbs_value]

/-- Exact 1-limb subtraction step matching `ResidentBigNumeric.differenceStep`. -/
def limbDiffLow (leftLow rightLow borrow : UInt32) : UInt32 :=
  (leftLow - rightLow) - borrow

def limbDiffMiddleBorrow (leftLow rightLow borrow : UInt32) : UInt32 :=
  (if leftLow < rightLow then 1 else 0) + (if leftLow - rightLow < borrow then 1 else 0)

def limbDiffHigh (leftLow leftHigh rightLow rightHigh borrow : UInt32) : UInt32 :=
  (leftHigh - rightHigh) - limbDiffMiddleBorrow leftLow rightLow borrow

def limbDiffBorrowOut (leftLow leftHigh rightLow rightHigh borrow : UInt32) : UInt32 :=
  (if leftHigh < rightHigh then 1 else 0) +
    (if leftHigh - rightHigh < limbDiffMiddleBorrow leftLow rightLow borrow then 1 else 0)

theorem wordSub_exact (a b borrow : UInt32) (hB : borrow = 0 ∨ borrow = 1) :
    let d := (a - b) - borrow
    let bOut := (if a < b then (1 : UInt32) else 0) + (if a - b < borrow then 1 else 0)
    (bOut = 0 ∨ bOut = 1) ∧
    d.toNat + b.toNat + borrow.toNat = a.toNat + UInt32.size * bOut.toNat := by
  have ha : a.toNat < 4294967296 := a.toNat_lt
  have hb : b.toNat < 4294967296 := b.toNat_lt
  have h1Nat : (1 : UInt32).toNat = 1 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  rcases hB with rfl | rfl
  · have hNotLt : ¬ (a - b < 0) := by
      rw [UInt32.lt_iff_toNat_lt]; simp
    simp only [UInt32.sub_zero, hNotLt, ↓reduceIte, UInt32.add_zero, UInt32.toNat_zero, Nat.add_zero]
    by_cases hLt : a < b
    · simp only [hLt, ↓reduceIte, h1Nat, hU]
      refine ⟨.inr trivial, ?_⟩
      rw [UInt32.lt_iff_toNat_lt] at hLt
      rw [UInt32.toNat_sub]; omega
    · simp only [hLt, ↓reduceIte, UInt32.toNat_zero, Nat.mul_zero, Nat.add_zero]
      refine ⟨.inl trivial, ?_⟩
      rw [UInt32.lt_iff_toNat_lt] at hLt
      rw [UInt32.toNat_sub]; omega
  · by_cases hLt : a < b
    · have hLtNat : a.toNat < b.toNat := UInt32.lt_iff_toNat_lt.mp hLt
      have hSubNat : (a - b).toNat = 4294967296 - b.toNat + a.toNat := by
        rw [UInt32.toNat_sub]; omega
      have hNotZero : ¬ (a - b < 1) := by
        rw [UInt32.lt_iff_toNat_lt, hSubNat, h1Nat]; omega
      simp only [hLt, hNotZero, ↓reduceIte, UInt32.add_zero, h1Nat, hU]
      refine ⟨.inr trivial, ?_⟩
      rw [UInt32.toNat_sub, hSubNat, h1Nat]; omega
    · have hGeNat : b.toNat ≤ a.toNat := Nat.le_of_not_lt (by simpa [UInt32.lt_iff_toNat_lt] using hLt)
      have hSubNat : (a - b).toNat = a.toNat - b.toNat := by
        rw [UInt32.toNat_sub]; omega
      by_cases hEq : a.toNat = b.toNat
      · have hLt1 : a - b < 1 := by
          rw [UInt32.lt_iff_toNat_lt, hSubNat, h1Nat]; omega
        simp only [hLt, hLt1, ↓reduceIte, UInt32.zero_add, h1Nat, hU]
        refine ⟨.inr trivial, ?_⟩
        rw [UInt32.toNat_sub, hSubNat, h1Nat]; omega
      · have hNotLt1 : ¬ (a - b < 1) := by
          rw [UInt32.lt_iff_toNat_lt, hSubNat, h1Nat]; omega
        simp only [hLt, hNotLt1, ↓reduceIte, UInt32.add_zero, UInt32.toNat_zero, Nat.mul_zero,
          Nat.add_zero, h1Nat]
        refine ⟨.inl trivial, ?_⟩
        rw [UInt32.toNat_sub, hSubNat, h1Nat]; omega

theorem limbDiff_exact (leftLow leftHigh rightLow rightHigh borrow : UInt32)
    (hB : borrow = 0 ∨ borrow = 1) :
    let lo := limbDiffLow leftLow rightLow borrow
    let hi := limbDiffHigh leftLow leftHigh rightLow rightHigh borrow
    let bOut := limbDiffBorrowOut leftLow leftHigh rightLow rightHigh borrow
    (bOut = 0 ∨ bOut = 1) ∧
    (lo.toNat + UInt32.size * hi.toNat) + (rightLow.toNat + UInt32.size * rightHigh.toNat) +
      borrow.toNat =
      (leftLow.toNat + UInt32.size * leftHigh.toNat) + UInt64.size * bOut.toNat := by
  have h1 := wordSub_exact leftLow rightLow borrow hB
  dsimp only at h1
  have h2 := wordSub_exact leftHigh rightHigh (limbDiffMiddleBorrow leftLow rightLow borrow) h1.1
  dsimp only at h2
  refine ⟨h2.1, ?_⟩
  have hU64 : UInt64.size = UInt32.size * UInt32.size := by decide
  change ((leftLow - rightLow - borrow).toNat +
    UInt32.size * (leftHigh - rightHigh - limbDiffMiddleBorrow leftLow rightLow borrow).toNat) +
    (rightLow.toNat + UInt32.size * rightHigh.toNat) + borrow.toNat =
    (leftLow.toNat + UInt32.size * leftHigh.toNat) +
    UInt64.size * ((if leftHigh < rightHigh then (1 : UInt32) else 0) +
      (if leftHigh - rightHigh < limbDiffMiddleBorrow leftLow rightLow borrow then 1 else 0)).toNat
  rw [hU64]
  have e1 := h1.2
  have e2 := h2.2
  have hMid :
      ((if leftLow < rightLow then (1 : UInt32) else 0) + (if leftLow - rightLow < borrow then 1 else 0)) =
      limbDiffMiddleBorrow leftLow rightLow borrow := rfl
  rw [hMid] at e1
  linarith

/-- Pure multi-limb subtraction model matching `differenceScanFromFunction` and
`writeDifferenceFromFunction`. Returns `(diffLimbs, finalBorrow, lastNonZeroIndex)`. -/
def subLimbWordsAux : List LimbWords → List LimbWords → UInt32 → Nat → Nat →
    List LimbWords × UInt32 × Nat
  | [], [], borrow, _, last => ([], borrow, last)
  | x :: xs, y :: ys, borrow, idx, last =>
    let lo := limbDiffLow x.1 y.1 borrow
    let hi := limbDiffHigh x.1 x.2 y.1 y.2 borrow
    let bOut := limbDiffBorrowOut x.1 x.2 y.1 y.2 borrow
    let nextLast := if lo = 0 ∧ hi = 0 then last else idx + 1
    let rest := subLimbWordsAux xs ys bOut (idx + 1) nextLast
    ((lo, hi) :: rest.1, rest.2.1, rest.2.2)
  | _, _, borrow, _, last => ([], borrow, last)

theorem subLimbWordsAux_spec :
    ∀ (xs ys : List LimbWords) (borrow : UInt32) (idx last : Nat),
      xs.length = ys.length → (borrow = 0 ∨ borrow = 1) → last ≤ idx →
      let res := subLimbWordsAux xs ys borrow idx last
      res.1.length = xs.length ∧
      (res.2.1 = 0 ∨ res.2.1 = 1) ∧
      res.2.2 ≤ idx + xs.length ∧
      limbWordsListValue res.1 + limbWordsListValue ys + borrow.toNat =
        limbWordsListValue xs + UInt64.size ^ xs.length * res.2.1.toNat ∧
      (∀ k (hk : k < res.1.length), res.2.2 ≤ idx + k → res.1[k] = (0, 0)) ∧
      (last < res.2.2 → ∃ k, ∃ (hk : k < res.1.length), res.2.2 = idx + k + 1 ∧ res.1[k] ≠ (0, 0))
  | [], [], borrow, idx, last, _, hB, hLast => by
    refine ⟨rfl, hB, by simp [subLimbWordsAux, hLast], by simp [subLimbWordsAux, limbWordsListValue],
      fun _ hk => absurd hk (Nat.not_lt_zero _), fun h => by simp [subLimbWordsAux] at h⟩
  | x :: xs, y :: ys, borrow, idx, last, hLen, hB, hLast => by
    have hLen' : xs.length = ys.length := by simpa using hLen
    have hStep := limbDiff_exact x.1 x.2 y.1 y.2 borrow hB
    set lo := limbDiffLow x.1 y.1 borrow
    set hi := limbDiffHigh x.1 x.2 y.1 y.2 borrow
    set bOut := limbDiffBorrowOut x.1 x.2 y.1 y.2 borrow
    set nextLast := if lo = 0 ∧ hi = 0 then last else idx + 1
    have hNextLast : nextLast ≤ idx + 1 := by
      dsimp only [nextLast]; split <;> omega
    have ih := subLimbWordsAux_spec xs ys bOut (idx + 1) nextLast hLen' hStep.1 hNextLast
    dsimp only at ih ⊢
    change ((lo, hi) :: (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1).length = (x :: xs).length ∧
      ((subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.1 = 0 ∨
        (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.1 = 1) ∧
      (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.2 ≤ idx + (x :: xs).length ∧
      limbWordsListValue ((lo, hi) :: (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1) +
        limbWordsListValue (y :: ys) + borrow.toNat =
        limbWordsListValue (x :: xs) + UInt64.size ^ (x :: xs).length *
          (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.1.toNat ∧
      (∀ k (hk : k < ((lo, hi) :: (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1).length),
        (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.2 ≤ idx + k →
        ((lo, hi) :: (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1)[k] = (0, 0)) ∧
      (last < (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.2 →
        ∃ k, ∃ (hk : k < ((lo, hi) :: (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1).length),
          (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.2 = idx + k + 1 ∧
          ((lo, hi) :: (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1)[k] ≠ (0, 0))
    have hEq1 : (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1.length = xs.length := ih.1
    have hMono : ∀ (as bs : List LimbWords) (br : UInt32) (j l : Nat),
        as.length = bs.length → l ≤ j → l ≤ (subLimbWordsAux as bs br j l).2.2 := by
      intro as bs br j l hl hlj
      induction as generalizing bs br j l with
      | nil => cases bs <;> simp [subLimbWordsAux]
      | cons a as ih' =>
        cases bs with
        | nil => simp at hl
        | cons b bs =>
          unfold subLimbWordsAux; dsimp only
          by_cases hC : limbDiffLow a.1 b.1 br = 0 ∧ limbDiffHigh a.1 a.2 b.1 b.2 br = 0
          · simp only [hC, and_self, ↓reduceIte]
            exact ih' bs (limbDiffBorrowOut a.1 a.2 b.1 b.2 br) (j + 1) l (by simpa using hl) (by omega)
          · simp only [hC, ↓reduceIte]
            exact Nat.le_trans (by omega)
              (ih' bs (limbDiffBorrowOut a.1 a.2 b.1 b.2 br) (j + 1) (j + 1) (by simpa using hl) (Nat.le_refl _))
    have hGeNL : nextLast ≤ (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.2 :=
      hMono xs ys bOut (idx + 1) nextLast hLen' hNextLast
    refine ⟨by simp [hEq1], ih.2.1, by simp only [List.length_cons]; have := ih.2.2.1; omega, ?_, ?_, ?_⟩
    · simp only [limbWordsListValue, limbWordsValue, naturalWordsValue, List.length_cons]
      rw [Nat.pow_succ]
      have hE1 : lo.toNat + 2 ^ 32 * hi.toNat + (y.1.toNat + 2 ^ 32 * y.2.toNat) + borrow.toNat =
          x.1.toNat + 2 ^ 32 * x.2.toNat + UInt64.size * bOut.toNat := hStep.2
      have hE2 := ih.2.2.2.1
      calc
        (lo.toNat + 2 ^ 32 * hi.toNat +
            UInt64.size * limbWordsListValue (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1) +
          (y.1.toNat + 2 ^ 32 * y.2.toNat + UInt64.size * limbWordsListValue ys) + borrow.toNat
          = (lo.toNat + 2 ^ 32 * hi.toNat + (y.1.toNat + 2 ^ 32 * y.2.toNat) + borrow.toNat) +
            UInt64.size * (limbWordsListValue (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1 +
              limbWordsListValue ys) := by ring
        _ = (x.1.toNat + 2 ^ 32 * x.2.toNat) +
            UInt64.size * (limbWordsListValue (subLimbWordsAux xs ys bOut (idx + 1) nextLast).1 +
              limbWordsListValue ys + bOut.toNat) := by rw [hE1]; ring
        _ = (x.1.toNat + 2 ^ 32 * x.2.toNat) +
            UInt64.size * (limbWordsListValue xs +
              UInt64.size ^ xs.length * (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.1.toNat) := by
            rw [hE2]
        _ = x.1.toNat + 2 ^ 32 * x.2.toNat + UInt64.size * limbWordsListValue xs +
            UInt64.size ^ xs.length * UInt64.size *
              (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.1.toNat := by ring
    · intro k hk hGe
      cases k with
      | zero =>
        by_cases hZ : lo = 0 ∧ hi = 0
        · exact Prod.ext hZ.1 hZ.2
        · have : nextLast = idx + 1 := by simp [nextLast, hZ]
          omega
      | succ k' =>
        simp only [List.getElem_cons_succ]
        exact ih.2.2.2.2.1 k' (by simpa using hk) (by omega)
    · intro hLtLast
      by_cases hGrow : nextLast < (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.2
      · obtain ⟨k', hk', hEqL, hNe⟩ := ih.2.2.2.2.2 hGrow
        exact ⟨k' + 1, by simp [hk'], by omega, by simpa using hNe⟩
      · have hEqNL : (subLimbWordsAux xs ys bOut (idx + 1) nextLast).2.2 = nextLast := by omega
        rw [hEqNL] at hLtLast ⊢
        by_cases hZ : lo = 0 ∧ hi = 0
        · simp [nextLast, hZ] at hLtLast
        · refine ⟨0, by simp, ?_, ?_⟩
          · dsimp only [nextLast]; rw [ite_eq_right hZ]
          · intro hPair; simp only [List.getElem_cons_zero, Prod.mk.injEq] at hPair; exact hZ hPair

/-- Exact canonical-length and canonical-limbs theorem for multi-limb subtraction when `y < x`! -/
theorem subLimbWords_padded_canonical {x y : Nat} (hLt : y < x) :
    let count := (naturalLimbs x).length
    let res := subLimbWordsAux (paddedLimbWords x count) (paddedLimbWords y count) 0 0 0
    (naturalLimbs y).length ≤ count ∧
    res.2.1 = 0 ∧
    res.2.2 = (naturalLimbs (x - y)).length ∧
    1 ≤ res.2.2 ∧
    res.2.2 ≤ count ∧
    (res.1.take res.2.2).map limbUInt64OfWords = naturalLimbs (x - y) := by
  dsimp only
  set count := (naturalLimbs x).length
  set res := subLimbWordsAux (paddedLimbWords x count) (paddedLimbWords y count) 0 0 0
  have hLenY : (naturalLimbs y).length ≤ count := by
    by_contra hGt
    have hGe2 : 2 ≤ (naturalLimbs y).length := by
      have := naturalLimbs_length_pos x; omega
    have hPowY := naturalLimbs_ge_pow_pred y hGe2
    have hLtX : x < UInt64.size ^ count := naturalLimbs_lt_pow x
    have hMono : UInt64.size ^ count ≤ UInt64.size ^ ((naturalLimbs y).length - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hSpec := subLimbWordsAux_spec (paddedLimbWords x count) (paddedLimbWords y count) 0 0 0
    (by simp) (.inl rfl) (Nat.le_refl _)
  dsimp only at hSpec
  have hResLen : res.1.length = count := by simpa using hSpec.1
  have hEqVal : limbWordsListValue res.1 + y = x + UInt64.size ^ count * res.2.1.toNat := by
    have h1 := hSpec.2.2.2.1
    rw [paddedLimbWords_length, limbWordsListValue_paddedLimbWords x count (Nat.le_refl _),
      limbWordsListValue_paddedLimbWords y count hLenY] at h1
    simpa using h1
  have hBorrow0 : res.2.1 = 0 := by
    rcases hSpec.2.1 with h0 | h1
    · exact h0
    · exfalso
      have hLtRes : limbWordsListValue res.1 < UInt64.size ^ count := by
        rw [← naturalLimbsValue_eq_limbWordsListValue]
        have := naturalLimbsValue_lt_pow_length (res.1.map limbUInt64OfWords)
        simpa [hResLen] using this
      rw [h1] at hEqVal
      have : (1 : UInt32).toNat = 1 := rfl
      rw [this, Nat.mul_one] at hEqVal
      have hLtX : x < UInt64.size ^ count := naturalLimbs_lt_pow x
      omega
  have hDiffVal : limbWordsListValue res.1 = x - y := by
    rw [hBorrow0] at hEqVal; simp at hEqVal; omega
  have hLastLe : res.2.2 ≤ count := by simpa using hSpec.2.2.1
  have hTakeVal : limbWordsListValue (res.1.take res.2.2) = limbWordsListValue res.1 := by
    have hDropZero : ∀ (j : Nat) (hj : j < (res.1.drop res.2.2).length),
        (res.1.drop res.2.2)[j] = (0, 0) := by
      intro j hj
      rw [List.getElem_drop]
      simp only [List.length_drop] at hj
      exact hSpec.2.2.2.2.1 (res.2.2 + j) (by change res.2.2 + j < res.1.length; omega)
        (by change res.2.2 ≤ 0 + (res.2.2 + j); omega)
    have hZeroList : ∀ (zs : List LimbWords), (∀ j (hj : j < zs.length), zs[j] = (0, 0)) →
        limbWordsListValue zs = 0 := by
      intro zs hz
      induction zs with
      | nil => rfl
      | cons z zs ih =>
        have hz0 : z = (0, 0) := hz 0 (by simp)
        have hzs : limbWordsListValue zs = 0 := ih (fun j hj => hz (j + 1) (by simpa using hj))
        simp [hz0, limbWordsListValue, limbWordsValue, naturalWordsValue, hzs]
    have hAppendVal : ∀ (as bs : List LimbWords),
        limbWordsListValue (as ++ bs) =
          limbWordsListValue as + UInt64.size ^ as.length * limbWordsListValue bs := by
      intro as bs
      induction as with
      | nil => simp [limbWordsListValue]
      | cons a as ih =>
        simp only [List.cons_append, limbWordsListValue, List.length_cons, Nat.pow_succ, ih]
        ring
    have hSplit : res.1 = res.1.take res.2.2 ++ res.1.drop res.2.2 := (List.take_append_drop ..).symm
    conv_rhs => rw [hSplit]
    rw [hAppendVal, hZeroList (res.1.drop res.2.2) hDropZero]; simp
  have hTakeDiff : limbWordsListValue (res.1.take res.2.2) = x - y := hTakeVal.trans hDiffVal
  have hLastPos : 1 ≤ res.2.2 := by
    by_contra h0
    have hZ : res.2.2 = 0 := by omega
    rw [hZ, List.take_zero] at hTakeDiff
    simp [limbWordsListValue] at hTakeDiff; omega
  have hTakeLen : (res.1.take res.2.2).length = res.2.2 := by
    rw [List.length_take, hResLen]; omega
  obtain ⟨kLast, hkLt, hLastEq, hTopNe⟩ := hSpec.2.2.2.2.2 hLastPos
  have hLastNatLen : res.2.2 = (naturalLimbs (x - y)).length := by
    have hLtPow : x - y < UInt64.size ^ res.2.2 := by
      rw [← hTakeDiff, ← naturalLimbsValue_eq_limbWordsListValue]
      have h1 := naturalLimbsValue_lt_pow_length ((res.1.take res.2.2).map limbUInt64OfWords)
      rwa [List.length_map, hTakeLen] at h1
    have hLeNat : (naturalLimbs (x - y)).length ≤ res.2.2 := by
      by_contra hGt
      have hGe2 : 2 ≤ (naturalLimbs (x - y)).length := by omega
      have hPow := naturalLimbs_ge_pow_pred (x - y) hGe2
      have hMono : UInt64.size ^ res.2.2 ≤ UInt64.size ^ ((naturalLimbs (x - y)).length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hGeNat : res.2.2 ≤ (naturalLimbs (x - y)).length := by
      by_contra hGt
      have hGe2 : 2 ≤ res.2.2 := by have := naturalLimbs_length_pos (x - y); omega
      have hTopPos : 0 < limbWordsValue (res.1[kLast]'hkLt) := by
        unfold limbWordsValue naturalWordsValue
        by_contra h0
        apply hTopNe
        have h1 : (res.1[kLast]'hkLt).1 = 0 := UInt32.toNat_inj.mp (by rw [UInt32.toNat_zero]; omega)
        have h2 : (res.1[kLast]'hkLt).2 = 0 := UInt32.toNat_inj.mp (by rw [UInt32.toNat_zero]; omega)
        exact Prod.ext h1 h2
      have hAtVal : ∀ (ws : List LimbWords) (i : Nat) (hi : i < ws.length),
          UInt64.size ^ i * limbWordsValue (ws[i]'hi) ≤ limbWordsListValue ws := by
        intro ws i hi
        induction ws generalizing i with
        | nil => simp at hi
        | cons w ws ih =>
          cases i with
          | zero => simp [limbWordsListValue]
          | succ i' =>
            have hi' : i' < ws.length := by simpa using hi
            have hIH := ih i' hi'
            simp only [List.getElem_cons_succ, limbWordsListValue, Nat.pow_succ]
            have hMul : UInt64.size * (UInt64.size ^ i' * limbWordsValue (ws[i']'hi')) ≤
                UInt64.size * limbWordsListValue ws := Nat.mul_le_mul_left _ hIH
            calc UInt64.size ^ i' * UInt64.size * limbWordsValue (ws[i']'hi')
                = UInt64.size * (UInt64.size ^ i' * limbWordsValue (ws[i']'hi')) := by ring
              _ ≤ UInt64.size * limbWordsListValue ws := hMul
              _ ≤ limbWordsValue w + UInt64.size * limbWordsListValue ws := Nat.le_add_left ..
      have hGePow : UInt64.size ^ kLast ≤ x - y := by
        rw [← hDiffVal]
        have := hAtVal res.1 kLast hkLt
        have h1 : UInt64.size ^ kLast * 1 ≤ UInt64.size ^ kLast * limbWordsValue (res.1[kLast]'hkLt) :=
          Nat.mul_le_mul_left _ hTopPos
        omega
      have hLtN := naturalLimbs_lt_pow (x - y)
      change res.2.2 = 0 + kLast + 1 at hLastEq
      have hMono : UInt64.size ^ (naturalLimbs (x - y)).length ≤ UInt64.size ^ kLast :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  refine ⟨hLenY, hBorrow0, hLastNatLen, hLastPos, hLastLe, ?_⟩
  apply naturalLimbsValue_injective_of_length_eq
  · rw [List.length_map, hTakeLen, hLastNatLen]
  · rw [naturalLimbsValue_eq_limbWordsListValue, hTakeDiff, naturalLimbs_value]

/-- When `y < x` and `x - y < 2^64`, the 64-bit difference of limb 0 of `x` and limb 0 of `y`
equals `(naturalLimbWordsAt (x - y) 0)`! -/
theorem differenceLowHigh_exact {x y : Nat} (hLt : y < x) (hSmall : x - y < UInt64.size) :
    let lx := naturalLimbWordsAt x 0
    let ly := naturalLimbWordsAt y 0
    let borrow : UInt32 := if lx.1 < ly.1 then 1 else 0
    lx.1 - ly.1 = (naturalLimbWordsAt (x - y) 0).1 ∧
    lx.2 - ly.2 - borrow = (naturalLimbWordsAt (x - y) 0).2 := by
  have hMod : x % UInt64.size = (naturalLimbAt x 0).toNat := by
    unfold naturalLimbAt
    rw [naturalLimbs]
    split
    · next h => simp [UInt64.toNat_ofNat_of_lt' h, Nat.mod_eq_of_lt h]
    · simp [UInt64.toNat_ofNat_of_lt' (Nat.mod_lt x (by decide : 0 < UInt64.size))]
  have hModY : y % UInt64.size = (naturalLimbAt y 0).toNat := by
    unfold naturalLimbAt
    rw [naturalLimbs]
    split
    · next h => simp [UInt64.toNat_ofNat_of_lt' h, Nat.mod_eq_of_lt h]
    · simp [UInt64.toNat_ofNat_of_lt' (Nat.mod_lt y (by decide : 0 < UInt64.size))]
  have hModD : x - y = (naturalLimbAt (x - y) 0).toNat := by
    unfold naturalLimbAt
    rw [naturalLimbs]
    simp [hSmall, UInt64.toNat_ofNat_of_lt' hSmall]
  have h64 : (naturalLimbAt x 0) - (naturalLimbAt y 0) = naturalLimbAt (x - y) 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, ← hMod, ← hModY, ← hModD]
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    have hEq : x = (x - y) + y := by omega
    have hXMod : x % UInt64.size = ((x - y) + y % UInt64.size) % UInt64.size := by
      conv_lhs => rw [hEq]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hSmall]
    rw [hXMod]
    have hyM : y % UInt64.size < UInt64.size := Nat.mod_lt y (by decide)
    change ((18446744073709551616 - y % UInt64.size + ((x - y) + y % UInt64.size) % UInt64.size) %
      18446744073709551616) = x - y
    rw [hU64] at hSmall hyM ⊢
    by_cases hWrap : (x - y) + y % 18446744073709551616 < 18446744073709551616
    · rw [Nat.mod_eq_of_lt hWrap]; omega
    · have hGe : 18446744073709551616 ≤ (x - y) + y % 18446744073709551616 := Nat.le_of_not_lt hWrap
      have hSub : ((x - y) + y % 18446744073709551616) % 18446744073709551616 =
          (x - y) + y % 18446744073709551616 - 18446744073709551616 := by omega
      rw [hSub]; omega
  have hStep := limbDiff_exact (naturalLimbWordsAt x 0).1 (naturalLimbWordsAt x 0).2
    (naturalLimbWordsAt y 0).1 (naturalLimbWordsAt y 0).2 0 (.inl rfl)
  dsimp only at hStep
  have hLoEq : limbDiffLow (naturalLimbWordsAt x 0).1 (naturalLimbWordsAt y 0).1 0 =
      (naturalLimbWordsAt x 0).1 - (naturalLimbWordsAt y 0).1 := by
    simp [limbDiffLow]
  have hMidEq : limbDiffMiddleBorrow (naturalLimbWordsAt x 0).1 (naturalLimbWordsAt y 0).1 0 =
      if (naturalLimbWordsAt x 0).1 < (naturalLimbWordsAt y 0).1 then 1 else 0 := by
    unfold limbDiffMiddleBorrow
    have : ¬ ((naturalLimbWordsAt x 0).1 - (naturalLimbWordsAt y 0).1 < 0) := by
      rw [UInt32.lt_iff_toNat_lt]; simp
    simp [this]
  have hHiEq : limbDiffHigh (naturalLimbWordsAt x 0).1 (naturalLimbWordsAt x 0).2
      (naturalLimbWordsAt y 0).1 (naturalLimbWordsAt y 0).2 0 =
      (naturalLimbWordsAt x 0).2 - (naturalLimbWordsAt y 0).2 -
        (if (naturalLimbWordsAt x 0).1 < (naturalLimbWordsAt y 0).1 then 1 else 0) := by
    simp [limbDiffHigh, hMidEq]
  have hValX : (naturalLimbWordsAt x 0).1.toNat + UInt32.size * (naturalLimbWordsAt x 0).2.toNat =
      (naturalLimbAt x 0).toNat := limbWordsValue_limbHalves _
  have hValY : (naturalLimbWordsAt y 0).1.toNat + UInt32.size * (naturalLimbWordsAt y 0).2.toNat =
      (naturalLimbAt y 0).toNat := limbWordsValue_limbHalves _
  have hValD : (naturalLimbWordsAt (x - y) 0).1.toNat + UInt32.size * (naturalLimbWordsAt (x - y) 0).2.toNat =
      (naturalLimbAt (x - y) 0).toNat := limbWordsValue_limbHalves _
  have hSum := hStep.2
  rw [hLoEq, hHiEq, hValX, hValY] at hSum
  simp only [UInt32.toNat_zero, Nat.add_zero] at hSum
  have hEqPair :
      ((naturalLimbWordsAt x 0).1 - (naturalLimbWordsAt y 0).1).toNat +
      UInt32.size * ((naturalLimbWordsAt x 0).2 - (naturalLimbWordsAt y 0).2 -
        (if (naturalLimbWordsAt x 0).1 < (naturalLimbWordsAt y 0).1 then 1 else 0)).toNat =
      (naturalLimbAt (x - y) 0).toNat := by
    rw [← h64, UInt64.toNat_sub]
    have hU32 : UInt32.size = 4294967296 := rfl
    have hU64 : UInt64.size = 18446744073709551616 := rfl
    have hLtA : ((naturalLimbWordsAt x 0).1 - (naturalLimbWordsAt y 0).1).toNat < 4294967296 :=
      ((naturalLimbWordsAt x 0).1 - (naturalLimbWordsAt y 0).1).toNat_lt
    have hLtB : ((naturalLimbWordsAt x 0).2 - (naturalLimbWordsAt y 0).2 -
      (if (naturalLimbWordsAt x 0).1 < (naturalLimbWordsAt y 0).1 then 1 else 0)).toNat < 4294967296 :=
      ((naturalLimbWordsAt x 0).2 - (naturalLimbWordsAt y 0).2 -
        (if (naturalLimbWordsAt x 0).1 < (naturalLimbWordsAt y 0).1 then 1 else 0)).toNat_lt
    have hAx : (naturalLimbAt x 0).toNat < 18446744073709551616 := (naturalLimbAt x 0).toNat_lt
    have hAy : (naturalLimbAt y 0).toNat < 18446744073709551616 := (naturalLimbAt y 0).toNat_lt
    simp only [UInt32.size, UInt64.size] at hSum ⊢
    rcases hStep.1 with hb0 | hb1
    · rw [hb0] at hSum; simp at hSum; omega
    · rw [hb1] at hSum
      have : (1 : UInt32).toNat = 1 := rfl
      rw [this, Nat.mul_one] at hSum; omega
  have hLoLt1 := ((naturalLimbWordsAt x 0).1 - (naturalLimbWordsAt y 0).1).toNat_lt
  have hLoLt2 := (naturalLimbWordsAt (x - y) 0).1.toNat_lt
  rw [← hValD] at hEqPair
  have hMod32 : ((naturalLimbWordsAt x 0).1 - (naturalLimbWordsAt y 0).1).toNat =
      (naturalLimbWordsAt (x - y) 0).1.toNat := by
    have := congrArg (· % UInt32.size) hEqPair
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLoLt1, Nat.mod_eq_of_lt hLoLt2] using this
  have hDiv32 : ((naturalLimbWordsAt x 0).2 - (naturalLimbWordsAt y 0).2 -
      (if (naturalLimbWordsAt x 0).1 < (naturalLimbWordsAt y 0).1 then 1 else 0)).toNat =
      (naturalLimbWordsAt (x - y) 0).2.toNat := by
    have hU32 : UInt32.size = 4294967296 := rfl
    rw [hU32] at hEqPair; omega
  exact ⟨UInt32.toNat_inj.mp hMod32, UInt32.toNat_inj.mp hDiv32⟩

/-- Pure base-`2^64` limb comparison function matching `ResidentBigNumeric.compareAtFunction`. -/
def compareNatAt (x y : Nat) : Nat → UInt32
  | 0 =>
    let lx := naturalLimbWordsAt x 0
    let ly := naturalLimbWordsAt y 0
    if lx.2 = ly.2 then
      if lx.1 = ly.1 then 0 else if lx.1 < ly.1 then 1 else 2
    else if lx.2 < ly.2 then 1 else 2
  | k + 1 =>
    let lx := naturalLimbWordsAt x (k + 1)
    let ly := naturalLimbWordsAt y (k + 1)
    if lx.2 = ly.2 then
      if lx.1 = ly.1 then compareNatAt x y k else if lx.1 < ly.1 then 1 else 2
    else if lx.2 < ly.2 then 1 else 2

/-- Pure comparison value of two naturals: `0` if `x = y`, `1` if `x < y`, `2` if `x > y`. -/
def natOrderWord (x y : Nat) : UInt32 :=
  if x = y then 0 else if x < y then 1 else 2

theorem compareNatAt_exact (x y : Nat) :
    ∀ k, (∀ j, k < j → naturalLimbAt x j = naturalLimbAt y j) →
      (naturalLimbs x).length ≤ k + 1 → (naturalLimbs y).length ≤ k + 1 →
      compareNatAt x y k = natOrderWord x y := by
  have hSplit : ∀ (n m : Nat),
      (naturalLimbs n).length ≤ m →
      n = limbWordsListValue (paddedLimbWords n m) := fun n m h =>
    (limbWordsListValue_paddedLimbWords n m h).symm
  have hCons : ∀ (n m : Nat),
      limbWordsListValue (paddedLimbWords n (m + 1)) =
        limbWordsListValue (paddedLimbWords n m) + UInt64.size ^ m * (naturalLimbAt n m).toNat := by
    intro n m
    have hApp : paddedLimbWords n (m + 1) = paddedLimbWords n m ++ [naturalLimbWordsAt n m] := by
      simp [paddedLimbWords, List.range_succ]
    have hAppendVal : ∀ (as : List LimbWords) (w : LimbWords),
        limbWordsListValue (as ++ [w]) = limbWordsListValue as + UInt64.size ^ as.length * limbWordsValue w := by
      intro as w
      induction as with
      | nil => simp [limbWordsListValue]
      | cons a as ih =>
        simp only [List.cons_append, limbWordsListValue, List.length_cons, Nat.pow_succ, ih]; ring
    rw [hApp, hAppendVal, paddedLimbWords_length, naturalLimbWordsAt, limbWordsValue_limbHalves]
  have hLtPad : ∀ (n m : Nat), limbWordsListValue (paddedLimbWords n m) < UInt64.size ^ m := by
    intro n m
    rw [← naturalLimbsValue_eq_limbWordsListValue]
    have := naturalLimbsValue_lt_pow_length ((paddedLimbWords n m).map limbUInt64OfWords)
    simpa [paddedLimbWords_length] using this
  have hLex : ∀ (a b : UInt64),
      let la := limbHalves a
      let lb := limbHalves b
      (if la.2 = lb.2 then
        if la.1 = lb.1 then (0 : UInt32) else if la.1 < lb.1 then 1 else 2
       else if la.2 < lb.2 then 1 else 2) =
      (if a = b then 0 else if a.toNat < b.toNat then 1 else 2) := by
    intro a b
    have ha := limbWordsValue_limbHalves a
    have hb := limbWordsValue_limbHalves b
    unfold limbWordsValue naturalWordsValue at ha hb
    have h1 := (limbHalves a).1.toNat_lt
    have h2 := (limbHalves b).1.toNat_lt
    dsimp only
    by_cases hHi : (limbHalves a).2 = (limbHalves b).2
    · rw [ite_eq_left hHi]
      by_cases hLo : (limbHalves a).1 = (limbHalves b).1
      · rw [ite_eq_left hLo]
        have hEq : a = b := UInt64.toNat_inj.mp (by rw [← ha, ← hb, hHi, hLo])
        simp [hEq]
      · rw [ite_eq_right hLo]
        have hNe : a ≠ b := fun h => hLo (by subst h; rfl)
        rw [ite_eq_right hNe]
        by_cases hL : (limbHalves a).1 < (limbHalves b).1
        · rw [ite_eq_left hL, ite_eq_left (by rw [← ha, ← hb, hHi]; have := UInt32.lt_iff_toNat_lt.mp hL; omega)]
        · rw [ite_eq_right hL, ite_eq_right (by
            have hGe := Nat.le_of_not_lt (by simpa [UInt32.lt_iff_toNat_lt] using hL)
            have hNeN : (limbHalves a).1.toNat ≠ (limbHalves b).1.toNat := fun h => hLo (UInt32.toNat_inj.mp h)
            rw [← ha, ← hb, hHi]; omega)]
    · rw [ite_eq_right hHi]
      have hNe : a ≠ b := fun h => hHi (by subst h; rfl)
      rw [ite_eq_right hNe]
      by_cases hL : (limbHalves a).2 < (limbHalves b).2
      · rw [ite_eq_left hL, ite_eq_left (by
          have := UInt32.lt_iff_toNat_lt.mp hL; rw [← ha, ← hb]; nlinarith)]
      · rw [ite_eq_right hL, ite_eq_right (by
          have hGe := Nat.le_of_not_lt (by simpa [UInt32.lt_iff_toNat_lt] using hL)
          have hNeN : (limbHalves a).2.toNat ≠ (limbHalves b).2.toNat := fun h => hHi (UInt32.toNat_inj.mp h)
          rw [← ha, ← hb]; omega)]
  -- Prove a stronger statement on prefixes of length `k + 1`
  suffices hGen : ∀ k, compareNatAt x y k =
      natOrderWord (limbWordsListValue (paddedLimbWords x (k + 1)))
        (limbWordsListValue (paddedLimbWords y (k + 1))) by
    intro k _ hx hy
    rw [hGen k, ← hSplit x (k + 1) hx, ← hSplit y (k + 1) hy]
  intro k
  induction k with
  | zero =>
    unfold compareNatAt natOrderWord
    have h0x : limbWordsListValue (paddedLimbWords x 1) = (naturalLimbAt x 0).toNat := by
      rw [hCons x 0]; simp [paddedLimbWords, limbWordsListValue]
    have h0y : limbWordsListValue (paddedLimbWords y 1) = (naturalLimbAt y 0).toNat := by
      rw [hCons y 0]; simp [paddedLimbWords, limbWordsListValue]
    rw [h0x, h0y]
    have hL := hLex (naturalLimbAt x 0) (naturalLimbAt y 0)
    dsimp only [naturalLimbWordsAt] at hL ⊢
    rw [hL]
    by_cases hEq : naturalLimbAt x 0 = naturalLimbAt y 0
    · simp [hEq]
    · have hNe : (naturalLimbAt x 0).toNat ≠ (naturalLimbAt y 0).toNat := fun h => hEq (UInt64.toNat_inj.mp h)
      simp [hEq, hNe]
  | succ k ih =>
    unfold compareNatAt
    rw [hCons x (k + 1), hCons y (k + 1)]
    have hX := hLtPad x (k + 1)
    have hY := hLtPad y (k + 1)
    have hTop := hLex (naturalLimbAt x (k + 1)) (naturalLimbAt y (k + 1))
    dsimp only [naturalLimbWordsAt] at hTop ⊢
    by_cases hHi : (limbHalves (naturalLimbAt x (k + 1))).2 = (limbHalves (naturalLimbAt y (k + 1))).2
    · rw [ite_eq_left hHi]
      by_cases hLo : (limbHalves (naturalLimbAt x (k + 1))).1 = (limbHalves (naturalLimbAt y (k + 1))).1
      · rw [ite_eq_left hLo, ih]
        have hEqTop : naturalLimbAt x (k + 1) = naturalLimbAt y (k + 1) := by
          rw [← limbUInt64OfWords_limbHalves (naturalLimbAt x (k + 1)),
            ← limbUInt64OfWords_limbHalves (naturalLimbAt y (k + 1))]
          exact congrArg limbUInt64OfWords (Prod.ext hLo hHi)
        rw [hEqTop]
        unfold natOrderWord
        by_cases h1 : limbWordsListValue (paddedLimbWords x (k + 1)) =
            limbWordsListValue (paddedLimbWords y (k + 1))
        · simp [h1]
        · by_cases h2 : limbWordsListValue (paddedLimbWords x (k + 1)) <
              limbWordsListValue (paddedLimbWords y (k + 1))
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hLo]
        have hNeTop : naturalLimbAt x (k + 1) ≠ naturalLimbAt y (k + 1) := fun h => hLo (by rw [h])
        rw [ite_eq_left hHi, ite_eq_right hLo, ite_eq_right hNeTop] at hTop
        by_cases hLtTop : (naturalLimbAt x (k + 1)).toNat < (naturalLimbAt y (k + 1)).toNat
        · rw [ite_eq_left hLtTop] at hTop
          rw [hTop]; unfold natOrderWord
          rw [ite_eq_right (by nlinarith), ite_eq_left (by nlinarith)]
        · rw [ite_eq_right hLtTop] at hTop
          have hGtTop : (naturalLimbAt y (k + 1)).toNat < (naturalLimbAt x (k + 1)).toNat := by
            have hNeN : (naturalLimbAt x (k + 1)).toNat ≠ (naturalLimbAt y (k + 1)).toNat :=
              fun h => hNeTop (UInt64.toNat_inj.mp h)
            omega
          rw [hTop]; unfold natOrderWord
          rw [ite_eq_right (by nlinarith), ite_eq_right (by nlinarith)]
    · rw [ite_eq_right hHi]
      have hNeTop : naturalLimbAt x (k + 1) ≠ naturalLimbAt y (k + 1) := fun h => hHi (by rw [h])
      rw [ite_eq_right hHi, ite_eq_right hNeTop] at hTop
      by_cases hLtTop : (naturalLimbAt x (k + 1)).toNat < (naturalLimbAt y (k + 1)).toNat
      · rw [ite_eq_left hLtTop] at hTop
        rw [hTop]; unfold natOrderWord
        rw [ite_eq_right (by nlinarith), ite_eq_left (by nlinarith)]
      · rw [ite_eq_right hLtTop] at hTop
        have hGtTop : (naturalLimbAt y (k + 1)).toNat < (naturalLimbAt x (k + 1)).toNat := by
          have hNeN : (naturalLimbAt x (k + 1)).toNat ≠ (naturalLimbAt y (k + 1)).toNat :=
            fun h => hNeTop (UInt64.toNat_inj.mp h)
          omega
        rw [hTop]; unfold natOrderWord
        rw [ite_eq_right (by nlinarith), ite_eq_right (by nlinarith)]

theorem compare_nat_exact (x y : Nat) :
    (if (naturalLimbs x).length = (naturalLimbs y).length then
      compareNatAt x y ((naturalLimbs x).length - 1)
     else if (naturalLimbs x).length < (naturalLimbs y).length then 1 else 2) =
    natOrderWord x y := by
  by_cases hEq : (naturalLimbs x).length = (naturalLimbs y).length
  · rw [ite_eq_left hEq]
    have hPos := naturalLimbs_length_pos x
    exact compareNatAt_exact x y ((naturalLimbs x).length - 1)
      (fun j hj => by
        unfold naturalLimbAt
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])
      (by omega) (by omega)
  · rw [ite_eq_right hEq]
    by_cases hLt : (naturalLimbs x).length < (naturalLimbs y).length
    · rw [ite_eq_left hLt]
      have hGe2 : 2 ≤ (naturalLimbs y).length := by have := naturalLimbs_length_pos x; omega
      have hPowY := naturalLimbs_ge_pow_pred y hGe2
      have hLtX := naturalLimbs_lt_pow x
      have hMono : UInt64.size ^ (naturalLimbs x).length ≤ UInt64.size ^ ((naturalLimbs y).length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      unfold natOrderWord
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right hLt]
      have hGt : (naturalLimbs y).length < (naturalLimbs x).length := by omega
      have hGe2 : 2 ≤ (naturalLimbs x).length := by have := naturalLimbs_length_pos y; omega
      have hPowX := naturalLimbs_ge_pow_pred x hGe2
      have hLtY := naturalLimbs_lt_pow y
      have hMono : UInt64.size ^ (naturalLimbs y).length ≤ UInt64.size ^ ((naturalLimbs x).length - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      unfold natOrderWord
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### Direct Header + Limb-Pair Memory Equality with `LinkerLiteral.writeNaturalBytes` -/

private theorem mem_ext {m1 m2 : Wasm.Mem}
    (hp : m1.pages = m2.pages) (hb : ∀ k, m1.bytes k = m2.bytes k) : m1 = m2 := by
  cases m1; cases m2; simp only [Wasm.Mem.mk.injEq] at *; exact ⟨hp, funext hb⟩

/-- Write a list of 64-bit limbs starting at limb index `startIdx` using pairs of
`i32.store` (low word at `+0`, high word at `+4`), matching `ResidentBigNumeric`'s
`dynamicLimbStore`. -/
def writeLimbs32 (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat) : List UInt64 → Wasm.Mem
  | [] => mem
  | u :: rest =>
    let base := addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)
    let m1 := mem.write32 base u.toUInt32
    let m2 := m1.write32 (base + 4) (u >>> (32 : UInt64)).toUInt32
    writeLimbs32 m2 addr (startIdx + 1) rest

theorem writeLimbs32_pages (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat) (limbs : List UInt64) :
    (writeLimbs32 mem addr startIdx limbs).pages = mem.pages := by
  induction limbs generalizing mem startIdx with
  | nil => rfl
  | cons _ _ ih => simp only [writeLimbs32]; rw [ih]; rfl

theorem writeLimbs32_eq_writeLimbsWasm (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat)
    (limbs : List UInt64)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (startIdx + limbs.length) ≤ UInt32.size) :
    writeLimbs32 mem addr startIdx limbs = writeLimbsWasm mem addr startIdx limbs := by
  induction limbs generalizing mem startIdx with
  | nil => rfl
  | cons u rest ih =>
    unfold writeLimbs32 writeLimbsWasm
    dsimp only
    have hB : headerBytes = 32 := rfl
    have hL : naturalLimbBytes = 8 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    have hFit' : addr.toNat + 32 + 8 * (startIdx + (rest.length + 1)) ≤ 4294967296 := by
      simpa only [hB, hL, hU, List.length_cons] using hFit
    have hBaseToNat : (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)).toNat =
        addr.toNat + headerBytes + naturalLimbBytes * startIdx := by
      rw [UInt32.toNat_add, UInt32.toNat_add,
        UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
        UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
      rw [hB, hL, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hAddr1 : addr + UInt32.ofNat (headerBytes + naturalLimbBytes * startIdx) =
        addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx) := by
      rw [UInt32.add_assoc]; exact congrArg (addr + ·) (UInt32.ofNat_add _ _)
    have hHighToNat : ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)) + 4).toNat =
        (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * startIdx)).toNat + 4 := by
      rw [UInt32.toNat_add, hBaseToNat]
      change (addr.toNat + headerBytes + naturalLimbBytes * startIdx + 4) % UInt32.size = _
      exact Nat.mod_eq_of_lt (by rw [hB, hL, hU]; omega)
    rw [hAddr1, ← ResidentMemoryRel.write64_eq_write32_pair mem _ _ u hHighToNat]
    exact ih _ (startIdx + 1) (by rw [hB, hL, hU]; omega)

theorem writeLimbs32_append (mem : Wasm.Mem) (addr : UInt32) (startIdx : Nat)
    (xs ys : List UInt64) :
    writeLimbs32 mem addr startIdx (xs ++ ys) =
      writeLimbs32 (writeLimbs32 mem addr startIdx xs) addr (startIdx + xs.length) ys := by
  induction xs generalizing mem startIdx with
  | nil => simp [writeLimbs32]
  | cons x xs ih =>
    simp only [List.cons_append, writeLimbs32, List.length_cons]
    rw [ih, show startIdx + 1 + xs.length = startIdx + (xs.length + 1) by omega]

theorem writeLimbsWasm_writeHeader32_eq_writeNaturalBytes (mem : Wasm.Mem) (addr : UInt32) (value : Nat)
    (hFit : addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ≤ UInt32.size) :
    let limbs := naturalLimbs value
    let allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
    writeLimbsWasm
      (writeHeader32 mem addr ObjectKind.natural.code bigNaturalMarker
        (UInt32.ofNat limbs.length) (UInt32.ofNat allocSize))
      addr 0 limbs =
    writeNaturalBytes mem addr value := by
  set limbs := naturalLimbs value
  set allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAllocEq : allocSize = 32 + 8 * limbs.length := by
    simp only [allocSize, align8, hB, hL]; omega
  refine mem_ext (by simp [writeNaturalBytes]) fun x => ?_
  unfold writeNaturalBytes
  dsimp only
  by_cases hIn : addr.toNat ≤ x ∧ x < addr.toNat + allocSize
  · set off := x - addr.toNat
    have hX : x = addr.toNat + off := by omega
    rw [hX]
    refine writeLimbsWasm_rel_eq _ _ addr addr 0 off limbs (by rw [hB, hL]; omega) (by rw [hB, hL]; omega) ?_
    intro hOut
    rw [hB, hL] at hOut
    have hOffHdr : off < headerBytes := by rw [hB]; omega
    exact writeHeader32_rel_eq _ _ addr addr _ _ _ _ off (by rw [hB]; omega) (by rw [hB]; omega) hOffHdr
  · have hOut : x < addr.toNat ∨ addr.toNat + allocSize ≤ x := by omega
    have hOutLimbs : x < addr.toNat + headerBytes + naturalLimbBytes * 0 ∨
        addr.toNat + headerBytes + naturalLimbBytes * (0 + limbs.length) ≤ x := by
      rw [hB, hL]; omega
    have hOutHdr : x < addr.toNat ∨ addr.toNat + headerBytes ≤ x := by rw [hB]; omega
    have hDiv4 : 4 * (allocSize / 4) = allocSize := by omega
    rw [writeLimbsWasm_outside _ (by rw [hB, hL]; omega) hOutLimbs,
      writeHeader32_outside _ (by rw [hB]; omega) hOutHdr,
      writeLimbsWasm_outside _ (by rw [hB, hL]; omega) hOutLimbs,
      writeHeader32_outside _ (by rw [hB]; omega) hOutHdr,
      zeroMemWords_outside _ (by rw [hDiv4]; exact hFit) (by rw [hDiv4]; exact hOut)]

theorem writeLimbs32_writeHeader32_eq_writeNaturalBytes (mem : Wasm.Mem) (addr : UInt32) (value : Nat)
    (hFit : addr.toNat + align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ≤ UInt32.size) :
    let limbs := naturalLimbs value
    let allocSize := align8 (headerBytes + naturalLimbBytes * limbs.length)
    writeLimbs32
      (writeHeader32 mem addr ObjectKind.natural.code bigNaturalMarker
        (UInt32.ofNat limbs.length) (UInt32.ofNat allocSize))
      addr 0 limbs =
    writeNaturalBytes mem addr value := by
  dsimp only
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hAlign : align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) =
      headerBytes + naturalLimbBytes * (naturalLimbs value).length := by
    simp only [align8, hB, hL]; omega
  rw [writeLimbs32_eq_writeLimbsWasm _ _ 0 (naturalLimbs value)
    (by rw [Nat.zero_add, Nat.add_assoc, ← hAlign]; exact hFit)]
  exact writeLimbsWasm_writeHeader32_eq_writeNaturalBytes mem addr value hFit

/-- Writing a 1-limb natural header + 2 payload words matches `writeNaturalBytes`. -/
theorem writeOneLimb_eq_writeNaturalBytes (mem : Wasm.Mem) (addr : UInt32) (value : Nat)
    (hLt64 : value < UInt64.size)
    (hFit : addr.toNat + (headerBytes + naturalLimbBytes) ≤ UInt32.size) :
    let mHdr := writeHeader32 mem addr ObjectKind.natural.code bigNaturalMarker 1
      (UInt32.ofNat (headerBytes + naturalLimbBytes))
    let mLo := mHdr.write32 (addr + UInt32.ofNat headerBytes) (UInt64.ofNat value).toUInt32
    let mHi := mLo.write32 (addr + UInt32.ofNat (headerBytes + 4))
      ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32
    mHi = writeNaturalBytes mem addr value := by
  have hLimbs : naturalLimbs value = [UInt64.ofNat value] := by
    rw [naturalLimbs]; simp [hLt64]
  have hAlign : align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) =
      headerBytes + naturalLimbBytes := by
    rw [hLimbs]; simp [align8, headerBytes, naturalLimbBytes]
  have hEq := writeLimbs32_writeHeader32_eq_writeNaturalBytes mem addr value (by rw [hAlign]; exact hFit)
  dsimp only at hEq
  rw [hAlign, hLimbs] at hEq
  simpa only [writeLimbs32, List.length_cons, List.length_nil, Nat.mul_zero,
    show UInt32.ofNat 0 = (0 : UInt32) from rfl, UInt32.add_zero, UInt32.add_assoc,
    show UInt32.ofNat headerBytes + 4 = UInt32.ofNat (headerBytes + 4) from rfl,
    show UInt32.ofNat 1 = (1 : UInt32) from rfl] using hEq

/-! ### Memory Framing for `NaturalRep` across Disjoint Allocations & Writes -/

/-- Construct a `MemoryState` view of a `Wasm.Mem` preserving `heapCursor` and `released`
from a prior `MemoryState` `t`, with `ResidentMemoryRel` immediate. -/
def memStateView (mem : Wasm.Mem) (cursor : Nat) (released : ReleasedBlockIndex) : MemoryState :=
  { memory := Array.ofFn (n := mem.pages * wasmPageBytes) fun i => mem.bytes i.val
    heapCursor := cursor
    released := released }

theorem memStateView_rel (mem : Wasm.Mem) (cursor : Nat) (released : ReleasedBlockIndex)
    (hCap : mem.pages * wasmPageBytes ≤ UInt32.size) :
    ResidentMemoryRel (memStateView mem cursor released) mem :=
  ⟨by simp [memStateView], by simpa [memStateView] using hCap, fun i hi => by
    simp [memStateView] at hi ⊢⟩

/-- Any memory `mem2` that agrees with `mem1` on `[w.value, w.value + 32 + 8 * (naturalLimbs n).length)`
and has `mem1.pages ≤ mem2.pages` preserves `NaturalRep`! -/
theorem naturalRep_mem_frame {t : MemoryState} {mem1 mem2 : Wasm.Mem} {w : Word32} {n : Nat}
    (hRel1 : ResidentMemoryRel t mem1)
    (hRep : NaturalRep t w n)
    (hPages : mem1.pages ≤ mem2.pages)
    (hCap2 : mem2.pages * wasmPageBytes ≤ UInt32.size)
    (hSame : ∀ x, w.value ≤ x → x < w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length →
      mem2.bytes x = mem1.bytes x) :
    ResidentMemoryRel (memStateView mem2 t.heapCursor t.released) mem2 ∧
    NaturalRep (memStateView mem2 t.heapCursor t.released) w n := by
  refine ⟨memStateView_rel mem2 t.heapCursor t.released hCap2, ?_⟩
  cases hRep with
  | immediate hFits hW => exact .immediate hFits hW
  | heap hdr hAdm =>
    set t2 := memStateView mem2 t.heapCursor t.released
    have hSizeLe : t.memory.size ≤ t2.memory.size := by
      simp only [t2, memStateView, Array.size_ofFn]
      rw [hRel1.size_eq]; exact Nat.mul_le_mul_right _ hPages
    have hByteEq : ∀ x, w.value ≤ x → x < w.value + hdr.allocationBytes.toNat →
        t2.memory.readByte x = t.memory.readByte x := by
      intro x hLo hHi
      have hAllocEq := hAdm.allocationBytes
      have hLt1 : x < t.memory.size := by
        have hLastIdx : (naturalLimbs n).length - 1 < (naturalLimbs n).length := by
          have := naturalLimbs_length_pos n; omega
        obtain ⟨u, hu⟩ : ∃ u, (naturalLimbs n)[(naturalLimbs n).length - 1]? = some u :=
          ⟨_, List.getElem?_eq_getElem hLastIdx⟩
        have hReadU := hAdm.limbAt _ _ hu
        have hS : ∀ {m : LinearMemory} {a : Nat} {v : UInt64},
            m.readUInt64 a = .ok v → a + 8 ≤ m.size := by
          intro m a v h
          unfold LinearMemory.readUInt64 at h
          simp only [bind, Except.bind] at h
          cases h0 : m.readUInt32 a with
          | error _ => rw [h0] at h; cases h
          | ok lo =>
            rw [h0] at h; dsimp only at h
            cases h1 : m.readUInt32 (a + 4) with
            | error _ => rw [h1] at h; cases h
            | ok hi =>
              unfold LinearMemory.readUInt32 LinearMemory.readByte at h1
              simp only [bind, Except.bind] at h1
              cases g0 : m[a + 4]? with
              | none => rw [g0] at h1; cases h1
              | some _ =>
                rw [g0] at h1; dsimp only at h1
                cases g1 : m[a + 5]? with
                | none => rw [g1] at h1; cases h1
                | some _ =>
                  rw [g1] at h1; dsimp only at h1
                  cases g2 : m[a + 6]? with
                  | none => rw [g2] at h1; cases h1
                  | some _ =>
                    rw [g2] at h1; dsimp only at h1
                    cases g3 : m[a + 7]? with
                    | none => rw [g3] at h1; cases h1
                    | some _ =>
                      have := (Array.getElem?_eq_some_iff.mp g3).1; omega
        have hBoundU := hS hReadU
        have hL : naturalLimbBytes = 8 := rfl
        have hPos := naturalLimbs_length_pos n
        rw [hL] at hBoundU hAllocEq
        omega
      have hLt2 : x < t2.memory.size := Nat.lt_of_lt_of_le hLt1 hSizeLe
      simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hLt1, Array.getElem?_eq_getElem hLt2]
      have hB2 : t2.memory[x] = mem2.bytes x := by simp [t2, memStateView]
      rw [hB2, hSame x hLo (by omega), hRel1.byte_eq x hLt1]
    have hHdrRead2 : t2.readLiveHeader w = .ok hdr :=
      readLiveHeader_of_bytes_eq hSizeLe hAdm.headerRead fun off hLo hHi =>
        hByteEq off hLo (by
          have := hAdm.allocationBytes
          have := naturalLimbs_length_pos n
          have : naturalLimbBytes = 8 := rfl; omega)
    have hExact2 : Header.ExactWords t2.memory w hdr :=
      exactWords_of_bytes_eq hAdm.rawHeader fun off hLo hHi =>
        hByteEq off hLo (by
          have := hAdm.allocationBytes
          have := naturalLimbs_length_pos n
          have : naturalLimbBytes = 8 := rfl; omega)
    have hLimb2 : ∀ offset limb, (naturalLimbs n)[offset]? = some limb →
        t2.memory.readUInt64 (w.value + headerBytes + naturalLimbBytes * offset) = .ok limb := by
      intro offset limb hAt
      have hOld := hAdm.limbAt offset limb hAt
      have hOffLt : offset < (naturalLimbs n).length := (List.getElem?_eq_some_iff.mp hAt).1
      have hL : naturalLimbBytes = 8 := rfl
      have hAllocEq := hAdm.allocationBytes
      have hRd32 : ∀ a, w.value ≤ a → a + 4 ≤ w.value + hdr.allocationBytes.toNat →
          t2.memory.readUInt32 a = t.memory.readUInt32 a := fun a hLo hHi => by
        unfold LinearMemory.readUInt32
        rw [hByteEq a hLo (by omega), hByteEq (a + 1) (by omega) (by omega),
          hByteEq (a + 2) (by omega) (by omega), hByteEq (a + 3) (by omega) (by omega)]
      rw [hL] at hAllocEq
      unfold LinearMemory.readUInt64 at hOld ⊢
      rw [hRd32 _ (by omega) (by rw [hL]; omega), hRd32 _ (by omega) (by rw [hL]; omega)]
      exact hOld
    exact .heap hdr {
      headerRead := hHdrRead2
      rawHeader := hExact2
      addressBase := hAdm.addressBase
      headerKind := hAdm.headerKind
      marker := hAdm.marker
      limbCount := hAdm.limbCount
      reserved2 := hAdm.reserved2
      reserved3 := hAdm.reserved3
      allocationBytes := hAdm.allocationBytes
      limbAt := hLimb2
      heapBacked := hAdm.heapBacked
      ownership := hAdm.ownership
      extent := hAdm.extent }

/-- Any write to `[dst, dst + bytes)` that is disjoint from a live `NaturalRep t w n`
preserves `NaturalRep`! -/
theorem naturalRep_disjoint_write {t : MemoryState} {mem1 mem2 : Wasm.Mem} {w : Word32} {n dst bytes : Nat}
    (hRel1 : ResidentMemoryRel t mem1)
    (hRep : NaturalRep t w n)
    (hPages : mem1.pages ≤ mem2.pages)
    (hCap2 : mem2.pages * wasmPageBytes ≤ UInt32.size)
    (hOut : ∀ x, x < dst ∨ dst + bytes ≤ x → mem2.bytes x = mem1.bytes x)
    (hDisj : w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ dst ∨
      dst + bytes ≤ w.value) :
    ResidentMemoryRel (memStateView mem2 t.heapCursor t.released) mem2 ∧
    NaturalRep (memStateView mem2 t.heapCursor t.released) w n :=
  naturalRep_mem_frame hRel1 hRep hPages hCap2 fun x hLo hHi =>
    hOut x (by rcases hDisj with h1 | h2 <;> omega)

/-- A heap-backed `NaturalRep t w n` has strictly fewer than `536870908` limbs
because its allocation fits inside Wasm32 linear memory. -/
theorem naturalRep_limbCount_lt_max {t : MemoryState} {mem : Wasm.Mem} {w : Word32} {n : Nat}
    (hRel : ResidentMemoryRel t mem) (hRep : NaturalRep t w n) :
    (naturalLimbs n).length < 536870908 := by
  cases hRep with
  | immediate hFits _ =>
    rw [NaturalRep.immediate_naturalLimbs hFits]; simp
  | heap hdr hAdm =>
    have hAlloc := hAdm.allocationBytes
    have hBase := hAdm.addressBase
    have hExt := hAdm.extent
    have hSize : t.memory.size ≤ UInt32.size := hRel.size_le
    have hLastIdx : (naturalLimbs n).length - 1 < (naturalLimbs n).length := by
      have := naturalLimbs_length_pos n; omega
    obtain ⟨u, hu⟩ : ∃ u, (naturalLimbs n)[(naturalLimbs n).length - 1]? = some u :=
      ⟨_, List.getElem?_eq_getElem hLastIdx⟩
    have hReadU := hAdm.limbAt _ _ hu
    have hBoundU : w.value + headerBytes + naturalLimbBytes * ((naturalLimbs n).length - 1) + 8 ≤ t.memory.size := by
      have hS : ∀ {m : LinearMemory} {a : Nat} {v : UInt64},
          m.readUInt64 a = .ok v → a + 8 ≤ m.size := by
        intro m a v h
        unfold LinearMemory.readUInt64 at h
        simp only [bind, Except.bind] at h
        cases h0 : m.readUInt32 a with
        | error _ => rw [h0] at h; cases h
        | ok _ =>
          rw [h0] at h; dsimp only at h
          cases h1 : m.readUInt32 (a + 4) with
          | error _ => rw [h1] at h; cases h
          | ok _ =>
            unfold LinearMemory.readUInt32 LinearMemory.readByte at h1
            simp only [bind, Except.bind] at h1
            cases g0 : m[a + 4]? with
            | none => rw [g0] at h1; cases h1
            | some _ =>
              rw [g0] at h1; dsimp only at h1
              cases g1 : m[a + 5]? with
              | none => rw [g1] at h1; cases h1
              | some _ =>
                rw [g1] at h1; dsimp only at h1
                cases g2 : m[a + 6]? with
                | none => rw [g2] at h1; cases h1
                | some _ =>
                  rw [g2] at h1; dsimp only at h1
                  cases g3 : m[a + 7]? with
                  | none => rw [g3] at h1; cases h1
                  | some _ =>
                    have := (Array.getElem?_eq_some_iff.mp g3).1; omega
      exact hS hReadU
    have hB : headerBytes = 32 := rfl
    have hL : naturalLimbBytes = 8 := rfl
    have hHB : heapBase = 1024 := rfl
    have hU : UInt32.size = 4294967296 := rfl
    have hPos := naturalLimbs_length_pos n
    rw [hB, hL] at hBoundU
    rw [hHB] at hBase
    rw [hU] at hSize
    omega

end PureLimbArithmetic

/-! ## Section 2: `StoreView` / `Allocating` / `HostedStoreRel` / `RoomStore` Dispatch for `Natural` Allocation -/

section NaturalAllocStoreBridge

/-- Exact 3-way outcome of allocating a heap `Natural` (`maxImmediatePayload < value`)
via `ResidentAllocator.allocateFunction` + writing its header and limbs (`writeNaturalBytes`),
synchronized with `allocateIn (allocateNatural · value)` on the hosted heap! -/
inductive NatAllocOutcome (n : Wasm.Module) (start g : Nat)
    (a : Store Host) (b : Store Unit) (value : Nat)
    (R : Store Host → Store Unit → Prop) (V : Type) (view : Store Unit → V)
    (full : Store Unit → Prop) : Prop where
  | allocated (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit)
      (hHost : allocateIn (allocateNatural · value) a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', rest, addr))
      (hRel' : R (setHeap (clearFailure a) s' rest) b')
      (hMem' : ∃ bMid : Store Unit,
        b' = { bMid with mem := writeNaturalBytes bMid.mem (UInt32.ofNat addr.value) value })
  | oom
      (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released
        (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) = none)
      (hFull : full (setFrontierStore b g oomFrontierMark))
      (hView : view (setFrontierStore b g oomFrontierMark) = view b)

/-- Store interface for allocating private externals (`Nat.add`, `Nat.sub`, etc.),
combining `Allocating` with `pinned` and `silent` event push. -/
structure AllocatingExternalStore {V : Type} (tgt : TargetOracle) (n : Wasm.Module)
    (start g : Nat) (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (full : Store Unit → Prop) (ends : Store Host → Prop) : Prop extends
    Allocating n R view full ends start g where
  pinned : ∀ {a b}, R a b → a.host.externals = hostedServices.externals tgt
  noFailure : ∀ {a b}, R a b → a.host.failure? = none
  silent : ∀ {a b e}, R a b → hostedServices.observe tgt e = none →
    R (replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e }) b

/-- `AllocatingExternalStore` instance for `HostedStoreRel` (semantic refinement with
`ReportImage` and `ReadableMarked`). -/
theorem allocatingExternalStore_resident {tgt : TargetOracle} {n : Wasm.Module} {T : Table}
    {slots : List Name} {init : TargetInit} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hRepLow : heapBase ≤ (reportDescriptor n).start)
    (hRepHigh : (reportDescriptor n).finish ≤ start)
    (hStartFits : start ≤ UInt32.size) :
    AllocatingExternalStore tgt n start g
      (Pinned (hostedServices.externals tgt)
        (HostedStoreRel n T start g init.world dispatch descriptors
          (ReportImage n (hostedServices.observe tgt))))
      (shows (observer n slots init)) (ReadableMarked n g) HostedExhausted where
  toAllocating :=
    let base := hostedStoreRel_allocating_observer (T := T) (slots := slots) (init := init)
      (observe := hostedServices.observe tgt) (dispatch := dispatch) (descriptors := descriptors)
      hStartBase hRepLow hRepHigh hStartFits
    { store := fun r => base.store r.1
      startBase := base.startBase
      startLe := fun r => base.startLe r.1
      releasedAbove := fun r => base.releasedAbove r.1
      frontier := fun r => base.frontier r.1
      pageAlign := fun r => base.pageAlign r.1
      zeroTail := fun r => base.zeroTail r.1
      cap := fun r => base.cap r.1
      clear := fun r => ⟨base.clear r.1, r.2⟩
      keep := fun r sv' s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 =>
        ⟨base.keep r.1 sv' s1 s2 s3 s4 s5 s6 s7 s8 s9 s10, r.2⟩
      oom := fun r => base.oom r.1
      endsIsOom := base.endsIsOom }
  pinned r := r.2
  noFailure r := r.1.noFailure
  silent r hObs :=
    ⟨{ store := ⟨r.1.store.memory, r.1.store.lists, r.1.store.frontier⟩
       startBase := r.1.startBase
       startLe := r.1.startLe
       releasedAbove := r.1.releasedAbove
       frontier := r.1.frontier
       pageAlign := r.1.pageAlign
       zeroTail := r.1.zeroTail
       cap := r.1.cap
       separate := r.1.separate
       distinct := r.1.distinct
       globals := r.1.globals
       world := r.1.world
       low := r.1.low.silent hObs
       dispatchEq := r.1.dispatchEq
       descriptorsEq := r.1.descriptorsEq
       noFailure := rfl }, r.2⟩

/-- `AllocatingExternalStore` instance for `RoomStore` (headroom simulation with
`RoomLowInv` and `b.memoryCap n 0 = Wasm.Module.memoryHardCap`). -/
theorem allocatingExternalStore_room {tgt : TargetOracle} {n : Wasm.Module} {T : Table}
    {init : TargetInit} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHeaderRoom : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size) :
    AllocatingExternalStore tgt n start g
      (Pinned (hostedServices.externals tgt)
        (RoomStore n T start g init.world dispatch descriptors))
      (shows (observer n [] init)) (fun _ : Store Unit => True) (fun _ : Store Host => False) where
  toAllocating :=
    let base := roomAllocating (n := n) (T := T) (init := init) (start := start) (g := g)
      (world0 := init.world) (dispatch := dispatch) (descriptors := descriptors)
      hStartBase hLow hHeaderRoom hHigh hFits
    { store := fun r => base.store r.1
      startBase := base.startBase
      startLe := fun r => base.startLe r.1
      releasedAbove := fun r => base.releasedAbove r.1
      frontier := fun r => base.frontier r.1
      pageAlign := fun r => base.pageAlign r.1
      zeroTail := fun r => base.zeroTail r.1
      cap := fun r => base.cap r.1
      clear := fun r => ⟨base.clear r.1, r.2⟩
      keep := fun r sv' s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 =>
        ⟨base.keep r.1 sv' s1 s2 s3 s4 s5 s6 s7 s8 s9 s10, r.2⟩
      oom := fun r => base.oom r.1
      endsIsOom := base.endsIsOom }
  pinned r := r.2
  noFailure r := r.1.1.noFailure
  silent r hidden :=
    ⟨⟨{ store := ⟨r.1.1.store.memory, r.1.1.store.lists, r.1.1.store.frontier⟩
        startBase := r.1.1.startBase
        startLe := r.1.1.startLe
        releasedAbove := r.1.1.releasedAbove
        frontier := r.1.1.frontier
        pageAlign := r.1.1.pageAlign
        zeroTail := r.1.1.zeroTail
        cap := r.1.1.cap
        separate := r.1.1.separate
        distinct := r.1.1.distinct
        globals := r.1.1.globals
        world := r.1.1.world
        low := r.1.1.low.silent hidden
        dispatchEq := r.1.1.dispatchEq
        descriptorsEq := r.1.1.descriptorsEq
        noFailure := rfl }, r.1.2⟩, r.2⟩

/-- Exact byte size of a heap `Natural` (`maxImmediatePayload < value`) equals
`32 + 8 * (naturalLimbs value).length` and equals `naturalAllocationBytes value`. -/
theorem naturalAllocationBytes_heap_eq {value : Nat} (hLarge : maxImmediatePayload < value) :
    naturalAllocationBytes value = headerBytes + naturalLimbBytes * (naturalLimbs value).length ∧
    align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) =
      headerBytes + naturalLimbBytes * (naturalLimbs value).length := by
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hNotSmall : ¬ value ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
    have : maxImmediatePayload = Fir.LeanIR.Impure.maxTaggedPayload := rfl; omega
  have hAl : align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) =
      headerBytes + naturalLimbBytes * (naturalLimbs value).length := by
    simp only [align8, hB, hL]; omega
  refine ⟨?_, hAl⟩
  unfold naturalAllocationBytes
  rw [ite_eq_right hNotSmall, hAl]

/-- On `RoomStore` (`b.memoryCap n 0 = Wasm.Module.memoryHardCap`), whenever the frontier has
room for `naturalAllocationBytes value` (`s.heapCursor + bytes < wordModulus`),
the limb count is `< 536870908`, `s.heapCursor + bytes < UInt32.size`, AND
`pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0` — ruling out OOM unconditionally! -/
theorem roomStore_natural_no_oom {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} {value : Nat}
    (hRoom : RoomStore n T start g world0 dispatch descriptors a b)
    (hLarge : maxImmediatePayload < value)
    (hBudget : a.host.runtime.heap.heapCursor + naturalAllocationBytes value < wordModulus) :
    let bytes := align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)
    (naturalLimbs value).length < 536870908 ∧
    a.host.runtime.heap.heapCursor + bytes < UInt32.size ∧
    pagesFor (a.host.runtime.heap.heapCursor + bytes) ≤ b.memoryCap n 0 := by
  have ⟨hNatEq, hAl⟩ := naturalAllocationBytes_heap_eq hLarge
  have hU : UInt32.size = 4294967296 := rfl
  have hW : wordModulus = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
    Nat.le_trans hRoom.1.startBase hRoom.1.startLe
  have hHB : heapBase = 1024 := rfl
  have hFit : a.host.runtime.heap.heapCursor +
      align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) < UInt32.size := by
    rw [hAl, ← hNatEq]; omega
  have hFitRaw : a.host.runtime.heap.heapCursor + (32 + 8 * (naturalLimbs value).length) < 4294967296 := by
    rw [hAl, hB, hL, hU] at hFit; exact hFit
  refine ⟨by rw [hHB] at hBase; omega, hFit, ?_⟩
  rw [hRoom.2]
  unfold pagesFor wasmPageBytes Wasm.Module.memoryHardCap
  omega

/-- Master reuse / bump / OOM allocation dispatcher for ANY heap `Natural` (`maxImmediatePayload < value`)
with `(naturalLimbs value).length < 536870908`:
- If `takeExact bytes = some (blk, rest)`: `allocateFunction` reuses `blk`, `writeNaturalBytes`
  produces exact `allocateIn (allocateNatural · value)` and preserves `R` + disjointness from
  every live block in `a.host.runtime.heap`!
- If `takeExact bytes = none` and memory + `memoryCap` have room: `allocateFunction` bumps to
  `frontier + bytes`, `writeNaturalBytes` produces exact `allocateIn (allocateNatural · value)`
  and preserves `R` + disjointness from `[0, frontier)`!
- Otherwise: `allocateFunction` traps cleanly in `setFrontierStore b g oomFrontierMark` with
  `"unreachable"`, satisfying `alloc.oom`! -/
theorem natural_allocBlock_dispatch {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {value : Nat}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hLarge : maxImmediatePayload < value)
    (hCountLt : (naturalLimbs value).length < 536870908) :
    let s := a.host.runtime.heap
    let bytes := align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)
    (∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b1 : Store Unit),
      allocateIn (allocateNatural · value) s.released s = .ok (s', rest, addr) ∧
      addr.value + bytes < UInt32.size ∧
      addr.value + bytes ≤ b1.mem.pages * wasmPageBytes ∧
      b.mem.pages ≤ b1.mem.pages ∧
      b1.mem.pages * wasmPageBytes ≤ UInt32.size ∧
      (∀ x, (addr.value ≤ x ∧ x < addr.value + bytes) ∨
        (∀ y, heapBase ≤ y → y < s.heapCursor → (∀ r ∈ s.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
          b1.mem.bytes y = b.mem.bytes y)) ∧
      (∀ r ∈ s.released, r.address.value ≠ addr.value →
        addr.value + bytes ≤ r.address.value ∨ r.address.value + r.bytes ≤ addr.value) ∧
      (s.heapCursor ≤ addr.value ∨ ∃ blk ∈ s.released, blk.address = addr ∧ blk.bytes = bytes) ∧
      Wasm.TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
        (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)]) ∧
      R (setHeap (clearFailure a) s' rest)
        { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) value }) ∨
    (ReleasedBlockIndex.takeExact s.released bytes = none ∧
      (UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))) ∧
      (∃ fuel, ∀ more ≥ fuel,
        Wasm.run more n allocFnIdx b [.i32 (UInt32.ofNat bytes)] {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b) := by
  set s := a.host.runtime.heap
  set bytes := align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hAl : bytes = 32 + 8 * (naturalLimbs value).length := by
    simp only [bytes, align8, hB, hL]; omega
  have hBytesSmall : bytes < UInt32.size := by omega
  have hLimbsSmall : (naturalLimbs value).length < UInt32.size := by omega
  have hLeast : headerBytes ≤ bytes := by omega
  have hAligned : bytes % 8 = 0 := by omega
  have sv := alloc.store rel
  have hStartLe := alloc.startLe rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase hStartLe
  have hSF := alloc.frontier rel
  have hSpec := bigNatural_objectWriteSpec hLarge hLimbsSmall hBytesSmall
  cases hTake : ReleasedBlockIndex.takeExact s.released bytes with
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    left
    obtain ⟨place, linkVal, hPlace, hBlkBytes', _, _, _, _, hLists1, hRuns⟩ :=
      allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound hTake
    obtain ⟨s', hAllocIn, sv', hSF', hPage', hCur', hRestAbove, hZero', hReport'⟩ :=
      storeView_alloc_reuse hSpec sv alloc.startBase (alloc.releasedAbove rel) hSF
        (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hPlace hLists1
    obtain ⟨before, after, hRelEq, _, _, hBlkBytes⟩ := takeExact_split hTake
    have hBlkMem : blk ∈ s.released := by rw [hRelEq]; simp
    have hDeadBlk := sv.lists.dead blk hBlkMem
    have hLimBlk : blk.address.value + blk.bytes ≤ s.heapCursor := hDeadBlk.limit
    have hFitsCur : s.heapCursor < UInt32.size := sv.lists.fits
    obtain ⟨t, hRelT, hMirT⟩ := sv.memory
    have hCurInB : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelT.size_eq, ← hMirT.cursor]; exact hMirT.frontier.cursorInBounds
    have hCapB : b.mem.pages * wasmPageBytes ≤ UInt32.size := by
      rw [← hRelT.size_eq]; exact hRelT.size_le
    let b1 : Store Unit := { b with mem := b.mem.write32 place linkVal }
    have hB1Pages : b1.mem.pages = b.mem.pages := rfl
    have hLiveUnchanged : ∀ y, heapBase ≤ y → y < s.heapCursor →
        (∀ r ∈ s.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
        b1.mem.bytes y = b.mem.bytes y := by
      intro y hLo _ hNotRel
      apply mem_write32_byte_outside
      rcases hPlace with rfl | ⟨r, hr, rfl⟩
      · have hSlotLt : slot bytes < 256 := slot_lt bytes
        have hEnt := entry_toNat hSlotLt
        have hHB : heapBase = 1024 := rfl; omega
      · have hPerm := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
        have hrMem : r ∈ s.released := hPerm.mem_iff.mpr (List.mem_cons_of_mem _ hr)
        have hDeadR := sv.lists.dead r hrMem
        have hDeadLim : r.address.value + r.bytes ≤ s.heapCursor := hDeadR.limit
        have hLeastR := hMirT.least r hrMem
        have hB : headerBytes = 32 := rfl
        have hAux3 : headerAux3Offset = 28 := rfl
        have hHeader : headerBytes = 32 := rfl
        have hLink : (linkAt r).toNat = r.address.value + headerAux3Offset := by
          unfold linkAt; unfold leastReusable at hLeastR; exact UInt32.toNat_ofNat_of_lt' (by omega)
        have hDisj := hNotRel r hrMem
        unfold leastReusable at hLeastR
        omega
    have hBlkDisj : ∀ r ∈ s.released, r.address.value ≠ blk.address.value →
        blk.address.value + bytes ≤ r.address.value ∨ r.address.value + r.bytes ≤ blk.address.value := by
      intro r hr hNe
      have hPerm := takeExact_perm (ReleasedBlockIndex.takeExact_sound hTake)
      have hPW : (blk :: rest).Pairwise Apart := (hPerm.pairwise_iff Apart.symm).mp sv.lists.apart
      rcases List.mem_cons.mp (hPerm.mem_iff.mp hr) with rfl | hrRest
      · exact absurd rfl hNe
      · have hAp := (List.pairwise_cons.mp hPW).1 r hrRest
        unfold Apart at hAp; rw [← hBlkBytes]; exact hAp
    have hFront' : ({ s' with released := rest } : MemoryState).FrontierInvariant :=
      ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
    have hCap' : ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).mem.pages ≤
        ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).memoryCap n 0 := by
      simpa only [writeNaturalBytes_pages, hB1Pages, Wasm.Store.memoryCap] using alloc.cap rel
    have hR' := alloc.keep rel sv' (by rw [hCur']; exact hStartLe) hRestAbove hFront' hPage'
      hZero' hCap' rfl rfl (fun _ _ => rfl) hReport'
    exact ⟨s', rest, blk.address, b1, hAllocIn, by omega, by rw [hB1Pages]; omega,
      Nat.le_of_eq hB1Pages.symm, by rw [hB1Pages]; exact hCapB,
      fun _ => .inr hLiveUnchanged, hBlkDisj, .inr ⟨blk, hBlkMem, rfl, hBlkBytes⟩, hRuns, hR'⟩
  | none =>
    by_cases hOom : UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))
    · right
      have hTrap := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound
        memory32 hTake hLeast hAligned hBytesSmall hOom
      have ⟨hFull, hView⟩ := alloc.oom rel
      exact ⟨hTake, hOom, hTrap, hFull, hView⟩
    · left
      have hFits : s.heapCursor + bytes < UInt32.size := by omega
      have hRoom : pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0 := by
        have hCapOld := alloc.cap rel; omega
      obtain ⟨hHere1, hLists1, hCapB1, hRuns⟩ :=
        allocBlock_storeView_bump sv hBase (alloc.cap rel) allocAdapted allocNotImport allocFound
          memory32 hTake hLeast hAligned hFits hRoom
      obtain ⟨s', hFrontLt, hAllocIn, sv', hSF', hPage', hCur', hZero', hReport'⟩ :=
        storeView_alloc_bump hSpec sv alloc.startBase hStartLe hSF (alloc.pageAlign rel)
          (alloc.zeroTail rel) hTake hFits
      let b1 := bumped b g (s.heapCursor + bytes)
      have hB1PagesGe : b.mem.pages ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_left ..
      have hPagesForGe : pagesFor (s.heapCursor + bytes) ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_right ..
      have hEndInB1 : s.heapCursor + bytes ≤ b1.mem.pages * wasmPageBytes := by
        have hP : s.heapCursor + bytes ≤ pagesFor (s.heapCursor + bytes) * wasmPageBytes := by
          unfold pagesFor wasmPageBytes; omega
        exact Nat.le_trans hP (Nat.mul_le_mul_right _ hPagesForGe)
      have hB1Cap : b1.mem.pages * wasmPageBytes ≤ UInt32.size := by
        have hP : pagesFor (s.heapCursor + bytes) * wasmPageBytes ≤ UInt32.size := by
          unfold pagesFor wasmPageBytes; omega
        obtain ⟨t, hRelT, _⟩ := sv.memory
        have hOldCap : b.mem.pages * wasmPageBytes ≤ UInt32.size := by
          rw [← hRelT.size_eq]; exact hRelT.size_le
        simp only [b1, bumped, setFrontierStore]
        by_cases hM : b.mem.pages ≤ pagesFor (s.heapCursor + bytes)
        · rw [Nat.max_eq_right hM]; exact hP
        · rw [Nat.max_eq_left (Nat.le_of_not_le hM)]; exact hOldCap
      have hB1Bytes : ∀ y, b1.mem.bytes y = b.mem.bytes y := fun _ => rfl
      have hDisjRel : ∀ r ∈ s.released, r.address.value ≠ s.heapCursor →
          s.heapCursor + bytes ≤ r.address.value ∨ r.address.value + r.bytes ≤ s.heapCursor :=
        fun r hr _ => .inr (sv.lists.dead r hr).limit
      have hCap' : ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat s.heapCursor) value } : Store Unit).mem.pages ≤
          ({ b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat s.heapCursor) value } : Store Unit).memoryCap n 0 := by
        simpa only [writeNaturalBytes_pages, Wasm.Store.memoryCap] using hCapB1
      have hFront' : ({ s' with released := s.released } : MemoryState).FrontierInvariant :=
        ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
      obtain ⟨hGF1, hGF2, hGF3⟩ := bumped_globals_frame b g (s.heapCursor + bytes)
        (writeNaturalBytes b1.mem (UInt32.ofNat s.heapCursor) value)
      have hR' := alloc.keep rel sv' (by rw [hCur']; omega) (alloc.releasedAbove rel) hFront' hPage'
        hZero' hCap' hGF1 hGF2 hGF3 hReport'
      exact ⟨s', s.released, ⟨s.heapCursor, hFrontLt⟩, b1, hAllocIn, hFits, hEndInB1,
        hB1PagesGe, hB1Cap, fun _ => .inr (fun y _ _ _ => hB1Bytes y), hDisjRel, .inl (Nat.le_refl _),
        hRuns, hR'⟩

end NaturalAllocStoreBridge

/-! ## Section 3A: Allocating & Accessor Callee Execution Proofs -/

section CalleeExecA

mutual
/-- Self-contained computable instruction adapter supporting `.loop`, `.br`, `.i64ExtendI32U`,
`.i32WrapI64`, and all scalar/memory/control instructions used in `ResidentBigNumeric`. -/
private def adaptBigInstr (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : Fir.Wasm.Instruction → Option Wasm.Instruction
  | .i32Const _ v => some (.const v)
  | .localGet fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localGetObject fv => (FirTalos.findFVar? locals fv).map .localGet
  | .localSet fv => (FirTalos.findFVar? locals fv).map .localSet
  | .globalGet i _ => some (.globalGet i)
  | .globalSet i _ => some (.globalSet i)
  | .call (.declaration nm) => (calls.lookup nm).map .call
  | .i32Eqz => some .eqz
  | .i32Eq => some .eq
  | .i32Ne => some .ne
  | .i32LtU => some .ltU
  | .i32GtU => some .gtU
  | .i32Add => some .add
  | .i32Sub => some .sub
  | .i32And => some .and
  | .i32ShrU => some .shrU
  | .i64ExtendI32U _ => some .extendUI32
  | .i32WrapI64 _ => some .wrapI64
  | .i32Load _ off => some (.load32 off)
  | .i32Load8U _ off => some (.load8U off)
  | .i32Store _ off => some (.store32 off)
  | .i32Store8 _ off => some (.store8 off)
  | .block l body => (adaptBigInstrs locals calls (some l :: labels) body).map (.block 0 0)
  | .loop l body => (adaptBigInstrs locals calls (some l :: labels) body).map (.loop 0 0)
  | .ifElse t e =>
      match adaptBigInstrs locals calls (none :: labels) t,
            adaptBigInstrs locals calls (none :: labels) e with
      | some wt, some we => some (.iff 0 0 wt we)
      | _, _ => none
  | .br l => (FirTalos.findLabel? labels l).map .br
  | .ret => some .ret
  | .unreachable => some .unreachable
  | _ => none

private def adaptBigInstrs (locals : List (FVarId × AbiKind)) (calls : List (Name × Nat))
    (labels : FirTalos.LabelContext) : List Fir.Wasm.Instruction → Option Wasm.Program
  | [] => some []
  | i :: is =>
      match adaptBigInstr locals calls labels i, adaptBigInstrs locals calls labels is with
      | some w, some ws => some (w :: ws)
      | _, _ => none
end

private theorem lookup_mem_big {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (k : α) (v : β), l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: xs, k, v, h => by
      simp only [List.lookup] at h
      by_cases hk : (k == a) = true
      · simp only [hk, Option.some.injEq] at h
        have ha : k = a := eq_of_beq hk
        subst ha; subst h; exact List.mem_cons_self
      · simp only [hk] at h
        exact List.mem_cons_of_mem _ (lookup_mem_big xs k v h)

mutual
private theorem adaptBigInstr_sound (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (L : FirTalos.LabelContext) : ∀ (i : Fir.Wasm.Instruction) (w : Wasm.Instruction),
    adaptBigInstr (f.params.toList ++ f.locals.toList) calls L i = some w →
    FirTalos.instruction sm f L i = .ok w
  | .i32Const _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .localGet _, _, h => by
      simp only [adaptBigInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .localGetObject _, _, h => by
      simp only [adaptBigInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .localSet _, _, h => by
      simp only [adaptBigInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .globalGet _ _, _, h => by cases h; unfold FirTalos.instruction; rfl
  | .globalSet _ _, _, h => by cases h; unfold FirTalos.instruction; rfl
  | .call (.declaration _), _, h => by
      simp only [adaptBigInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hLk, rfl⟩ := h
      have hMem := lookup_mem_big calls _ idx hLk
      simp [FirTalos.instruction, hCalls _ hMem, pure, Except.pure]
  | .i32Eqz, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Eq, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Ne, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32LtU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32GtU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Add, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Sub, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32And, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32ShrU, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64ExtendI32U _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32WrapI64 _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Load _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Load8U _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Store _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i32Store8 _ _, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .block l body, _, h => by
      simp only [adaptBigInstr, Option.map_eq_some_iff] at h
      obtain ⟨wb, hB, rfl⟩ := h
      simp [FirTalos.instruction, adaptBigInstrs_sound sm f calls hCalls (some l :: L) body wb hB,
        Bind.bind, Except.bind, pure, Except.pure]
  | .loop l body, _, h => by
      simp only [adaptBigInstr, Option.map_eq_some_iff] at h
      obtain ⟨wb, hB, rfl⟩ := h
      simp [FirTalos.instruction, adaptBigInstrs_sound sm f calls hCalls (some l :: L) body wb hB,
        Bind.bind, Except.bind, pure, Except.pure]
  | .ifElse t e, _, h => by
      simp only [adaptBigInstr] at h
      cases ht : adaptBigInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) t with
      | none => simp [ht] at h
      | some wt =>
        cases he : adaptBigInstrs (f.params.toList ++ f.locals.toList) calls (none :: L) e with
        | none => simp [ht, he] at h
        | some we =>
          simp only [ht, he, Option.some.injEq] at h; subst h
          simp [FirTalos.instruction,
            adaptBigInstrs_sound sm f calls hCalls (none :: L) t wt ht,
            adaptBigInstrs_sound sm f calls hCalls (none :: L) e we he,
            Bind.bind, Except.bind, pure, Except.pure]
  | .br l, _, h => by
      simp only [adaptBigInstr, Option.map_eq_some_iff] at h
      obtain ⟨idx, hIdx, rfl⟩ := h; simp [FirTalos.instruction, hIdx, pure, Except.pure]
  | .ret, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .unreachable, _, h => by cases h; simp [FirTalos.instruction, pure, Except.pure]
  | .i64Const _ _, _, h | .f32Const _, _, h | .f64Const _, _, h | .call (.runtime _), _, h
  | .i32LtS, _, h | .i32GtS, _, h | .i32LeS, _, h | .i32LeU, _, h | .i32GeS, _, h | .i32GeU, _, h
  | .i32Clz, _, h | .i32Ctz, _, h | .i32Popcnt, _, h | .i32Mul, _, h | .i32DivS, _, h | .i32DivU, _, h
  | .i32RemS, _, h | .i32RemU, _, h | .i32Or, _, h | .i32Xor, _, h | .i32Shl, _, h | .i32ShrS, _, h
  | .i32Rotl, _, h | .i32Rotr, _, h | .i64Eqz, _, h | .i64Eq, _, h | .i64Ne, _, h | .i64LtS, _, h
  | .i64LtU, _, h | .i64GtS, _, h | .i64GtU, _, h | .i64LeS, _, h | .i64LeU, _, h | .i64GeS, _, h
  | .i64GeU, _, h | .i64Clz, _, h | .i64Ctz, _, h | .i64Popcnt, _, h | .i64Add, _, h | .i64Sub, _, h
  | .i64Mul, _, h | .i64DivS, _, h | .i64DivU, _, h | .i64RemS, _, h | .i64RemU, _, h | .i64And, _, h
  | .i64Or, _, h | .i64Xor, _, h | .i64Shl, _, h | .i64ShrS, _, h | .i64ShrU, _, h | .i64Rotl, _, h
  | .i64Rotr, _, h | .f32Eq, _, h | .f32Ne, _, h | .f32Lt, _, h | .f32Gt, _, h | .f32Le, _, h
  | .f32Ge, _, h | .f32Abs, _, h | .f32Neg, _, h | .f32Ceil, _, h | .f32Floor, _, h | .f32Trunc, _, h
  | .f32Nearest, _, h | .f32Sqrt, _, h | .f32Add, _, h | .f32Sub, _, h | .f32Mul, _, h | .f32Div, _, h
  | .f32Min, _, h | .f32Max, _, h | .f32Copysign, _, h | .f64Eq, _, h | .f64Ne, _, h | .f64Lt, _, h
  | .f64Gt, _, h | .f64Le, _, h | .f64Ge, _, h | .f64Abs, _, h | .f64Neg, _, h | .f64Ceil, _, h
  | .f64Floor, _, h | .f64Trunc, _, h | .f64Nearest, _, h | .f64Sqrt, _, h | .f64Add, _, h
  | .f64Sub, _, h | .f64Mul, _, h | .f64Div, _, h | .f64Min, _, h | .f64Max, _, h | .f64Copysign, _, h
  | .i32Load8S _ _, _, h | .i32Load16S _ _, _, h | .i32Load16U _ _, _, h | .i64Load _ _, _, h
  | .i64Load8S _ _, _, h | .i64Load8U _ _, _, h | .i64Load16S _ _, _, h | .i64Load16U _ _, _, h
  | .i64Load32S _ _, _, h | .i64Load32U _ _, _, h | .f32Load _, _, h | .f64Load _, _, h
  | .i32Store16 _ _, _, h | .i64Store _ _, _, h | .i64Store8 _ _, _, h | .i64Store16 _ _, _, h
  | .i64Store32 _ _, _, h | .f32Store _, _, h | .f64Store _, _, h | .memorySize, _, h | .memoryGrow, _, h
  | .i64ExtendI32S _, _, h | .i32Extend8S _, _, h
  | .i32Extend16S _, _, h | .i64Extend8S _, _, h | .i64Extend16S _, _, h | .i64Extend32S _, _, h
  | .f32ConvertI32S, _, h | .f32ConvertI32U, _, h | .f32ConvertI64S, _, h | .f32ConvertI64U, _, h
  | .f64ConvertI32S, _, h | .f64ConvertI32U, _, h | .f64ConvertI64S, _, h | .f64ConvertI64U, _, h
  | .i32TruncF32S _, _, h | .i32TruncF32U _, _, h | .i32TruncF64S _, _, h | .i32TruncF64U _, _, h
  | .i64TruncF32S _, _, h | .i64TruncF32U _, _, h | .i64TruncF64S _, _, h | .i64TruncF64U _, _, h
  | .i32TruncSatF32S _, _, h | .i32TruncSatF32U _, _, h | .i32TruncSatF64S _, _, h
  | .i32TruncSatF64U _, _, h | .i64TruncSatF32S _, _, h | .i64TruncSatF32U _, _, h
  | .i64TruncSatF64S _, _, h | .i64TruncSatF64U _, _, h | .f32DemoteF64, _, h | .f64PromoteF32, _, h
  | .i32ReinterpretF32 _, _, h | .i64ReinterpretF64 _, _, h | .f32ReinterpretI32 _, _, h
  | .f64ReinterpretI64 _, _, h => by cases h

private theorem adaptBigInstrs_sound (sm : Fir.Wasm.Module) (f : Fir.Wasm.Function)
    (calls : List (Name × Nat))
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (L : FirTalos.LabelContext) : ∀ (is : List Fir.Wasm.Instruction) (ws : Wasm.Program),
    adaptBigInstrs (f.params.toList ++ f.locals.toList) calls L is = some ws →
    FirTalos.instructions sm f L is = .ok ws
  | [], _, h => by cases h; simp [FirTalos.instructions, pure, Except.pure]
  | i :: is, _, h => by
      simp only [adaptBigInstrs] at h
      cases h1 : adaptBigInstr (f.params.toList ++ f.locals.toList) calls L i with
      | none => simp [h1] at h
      | some w =>
        cases h2 : adaptBigInstrs (f.params.toList ++ f.locals.toList) calls L is with
        | none => simp [h1, h2] at h
        | some ws =>
          simp only [h1, h2, Option.some.injEq] at h; subst h
          have hw := adaptBigInstr_sound sm f calls hCalls L i w h1
          have hws := adaptBigInstrs_sound sm f calls hCalls L is ws h2
          simp [FirTalos.instructions, hw, hws, Bind.bind, Except.bind, pure, Except.pure]
end

/-- `Same`-aware adaptation bridge combining `function_decomp_of_same` with `adaptBigInstrs_sound`. -/
theorem adapted_body_of_same_map {sm : Fir.Wasm.Module} {f actual : Fir.Wasm.Function}
    {g : Wasm.Function} {prog : Wasm.Program} (calls : List (Name × Nat))
    (same : Same f actual)
    (hAdapt : FirTalos.function sm actual = .ok g)
    (hCalls : ∀ p ∈ calls, FirTalos.callIndex? sm (.declaration p.1) = some p.2)
    (hEq : adaptBigInstrs (f.params.toList ++ f.locals.toList) calls [] f.body = some prog) :
    g.params = f.params.toList.map (fun b => FirTalos.abiKind b.2) ∧
    g.locals = f.locals.toList.map (fun b => FirTalos.abiKind b.2) ∧
    g.results = f.results.toList.map FirTalos.abiKind ∧
    g.body = prog ++ FirTalos.functionTerminal sm actual :=
  function_decomp_of_same same hAdapt (adaptBigInstrs_sound sm f calls hCalls [] f.body prog hEq)

/-- When a function has no local variables (`f.locals = #[]`), `Same f actual` implies `actual = f`. -/
theorem same_eq_of_locals_empty {f actual : Fir.Wasm.Function}
    (same : Same f actual) (hEmpty : f.locals = #[]) : actual = f := by
  have hLocEmpty : actual.locals = #[] := by
    have hS := same.locals
    rw [hEmpty] at hS
    simp only [FirTalos.Linker.slots, List.map_nil] at hS
    have hLen : actual.locals.toList.length = 0 := by
      have := congrArg List.length hS; simpa using this
    exact Array.ext_getElem? (fun i => by
      have hSz : actual.locals.size = 0 := by simpa using hLen
      simp [Array.getElem?_eq_none (by omega : actual.locals.size ≤ i)])
  have h1 := same.name; have h2 := same.params; have h3 := same.results; have h4 := same.body
  cases f; cases actual
  dsimp only at h1 h2 h3 h4 hLocEmpty hEmpty
  subst h1; subst h2; subst h3; subst h4; subst hLocEmpty; subst hEmpty
  rfl

/-- `ResidentNumeric.allocateOneLimbFunction` writes a canonical 1-limb `Natural` header and
payload words `(low, high)` into the freshly allocated 40-byte block, matching `writeNaturalBytes`! -/
theorem allocateOneLimb_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {value : Nat} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hLt64 : value < UInt64.size)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hAddrFit : addr.toNat + (headerBytes + naturalLimbBytes) ≤ UInt32.size)
    (hAddrIn : addr.toNat + (headerBytes + naturalLimbBytes) ≤ b1.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat value).toUInt32,
        .i32 0, .i32 bigNaturalMarker, .i32 1, .i32 liveFlag,
        .i32 ObjectKind.natural.code] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := writeNaturalBytes b1.mem addr value } ∧
        out = .i32 addr :: tail) := by
  have hBody : gf.body = [
      .const (UInt32.ofNat (headerBytes + naturalLimbBytes)),
      .call allocIdx, .localSet 7,
      .localGet 7, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 7, .localGet 1, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 7, .localGet 2, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 7, .const (UInt32.ofNat (headerBytes + naturalLimbBytes)),
        .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 7, .localGet 3, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 7, .const 1, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 7, .localGet 4, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 7, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .localGet 7, .localGet 5, .store32 (UInt32.ofNat headerBytes),
      .localGet 7, .localGet 6, .store32 (UInt32.ofNat (headerBytes + 4)),
      .localGet 7, .ret] ++
      FirTalos.functionTerminal sm ResidentNumeric.allocateOneLimbFunction :=
    adapted_body_of_map [(allocateName, allocIdx)] hAdapt (by simp [hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 7 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.allocateOneLimbFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentNumeric.allocateOneLimbFunction]
  have hLoc : gf.locals = [.i32] := by
    simp [hSig.2.1, ResidentNumeric.allocateOneLimbFunction, FirTalos.abiKind, FirTalos.valueType,
      AbiKind.valueType]
  have hIn : ∀ off : Nat, off ≤ 36 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b1.mem.pages * 65536) := fun off ho => by
    have hU : UInt32.size = 4294967296 := rfl
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    unfold wasmPageBytes headerBytes naturalLimbBytes at hAddrIn; omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn12 := hIn headerAllocationBytesOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  have hIn32 := hIn headerBytes (by decide)
  have hIn36 := hIn (headerBytes + 4) (by decide)
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat value).toUInt32,
        .i32 0, .i32 bigNaturalMarker, .i32 1, .i32 liveFlag,
        .i32 ObjectKind.natural.code] ++ tail).take gf.numParams).reverse =
      { params := [.i32 ObjectKind.natural.code, .i32 liveFlag, .i32 1, .i32 bigNaturalMarker,
          .i32 0, .i32 (UInt64.ofNat value).toUInt32,
          .i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32],
        locals := [.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_const_cons]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro b1' _ ⟨hB1', rfl⟩; subst b1'
  have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_store32_cons, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil,
    show 0 < 7 by decide, show 1 < 7 by decide, show 2 < 7 by decide, show 3 < 7 by decide,
    show 4 < 7 by decide, show 5 < 7 by decide, show 6 < 7 by decide,
    show ¬ (7 < 7) by decide, show 7 < 7 + 1 by decide, show 7 - 7 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8, ite_eq_right hIn12,
    ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24, ite_eq_right hIn28,
    ite_eq_right hIn32, ite_eq_right hIn36,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  have hEqMem := writeOneLimb_eq_writeNaturalBytes b1.mem addr value hLt64 hAddrFit
  exact ⟨congrArg (fun m => { b1 with mem := m }) (by simpa only [writeHeader32] using hEqMem), trivial⟩

/-- OOM trap propagation through `ResidentNumeric.allocateOneLimbFunction`. -/
theorem allocateOneLimb_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx allocIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {k f rc mk a2 lo hi : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 hi, .i32 lo, .i32 a2, .i32 mk, .i32 rc, .i32 f, .i32 k] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [
      .const (UInt32.ofNat (headerBytes + naturalLimbBytes)),
      .call allocIdx, .localSet 7,
      .localGet 7, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 7, .localGet 1, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 7, .localGet 2, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 7, .const (UInt32.ofNat (headerBytes + naturalLimbBytes)),
        .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 7, .localGet 3, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 7, .const 1, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 7, .localGet 4, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 7, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .localGet 7, .localGet 5, .store32 (UInt32.ofNat headerBytes),
      .localGet 7, .localGet 6, .store32 (UInt32.ofNat (headerBytes + 4)),
      .localGet 7, .ret] ++
      FirTalos.functionTerminal sm ResidentNumeric.allocateOneLimbFunction :=
    adapted_body_of_map [(allocateName, allocIdx)] hAdapt (by simp [hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 7 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.allocateOneLimbFunction]
  have hLoc : gf.locals = [.i32] := by
    simp [hSig.2.1, ResidentNumeric.allocateOneLimbFunction, FirTalos.abiKind, FirTalos.valueType,
      AbiKind.valueType]
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 hi, .i32 lo, .i32 a2, .i32 mk, .i32 rc, .i32 f,
        .i32 k] ++ tail).take gf.numParams).reverse =
      { params := [.i32 k, .i32 f, .i32 rc, .i32 mk, .i32 a2, .i32 lo, .i32 hi],
        locals := [.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_const_cons]
  exact wp_call_trap hAllocOom rfl

/-- `ResidentNumeric.makeNaturalFunction` for ANY 1-limb value (`maxImmediatePayload < value < 2^64`):
allocates a 40-byte canonical `Natural` via `allocateOneLimbFunction`! -/
theorem makeNatural_oneLimb_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oneLimbIdx allocIdx : Nat} {gf gOne : Wasm.Function}
    {b b1 : Wasm.Store Unit} {value : Nat} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOneAdapt : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gOne)
    (hOneFound : n.funcs[oneLimbIdx]? = some gOne)
    (hLarge : maxImmediatePayload < value)
    (hLt64 : value < UInt64.size)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hAddrFit : addr.toNat + (headerBytes + naturalLimbBytes) ≤ UInt32.size)
    (hAddrIn : addr.toNat + (headerBytes + naturalLimbBytes) ≤ b1.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat value).toUInt32] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := writeNaturalBytes b1.mem addr value } ∧
        out = .i32 addr :: tail) := by
  have hBody : gf.body = [
      .localGet 1, .const 0, .eq,
      .iff 0 0
        [.localGet 0, .const 2147483648, .ltU,
         .iff 0 0
           [.localGet 0, .localGet 0, .add, .const 1, .add, .ret]
           [.const ObjectKind.natural.code, .const liveFlag, .const 1,
            .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
            .call oneLimbIdx, .ret]]
        [.const ObjectKind.natural.code, .const liveFlag, .const 1,
         .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
         .call oneLimbIdx, .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.makeNaturalFunction :=
    adapted_body_of_map [(ResidentNumeric.allocateOneLimbName, oneLimbIdx)] hAdapt
      (by simp [hOneCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.makeNaturalFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentNumeric.makeNaturalFunction]
  have hLoc : gf.locals = [] := by
    simp [hSig.2.1, ResidentNumeric.makeNaturalFunction]
  have hOneRun := allocateOneLimb_nat_runs hClosed hAllocCall hOneAdapt hOneFound
    hLt64 hAllocRun hAddrFit hAddrIn (tail := [])
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat value).toUInt32] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt64.ofNat value).toUInt32,
          .i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  by_cases hHi0 : ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32 = 0
  · rw [ite_eq_left hHi0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hValLo : (UInt64.ofNat value).toUInt32.toNat = value := by
      have hHiN : value / 4294967296 = 0 := by
        have h1 := congrArg UInt32.toNat hHi0
        simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64,
          UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow,
          UInt32.toNat_zero] at h1
        have : value / 4294967296 < 4294967296 := by
          have : UInt64.size = 18446744073709551616 := rfl; omega
        rw [Nat.mod_eq_of_lt this] at h1; exact h1
      simp only [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLt64]
      exact Nat.mod_eq_of_lt (by omega)
    have hNotLt : ¬ ((UInt64.ofNat value).toUInt32 < 2147483648) := by
      rw [UInt32.lt_iff_toNat_lt, hValLo]
      unfold maxImmediatePayload at hLarge; show ¬ (_ < 2147483648); omega
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotLt]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hOneRun ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩
  · rw [ite_eq_right hHi0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hOneRun ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩

/-- OOM trap propagation through `ResidentNumeric.makeNaturalFunction` for 1-limb values. -/
theorem makeNatural_oneLimb_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oneLimbIdx allocIdx : Nat} {gf gOne : Wasm.Function}
    {b bOom : Wasm.Store Unit} {value : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOneCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOneAdapt : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gOne)
    (hOneFound : n.funcs[oneLimbIdx]? = some gOne)
    (hLarge : maxImmediatePayload < value)
    (hLt64 : value < UInt64.size)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32,
          .i32 (UInt64.ofNat value).toUInt32] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [
      .localGet 1, .const 0, .eq,
      .iff 0 0
        [.localGet 0, .const 2147483648, .ltU,
         .iff 0 0
           [.localGet 0, .localGet 0, .add, .const 1, .add, .ret]
           [.const ObjectKind.natural.code, .const liveFlag, .const 1,
            .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
            .call oneLimbIdx, .ret]]
        [.const ObjectKind.natural.code, .const liveFlag, .const 1,
         .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
         .call oneLimbIdx, .ret]] ++
      FirTalos.functionTerminal sm ResidentNumeric.makeNaturalFunction :=
    adapted_body_of_map [(ResidentNumeric.allocateOneLimbName, oneLimbIdx)] hAdapt
      (by simp [hOneCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.makeNaturalFunction]
  have hLoc : gf.locals = [] := by
    simp [hSig.2.1, ResidentNumeric.makeNaturalFunction]
  have hOneOom := allocateOneLimb_oom_runs hClosed hAllocCall hOneAdapt hOneFound hAllocOom
    (k := ObjectKind.natural.code) (f := liveFlag) (rc := 1) (mk := bigNaturalMarker) (a2 := 0)
    (lo := (UInt64.ofNat value).toUInt32)
    (hi := ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32) (tail := [])
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat value).toUInt32] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt64.ofNat value).toUInt32,
          .i32 ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32],
        locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
  by_cases hHi0 : ((UInt64.ofNat value) >>> (32 : UInt64)).toUInt32 = 0
  · rw [ite_eq_left hHi0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hValLo : (UInt64.ofNat value).toUInt32.toNat = value := by
      have hHiN : value / 4294967296 = 0 := by
        have h1 := congrArg UInt32.toNat hHi0
        simp only [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hLt64,
          UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow,
          UInt32.toNat_zero] at h1
        have : value / 4294967296 < 4294967296 := by
          have : UInt64.size = 18446744073709551616 := rfl; omega
        rw [Nat.mod_eq_of_lt this] at h1; exact h1
      simp only [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hLt64]
      exact Nat.mod_eq_of_lt (by omega)
    have hNotLt : ¬ ((UInt64.ofNat value).toUInt32 < 2147483648) := by
      rw [UInt32.lt_iff_toNat_lt, hValLo]
      unfold maxImmediatePayload at hLarge; show ¬ (_ < 2147483648); omega
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotLt]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact wp_call_trap hOneOom rfl
  · rw [ite_eq_right hHi0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact wp_call_trap hOneOom rfl

/-- `ResidentNumeric.naturalSumFunction` for ANY two 64-bit values whose sum fits in `< 2^64`,
parametric on the `makeNatural` outcome (covers immediate, 1-limb allocated, and OOM!). -/
theorem naturalSum_of_makeNatural_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx makeIdx : Nat} {gf : Wasm.Function}
    {b bOut : Wasm.Store Unit} {x y : Nat} {res : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hMakeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.naturalSumFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hSumLt : x + y < UInt64.size)
    (hMakeRun : Wasm.TerminatesWith {} n makeIdx b
      [.i32 ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat (x + y)).toUInt32]
      (fun st' vs => st' = bOut ∧ vs = [.i32 res])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat y).toUInt32,
        .i32 ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32,
        .i32 (UInt64.ofNat x).toUInt32] ++ tail)
      (fun b' out => b' = bOut ∧ out = .i32 res :: tail) := by
  have hBody : gf.body = [
      .localGet 0, .localGet 2, .add, .localSet 4,
      .localGet 4, .localGet 0, .ltU, .localSet 6,
      .localGet 1, .localGet 3, .add, .localSet 5,
      .localGet 5, .localGet 1, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 5, .localGet 6, .add, .localSet 5,
      .localGet 5, .localGet 6, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 4, .localGet 5, .call makeIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentNumeric.naturalSumFunction :=
    adapted_body_of_map [(ResidentNumeric.makeNaturalName, makeIdx)] hAdapt
      (by simp [hMakeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.naturalSumFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentNumeric.naturalSumFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    rw [hSig.2.1]; rfl
  set lx := (UInt64.ofNat x).toUInt32
  set hx := ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32
  set ly := (UInt64.ofNat y).toUInt32
  set hy := ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32
  have hU32 : UInt32.size = 4294967296 := rfl
  have hU64 : UInt64.size = 18446744073709551616 := rfl
  have hxEq : lx.toNat + 4294967296 * hx.toNat = x := by
    have := limbWordsValue_limbHalves (UInt64.ofNat x)
    rw [UInt64.toNat_ofNat_of_lt' (by omega)] at this
    exact this
  have hyEq : ly.toNat + 4294967296 * hy.toNat = y := by
    have := limbWordsValue_limbHalves (UInt64.ofNat y)
    rw [UInt64.toNat_ofNat_of_lt' (by omega)] at this
    exact this
  have hsEq : (UInt64.ofNat (x + y)).toUInt32.toNat +
      4294967296 * ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32.toNat = x + y := by
    have := limbWordsValue_limbHalves (UInt64.ofNat (x + y))
    rw [UInt64.toNat_ofNat_of_lt' hSumLt] at this
    exact this
  have hLoLt : lx.toNat < 4294967296 := lx.toNat_lt
  have hLyLt : ly.toNat < 4294967296 := ly.toNat_lt
  have hHiLt : hx.toNat < 4294967296 := hx.toNat_lt
  have hHyLt : hy.toNat < 4294967296 := hy.toNat_lt
  have hCarryBit : (if ly + lx < lx then (1 : UInt32) else 0).toNat =
      if 4294967296 ≤ lx.toNat + ly.toNat then 1 else 0 := by
    by_cases h : ly + lx < lx
    · simp only [h, ↓reduceIte, show (1 : UInt32).toNat = 1 from rfl]
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add] at h
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, UInt32.toNat_zero]
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add] at h
      split_ifs <;> omega
  have hHiNoOv1 : ¬ (hy + hx < hx) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]; omega
  have hHiNoOv2 : ¬ ((if ly + lx < lx then (1 : UInt32) else 0) + (hy + hx) <
      (if ly + lx < lx then (1 : UInt32) else 0)) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_add, hCarryBit]
    split_ifs <;> omega
  have hLoRes : ly + lx = (UInt64.ofNat (x + y)).toUInt32 := by
    apply UInt32.toNat_inj.mp
    have hSum32 : (UInt64.ofNat (x + y)).toUInt32.toNat = (x + y) % 4294967296 := by
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hSumLt]
    rw [UInt32.toNat_add, hSum32]
    omega
  have hHiRes : (if ly + lx < lx then (1 : UInt32) else 0) + (hy + hx) =
      ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_add, hCarryBit]
    have hS1 : (UInt64.ofNat (x + y)).toUInt32.toNat < 4294967296 := (UInt64.ofNat (x + y)).toUInt32.toNat_lt
    split_ifs <;> omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 hy, .i32 ly, .i32 hx, .i32 lx] ++ tail).take gf.numParams).reverse =
      { params := [.i32 lx, .i32 hx, .i32 ly, .i32 hy],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_add_cons, Wasm.wp_ltU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 3 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 3 by decide, show 5 - 4 = 1 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 3 by decide, show 6 - 4 = 2 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero,
    List.getElem?_cons_succ, ite_eq_right hHiNoOv1]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (5 < 4) by decide, show 5 < 4 + 3 by decide, show 5 - 4 = 1 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 3 by decide, show 6 - 4 = 2 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero,
    List.getElem?_cons_succ, ite_eq_right hHiNoOv2]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (4 < 4) by decide, show 4 < 4 + 3 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 3 by decide, show 5 - 4 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  rw [hHiRes, hLoRes]
  refine Wasm.wp_call_tw hMakeRun ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- OOM trap propagation through `ResidentNumeric.naturalSumFunction`. -/
theorem naturalSum_oom_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx makeIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hMakeCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeIdx)
    (hAdapt : FirTalos.function sm ResidentNumeric.naturalSumFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hSumLt : x + y < UInt64.size)
    (hMakeOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n makeIdx b
        [.i32 ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32,
          .i32 (UInt64.ofNat (x + y)).toUInt32] {} = .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32,
          .i32 (UInt64.ofNat y).toUInt32,
          .i32 ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32,
          .i32 (UInt64.ofNat x).toUInt32] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [
      .localGet 0, .localGet 2, .add, .localSet 4,
      .localGet 4, .localGet 0, .ltU, .localSet 6,
      .localGet 1, .localGet 3, .add, .localSet 5,
      .localGet 5, .localGet 1, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 5, .localGet 6, .add, .localSet 5,
      .localGet 5, .localGet 6, .ltU, .iff 0 0 [.unreachable] [],
      .localGet 4, .localGet 5, .call makeIdx, .ret] ++
      FirTalos.functionTerminal sm ResidentNumeric.naturalSumFunction :=
    adapted_body_of_map [(ResidentNumeric.makeNaturalName, makeIdx)] hAdapt
      (by simp [hMakeCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentNumeric.naturalSumFunction]
  have hLoc : gf.locals = [.i32, .i32, .i32] := by
    rw [hSig.2.1]; rfl
  set lx := (UInt64.ofNat x).toUInt32
  set hx := ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32
  set ly := (UInt64.ofNat y).toUInt32
  set hy := ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32
  have hU32 : UInt32.size = 4294967296 := rfl
  have hU64 : UInt64.size = 18446744073709551616 := rfl
  have hxEq : lx.toNat + 4294967296 * hx.toNat = x := by
    have := limbWordsValue_limbHalves (UInt64.ofNat x)
    rw [UInt64.toNat_ofNat_of_lt' (by omega)] at this
    exact this
  have hyEq : ly.toNat + 4294967296 * hy.toNat = y := by
    have := limbWordsValue_limbHalves (UInt64.ofNat y)
    rw [UInt64.toNat_ofNat_of_lt' (by omega)] at this
    exact this
  have hsEq : (UInt64.ofNat (x + y)).toUInt32.toNat +
      4294967296 * ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32.toNat = x + y := by
    have := limbWordsValue_limbHalves (UInt64.ofNat (x + y))
    rw [UInt64.toNat_ofNat_of_lt' hSumLt] at this
    exact this
  have hLoLt : lx.toNat < 4294967296 := lx.toNat_lt
  have hLyLt : ly.toNat < 4294967296 := ly.toNat_lt
  have hHiLt : hx.toNat < 4294967296 := hx.toNat_lt
  have hHyLt : hy.toNat < 4294967296 := hy.toNat_lt
  have hCarryBit : (if ly + lx < lx then (1 : UInt32) else 0).toNat =
      if 4294967296 ≤ lx.toNat + ly.toNat then 1 else 0 := by
    by_cases h : ly + lx < lx
    · simp only [h, ↓reduceIte, show (1 : UInt32).toNat = 1 from rfl]
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add] at h
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, UInt32.toNat_zero]
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add] at h
      split_ifs <;> omega
  have hHiNoOv1 : ¬ (hy + hx < hx) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]; omega
  have hHiNoOv2 : ¬ ((if ly + lx < lx then (1 : UInt32) else 0) + (hy + hx) <
      (if ly + lx < lx then (1 : UInt32) else 0)) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add, UInt32.toNat_add, hCarryBit]
    split_ifs <;> omega
  have hLoRes : ly + lx = (UInt64.ofNat (x + y)).toUInt32 := by
    apply UInt32.toNat_inj.mp
    have hSum32 : (UInt64.ofNat (x + y)).toUInt32.toNat = (x + y) % 4294967296 := by
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hSumLt]
    rw [UInt32.toNat_add, hSum32]; omega
  have hHiRes : (if ly + lx < lx then (1 : UInt32) else 0) + (hy + hx) =
      ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_add, hCarryBit]
    have hS1 : (UInt64.ofNat (x + y)).toUInt32.toNat < 4294967296 := (UInt64.ofNat (x + y)).toUInt32.toNat_lt
    split_ifs <;> omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 hy, .i32 ly, .i32 hx, .i32 lx] ++ tail).take gf.numParams).reverse =
      { params := [.i32 lx, .i32 hx, .i32 ly, .i32 hy],
        locals := [.i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_add_cons, Wasm.wp_ltU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 3 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 3 by decide, show 5 - 4 = 1 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 3 by decide, show 6 - 4 = 2 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero,
    List.getElem?_cons_succ, ite_eq_right hHiNoOv1]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_ltU_cons,
    Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
    show ¬ (5 < 4) by decide, show 5 < 4 + 3 by decide, show 5 - 4 = 1 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 3 by decide, show 6 - 4 = 2 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero,
    List.getElem?_cons_succ, ite_eq_right hHiNoOv2]
  refine wp_when_eq ?_
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show ¬ (4 < 4) by decide, show 4 < 4 + 3 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 3 by decide, show 5 - 4 = 1 by decide,
    ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
  rw [hHiRes, hLoRes]
  exact wp_call_trap hMakeOom rfl

/-- `ResidentBigNumeric.allocateFunction` allocates `32 + 8 * count` bytes and writes the
canonical 8-word `Natural` header (`writeHeader32`), for any `count < 536870908`. -/
theorem bigAllocate_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx : Nat} {gf : Wasm.Function}
    {b b1 : Wasm.Store Unit} {count : Nat} {addr : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hCountLt : count < 536870908)
    (hAllocRun : Wasm.TerminatesWith {} n allocIdx b
      [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes * count))]
      (fun st' vs => st' = b1 ∧ vs = [.i32 addr]))
    (hAddrIn : addr.toNat + headerBytes ≤ b1.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat count), .i32 0, .i32 bigNaturalMarker,
        .i32 ObjectKind.natural.code] ++ tail)
      (fun b' out =>
        b' = { b1 with mem := (writeHeader32 b1.mem addr ObjectKind.natural.code bigNaturalMarker
          (UInt32.ofNat count) (UInt32.ofNat (headerBytes + naturalLimbBytes * count))) } ∧
        out = .i32 addr :: tail) := by
  have hBody : gf.body = [
      .localGet 3, .const 536870908, .ltU, .iff 0 0 [] [.call oomIdx],
      .localGet 3, .localGet 3, .add, .localSet 4,
      .localGet 4, .localGet 4, .add, .localSet 4,
      .localGet 4, .localGet 4, .add, .localSet 4,
      .const (UInt32.ofNat headerBytes), .localGet 4, .add, .call allocIdx, .localSet 5,
      .localGet 5, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 5, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 5, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 5, .const (UInt32.ofNat headerBytes), .localGet 4, .add,
        .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 5, .localGet 1, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 5, .localGet 3, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 5, .localGet 2, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 5, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .localGet 5, .ret] ++
      FirTalos.functionTerminal sm ResidentBigNumeric.allocateFunction :=
    adapted_body_of_map [(oomTrapName, oomIdx), (allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentBigNumeric.allocateFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentBigNumeric.allocateFunction]
  have hLoc : gf.locals = [.i32, .i32] := by
    simp [hSig.2.1, ResidentBigNumeric.allocateFunction, FirTalos.abiKind, FirTalos.valueType,
      AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hLt : UInt32.ofNat count < 536870908 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hCountLt
  have hScale8 :
      ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) +
      ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) =
      UInt32.ofNat (naturalLimbBytes * count) := by
    apply UInt32.toNat_inj.mp
    rw [hL]
    simp only [UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : count < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * count < UInt32.size)]
    omega
  have hAdd32 : UInt32.ofNat (naturalLimbBytes * count) + UInt32.ofNat headerBytes =
      UInt32.ofNat (headerBytes + naturalLimbBytes * count) := by
    apply UInt32.toNat_inj.mp
    rw [hB, hL]
    simp only [UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * count < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 32 < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 32 + 8 * count < UInt32.size)]
    omega
  have hIn : ∀ off : Nat, off ≤ 28 →
      ¬ (addr.toNat + (UInt32.ofNat off).toNat + 4 > b1.mem.pages * 65536) := fun off ho => by
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    unfold wasmPageBytes headerBytes at hAddrIn; omega
  have hIn0 := hIn headerKindOffset (by decide)
  have hIn4 := hIn headerFlagsOffset (by decide)
  have hIn8 := hIn headerRefCountOffset (by decide)
  have hIn12 := hIn headerAllocationBytesOffset (by decide)
  have hIn16 := hIn headerAux0Offset (by decide)
  have hIn20 := hIn headerAux1Offset (by decide)
  have hIn24 := hIn headerAux2Offset (by decide)
  have hIn28 := hIn headerAux3Offset (by decide)
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat count), .i32 0,
        .i32 bigNaturalMarker, .i32 ObjectKind.natural.code] ++ tail).take gf.numParams).reverse =
      { params := [.i32 ObjectKind.natural.code, .i32 bigNaturalMarker, .i32 0,
          .i32 (UInt32.ofNat count)],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 3 < 4 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_left hLt]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_const_cons, List.length_cons, List.length_nil,
    show 3 < 4 by decide, show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, hScale8, hAdd32]
  refine Wasm.wp_call_tw hAllocRun ?_
  rintro b1' _ ⟨hB1', rfl⟩; subst b1'
  have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_store32_cons, Wasm.wp_ret_cons,
    List.length_cons, List.length_nil,
    show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 2 by decide, show 5 - 4 = 1 by decide,
    ↓reduceIte, List.set_cons_zero, List.set_cons_succ, List.getElem?_cons_zero,
    List.getElem?_cons_succ, hAdd32, hWrPages,
    ite_eq_right hIn0, ite_eq_right hIn4, ite_eq_right hIn8, ite_eq_right hIn12,
    ite_eq_right hIn16, ite_eq_right hIn20, ite_eq_right hIn24, ite_eq_right hIn28,
    FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨by congr 1, trivial⟩

/-- Clean marked OOM trap of `ResidentBigNumeric.allocateFunction` when `536870908 ≤ count < 2^32`
(routes directly through `ResidentAllocator.oomTrapName`, setting `oomFrontierMark`). -/
theorem bigAllocate_oom_cap_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx g : Nat} {gf gOom : Wasm.Function}
    {b : Wasm.Store Unit} {count : Nat} {k mk sg : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom)
    (hGlobal : g < b.globals.globals.length)
    (hCountBig : 536870908 ≤ count)
    (hCountLt : count < UInt32.size) :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat count), .i32 sg, .i32 mk, .i32 k] ++ tail) {} =
        .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
  have hBody : gf.body = [
      .localGet 3, .const 536870908, .ltU, .iff 0 0 [] [.call oomIdx],
      .localGet 3, .localGet 3, .add, .localSet 4,
      .localGet 4, .localGet 4, .add, .localSet 4,
      .localGet 4, .localGet 4, .add, .localSet 4,
      .const (UInt32.ofNat headerBytes), .localGet 4, .add, .call allocIdx, .localSet 5,
      .localGet 5, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 5, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 5, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 5, .const (UInt32.ofNat headerBytes), .localGet 4, .add,
        .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 5, .localGet 1, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 5, .localGet 3, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 5, .localGet 2, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 5, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .localGet 5, .ret] ++
      FirTalos.functionTerminal sm ResidentBigNumeric.allocateFunction :=
    adapted_body_of_map [(oomTrapName, oomIdx), (allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentBigNumeric.allocateFunction]
  have hLoc : gf.locals = [.i32, .i32] := by
    simp [hSig.2.1, ResidentBigNumeric.allocateFunction, FirTalos.abiKind, FirTalos.valueType,
      AbiKind.valueType]
  have hNotLt : ¬ (UInt32.ofNat count < 536870908) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hCountLt]; show ¬ (count < 536870908); omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat count), .i32 sg, .i32 mk,
        .i32 k] ++ tail).take gf.numParams).reverse =
      { params := [.i32 k, .i32 mk, .i32 sg, .i32 (UInt32.ofNat count)],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 3 < 4 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_right hNotLt]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
  exact wp_call_trap (oomTrap_traps hClosed hOomAdapt hOomFound
    ⟨b.globals.globals[g], List.getElem?_eq_getElem hGlobal⟩ (args := [])) rfl

/-- OOM trap propagation through `ResidentBigNumeric.allocateFunction` when
`ResidentAllocator.allocateFunction` traps. -/
theorem bigAllocate_oom_alloc_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx oomIdx allocIdx : Nat} {gf : Wasm.Function}
    {b bOom : Wasm.Store Unit} {count : Nat} {k mk sg : UInt32} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx)
    (hAdapt : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hCountLt : count < 536870908)
    (hAllocOom : ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n allocIdx b [.i32 (UInt32.ofNat (headerBytes + naturalLimbBytes * count))] {} =
        .Trap bOom "unreachable") :
    ∃ N, ∀ fuel ≥ N,
      Wasm.run fuel n idx b
        ([.i32 (UInt32.ofNat count), .i32 sg, .i32 mk, .i32 k] ++ tail) {} =
        .Trap bOom "unreachable" := by
  have hBody : gf.body = [
      .localGet 3, .const 536870908, .ltU, .iff 0 0 [] [.call oomIdx],
      .localGet 3, .localGet 3, .add, .localSet 4,
      .localGet 4, .localGet 4, .add, .localSet 4,
      .localGet 4, .localGet 4, .add, .localSet 4,
      .const (UInt32.ofNat headerBytes), .localGet 4, .add, .call allocIdx, .localSet 5,
      .localGet 5, .localGet 0, .store32 (UInt32.ofNat headerKindOffset),
      .localGet 5, .const liveFlag, .store32 (UInt32.ofNat headerFlagsOffset),
      .localGet 5, .const 1, .store32 (UInt32.ofNat headerRefCountOffset),
      .localGet 5, .const (UInt32.ofNat headerBytes), .localGet 4, .add,
        .store32 (UInt32.ofNat headerAllocationBytesOffset),
      .localGet 5, .localGet 1, .store32 (UInt32.ofNat headerAux0Offset),
      .localGet 5, .localGet 3, .store32 (UInt32.ofNat headerAux1Offset),
      .localGet 5, .localGet 2, .store32 (UInt32.ofNat headerAux2Offset),
      .localGet 5, .const 0, .store32 (UInt32.ofNat headerAux3Offset),
      .localGet 5, .ret] ++
      FirTalos.functionTerminal sm ResidentBigNumeric.allocateFunction :=
    adapted_body_of_map [(oomTrapName, oomIdx), (allocateName, allocIdx)] hAdapt
      (by simp [hOomCall, hAllocCall]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 4 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentBigNumeric.allocateFunction]
  have hLoc : gf.locals = [.i32, .i32] := by
    simp [hSig.2.1, ResidentBigNumeric.allocateFunction, FirTalos.abiKind, FirTalos.valueType,
      AbiKind.valueType]
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hLt : UInt32.ofNat count < 536870908 := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega)]; exact hCountLt
  have hScale8 :
      ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) +
      ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) =
      UInt32.ofNat (naturalLimbBytes * count) := by
    apply UInt32.toNat_inj.mp
    rw [hL]
    simp only [UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : count < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * count < UInt32.size)]
    omega
  have hAdd32 : UInt32.ofNat (naturalLimbBytes * count) + UInt32.ofNat headerBytes =
      UInt32.ofNat (headerBytes + naturalLimbBytes * count) := by
    apply UInt32.toNat_inj.mp
    rw [hB, hL]
    simp only [UInt32.toNat_add,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 8 * count < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 32 < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega : 32 + 8 * count < UInt32.size)]
    omega
  refine run_trap_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat count), .i32 sg, .i32 mk,
        .i32 k] ++ tail).take gf.numParams).reverse =
      { params := [.i32 k, .i32 mk, .i32 sg, .i32 (UInt32.ofNat count)],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 3 < 4 by decide, ↓reduceIte, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons, ite_eq_left hLt]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0), Wasm.wp_nil]
  simp only [List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_localGet_cons,
    Wasm.Locals.get, Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
    Wasm.wp_const_cons, List.length_cons, List.length_nil,
    show 3 < 4 by decide, show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, hScale8, hAdd32]
  exact wp_call_trap hAllocOom rfl

/-- `ResidentBigNumeric.magnitudeCountFunction` at `flavor = 0` delegates directly to
`ResidentBigNumeric.naturalCountFunction`. -/
theorem magnitudeCount_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx intCountIdx : Nat} {gf : Wasm.Function}
    (core : NatCoreInstalled sm n)
    {t : MemoryState} {b : Wasm.Store Unit} {w : Word32} {v : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hIntCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCountName) = some intCountIdx)
    (hAdapt : FirTalos.function sm ResidentBigNumeric.magnitudeCountFunction = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMem : ResidentMemoryRel t b.mem)
    (hRep : NaturalRep t w v) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat w.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (naturalLimbs v).length) :: tail) := by
  have hBody : gf.body = [
      .localGet 1,
      .iff 0 0 [.localGet 0, .call intCountIdx, .ret]
        [.localGet 0, .call core.naturalCountIdx, .ret]] ++
      FirTalos.functionTerminal sm ResidentBigNumeric.magnitudeCountFunction :=
    adapted_body_of_map [
      (ResidentBigNumeric.integerCountName, intCountIdx),
      (ResidentBigNumeric.naturalCountName, core.naturalCountIdx)] hAdapt
      (by simp [hIntCountCall, core.naturalCountFound]) rfl
  have hSig := FirTalos.Correctness.function_preserves_signature hAdapt
  have hNP : gf.numParams = 2 := by
    simp [Wasm.Function.numParams, hSig.1, ResidentBigNumeric.magnitudeCountFunction]
  have hNR : gf.results.length = 1 := by
    simp [hSig.2.2, ResidentBigNumeric.magnitudeCountFunction]
  have hLoc : gf.locals = [] := by
    simp [hSig.2.1, ResidentBigNumeric.magnitudeCountFunction]
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat w.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value), .i32 0], locals := [], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
  simp only [List.take_zero, List.drop_zero, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
    show 0 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero]
  refine Wasm.wp_call_tw (core.naturalCount hMem hRep (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentBigNumeric.magnitudeLowFunction` (under `Same`) at `flavor = 0` returns
`(naturalLimbWordsAt v index).1` for EVERY `index < UInt32.size` (in-bounds limb or zero out-of-bounds)! -/
theorem magnitudeLow_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magCountIdx intLowIdx intCountIdx : Nat} {actual : Fir.Wasm.Function}
    {gf gMagCount : Wasm.Function}
    (core : NatCoreInstalled sm n)
    {t : MemoryState} {b : Wasm.Store Unit} {w : Word32} {v index : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hMagCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magCountIdx)
    (hIntCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCountName) = some intCountIdx)
    (hIntLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerLowName) = some intLowIdx)
    (hSame : Same ResidentBigNumeric.magnitudeLowFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagCountAdapt : FirTalos.function sm ResidentBigNumeric.magnitudeCountFunction = .ok gMagCount)
    (hMagCountFound : n.funcs[magCountIdx]? = some gMagCount)
    (hMem : ResidentMemoryRel t b.mem)
    (hRep : NaturalRep t w v)
    (hIdxLt : index < UInt32.size) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat index), .i32 0, .i32 (UInt32.ofNat w.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (naturalLimbWordsAt v index).1 :: tail) := by
  have hDec := adapted_body_of_same_map [
      (ResidentBigNumeric.magnitudeCountName, magCountIdx),
      (ResidentBigNumeric.integerLowName, intLowIdx),
      (ResidentBigNumeric.naturalLowName, core.naturalLowIdx)] hSame hAdapt
      (by simp [hMagCountCall, hIntLowCall, core.naturalLowFound])
      (prog := [
        .localGet 0, .localGet 1, .call magCountIdx, .localSet 3,
        .localGet 2, .localGet 3, .ltU,
        .iff 0 0
          [.localGet 1,
           .iff 0 0 [.localGet 0, .localGet 2, .call intLowIdx, .ret]
             [.localGet 0, .localGet 2, .call core.naturalLowIdx, .ret]]
          [.const 0, .ret]]) rfl
  have hBody := hDec.2.2.2
  have hNP : gf.numParams = 3 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32] := by rw [hDec.2.1]; rfl
  have hCntLt : (naturalLimbs v).length < UInt32.size := by
    have := naturalRep_limbCount_lt_max hMem hRep; simp [UInt32.size]; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat index), .i32 0,
        .i32 (UInt32.ofNat w.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value), .i32 0, .i32 (UInt32.ofNat index)],
        locals := [.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (magnitudeCount_nat_runs core hClosed hIntCountCall hMagCountAdapt
    hMagCountFound hMem hRep (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show 2 < 3 by decide, show ¬ (3 < 3) by decide, show 3 < 3 + 1 by decide, show 3 - 3 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  by_cases hIn : index < (naturalLimbs v).length
  · have hLtU : UInt32.ofNat index < UInt32.ofNat (naturalLimbs v).length := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hIdxLt, UInt32.toNat_ofNat_of_lt' hCntLt]
      exact hIn
    rw [ite_eq_left hLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 1 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    have hAt : (naturalLimbs v)[index]? = some ((naturalLimbs v)[index]'hIn) :=
      List.getElem?_eq_getElem hIn
    refine Wasm.wp_call_tw (core.naturalLimb (part := .low) hMem hRep hAt (tail := [])) ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    have hEqWord : ((naturalLimbs v)[index]'hIn).toUInt32 = (naturalLimbWordsAt v index).1 := by
      simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, List.getD_eq_getElem?_getD, hAt]
    exact ⟨trivial, by rw [hEqWord]⟩
  · have hNotLtU : ¬ (UInt32.ofNat index < UInt32.ofNat (naturalLimbs v).length) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hIdxLt, UInt32.toNat_ofNat_of_lt' hCntLt]
      exact hIn
    rw [ite_eq_right hNotLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append]
    have hNone : (naturalLimbs v)[index]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hIn)
    have hZero : (naturalLimbWordsAt v index).1 = 0 := by
      simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, List.getD_eq_getElem?_getD, hNone]
    exact ⟨trivial, by rw [hZero]⟩

/-- `ResidentBigNumeric.magnitudeHighFunction` (under `Same`) at `flavor = 0` returns
`(naturalLimbWordsAt v index).2` for EVERY `index < UInt32.size` (in-bounds limb or zero out-of-bounds)! -/
theorem magnitudeHigh_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magCountIdx intHighIdx intCountIdx : Nat} {actual : Fir.Wasm.Function}
    {gf gMagCount : Wasm.Function}
    (core : NatCoreInstalled sm n)
    {t : MemoryState} {b : Wasm.Store Unit} {w : Word32} {v index : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hMagCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magCountIdx)
    (hIntCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCountName) = some intCountIdx)
    (hIntHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerHighName) = some intHighIdx)
    (hSame : Same ResidentBigNumeric.magnitudeHighFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagCountAdapt : FirTalos.function sm ResidentBigNumeric.magnitudeCountFunction = .ok gMagCount)
    (hMagCountFound : n.funcs[magCountIdx]? = some gMagCount)
    (hMem : ResidentMemoryRel t b.mem)
    (hRep : NaturalRep t w v)
    (hIdxLt : index < UInt32.size) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat index), .i32 0, .i32 (UInt32.ofNat w.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (naturalLimbWordsAt v index).2 :: tail) := by
  have hDec := adapted_body_of_same_map [
      (ResidentBigNumeric.magnitudeCountName, magCountIdx),
      (ResidentBigNumeric.integerHighName, intHighIdx),
      (ResidentBigNumeric.naturalHighName, core.naturalHighIdx)] hSame hAdapt
      (by simp [hMagCountCall, hIntHighCall, core.naturalHighFound])
      (prog := [
        .localGet 0, .localGet 1, .call magCountIdx, .localSet 3,
        .localGet 2, .localGet 3, .ltU,
        .iff 0 0
          [.localGet 1,
           .iff 0 0 [.localGet 0, .localGet 2, .call intHighIdx, .ret]
             [.localGet 0, .localGet 2, .call core.naturalHighIdx, .ret]]
          [.const 0, .ret]]) rfl
  have hBody := hDec.2.2.2
  have hNP : gf.numParams = 3 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32] := by rw [hDec.2.1]; rfl
  have hCntLt : (naturalLimbs v).length < UInt32.size := by
    have := naturalRep_limbCount_lt_max hMem hRep; simp [UInt32.size]; omega
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hBody]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat index), .i32 0,
        .i32 (UInt32.ofNat w.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat w.value), .i32 0, .i32 (UInt32.ofNat index)],
        locals := [.i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 0 < 3 by decide, show 1 < 3 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw (magnitudeCount_nat_runs core hClosed hIntCountCall hMagCountAdapt
    hMagCountFound hMem hRep (tail := [])) ?_
  rintro b' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
    show 2 < 3 by decide, show ¬ (3 < 3) by decide, show 3 < 3 + 1 by decide, show 3 - 3 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  by_cases hIn : index < (naturalLimbs v).length
  · have hLtU : UInt32.ofNat index < UInt32.ofNat (naturalLimbs v).length := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hIdxLt, UInt32.toNat_ofNat_of_lt' hCntLt]
      exact hIn
    rw [ite_eq_left hLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 1 < 3 by decide, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 3 by decide, show 2 < 3 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    have hAt : (naturalLimbs v)[index]? = some ((naturalLimbs v)[index]'hIn) :=
      List.getElem?_eq_getElem hIn
    refine Wasm.wp_call_tw (core.naturalLimb (part := .high) hMem hRep hAt (tail := [])) ?_
    rintro b' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    have hEqWord : (((naturalLimbs v)[index]'hIn) >>> (32 : UInt64)).toUInt32 =
        (naturalLimbWordsAt v index).2 := by
      simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, List.getD_eq_getElem?_getD, hAt]
    exact ⟨trivial, by rw [hEqWord]⟩
  · have hNotLtU : ¬ (UInt32.ofNat index < UInt32.ofNat (naturalLimbs v).length) := by
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hIdxLt, UInt32.toNat_ofNat_of_lt' hCntLt]
      exact hIn
    rw [ite_eq_right hNotLtU]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
      List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append]
    have hNone : (naturalLimbs v)[index]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hIn)
    have hZero : (naturalLimbWordsAt v index).2 = 0 := by
      simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, List.getD_eq_getElem?_getD, hNone]
    exact ⟨trivial, by rw [hZero]⟩

end CalleeExecA

/-! ## Section 3B: Loop & Difference Callee Execution Proofs (`Same`-Aware) -/

section CalleeExecB

/-- Recover low/high halves from `limbUInt64OfWords (lo, hi)`. -/
theorem limbUInt64OfWords_halves (lo hi : UInt32) :
    (limbUInt64OfWords (lo, hi)).toUInt32 = lo ∧
    ((limbUInt64OfWords (lo, hi)) >>> (32 : UInt64)).toUInt32 = hi := by
  have hVal := limbUInt64OfWords_toNat (lo, hi)
  have hLoLt : lo.toNat < 4294967296 := lo.toNat_lt
  have hHiLt : hi.toNat < 4294967296 := hi.toNat_lt
  constructor
  · apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, hVal]
    change (lo.toNat + 4294967296 * hi.toNat) % 4294967296 = lo.toNat
    omega
  · apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, hVal]
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    change ((lo.toNat + 4294967296 * hi.toNat) / 4294967296) % 4294967296 = hi.toNat
    omega

/-- `checkedLimbBase addr (UInt32.ofNat k)` matches `addr + 32 + 8 * k` as `UInt32`. -/
theorem checkedLimbBase_eq (addr : UInt32) (k : Nat) (hk : k < 536870908) :
    ResidentNat.checkedLimbBase addr (UInt32.ofNat k) =
      addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k) := by
  have hU : UInt32.size = 4294967296 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hScale : ResidentNat.checkedScale8Word (UInt32.ofNat k) = UInt32.ofNat (naturalLimbBytes * k) := by
    apply UInt32.toNat_inj.mp
    rw [ResidentNat.checkedScale8Word_eq_mul8, UInt32.toNat_mul,
      UInt32.toNat_ofNat_of_lt' (by rw [hU]; omega),
      UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
    rw [hL]
    simp only [UInt32.reduceToNat]
    omega
  unfold ResidentNat.checkedLimbBase
  rw [hScale]
  ac_rfl

/-- `WrittenLimbPrefix` writes the exact same bytes as `writeLimbs32` on the `k`-element prefix! -/
theorem writtenLimbPrefix_eq_writeLimbs32 {host : Type} {initial final : Wasm.Store host}
    {addr : UInt32} {words : List LimbWords} {k : Nat}
    (hPre : ResidentNat.WrittenLimbPrefix initial addr words k final)
    (hk : k < 536870908) :
    final = { initial with mem := (writeLimbs32 initial.mem addr 0
      ((words.take k).map limbUInt64OfWords)) } := by
  induction hPre with
  | zero => simp [writeLimbs32]
  | @step index current low high hPre' hAt ih =>
    have hIH := ih (by omega)
    have hTakeSucc : words.take (index + 1) = words.take index ++ [(low, high)] :=
      List.take_succ_eq_append_getElem (List.getElem?_eq_some_iff.mp hAt).1 |>.trans (by
        rw [(List.getElem?_eq_some_iff.mp hAt).2])
    have hLenTake : ((words.take index).map limbUInt64OfWords).length = index := by
      rw [List.length_map, List.length_take]
      have := (List.getElem?_eq_some_iff.mp hAt).1; omega
    rw [hTakeSucc, List.map_append, List.map_singleton, writeLimbs32_append, Nat.zero_add, hLenTake]
    unfold ResidentNat.writeSumFinalStore ResidentNat.writeSumLowStore
    rw [hIH, checkedLimbBase_eq addr index (by omega)]
    have hHalves := limbUInt64OfWords_halves low high
    simp only [writeLimbs32, hHalves.1, hHalves.2,
      show (UInt32.ofNat 0 : UInt32) = 0 from rfl, UInt32.add_zero,
      show (UInt32.ofNat 4 : UInt32) = 4 from rfl]

/-- `WrittenLimbPrefix` leaves every byte outside `[addr + 32, addr + 32 + 8 * k)` untouched. -/
theorem writtenLimbPrefix_bytes_outside {host : Type} {initial final : Wasm.Store host}
    {addr : UInt32} {words : List LimbWords} {k : Nat}
    (hPre : ResidentNat.WrittenLimbPrefix initial addr words k final)
    (hk : k < 536870908)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * k ≤ UInt32.size) :
    ∀ x, x < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * k ≤ x →
      final.mem.bytes x = initial.mem.bytes x := by
  have hEq := writtenLimbPrefix_eq_writeLimbs32 hPre hk
  have hLenLe : ((words.take k).map limbUInt64OfWords).length ≤ k := by
    rw [List.length_map, List.length_take]; exact Nat.min_le_left ..
  intro x hOut
  have hB : headerBytes = 32 := rfl; have hL : naturalLimbBytes = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hFit' : addr.toNat + 32 + 8 * k ≤ 4294967296 := by simpa only [hB, hL, hU] using hFit
  rw [hEq, writeLimbs32_eq_writeLimbsWasm _ _ 0 _ (by rw [hB, hL, hU]; omega)]
  exact writeLimbsWasm_outside initial.mem (by rw [hB, hL, hU]; omega) (by
    rw [hB, hL] at hOut ⊢; omega)

/-- `ResidentBigNumeric.sumCarryFromFunction` (under `Same`) returns the exact pure carry-out
`(addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2`! -/
theorem sumCarryFrom_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : Fir.Wasm.Function} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR : Word32} {x y count : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.sumCarryFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hCntLt : count < UInt32.size)
    (hLLow : ∀ j < count, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ j < count, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ j < count, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ j < count, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 0, .i32 (UInt32.ofNat wR.value),
        .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2 :: tail) := by
  have hInst : FirTalos.instructions sm ResidentBigNumeric.sumCarryFromFunction []
      ResidentBigNumeric.sumCarryFromFunction.body =
      .ok (ResidentNat.sumCarryLoopProgram magLowIdx magHighIdx) :=
    ResidentNat.instructions_sumCarryFromFunction hMagLowCall hMagHighCall
  have hDec := function_decomp_of_same hSame hAdapt hInst
  have hNP : gf.numParams = 7 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 0,
        .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail).take gf.numParams).reverse =
      ResidentNat.sumCarryArithmeticLocals (UInt32.ofNat wL.value) 0 (UInt32.ofNat wR.value) 0
        0 (UInt32.ofNat count) 0 0 0 0 0 0 0 0 0 0 [] := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero,
      ResidentNat.sumCarryArithmeticLocals]
  rw [hInitEq]
  have hCntVal : (UInt32.ofNat count).toNat = count := UInt32.toNat_ofNat_of_lt' hCntLt
  have hRetPost : FunctionBodyPost gf
      ([.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 0, .i32 (UInt32.ofNat wR.value),
        .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out => b' = b ∧
        out = .i32 (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2 :: tail)
      (.Return b [.i32 (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2]) := by
    simp [FunctionBodyPost, hNP, hNR]
  refine ResidentNat.wp_sumCarryLoopProgram_of_limbWords
    (leftWords := paddedLimbWords x count) (rightWords := paddedLimbWords y count)
    (by simp [hCntVal]) (by simp [hCntVal]) ?_ ?_ ?_ ?_ hRetPost
  · intro j hj
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    simpa [hOf, paddedLimbWords, hj'] using hLLow j.toNat hj'
  · intro j hj
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    simpa [hOf, paddedLimbWords, hj'] using hLHigh j.toNat hj'
  · intro j hj
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    simpa [hOf, paddedLimbWords, hj'] using hRLow j.toNat hj'
  · intro j hj
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    simpa [hOf, paddedLimbWords, hj'] using hRHigh j.toNat hj'

/-- `ResidentBigNumeric.writeSumFromFunction` (under `Same`) writes every limb of
`(addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).1` into `[addr + 32, addr + 32 + 8 * count)`
(preserving `NaturalRep` for both inputs via disjointness!) and returns the exact carry-out! -/
theorem writeSumFrom_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : Fir.Wasm.Function} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR : Word32} {addr : UInt32} {x y count : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.writeSumFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hCntMax : count < 536870908)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * count ≤ UInt32.size)
    (hInMem : addr.toNat + headerBytes + naturalLimbBytes * count ≤ b.mem.pages * wasmPageBytes)
    (hLLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < count →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur
        [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < count →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur
        [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < count →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur
        [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < count →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨ addr.toNat + headerBytes + naturalLimbBytes * count ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur
        [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    let res := addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 addr,
        .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out =>
        b' = { b with mem := writeLimbs32 b.mem addr 0 (res.1.map limbUInt64OfWords) } ∧
        out = .i32 res.2 :: tail) := by
  dsimp only
  set res := addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hFit' : addr.toNat + 32 + 8 * count ≤ 4294967296 := by simpa only [hB, hL, hU] using hFit
  have hInMem' : addr.toNat + 32 + 8 * count ≤ b.mem.pages * 65536 := by
    simpa only [hB, hL, wasmPageBytes] using hInMem
  have hCntLt : count < UInt32.size := by omega
  have hCntVal : (UInt32.ofNat count).toNat = count := UInt32.toNat_ofNat_of_lt' hCntLt
  have hInst : FirTalos.instructions sm ResidentBigNumeric.writeSumFromFunction []
      ResidentBigNumeric.writeSumFromFunction.body =
      .ok (ResidentNat.writeSumLoopProgram magLowIdx magHighIdx) :=
    ResidentNat.instructions_writeSumFromFunction hMagLowCall hMagHighCall
  have hDec := function_decomp_of_same hSame hAdapt hInst
  have hNP : gf.numParams = 8 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 addr,
        .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail).take gf.numParams).reverse =
      ResidentNat.writeSumArithmeticLocals (UInt32.ofNat wL.value) 0 (UInt32.ofNat wR.value) 0
        addr 0 (UInt32.ofNat count) 0 0 0 0 0 0 0 0 0 0 [] := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero,
      ResidentNat.writeSumArithmeticLocals]
  rw [hInitEq]
  have hResLen : res.1.length = count := by
    have := (addLimbWords_value (paddedLimbWords x count) (paddedLimbWords y count) 0
      (by simp) (.inl rfl)).1
    simpa [res] using this
  refine ResidentNat.wp_writeSumLoopProgram_of_exactPrefix
    (leftWords := paddedLimbWords x count) (rightWords := paddedLimbWords y count)
    (by simp [hCntVal]) (by simp [hCntVal]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hOut := writtenLimbPrefix_bytes_outside hPre (by omega) (by rw [hB, hL, hU]; omega)
    simpa [hOf, paddedLimbWords, hj'] using hLLow j.toNat cur hj' hPre.pages_eq (fun z hz =>
      hOut z (by rw [hB, hL] at hz ⊢; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega)))
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hOut := writtenLimbPrefix_bytes_outside hPre (by omega) (by rw [hB, hL, hU]; omega)
    simpa [hOf, paddedLimbWords, hj'] using hLHigh j.toNat cur hj' hPre.pages_eq (fun z hz =>
      hOut z (by rw [hB, hL] at hz ⊢; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega)))
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hOut := writtenLimbPrefix_bytes_outside hPre (by omega) (by rw [hB, hL, hU]; omega)
    simpa [hOf, paddedLimbWords, hj'] using hRLow j.toNat cur hj' hPre.pages_eq (fun z hz =>
      hOut z (by rw [hB, hL] at hz ⊢; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega)))
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    have hOut := writtenLimbPrefix_bytes_outside hPre (by omega) (by rw [hB, hL, hU]; omega)
    simpa [hOf, paddedLimbWords, hj'] using hRHigh j.toNat cur hj' hPre.pages_eq (fun z hz =>
      hOut z (by rw [hB, hL] at hz ⊢; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega)))
  · intro j cur hj hPre
    have hj' : j.toNat < count := by omega
    have hOf : UInt32.ofNat j.toNat = j := UInt32.toNat_inj.mp (by simp)
    rw [← hOf, checkedLimbBase_eq addr j.toNat (by omega), hPre.pages_eq]
    have hBaseVal : (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * j.toNat)).toNat =
        addr.toNat + headerBytes + naturalLimbBytes * j.toNat := by
      rw [UInt32.toNat_add, UInt32.toNat_add,
        UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega), UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
      rw [hB, hL, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hBaseVal, hB, hL]
    constructor <;> omega
  · intro cur hPre
    have hEqCur := writtenLimbPrefix_eq_writeLimbs32 hPre (by rw [hCntVal]; exact hCntMax)
    rw [hCntVal, show res.1.take count = res.1 from List.take_of_length_le (by omega)] at hEqCur
    simp [FunctionBodyPost, hNP, hNR, hEqCur, res]

/-- `ResidentBigNumeric.compareAtFunction` (under `Same`) returns `compareNatAt x y index`
for every `index < UInt32.size`. -/
theorem compareAt_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : Fir.Wasm.Function} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR : Word32} {x y index : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.compareAtFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hIdxLt : index < UInt32.size)
    (hLLow : ∀ j ≤ index, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ j ≤ index, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ j ≤ index, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ j ≤ index, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat index), .i32 0, .i32 (UInt32.ofNat wR.value),
        .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (compareNatAt x y index) :: tail) := by
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeLowName, magLowIdx),
     (ResidentBigNumeric.magnitudeHighName, magHighIdx)]
    hSame hAdapt (by simp [hMagLowCall, hMagHighCall])
    (prog := [.loop 0 0 [
      .localGet 0, .localGet 1, .localGet 4, .call magLowIdx, .localSet 5,
      .localGet 0, .localGet 1, .localGet 4, .call magHighIdx, .localSet 6,
      .localGet 2, .localGet 3, .localGet 4, .call magLowIdx, .localSet 7,
      .localGet 2, .localGet 3, .localGet 4, .call magHighIdx, .localSet 8,
      .localGet 6, .localGet 8, .eq,
      .iff 0 0
        [.localGet 5, .localGet 7, .eq,
         .iff 0 0
           [.localGet 4, .const 0, .eq,
            .iff 0 0 [.const 0, .ret] [.localGet 4, .const 1, .sub, .localSet 4, .br 3]]
           [.localGet 5, .localGet 7, .ltU, .iff 0 0 [.const 1, .ret] [.const 2, .ret]]]
        [.localGet 6, .localGet 8, .ltU, .iff 0 0 [.const 1, .ret] [.const 2, .ret]]]]) rfl
  have hNP : gf.numParams = 5 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32] := by rw [hDec.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 (UInt32.ofNat index), .i32 0,
        .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value),
          .i32 0, .i32 (UInt32.ofNat index)],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  let Inv : Wasm.Store Unit → Wasm.Locals → Prop := fun st ls =>
    st = b ∧ ∃ k l0 l1 l2 l3, k ≤ index ∧ compareNatAt x y k = compareNatAt x y index ∧
      ls = { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value),
               .i32 0, .i32 (UInt32.ofNat k)],
             locals := [.i32 l0, .i32 l1, .i32 l2, .i32 l3], values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ ls =>
    match ls.params[4]? with
    | some (Wasm.Value.i32 v) => v.toNat
    | _ => 0
  have hU : UInt32.size = 4294967296 := rfl
  simp only [List.cons_append]
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · exact ⟨rfl, index, 0, 0, 0, 0, Nat.le_refl _, rfl, rfl⟩
  · rintro st ls ⟨rfl, k, l0, l1, l2, l3, hKLe, hCmpEq, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 5 by decide, show 1 < 5 by decide, show 4 < 5 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw (hLLow k hKLe) ?_
    rintro st' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show 0 < 5 by decide, show 1 < 5 by decide, show 4 < 5 by decide,
      show ¬ (5 < 5) by decide, show 5 < 5 + 4 by decide, show 5 - 5 = 0 by decide,
      ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw (hLHigh k hKLe) ?_
    rintro st' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show 2 < 5 by decide, show 3 < 5 by decide, show 4 < 5 by decide,
      show ¬ (6 < 5) by decide, show 6 < 5 + 4 by decide, show 6 - 5 = 1 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw (hRLow k hKLe) ?_
    rintro st' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show 2 < 5 by decide, show 3 < 5 by decide, show 4 < 5 by decide,
      show ¬ (7 < 5) by decide, show 7 < 5 + 4 by decide, show 7 - 5 = 2 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw (hRHigh k hKLe) ?_
    rintro st' _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_eq_cons, List.length_cons, List.length_nil,
      show ¬ (6 < 5) by decide, show 6 < 5 + 4 by decide, show 6 - 5 = 1 by decide,
      show ¬ (8 < 5) by decide, show 8 < 5 + 4 by decide, show 8 - 5 = 3 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hHiEq : (naturalLimbWordsAt x k).2 = (naturalLimbWordsAt y k).2
    · rw [ite_eq_left hHiEq]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_eq_cons,
        List.length_cons, List.length_nil,
        show ¬ (5 < 5) by decide, show 5 < 5 + 4 by decide, show 5 - 5 = 0 by decide,
        show ¬ (7 < 5) by decide, show 7 < 5 + 4 by decide, show 7 - 5 = 2 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      by_cases hLoEq : (naturalLimbWordsAt x k).1 = (naturalLimbWordsAt y k).1
      · rw [ite_eq_left hLoEq]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_eq_cons,
          List.length_cons, List.length_nil, show 4 < 5 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ]
        cases k with
        | zero =>
          rw [show UInt32.ofNat 0 = (0 : UInt32) from rfl, ite_eq_left rfl]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          have hVal0 : compareNatAt x y 0 = 0 := by simp [compareNatAt, hHiEq, hLoEq]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
            List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
            List.cons_append, List.nil_append, ← hCmpEq, hVal0]
          exact ⟨trivial, trivial⟩
        | succ k' =>
          have hNe0 : UInt32.ofNat (k' + 1) ≠ 0 := by
            intro h; have := congrArg UInt32.toNat h
            rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_zero] at this; omega
          rw [ite_eq_right hNe0]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
          have hSub1 : UInt32.ofNat (k' + 1) - 1 = UInt32.ofNat k' := by
            apply UInt32.toNat_inj.mp
            rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' (by omega),
              UInt32.toNat_ofNat_of_lt' (by omega)]
            simp only [UInt32.reduceToNat]; rw [hU] at hIdxLt; omega
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_br_cons,
            List.length_cons, List.length_nil, show 4 < 5 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, List.set_cons_succ, List.set_cons_zero,
            hSub1]
          have hStepEq : compareNatAt x y k' = compareNatAt x y index := by
            rw [← hCmpEq]; simp [compareNatAt, hHiEq, hLoEq]
          refine ⟨⟨rfl, k', _, _, _, _, by omega, hStepEq, rfl⟩, ?_⟩
          simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
            UInt32.toNat_ofNat_of_lt' (by omega : k' < UInt32.size),
            UInt32.toNat_ofNat_of_lt' (by omega : k' + 1 < UInt32.size)]
          omega
      · rw [ite_eq_right hLoEq]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
          List.length_cons, List.length_nil,
          show ¬ (5 < 5) by decide, show 5 < 5 + 4 by decide, show 5 - 5 = 0 by decide,
          show ¬ (7 < 5) by decide, show 7 < 5 + 4 by decide, show 7 - 5 = 2 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        by_cases hLoLt : (naturalLimbWordsAt x k).1 < (naturalLimbWordsAt y k).1
        · rw [ite_eq_left hLoLt]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          have hVal : compareNatAt x y k = 1 := by cases k <;> simp [compareNatAt, hHiEq, hLoEq, hLoLt]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
            List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
            List.cons_append, List.nil_append, ← hCmpEq, hVal]
          exact ⟨trivial, trivial⟩
        · rw [ite_eq_right hLoLt]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
          have hVal : compareNatAt x y k = 2 := by cases k <;> simp [compareNatAt, hHiEq, hLoEq, hLoLt]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
            List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
            List.cons_append, List.nil_append, ← hCmpEq, hVal]
          exact ⟨trivial, trivial⟩
    · rw [ite_eq_right hHiEq]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
        List.length_cons, List.length_nil,
        show ¬ (6 < 5) by decide, show 6 < 5 + 4 by decide, show 6 - 5 = 1 by decide,
        show ¬ (8 < 5) by decide, show 8 < 5 + 4 by decide, show 8 - 5 = 3 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      by_cases hHiLt : (naturalLimbWordsAt x k).2 < (naturalLimbWordsAt y k).2
      · rw [ite_eq_left hHiLt]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hVal : compareNatAt x y k = 1 := by cases k <;> simp [compareNatAt, hHiEq, hHiLt]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
          List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
          List.cons_append, List.nil_append, ← hCmpEq, hVal]
        exact ⟨trivial, trivial⟩
      · rw [ite_eq_right hHiLt]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        have hVal : compareNatAt x y k = 2 := by cases k <;> simp [compareNatAt, hHiEq, hHiLt]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
          List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
          List.cons_append, List.nil_append, ← hCmpEq, hVal]
        exact ⟨trivial, trivial⟩

/-- `ResidentBigNumeric.compareFunction` (under `Same`) returns `natOrderWord x y`
(`0` if `x = y`, `1` if `x < y`, `2` if `x > y`) for arbitrary multi-limb `Natural`s! -/
theorem compare_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magCountIdx cmpAtIdx : Nat} {actual : Fir.Wasm.Function} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.compareFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magCountIdx)
    (hCmpAtCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareAtName) = some cmpAtIdx)
    (hLxLt : (naturalLimbs x).length < UInt32.size)
    (hLyLt : (naturalLimbs y).length < UInt32.size)
    (hLCount : Wasm.TerminatesWith {} n magCountIdx b
      [.i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (UInt32.ofNat (naturalLimbs x).length)]))
    (hRCount : Wasm.TerminatesWith {} n magCountIdx b
      [.i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (UInt32.ofNat (naturalLimbs y).length)]))
    (hCmpAt : (naturalLimbs x).length = (naturalLimbs y).length →
      Wasm.TerminatesWith {} n cmpAtIdx b
        [.i32 (UInt32.ofNat ((naturalLimbs x).length - 1)), .i32 0, .i32 (UInt32.ofNat wR.value),
          .i32 0, .i32 (UInt32.ofNat wL.value)]
        (fun st' vs => st' = b ∧ vs = [.i32 (compareNatAt x y ((naturalLimbs x).length - 1))])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (natOrderWord x y) :: tail) := by
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeCountName, magCountIdx),
     (ResidentBigNumeric.compareAtName, cmpAtIdx)]
    hSame hAdapt (by simp [hMagCountCall, hCmpAtCall])
    (prog := [
      .localGet 0, .localGet 1, .call magCountIdx, .localSet 4,
      .localGet 2, .localGet 3, .call magCountIdx, .localSet 5,
      .localGet 4, .localGet 5, .eq,
      .iff 0 0
        [.localGet 0, .localGet 1, .localGet 2, .localGet 3,
         .localGet 4, .const 1, .sub, .call cmpAtIdx, .ret]
        [.localGet 4, .localGet 5, .ltU, .iff 0 0 [.const 1, .ret] [.const 2, .ret]]]) rfl
  have hNP : gf.numParams = 4 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32] := by rw [hDec.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat wR.value),
        .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.length_nil, show 0 < 4 by decide, show 1 < 4 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hLCount ?_
  rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hRCount ?_
  rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_eq_cons, List.length_cons, List.length_nil,
    show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 2 by decide, show 5 - 4 = 1 by decide,
    ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  by_cases hLenEq : (naturalLimbs x).length = (naturalLimbs y).length
  · rw [ite_eq_left (congrArg UInt32.ofNat hLenEq)]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
    have hPos := naturalLimbs_length_pos x
    have hU : UInt32.size = 4294967296 := rfl
    have hSub1 : UInt32.ofNat (naturalLimbs x).length - 1 = UInt32.ofNat ((naturalLimbs x).length - 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat_of_lt' hLxLt, UInt32.toNat_ofNat_of_lt' (by omega)]
      simp only [UInt32.reduceToNat]; rw [hU] at hLxLt; omega
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_sub_cons,
      List.length_cons, List.length_nil,
      show 0 < 4 by decide, show 1 < 4 by decide, show 2 < 4 by decide, show 3 < 4 by decide,
      show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hSub1]
    refine Wasm.wp_call_tw (hCmpAt hLenEq) ?_
    rintro st' _ ⟨rfl, rfl⟩
    have hOrd := compare_nat_exact x y
    rw [ite_eq_left hLenEq] at hOrd
    simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, hOrd]
    exact ⟨trivial, trivial⟩
  · have hU32Ne : UInt32.ofNat (naturalLimbs x).length ≠ UInt32.ofNat (naturalLimbs y).length := by
      intro h; apply hLenEq
      have := congrArg UInt32.toNat h
      rwa [UInt32.toNat_ofNat_of_lt' hLxLt, UInt32.toNat_ofNat_of_lt' hLyLt] at this
    rw [ite_eq_right hU32Ne]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
      List.length_cons, List.length_nil,
      show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
      show ¬ (5 < 4) by decide, show 5 < 4 + 2 by decide, show 5 - 4 = 1 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    have hOrd := compare_nat_exact x y
    rw [ite_eq_right hLenEq] at hOrd
    by_cases hLt : (naturalLimbs x).length < (naturalLimbs y).length
    · have hLtU : UInt32.ofNat (naturalLimbs x).length < UInt32.ofNat (naturalLimbs y).length := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLxLt, UInt32.toNat_ofNat_of_lt' hLyLt]
        exact hLt
      rw [ite_eq_left hLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      rw [ite_eq_left hLt] at hOrd
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append, ← hOrd]
      exact ⟨trivial, trivial⟩
    · have hNotLtU : ¬ (UInt32.ofNat (naturalLimbs x).length < UInt32.ofNat (naturalLimbs y).length) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLxLt, UInt32.toNat_ofNat_of_lt' hLyLt]
        exact hLt
      rw [ite_eq_right hNotLtU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      rw [ite_eq_right hLt] at hOrd
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append, ← hOrd]
      exact ⟨trivial, trivial⟩

/-- `ResidentBigNumeric.differenceLowFunction` (under `Same`) returns `(naturalLimbWordsAt (x - y) 0).1`
whenever `y < x` and `x - y < 2^64`. -/
theorem differenceLow_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magLowIdx : Nat} {actual : Fir.Wasm.Function} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.differenceLowFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hLt : y < x)
    (hSmall : x - y < UInt64.size)
    (hLLow0 : Wasm.TerminatesWith {} n magLowIdx b
      [.i32 0, .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x 0).1]))
    (hRLow0 : Wasm.TerminatesWith {} n magLowIdx b
      [.i32 0, .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y 0).1])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt64.ofNat (x - y)).toUInt32 :: tail) := by
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeLowName, magLowIdx)]
    hSame hAdapt (by simp [hMagLowCall])
    (prog := [
      .localGet 0, .localGet 1, .const 0, .call magLowIdx, .localSet 4,
      .localGet 2, .localGet 3, .const 0, .call magLowIdx, .localSet 5,
      .localGet 4, .localGet 5, .sub, .ret]) rfl
  have hNP : gf.numParams = 4 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32] := by rw [hDec.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat wR.value),
        .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0],
        locals := [.i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 1 < 4 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hLLow0 ?_
  rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, List.length_cons, List.length_nil,
    show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hRLow0 ?_
  rintro st' _ ⟨rfl, rfl⟩
  have hDiffLo : (naturalLimbWordsAt x 0).1 - (naturalLimbWordsAt y 0).1 = (UInt64.ofNat (x - y)).toUInt32 := by
    rw [(differenceLowHigh_exact hLt hSmall).1]
    simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, naturalLimbs, hSmall]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_sub_cons, Wasm.wp_ret_cons, List.length_cons, List.length_nil,
    show ¬ (4 < 4) by decide, show 4 < 4 + 2 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 2 by decide, show 5 - 4 = 1 by decide,
    ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hDiffLo, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- `ResidentBigNumeric.differenceHighFunction` (under `Same`) returns `((UInt64.ofNat (x - y)) >>> 32).toUInt32`
whenever `y < x` and `x - y < 2^64`. -/
theorem differenceHigh_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : Fir.Wasm.Function} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.differenceHighFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hLt : y < x)
    (hSmall : x - y < UInt64.size)
    (hLLow0 : Wasm.TerminatesWith {} n magLowIdx b
      [.i32 0, .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x 0).1]))
    (hLHigh0 : Wasm.TerminatesWith {} n magHighIdx b
      [.i32 0, .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x 0).2]))
    (hRLow0 : Wasm.TerminatesWith {} n magLowIdx b
      [.i32 0, .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y 0).1]))
    (hRHigh0 : Wasm.TerminatesWith {} n magHighIdx b
      [.i32 0, .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y 0).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 ((UInt64.ofNat (x - y)) >>> (32 : UInt64)).toUInt32 :: tail) := by
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeLowName, magLowIdx),
     (ResidentBigNumeric.magnitudeHighName, magHighIdx)]
    hSame hAdapt (by simp [hMagLowCall, hMagHighCall])
    (prog := [
      .localGet 0, .localGet 1, .const 0, .call magLowIdx, .localSet 4,
      .localGet 0, .localGet 1, .const 0, .call magHighIdx, .localSet 5,
      .localGet 2, .localGet 3, .const 0, .call magLowIdx, .localSet 6,
      .localGet 2, .localGet 3, .const 0, .call magHighIdx, .localSet 7,
      .localGet 4, .localGet 6, .ltU, .localSet 8,
      .localGet 5, .localGet 7, .sub, .localGet 8, .sub, .ret]) rfl
  have hNP : gf.numParams = 4 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32] := by rw [hDec.2.1]; rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat wR.value),
        .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
    List.length_cons, List.length_nil, show 0 < 4 by decide, show 1 < 4 by decide, ↓reduceIte,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hLLow0 ?_
  rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, List.length_cons, List.length_nil, show 0 < 4 by decide, show 1 < 4 by decide,
    show ¬ (4 < 4) by decide, show 4 < 4 + 5 by decide, show 4 - 4 = 0 by decide,
    ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hLHigh0 ?_
  rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, List.length_cons, List.length_nil, show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 5 by decide, show 5 - 4 = 1 by decide,
    ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hRLow0 ?_
  rintro st' _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, List.length_cons, List.length_nil, show 2 < 4 by decide, show 3 < 4 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 5 by decide, show 6 - 4 = 2 by decide,
    ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
  refine Wasm.wp_call_tw hRHigh0 ?_
  rintro st' _ ⟨rfl, rfl⟩
  have hDiffHi :
      (naturalLimbWordsAt x 0).2 - (naturalLimbWordsAt y 0).2 -
        (if (naturalLimbWordsAt x 0).1 < (naturalLimbWordsAt y 0).1 then 1 else 0) =
      ((UInt64.ofNat (x - y)) >>> (32 : UInt64)).toUInt32 := by
    rw [(differenceLowHigh_exact hLt hSmall).2]
    simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, naturalLimbs, hSmall]
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_ltU_cons, Wasm.wp_sub_cons, Wasm.wp_ret_cons, List.length_cons, List.length_nil,
    show ¬ (4 < 4) by decide, show 4 < 4 + 5 by decide, show 4 - 4 = 0 by decide,
    show ¬ (5 < 4) by decide, show 5 < 4 + 5 by decide, show 5 - 4 = 1 by decide,
    show ¬ (6 < 4) by decide, show 6 < 4 + 5 by decide, show 6 - 4 = 2 by decide,
    show ¬ (7 < 4) by decide, show 7 < 4 + 5 by decide, show 7 - 4 = 3 by decide,
    show ¬ (8 < 4) by decide, show 8 < 4 + 5 by decide, show 8 - 4 = 4 by decide,
    ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
    hDiffHi, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
    List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  exact ⟨trivial, trivial⟩

/-- Helper lemma: `(if a = 0 then (1 : UInt32) else 0) &&& (if b = 0 then 1 else 0) ≠ 0 ↔ a = 0 ∧ b = 0`. -/
private theorem and_eq_zero_flags_iff (a b : UInt32) :
    ((if a = 0 then (1 : UInt32) else 0) &&& (if b = 0 then 1 else 0) ≠ 0) ↔ (a = 0 ∧ b = 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-- Helper: `subLimbWordsAux` drop step at index `k < count`. -/
private theorem subLimbWordsAux_drop_step (x y count k last : Nat) (borrow : UInt32) (hk : k < count) :
    let lx := naturalLimbWordsAt x k
    let ly := naturalLimbWordsAt y k
    let lo := limbDiffLow lx.1 ly.1 borrow
    let hi := limbDiffHigh lx.1 lx.2 ly.1 ly.2 borrow
    let bOut := limbDiffBorrowOut lx.1 lx.2 ly.1 ly.2 borrow
    let nextLast := if lo = 0 ∧ hi = 0 then last else k + 1
    subLimbWordsAux ((paddedLimbWords x count).drop k) ((paddedLimbWords y count).drop k) borrow k last =
      let rest := subLimbWordsAux ((paddedLimbWords x count).drop (k + 1))
        ((paddedLimbWords y count).drop (k + 1)) bOut (k + 1) nextLast
      ((lo, hi) :: rest.1, rest.2.1, rest.2.2) := by
  have hDropX : (paddedLimbWords x count).drop k =
      naturalLimbWordsAt x k :: (paddedLimbWords x count).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hk])]
    simp [paddedLimbWords]
  have hDropY : (paddedLimbWords y count).drop k =
      naturalLimbWordsAt y k :: (paddedLimbWords y count).drop (k + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [hk])]
    simp [paddedLimbWords]
  rw [hDropX, hDropY]; rfl

set_option maxRecDepth 2048 in
/-- `ResidentBigNumeric.differenceScanFromFunction` (under `Same`) scans `count = (naturalLimbs x).length`
limbs when `y < x` and returns the exact canonical result limb count `(naturalLimbs (x - y)).length`! -/
theorem differenceScanFrom_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : Fir.Wasm.Function} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.differenceScanFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hLt : y < x)
    (hCntLt : (naturalLimbs x).length < 536870908)
    (hLLow : ∀ j < (naturalLimbs x).length, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ j < (naturalLimbs x).length, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ j < (naturalLimbs x).length, Wasm.TerminatesWith {} n magLowIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ j < (naturalLimbs x).length, Wasm.TerminatesWith {} n magHighIdx b
      [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
      (fun st' vs => st' = b ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 0, .i32 (UInt32.ofNat (naturalLimbs x).length), .i32 0,
        .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out => b' = b ∧ out = .i32 (UInt32.ofNat (naturalLimbs (x - y)).length) :: tail) := by
  set count := (naturalLimbs x).length
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeLowName, magLowIdx),
     (ResidentBigNumeric.magnitudeHighName, magHighIdx)]
    hSame hAdapt (by simp [hMagLowCall, hMagHighCall])
    (prog := [.loop 0 0 [
      .localGet 4, .localGet 5, .eq,
      .iff 0 0 [.localGet 6, .iff 0 0 [.unreachable] [], .localGet 7, .ret] [],
      .localGet 0, .localGet 1, .localGet 4, .call magLowIdx, .localSet 8,
      .localGet 0, .localGet 1, .localGet 4, .call magHighIdx, .localSet 9,
      .localGet 2, .localGet 3, .localGet 4, .call magLowIdx, .localSet 10,
      .localGet 2, .localGet 3, .localGet 4, .call magHighIdx, .localSet 11,
      .localGet 8, .localGet 10, .sub, .localSet 12,
      .localGet 8, .localGet 10, .ltU, .localSet 17,
      .localGet 12, .localGet 6, .ltU, .localSet 18,
      .localGet 12, .localGet 6, .sub, .localSet 12,
      .localGet 17, .localGet 18, .add, .localSet 17,
      .localGet 9, .localGet 11, .sub, .localSet 13,
      .localGet 9, .localGet 11, .ltU, .localSet 18,
      .localGet 13, .localGet 17, .ltU, .localSet 15,
      .localGet 13, .localGet 17, .sub, .localSet 13,
      .localGet 18, .localGet 15, .add, .localSet 17,
      .localGet 12, .const 0, .eq, .localGet 13, .const 0, .eq, .and,
      .iff 0 0
        [.localGet 7, .localSet 19]
        [.localGet 4, .const 1, .add, .localSet 19],
      .localGet 19, .localSet 7,
      .localGet 17, .localSet 6,
      .localGet 4, .const 1, .add, .localSet 4,
      .br 0]]) rfl
  have hNP : gf.numParams = 8 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 1 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  have hCanon := subLimbWords_padded_canonical hLt
  dsimp only at hCanon
  have hU : UInt32.size = 4294967296 := rfl
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 0, .i32 (UInt32.ofNat count), .i32 0,
        .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0,
          .i32 0, .i32 (UInt32.ofNat count), .i32 0, .i32 0],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  let Inv : Wasm.Store Unit → Wasm.Locals → Prop := fun st ls =>
    st = b ∧ ∃ (k last : Nat) (borrow : UInt32) (sLoc : List Wasm.Value),
      k ≤ count ∧ last ≤ k ∧
      (subLimbWordsAux ((paddedLimbWords x count).drop k) ((paddedLimbWords y count).drop k)
        borrow k last).2 = (0, (naturalLimbs (x - y)).length) ∧
      sLoc.length = 12 ∧
      ls = { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0,
               .i32 (UInt32.ofNat k), .i32 (UInt32.ofNat count), .i32 borrow, .i32 (UInt32.ofNat last)],
             locals := sLoc, values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ ls =>
    match ls.params[4]? with
    | some (Wasm.Value.i32 v) => count - v.toNat
    | _ => 0
  simp only [List.cons_append]
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · refine ⟨rfl, 0, 0, 0, _, Nat.zero_le _, Nat.le_refl _, ?_, rfl, rfl⟩
    exact Prod.ext hCanon.2.1 hCanon.2.2.1
  · rintro st ls ⟨rfl, k, last, borrow, sLoc, hKLe, hLastLe, hSubEq, hSLen, rfl⟩
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩ :
        ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11,
          sLoc = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := by
      match sLoc, hSLen with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11], _ =>
        exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_eq_cons,
      List.length_cons, List.length_nil, show 4 < 8 by decide, show 5 < 8 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hDone : k = count
    · subst hDone
      rw [ite_eq_left rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hDropX : (paddedLimbWords x count).drop count = [] := List.drop_of_length_le (by simp)
      have hDropY : (paddedLimbWords y count).drop count = [] := List.drop_of_length_le (by simp)
      rw [hDropX, hDropY] at hSubEq
      simp only [subLimbWordsAux, Prod.mk.injEq] at hSubEq
      rcases hSubEq with ⟨rfl, hLastEq⟩
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 6 < 8 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine wp_when_eq ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ret_cons,
        List.length_cons, List.length_nil, show 7 < 8 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, hLastEq,
        FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact ⟨trivial, trivial⟩
    · have hkLt : k < count := by omega
      have hNeU : UInt32.ofNat k ≠ UInt32.ofNat count := by
        intro h; apply hDone
        have := congrArg UInt32.toNat h
        rwa [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this
      rw [ite_eq_right hNeU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 8 by decide, show 1 < 8 by decide, show 4 < 8 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLLow k hkLt) ?_
      rintro st' _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 8 by decide, show 1 < 8 by decide, show 4 < 8 by decide,
        show ¬ (8 < 8) by decide, show 8 < 8 + 12 by decide, show 8 - 8 = 0 by decide,
        ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLHigh k hkLt) ?_
      rintro st' _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 2 < 8 by decide, show 3 < 8 by decide, show 4 < 8 by decide,
        show ¬ (9 < 8) by decide, show 9 < 8 + 12 by decide, show 9 - 8 = 1 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hRLow k hkLt) ?_
      rintro st' _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 2 < 8 by decide, show 3 < 8 by decide, show 4 < 8 by decide,
        show ¬ (10 < 8) by decide, show 10 < 8 + 12 by decide, show 10 - 8 = 2 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hRHigh k hkLt) ?_
      rintro st' _ ⟨rfl, rfl⟩
      have hStep := subLimbWordsAux_drop_step x y count k last borrow hkLt
      dsimp only at hStep
      rw [hStep] at hSubEq
      set lx := naturalLimbWordsAt x k
      set ly := naturalLimbWordsAt y k
      set lo := limbDiffLow lx.1 ly.1 borrow
      set hi := limbDiffHigh lx.1 lx.2 ly.1 ly.2 borrow
      set bOut := limbDiffBorrowOut lx.1 lx.2 ly.1 ly.2 borrow
      have hMidComm : (if lx.1 - ly.1 < borrow then (1 : UInt32) else 0) +
          (if lx.1 < ly.1 then 1 else 0) = limbDiffMiddleBorrow lx.1 ly.1 borrow := by
        unfold limbDiffMiddleBorrow; ac_rfl
      have hBOutComm : (if lx.2 - ly.2 < limbDiffMiddleBorrow lx.1 ly.1 borrow then (1 : UInt32) else 0) +
          (if lx.2 < ly.2 then 1 else 0) = bOut := by
        unfold bOut limbDiffBorrowOut; ac_rfl
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_sub_cons, Wasm.wp_ltU_cons, Wasm.wp_add_cons, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, Wasm.wp_and_cons, List.length_cons, List.length_nil,
        show 6 < 8 by decide,
        show ¬ (8 < 8) by decide, show 8 < 8 + 12 by decide, show 8 - 8 = 0 by decide,
        show ¬ (9 < 8) by decide, show 9 < 8 + 12 by decide, show 9 - 8 = 1 by decide,
        show ¬ (10 < 8) by decide, show 10 < 8 + 12 by decide, show 10 - 8 = 2 by decide,
        show ¬ (11 < 8) by decide, show 11 < 8 + 12 by decide, show 11 - 8 = 3 by decide,
        show ¬ (12 < 8) by decide, show 12 < 8 + 12 by decide, show 12 - 8 = 4 by decide,
        show ¬ (13 < 8) by decide, show 13 < 8 + 12 by decide, show 13 - 8 = 5 by decide,
        show ¬ (15 < 8) by decide, show 15 < 8 + 12 by decide, show 15 - 8 = 7 by decide,
        show ¬ (17 < 8) by decide, show 17 < 8 + 12 by decide, show 17 - 8 = 9 by decide,
        show ¬ (18 < 8) by decide, show 18 < 8 + 12 by decide, show 18 - 8 = 10 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hMidComm, hBOutComm]
      have hLoEq : lx.1 - ly.1 - borrow = lo := rfl
      have hHiEq : lx.2 - ly.2 - limbDiffMiddleBorrow lx.1 ly.1 borrow = hi := rfl
      rw [hLoEq, hHiEq]
      have hKSucc : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega)]
        simp only [UInt32.reduceToNat]; omega
      by_cases hZero : lo = 0 ∧ hi = 0
      · have hCond : (if hi = 0 then (1 : UInt32) else 0) &&& (if lo = 0 then 1 else 0) ≠ 0 := by
          rw [and_eq_zero_flags_iff]; exact ⟨hZero.2, hZero.1⟩
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left hCond]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show 4 < 8 by decide, show 6 < 8 by decide, show 7 < 8 by decide,
          show ¬ (17 < 8) by decide, show 17 < 8 + 12 by decide, show 17 - 8 = 9 by decide,
          show ¬ (19 < 8) by decide, show 19 < 8 + 12 by decide, show 19 - 8 = 11 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hKSucc]
        refine ⟨⟨rfl, k + 1, last, bOut, _, by omega, by omega, by simpa [hZero] using hSubEq, rfl, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
        omega
      · have hCond : ¬ ((if hi = 0 then (1 : UInt32) else 0) &&& (if lo = 0 then 1 else 0) ≠ 0) := by
          rw [and_eq_zero_flags_iff]; intro ⟨h2, h1⟩; exact hZero ⟨h1, h2⟩
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right hCond]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_localSet_cons, Wasm.Locals.set?,
          Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show 4 < 8 by decide, show 6 < 8 by decide, show 7 < 8 by decide,
          show ¬ (17 < 8) by decide, show 17 < 8 + 12 by decide, show 17 - 8 = 9 by decide,
          show ¬ (19 < 8) by decide, show 19 < 8 + 12 by decide, show 19 - 8 = 11 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hKSucc]
        refine ⟨⟨rfl, k + 1, k + 1, bOut, _, by omega, Nat.le_refl _, by simpa [hZero] using hSubEq, rfl, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
        omega

set_option maxRecDepth 4096 in
/-- `ResidentBigNumeric.writeDifferenceFromFunction` (under `Same`) writes every limb of
`naturalLimbs (x - y)` into `[addr + 32, addr + 32 + 8 * (naturalLimbs (x - y)).length)`
when `y < x`, preserving `NaturalRep` for both inputs via disjointness! -/
theorem writeDifferenceFrom_nat_runs {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {idx magLowIdx magHighIdx : Nat} {actual : Fir.Wasm.Function} {gf : Wasm.Function}
    {b : Wasm.Store Unit} {wL wR : Word32} {addr : UInt32} {x y : Nat}
    {tail : List Wasm.Value}
    (hClosed : n.imports = [])
    (hSame : Same ResidentBigNumeric.writeDifferenceFromFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf)
    (hFound : n.funcs[idx]? = some gf)
    (hMagLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMagHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hLt : y < x)
    (hCntLt : (naturalLimbs x).length < 536870908)
    (hFit : addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ UInt32.size)
    (hInMem : addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤
      b.mem.pages * wasmPageBytes)
    (hLLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs x).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur
        [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt x j).1]))
    (hLHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs x).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur
        [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wL.value)]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt x j).2]))
    (hRLow : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs x).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magLowIdx cur
        [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt y j).1]))
    (hRHigh : ∀ (j : Nat) (cur : Wasm.Store Unit), j < (naturalLimbs x).length →
      cur.mem.pages = b.mem.pages →
      (∀ z, z < addr.toNat + headerBytes ∨
        addr.toNat + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
        cur.mem.bytes z = b.mem.bytes z) →
      Wasm.TerminatesWith {} n magHighIdx cur
        [.i32 (UInt32.ofNat j), .i32 0, .i32 (UInt32.ofNat wR.value)]
        (fun st' vs => st' = cur ∧ vs = [.i32 (naturalLimbWordsAt y j).2])) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 0, .i32 (UInt32.ofNat (naturalLimbs (x - y)).length),
        .i32 (UInt32.ofNat (naturalLimbs x).length), .i32 0, .i32 addr,
        .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail)
      (fun b' out =>
        b' = { b with mem := writeLimbs32 b.mem addr 0 (naturalLimbs (x - y)) } ∧
        out = tail) := by
  set count := (naturalLimbs x).length
  set storeCount := (naturalLimbs (x - y)).length
  set res := subLimbWordsAux (paddedLimbWords x count) (paddedLimbWords y count) 0 0 0
  have hCanon := subLimbWords_padded_canonical hLt
  dsimp only at hCanon
  have hStoreLe : storeCount ≤ count := by
    have h1 := hCanon.2.2.1
    have h2 := hCanon.2.2.2.2.1
    change res.2.2 = storeCount at h1
    change res.2.2 ≤ count at h2
    omega
  have hResLimbs : (res.1.take storeCount).map limbUInt64OfWords = naturalLimbs (x - y) := by
    have h1 := hCanon.2.2.1
    have h2 := hCanon.2.2.2.2.2
    change res.2.2 = storeCount at h1
    change (res.1.take res.2.2).map limbUInt64OfWords = naturalLimbs (x - y) at h2
    rwa [← h1]
  have hResLen : res.1.length = count := by
    have := (subLimbWordsAux_spec (paddedLimbWords x count) (paddedLimbWords y count) 0 0 0
      (by simp) (.inl rfl) (Nat.le_refl _)).1
    simpa [res] using this
  have hDec := adapted_body_of_same_map
    [(ResidentBigNumeric.magnitudeLowName, magLowIdx),
     (ResidentBigNumeric.magnitudeHighName, magHighIdx)]
    hSame hAdapt (by simp [hMagLowCall, hMagHighCall])
    (prog := [.loop 0 0 [
      .localGet 5, .localGet 6, .eq,
      .iff 0 0 [.localGet 8, .iff 0 0 [.unreachable] [], .ret] [],
      .localGet 0, .localGet 1, .localGet 5, .call magLowIdx, .localSet 9,
      .localGet 0, .localGet 1, .localGet 5, .call magHighIdx, .localSet 10,
      .localGet 2, .localGet 3, .localGet 5, .call magLowIdx, .localSet 11,
      .localGet 2, .localGet 3, .localGet 5, .call magHighIdx, .localSet 12,
      .localGet 9, .localGet 11, .sub, .localSet 13,
      .localGet 9, .localGet 11, .ltU, .localSet 18,
      .localGet 13, .localGet 8, .ltU, .localSet 19,
      .localGet 13, .localGet 8, .sub, .localSet 13,
      .localGet 18, .localGet 19, .add, .localSet 18,
      .localGet 10, .localGet 12, .sub, .localSet 14,
      .localGet 10, .localGet 12, .ltU, .localSet 19,
      .localGet 14, .localGet 18, .ltU, .localSet 16,
      .localGet 14, .localGet 18, .sub, .localSet 14,
      .localGet 19, .localGet 16, .add, .localSet 18,
      .localGet 5, .localGet 7, .ltU,
      .iff 0 0
        [.localGet 5, .localGet 5, .add, .localSet 17,
         .localGet 17, .localGet 17, .add, .localSet 17,
         .localGet 17, .localGet 17, .add, .localSet 17,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
         .localGet 13, .store32 0,
         .localGet 5, .localGet 5, .add, .localSet 17,
         .localGet 17, .localGet 17, .add, .localSet 17,
         .localGet 17, .localGet 17, .add, .localSet 17,
         .localGet 4, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
         .localGet 14, .store32 4]
        [],
      .localGet 18, .localSet 8,
      .localGet 5, .const 1, .add, .localSet 5,
      .br 0]]) rfl
  have hNP : gf.numParams = 9 := by rw [Wasm.Function.numParams, hDec.1]; rfl
  have hNR : gf.results.length = 0 := by rw [hDec.2.2.1]; rfl
  have hLoc : gf.locals = [.i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32, .i32] := by
    rw [hDec.2.1]; rfl
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hFit' : addr.toNat + 32 + 8 * storeCount ≤ 4294967296 := by simpa only [hB, hL, hU] using hFit
  have hInMem' : addr.toNat + 32 + 8 * storeCount ≤ b.mem.pages * 65536 := by
    simpa only [hB, hL, wasmPageBytes] using hInMem
  refine terminatesWith_of_wp_closed hClosed hFound ?_
  rw [hDec.2.2.2]
  have hInitEq : gf.toLocals (([Wasm.Value.i32 0, .i32 (UInt32.ofNat storeCount),
        .i32 (UInt32.ofNat count), .i32 0, .i32 addr,
        .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0, .i32 (UInt32.ofNat wL.value)] ++ tail).take gf.numParams).reverse =
      { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0,
          .i32 addr, .i32 0, .i32 (UInt32.ofNat count), .i32 (UInt32.ofNat storeCount), .i32 0],
        locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
        values := [] } := by
    simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
  rw [hInitEq]
  let Inv : Wasm.Store Unit → Wasm.Locals → Prop := fun st ls =>
    ∃ (k : Nat) (borrow : UInt32) (sLoc : List Wasm.Value),
      k ≤ count ∧
      st = { b with mem := (writeLimbs32 b.mem addr 0
        ((res.1.take (min k storeCount)).map limbUInt64OfWords)) } ∧
      (subLimbWordsAux ((paddedLimbWords x count).drop k) ((paddedLimbWords y count).drop k)
        borrow k 0).1 = res.1.drop k ∧
      (subLimbWordsAux ((paddedLimbWords x count).drop k) ((paddedLimbWords y count).drop k)
        borrow k 0).2.1 = 0 ∧
      sLoc.length = 12 ∧
      ls = { params := [.i32 (UInt32.ofNat wL.value), .i32 0, .i32 (UInt32.ofNat wR.value), .i32 0,
               .i32 addr, .i32 (UInt32.ofNat k), .i32 (UInt32.ofNat count),
               .i32 (UInt32.ofNat storeCount), .i32 borrow],
             locals := sLoc, values := [] }
  let μ : Wasm.Store Unit → Wasm.Locals → Nat := fun _ ls =>
    match ls.params[5]? with
    | some (Wasm.Value.i32 v) => count - v.toNat
    | _ => 0
  simp only [List.cons_append]
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · refine ⟨0, 0, _, Nat.zero_le _, by simp [writeLimbs32], by simp [res], hCanon.2.1, rfl, rfl⟩
  · rintro st ls ⟨k, borrow, sLoc, hKLe, hStEq, hRemList, hRemBr, hSLen, rfl⟩
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩ :
        ∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11,
          sLoc = [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11] := by
      match sLoc, hSLen with
      | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11], _ =>
        exact ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_eq_cons,
      List.length_cons, List.length_nil, show 5 < 9 by decide, show 6 < 9 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    by_cases hDone : k = count
    · subst hDone
      rw [ite_eq_left rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      have hDropX : (paddedLimbWords x count).drop count = [] := List.drop_of_length_le (by simp)
      have hDropY : (paddedLimbWords y count).drop count = [] := List.drop_of_length_le (by simp)
      rw [hDropX, hDropY] at hRemBr
      simp only [subLimbWordsAux] at hRemBr
      subst hRemBr
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 8 < 9 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine wp_when_eq ?_
      have hMinEq : min count storeCount = storeCount := Nat.min_eq_right hStoreLe
      rw [hMinEq, hResLimbs] at hStEq
      simp only [Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR,
        List.drop_succ_cons, List.drop_zero, List.take_zero, List.nil_append, hStEq]
      exact ⟨trivial, trivial⟩
    · have hkLt : k < count := by omega
      have hNeU : UInt32.ofNat k ≠ UInt32.ofNat count := by
        intro h; apply hDone
        have := congrArg UInt32.toNat h
        rwa [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by omega)] at this
      rw [ite_eq_right hNeU]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      have hStPages : st.mem.pages = b.mem.pages := by
        rw [hStEq]; exact writeLimbs32_pages _ _ _ _
      have hStOut : ∀ z, z < addr.toNat + headerBytes ∨
          addr.toNat + headerBytes + naturalLimbBytes * storeCount ≤ z →
          st.mem.bytes z = b.mem.bytes z := by
        intro z hz
        rw [hStEq]
        have hLenLe : ((res.1.take (min k storeCount)).map limbUInt64OfWords).length ≤ storeCount := by
          rw [List.length_map, List.length_take]; omega
        rw [writeLimbs32_eq_writeLimbsWasm _ _ 0 _ (by rw [hB, hL, hU]; omega)]
        exact writeLimbsWasm_outside b.mem (by rw [hB, hL, hU]; omega) (by rw [hB, hL] at hz ⊢; omega)
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
        show 0 < 9 by decide, show 1 < 9 by decide, show 5 < 9 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLLow k st hkLt hStPages hStOut) ?_
      rintro st1 _ ⟨hEq1, rfl⟩; subst st1
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 0 < 9 by decide, show 1 < 9 by decide, show 5 < 9 by decide,
        show ¬ (9 < 9) by decide, show 9 < 9 + 12 by decide, show 9 - 9 = 0 by decide,
        ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hLHigh k st hkLt hStPages hStOut) ?_
      rintro st2 _ ⟨hEq2, rfl⟩; subst st2
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 2 < 9 by decide, show 3 < 9 by decide, show 5 < 9 by decide,
        show ¬ (10 < 9) by decide, show 10 < 9 + 12 by decide, show 10 - 9 = 1 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hRLow k st hkLt hStPages hStOut) ?_
      rintro st3 _ ⟨hEq3, rfl⟩; subst st3
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil, show 2 < 9 by decide, show 3 < 9 by decide, show 5 < 9 by decide,
        show ¬ (11 < 9) by decide, show 11 < 9 + 12 by decide, show 11 - 9 = 2 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw (hRHigh k st hkLt hStPages hStOut) ?_
      rintro st4 _ ⟨hEq4, rfl⟩; subst st4
      have hStep := subLimbWordsAux_drop_step x y count k 0 borrow hkLt
      dsimp only at hStep
      have hSubIgnoreLast : ∀ (as bs : List LimbWords) (br : UInt32) (j l1 l2 : Nat),
          (subLimbWordsAux as bs br j l1).1 = (subLimbWordsAux as bs br j l2).1 ∧
          (subLimbWordsAux as bs br j l1).2.1 = (subLimbWordsAux as bs br j l2).2.1 := by
        intro as bs br j l1 l2
        induction as generalizing bs br j l1 l2 with
        | nil => cases bs <;> simp [subLimbWordsAux]
        | cons a as ih =>
          cases bs with
          | nil => simp [subLimbWordsAux]
          | cons b' bs =>
            simp only [subLimbWordsAux]
            have hIH := ih bs (limbDiffBorrowOut a.1 a.2 b'.1 b'.2 br) (j + 1)
              (if limbDiffLow a.1 b'.1 br = 0 ∧ limbDiffHigh a.1 a.2 b'.1 b'.2 br = 0 then l1 else j + 1)
              (if limbDiffLow a.1 b'.1 br = 0 ∧ limbDiffHigh a.1 a.2 b'.1 b'.2 br = 0 then l2 else j + 1)
            exact ⟨congrArg _ hIH.1, hIH.2⟩
      set lx := naturalLimbWordsAt x k
      set ly := naturalLimbWordsAt y k
      set lo := limbDiffLow lx.1 ly.1 borrow
      set hi := limbDiffHigh lx.1 lx.2 ly.1 ly.2 borrow
      set bOut := limbDiffBorrowOut lx.1 lx.2 ly.1 ly.2 borrow
      have hRemList' : (lo, hi) :: (subLimbWordsAux ((paddedLimbWords x count).drop (k + 1))
          ((paddedLimbWords y count).drop (k + 1)) bOut (k + 1) 0).1 = res.1.drop k := by
        have h1 := congrArg Prod.fst hStep
        rw [h1, (hSubIgnoreLast _ _ bOut (k + 1) _ 0).1] at hRemList
        exact hRemList
      have hRemBr' : (subLimbWordsAux ((paddedLimbWords x count).drop (k + 1))
          ((paddedLimbWords y count).drop (k + 1)) bOut (k + 1) 0).2.1 = 0 := by
        have h1 := congrArg (fun p => p.2.1) hStep
        rw [h1, (hSubIgnoreLast _ _ bOut (k + 1) _ 0).2] at hRemBr
        exact hRemBr
      have hResDropK : res.1.drop k = res.1[k]'(by omega) :: res.1.drop (k + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [hResDropK] at hRemList'
      have hResAtK : res.1[k]'(by omega) = (lo, hi) := (List.cons.inj hRemList').1.symm
      have hNextList : (subLimbWordsAux ((paddedLimbWords x count).drop (k + 1))
          ((paddedLimbWords y count).drop (k + 1)) bOut (k + 1) 0).1 = res.1.drop (k + 1) :=
        (List.cons.inj hRemList').2
      have hMidComm : (if lx.1 - ly.1 < borrow then (1 : UInt32) else 0) +
          (if lx.1 < ly.1 then 1 else 0) = limbDiffMiddleBorrow lx.1 ly.1 borrow := by
        unfold limbDiffMiddleBorrow; ac_rfl
      have hBOutComm : (if lx.2 - ly.2 < limbDiffMiddleBorrow lx.1 ly.1 borrow then (1 : UInt32) else 0) +
          (if lx.2 < ly.2 then 1 else 0) = bOut := by
        unfold bOut limbDiffBorrowOut; ac_rfl
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_sub_cons, Wasm.wp_ltU_cons, Wasm.wp_add_cons, List.length_cons, List.length_nil,
        show 5 < 9 by decide, show 7 < 9 by decide, show 8 < 9 by decide,
        show ¬ (9 < 9) by decide, show 9 < 9 + 12 by decide, show 9 - 9 = 0 by decide,
        show ¬ (10 < 9) by decide, show 10 < 9 + 12 by decide, show 10 - 9 = 1 by decide,
        show ¬ (11 < 9) by decide, show 11 < 9 + 12 by decide, show 11 - 9 = 2 by decide,
        show ¬ (12 < 9) by decide, show 12 < 9 + 12 by decide, show 12 - 9 = 3 by decide,
        show ¬ (13 < 9) by decide, show 13 < 9 + 12 by decide, show 13 - 9 = 4 by decide,
        show ¬ (14 < 9) by decide, show 14 < 9 + 12 by decide, show 14 - 9 = 5 by decide,
        show ¬ (16 < 9) by decide, show 16 < 9 + 12 by decide, show 16 - 9 = 7 by decide,
        show ¬ (18 < 9) by decide, show 18 < 9 + 12 by decide, show 18 - 9 = 9 by decide,
        show ¬ (19 < 9) by decide, show 19 < 9 + 12 by decide, show 19 - 9 = 10 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
        hMidComm, hBOutComm]
      have hLoEq : lx.1 - ly.1 - borrow = lo := rfl
      have hHiEq : lx.2 - ly.2 - limbDiffMiddleBorrow lx.1 ly.1 borrow = hi := rfl
      rw [hLoEq, hHiEq]
      have hKSucc : (1 : UInt32) + UInt32.ofNat k = UInt32.ofNat (k + 1) := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega)]
        simp only [UInt32.reduceToNat]; omega
      by_cases hStore : k < storeCount
      · have hLtU : UInt32.ofNat k < UInt32.ofNat storeCount := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          exact hStore
        rw [ite_eq_left hLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        have hScale8 :
            ((UInt32.ofNat k + UInt32.ofNat k) + (UInt32.ofNat k + UInt32.ofNat k)) +
            ((UInt32.ofNat k + UInt32.ofNat k) + (UInt32.ofNat k + UInt32.ofNat k)) =
            UInt32.ofNat (naturalLimbBytes * k) := by
          apply UInt32.toNat_inj.mp
          rw [hL]
          simp only [UInt32.toNat_add,
            UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
            UInt32.toNat_ofNat_of_lt' (by omega : 8 * k < UInt32.size)]
          omega
        have hAddrEq : UInt32.ofNat (naturalLimbBytes * k) + (UInt32.ofNat headerBytes + addr) =
            addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k) := by ac_rfl
        have hAddrToNat : (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat =
            addr.toNat + headerBytes + naturalLimbBytes * k := by
          rw [UInt32.toNat_add, UInt32.toNat_add,
            UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega), UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
          rw [hB, hL, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hIn0 : ¬ ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat +
            (0 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
          rw [hAddrToNat, hStPages, hB, hL]; simp only [UInt32.toNat_zero]; omega
        have hIn4 : ¬ ((addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)).toNat +
            (4 : UInt32).toNat + 4 > st.mem.pages * 65536) := by
          rw [hAddrToNat, hStPages, hB, hL]; simp only [UInt32.reduceToNat]
          have hK1 : 8 * k + 4 + 4 = 8 * (k + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
          exact Nat.not_lt.mpr (Nat.le_trans
            (by rw [Nat.add_assoc (addr.toNat + 32), Nat.add_assoc (addr.toNat + 32), hK1]
                exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hStore) _)
            hInMem')
        have hWrPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_store32_cons, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show 4 < 9 by decide, show 5 < 9 by decide, show 8 < 9 by decide,
          show ¬ (13 < 9) by decide, show 13 < 9 + 12 by decide, show 13 - 9 = 4 by decide,
          show ¬ (14 < 9) by decide, show 14 < 9 + 12 by decide, show 14 - 9 = 5 by decide,
          show ¬ (17 < 9) by decide, show 17 < 9 + 12 by decide, show 17 - 9 = 8 by decide,
          show ¬ (18 < 9) by decide, show 18 < 9 + 12 by decide, show 18 - 9 = 9 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hScale8, hAddrEq, hWrPages, ite_eq_right hIn0, ite_eq_right hIn4, UInt32.add_zero, hKSucc]
        have hNewMem :
            { st with mem := ((st.mem.write32 (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k)) lo).write32
                (addr + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * k) + 4) hi) } =
            { b with mem := (writeLimbs32 b.mem addr 0
                ((res.1.take (min (k + 1) storeCount)).map limbUInt64OfWords)) } := by
          have hMin1 : min k storeCount = k := Nat.min_eq_left (by omega)
          have hMin2 : min (k + 1) storeCount = k + 1 := Nat.min_eq_left (by omega)
          rw [hMin2, List.take_succ_eq_append_getElem (by omega), hResAtK,
            List.map_append, List.map_singleton, writeLimbs32_append, Nat.zero_add]
          have hLenK : ((res.1.take k).map limbUInt64OfWords).length = k := by
            rw [List.length_map, List.length_take]; omega
          rw [hLenK, hStEq, hMin1]
          have hHalves := limbUInt64OfWords_halves lo hi
          simp only [writeLimbs32, hHalves.1, hHalves.2]
        refine ⟨⟨k + 1, bOut, _, by omega, hNewMem, hNextList, hRemBr', rfl, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
        omega
      · have hNotLtU : ¬ (UInt32.ofNat k < UInt32.ofNat storeCount) := by
          rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
            UInt32.toNat_ofNat_of_lt' (by omega)]
          exact hStore
        rw [ite_eq_right hNotLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_br_cons,
          List.length_cons, List.length_nil,
          show 5 < 9 by decide, show 8 < 9 by decide,
          show ¬ (18 < 9) by decide, show 18 < 9 + 12 by decide, show 18 - 9 = 9 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hKSucc]
        have hMinSame : min (k + 1) storeCount = min k storeCount := by omega
        rw [← hMinSame] at hStEq
        refine ⟨⟨k + 1, bOut, _, by omega, hStEq, hNextList, hRemBr', rfl, rfl⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero,
          UInt32.toNat_ofNat_of_lt' (by omega : k < UInt32.size),
          UInt32.toNat_ofNat_of_lt' (by omega : k + 1 < UInt32.size)]
        omega

end CalleeExecB

/-! ## Section 4: Live Natural Framing, `NatBigCoreInstalled`, and Full Arbitrary-Precision `Nat.add` -/

section NatAddRefinement

/-- A live natural operand `w` in the logical heap `s`: either a tagged immediate
(`n ≤ maxImmediatePayload`) or a live heap-backed `Natural` block strictly below `s.heapCursor`
and disjoint from every released block in `s.released`. -/
def LiveNaturalBlock (s : MemoryState) (w : Word32) (n : Nat) : Prop :=
  (∃ hFits : n ≤ maxImmediatePayload, w = Word32.encodeImmediate n hFits) ∨
  (heapBase ≤ w.value ∧
   w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ s.heapCursor ∧
   ∀ r ∈ s.released,
     w.value + headerBytes + naturalLimbBytes * (naturalLimbs n).length ≤ r.address.value ∨
     r.address.value + r.bytes ≤ w.value)

/-- Recover BOTH `NaturalRep t w n` and `LiveNaturalBlock s w n` directly from
`SpecValueRel`, `HeapRel`, `Blocks`, `CanonicalNaturalHeap`, and `Mirrors`! -/
theorem liveNaturalBlock_of_specValueRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s t : MemoryState} {am : AddrMap} {start : Nat} {w : Word32} {v : Spec.Value .bits32}
    {n : Nat}
    (view : Mirrors start s t) (rel : HeapRel tables h s am)
    (free : Blocks s.released h s am) (canon : CanonicalNaturalHeap h s am)
    (hVal : SpecValueRel am (.word32 w) v)
    (hLive : LiveValue h v)
    (hDec : (∃ hb, v = .object (.tagged n hb)) ∨
      (∃ l c, v = .object (.heap l) ∧ h[l]? = some c ∧ c.object = .natural n)) :
    NaturalRep t w n ∧ LiveNaturalBlock s w n := by
  refine ⟨naturalRep_of_specValueRel view rel free canon hVal hLive hDec, ?_⟩
  rcases hDec with ⟨hb, rfl⟩ | ⟨l, c, rfl, hAt, hNat⟩
  · cases hVal with
    | tagged _ hFits => exact .inl ⟨hFits, rfl⟩
  · cases hVal with
    | heap _ _ hMap _ =>
      have hAlive : c.live = true := by
        obtain ⟨c', hAt', hL'⟩ := hLive l rfl
        cases hAt.symm.trans hAt'; exact hL'
      obtain ⟨a', hMap', _, hdrS, hReadS, _, _, _⟩ := rel.live l c hAt hAlive
      cases hMap.symm.trans hMap'
      have hAdmS := canon l c w hdrS hAt hAlive hMap hReadS n hNat
      have hAllocEq := hAdmS.allocationBytes
      have hEndLe : w.value + hdrS.allocationBytes.toNat ≤ s.heapCursor := hAdmS.extent
      have hB : headerBytes = 32 := rfl
      have hL : naturalLimbBytes = 8 := rfl
      refine .inr ⟨hAdmS.addressBase, by rw [hB, hL] at hAllocEq ⊢; omega, ?_⟩
      intro r hr
      have hAp := free.live r hr l c w hdrS hAt hAlive hMap hReadS
      unfold Apart at hAp
      dsimp only at hAp
      rw [hB, hL] at hAllocEq ⊢
      rcases hAp with h1 | h2
      · exact .inr h1
      · exact .inl (by omega)

/-- Any live `NaturalRep t w n` satisfying `LiveNaturalBlock s w n` is preserved across
`natural_allocBlock_dispatch` AND across any subsequent writes confined to the freshly
allocated block `[addr.value, addr.value + bytes)`! -/
theorem liveNaturalBlock_frame_after_alloc {s t : MemoryState} {b b1 cur : Wasm.Store Unit}
    {w addr : Word32} {n bytes : Nat}
    (hRelB : ResidentMemoryRel t b.mem)
    (hRep : NaturalRep t w n)
    (hLive : LiveNaturalBlock s w n)
    (hPages1 : b.mem.pages ≤ b1.mem.pages)
    (hPagesCur : b1.mem.pages ≤ cur.mem.pages)
    (hCapCur : cur.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hLiveUnch : ∀ y, heapBase ≤ y → y < s.heapCursor →
      (∀ r ∈ s.released, y < r.address.value ∨ r.address.value + r.bytes ≤ y) →
      b1.mem.bytes y = b.mem.bytes y)
    (hAddrLoc : s.heapCursor ≤ addr.value ∨
      ∃ r ∈ s.released, r.address.value = addr.value ∧ r.bytes = bytes)
    (hCurOut : ∀ z, z < addr.value ∨ addr.value + bytes ≤ z → cur.mem.bytes z = b1.mem.bytes z) :
    ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
    NaturalRep (memStateView cur.mem t.heapCursor t.released) w n := by
  rcases hLive with ⟨hFits, hW⟩ | ⟨hBaseW, hEndW, hDisjRel⟩
  · exact ⟨memStateView_rel cur.mem t.heapCursor t.released hCapCur, .immediate hFits hW⟩
  · refine naturalRep_mem_frame hRelB hRep (Nat.le_trans hPages1 hPagesCur) hCapCur ?_
    intro y hLo hHi
    have hNotInAlloc : y < addr.value ∨ addr.value + bytes ≤ y := by
      rcases hAddrLoc with hBump | ⟨r, hr, hEqA, hEqB⟩
      · exact .inl (by omega)
      · rcases hDisjRel r hr with h1 | h2
        · exact .inl (by omega)
        · exact .inr (by omega)
    rw [hCurOut y hNotInAlloc]
    exact hLiveUnch y (by omega) (by omega) (fun r hr => by
      rcases hDisjRel r hr with h1 | h2
      · exact .inl (by omega)
      · exact .inr (by omega))

/-- Shared installed resident big-numeric infrastructure (used by BOTH `Nat.add` and `Nat.sub`!).
Accepts `Same` actuals directly from `Kept` / `ResidentLinker`! -/
structure NatBigCoreInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat) where
  closed : n.imports = []
  memory32 : n.memIs64 = false
  core : NatCoreInstalled sm n
  allocIdx : Nat
  oomIdx : Nat
  oneLimbIdx : Nat
  bigAllocIdx : Nat
  magCountIdx : Nat
  magLowIdx : Nat
  magHighIdx : Nat
  intCountIdx : Nat
  intLowIdx : Nat
  intHighIdx : Nat
  allocFn : Wasm.Function
  oomFn : Wasm.Function
  oneLimbFn : Wasm.Function
  bigAllocFn : Wasm.Function
  magCountFn : Wasm.Function
  magLowActual : Fir.Wasm.Function
  magLowFn : Wasm.Function
  magHighActual : Fir.Wasm.Function
  magHighFn : Wasm.Function
  allocCall : FirTalos.callIndex? sm (.declaration allocateName) = some allocIdx
  oomCall : FirTalos.callIndex? sm (.declaration oomTrapName) = some oomIdx
  oneLimbCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some oneLimbIdx
  bigAllocCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some bigAllocIdx
  magCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magCountIdx
  magLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx
  magHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx
  intCountCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCountName) = some intCountIdx
  intLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerLowName) = some intLowIdx
  intHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerHighName) = some intHighIdx
  allocAdapted : FirTalos.function sm (allocateFunction g) = .ok allocFn
  allocFound : n.funcs[allocIdx]? = some allocFn
  oomAdapted : FirTalos.function sm (oomTrapFunction g) = .ok oomFn
  oomFound : n.funcs[oomIdx]? = some oomFn
  oneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok oneLimbFn
  oneLimbFound : n.funcs[oneLimbIdx]? = some oneLimbFn
  bigAllocAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok bigAllocFn
  bigAllocFound : n.funcs[bigAllocIdx]? = some bigAllocFn
  magCountAdapted : FirTalos.function sm ResidentBigNumeric.magnitudeCountFunction = .ok magCountFn
  magCountFound : n.funcs[magCountIdx]? = some magCountFn
  magLowSame : Same ResidentBigNumeric.magnitudeLowFunction magLowActual
  magLowAdapted : FirTalos.function sm magLowActual = .ok magLowFn
  magLowFound : n.funcs[magLowIdx]? = some magLowFn
  magHighSame : Same ResidentBigNumeric.magnitudeHighFunction magHighActual
  magHighAdapted : FirTalos.function sm magHighActual = .ok magHighFn
  magHighFound : n.funcs[magHighIdx]? = some magHighFn

/-- Installed resident `Nat.add` helper and all of its callees (`Same`-aware!). -/
structure NatAddInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat) where
  big : NatBigCoreInstalled sm n g
  natSumIdx : Nat
  sumCarryIdx : Nat
  writeSumIdx : Nat
  natAddIdx : Nat
  natSumFn : Wasm.Function
  sumCarryActual : Fir.Wasm.Function
  sumCarryFn : Wasm.Function
  writeSumActual : Fir.Wasm.Function
  writeSumFn : Wasm.Function
  natAddActual : Fir.Wasm.Function
  natAddFn : Wasm.Function
  natSumCall : FirTalos.callIndex? sm (.declaration ResidentNumeric.naturalSumName) = some natSumIdx
  sumCarryCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.sumCarryFromName) = some sumCarryIdx
  writeSumCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeSumFromName) = some writeSumIdx
  natSumAdapted : FirTalos.function sm ResidentNumeric.naturalSumFunction = .ok natSumFn
  natSumFound : n.funcs[natSumIdx]? = some natSumFn
  sumCarrySame : Same ResidentBigNumeric.sumCarryFromFunction sumCarryActual
  sumCarryAdapted : FirTalos.function sm sumCarryActual = .ok sumCarryFn
  sumCarryFound : n.funcs[sumCarryIdx]? = some sumCarryFn
  writeSumSame : Same ResidentBigNumeric.writeSumFromFunction writeSumActual
  writeSumAdapted : FirTalos.function sm writeSumActual = .ok writeSumFn
  writeSumFound : n.funcs[writeSumIdx]? = some writeSumFn
  natAddSame : Same ResidentBigNumeric.natAddFunction natAddActual
  natAddAdapted : FirTalos.function sm natAddActual = .ok natAddFn
  natAddFound : n.funcs[natAddIdx]? = some natAddFn

/-- Helper: `extendUI32` followed by `wrapI64` is the identity on every `UInt32`. -/
private theorem u32_extend_wrap (w : UInt32) :
    UInt32.ofNat ((UInt64.ofNat w.toNat).toNat % 2 ^ 32) = w := by
  apply UInt32.toNat_inj.mp
  have hLt : w.toNat < UInt64.size := Nat.lt_trans w.toNat_lt (by decide)
  rw [UInt64.toNat_ofNat_of_lt' hLt, Nat.mod_eq_of_lt (show w.toNat < 2 ^ 32 from w.toNat_lt),
    UInt32.toNat_ofNat_of_lt' w.toNat_lt]

/-- Continuation produced by `Wasm.wp_iff_cons` for an `ifElse` followed by `tail`. -/
private abbrev iffCont (n : Wasm.Module) (tail : Wasm.Program) (Q : Wasm.Assertion Unit) :
    Wasm.Assertion Unit := fun cont =>
  match cont with
  | .Fallthrough st' s' => Wasm.wp n tail Q st' { params := s'.params, locals := s'.locals }
  | .Break 0 st' s' => Wasm.wp n tail Q st' { params := s'.params, locals := s'.locals }
  | .Break (k + 1) st' s' => Q (.Break k st' s')
  | other => Q other

set_option maxRecDepth 2048 in
/-- Exact adapted body of `ResidentBigNumeric.natAddFunction` under `Same`. -/
private theorem natAdd_adapted_body {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Nat}
    (inst : NatAddInstalled sm n g) :
    inst.natAddFn.numParams = 2 ∧
    inst.natAddFn.results.length = 1 ∧
    inst.natAddFn.locals = List.replicate 17 .i32 ∧
    inst.natAddFn.body = [
      .localGet 0, .const 1, .and, .localGet 1, .const 1, .and, .and,
      .iff 0 0
        [.localGet 0, .const 1, .shrU, .const 0, .localGet 1, .const 1, .shrU, .const 0,
         .call inst.natSumIdx, .extendUI32, .wrapI64, .ret]
        [.const 0, .localSet 5, .const 0, .localSet 6,
         .localGet 0, .call inst.big.core.validateNaturalIdx,
         .localGet 1, .call inst.big.core.validateNaturalIdx,
         .localGet 0, .localGet 5, .call inst.big.magCountIdx, .localSet 7,
         .localGet 1, .localGet 6, .call inst.big.magCountIdx, .localSet 8,
         .localGet 7, .localGet 8, .ltU,
         .iff 0 0 [.localGet 8, .localSet 9] [.localGet 7, .localSet 9],
         .localGet 0, .localGet 5, .localGet 1, .localGet 6, .const 0, .localGet 9, .const 0,
         .call inst.sumCarryIdx, .localSet 15,
         .localGet 9, .localGet 15, .add, .localSet 10,
         .localGet 10, .const 1, .eq,
         .iff 0 0
           [.localGet 0, .localGet 5, .const 0, .call inst.big.magLowIdx, .localSet 11,
            .localGet 0, .localGet 5, .const 0, .call inst.big.magHighIdx, .localSet 12,
            .localGet 1, .localGet 6, .const 0, .call inst.big.magLowIdx, .localSet 13,
            .localGet 1, .localGet 6, .const 0, .call inst.big.magHighIdx, .localSet 14,
            .localGet 11, .localGet 12, .localGet 13, .localGet 14, .call inst.natSumIdx,
            .extendUI32, .wrapI64, .ret]
           [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 10,
            .call inst.big.bigAllocIdx, .localSet 2,
            .localGet 0, .localGet 5, .localGet 1, .localGet 6, .localGet 2, .const 0,
            .localGet 9, .const 0, .call inst.writeSumIdx, .localSet 16,
            .localGet 16, .localGet 15, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
            .localGet 15,
            .iff 0 0
              [.localGet 9, .localGet 9, .add, .localSet 17,
               .localGet 17, .localGet 17, .add, .localSet 17,
               .localGet 17, .localGet 17, .add, .localSet 17,
               .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
               .const 1, .store32 0,
               .localGet 9, .localGet 9, .add, .localSet 17,
               .localGet 17, .localGet 17, .add, .localSet 17,
               .localGet 17, .localGet 17, .add, .localSet 17,
               .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
               .const 0, .store32 4]
              [],
            .localGet 2, .extendUI32, .wrapI64, .ret]]] ++
      FirTalos.functionTerminal sm inst.natAddActual := by
  have hDec := adapted_body_of_same_map [
    (ResidentNumeric.naturalSumName, inst.natSumIdx),
    (ResidentBigNumeric.validateNaturalName, inst.big.core.validateNaturalIdx),
    (ResidentBigNumeric.magnitudeCountName, inst.big.magCountIdx),
    (ResidentBigNumeric.sumCarryFromName, inst.sumCarryIdx),
    (ResidentBigNumeric.magnitudeLowName, inst.big.magLowIdx),
    (ResidentBigNumeric.magnitudeHighName, inst.big.magHighIdx),
    (ResidentBigNumeric.allocateName, inst.big.bigAllocIdx),
    (ResidentBigNumeric.writeSumFromName, inst.writeSumIdx)]
    inst.natAddSame inst.natAddAdapted
    (by simp [inst.natSumCall, inst.big.core.validateNaturalFound, inst.big.magCountCall,
      inst.sumCarryCall, inst.big.magLowCall, inst.big.magHighCall, inst.big.bigAllocCall,
      inst.writeSumCall]) rfl
  refine ⟨by rw [Wasm.Function.numParams, hDec.1]; rfl,
    by rw [hDec.2.2.1]; rfl,
    by rw [hDec.2.1]; rfl,
    hDec.2.2.2⟩

/-- Helper: if `NaturalRep t w n` is heap-backed, then `1 &&& UInt32.ofNat w.value = 0` and
`maxImmediatePayload < n`. -/
private theorem naturalRep_heap_lowBit_and_large {t : MemoryState} {w : Word32} {n : Nat}
    {hdr : Header} (hAdm : NaturalValidatorAdmission t w n hdr) :
    (1 : UInt32) &&& UInt32.ofNat w.value = 0 ∧ maxImmediatePayload < n := by
  have hEven : w.value % 2 = 0 := by
    have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdm.headerRead).1
    unfold Word32.classify at hHeap
    split at hHeap
    · simp at hHeap
    · split at hHeap
      · simp at hHeap
      · omega
  have hBit : (1 : UInt32) &&& UInt32.ofNat w.value = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' w.isLt]
    change 1 &&& w.value = 0
    rw [Nat.and_comm, Nat.and_one_is_mod, hEven]
  exact ⟨hBit, hAdm.heapBacked⟩

/-- Unified 3-way execution outcome for an allocating `Nat` operation (`Nat.add`, `Nat.sub`, etc.)
returning mathematical result `value : Nat` over `Allocating n R view full ends start g`:
- `immediate`: `value ≤ maxImmediatePayload`, ZERO heap/store change, returns `Word32.encodeImmediate`.
- `allocated`: `maxImmediatePayload < value`, allocates canonical `Natural` block (reuse or bump!),
  synchronized with `allocateIn (allocateNatural · value)`, preserves `R`, returns live `Word32`.
- `oom`: `maxImmediatePayload < value`, cleanly traps in `setFrontierStore b g oomFrontierMark`
  preserving `full` and `view`, WITH an explicit `hNoRoom` witness (contradicted on `RoomStore`
  whenever `s.heapCursor + naturalAllocationBytes value < wordModulus`!). -/
inductive NatOpOutcome {V : Type} (n : Wasm.Module)
    (R : Store Host → Store Unit → Prop) (view : Store Unit → V)
    (full : Store Unit → Prop) (g : Nat)
    (a : Store Host) (b : Store Unit) (value : Nat)
    (Ran : Store Unit → Word32 → Prop) (Trapped : Prop) : Prop where
  | immediate (hFits : value ≤ maxImmediatePayload)
      (hRun : Ran b (Word32.encodeImmediate value hFits))
  | allocated (hLarge : maxImmediatePayload < value)
      (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit)
      (hHost : allocateIn (allocateNatural · value) a.host.runtime.heap.released a.host.runtime.heap =
        .ok (s', rest, addr))
      (hRel' : R (setHeap (clearFailure a) s' rest) b')
      (hRun : Ran b' addr)
  | oom (hLarge : maxImmediatePayload < value)
      (hNoRoom :
        536870908 ≤ (naturalLimbs value).length ∨
        (ReleasedBlockIndex.takeExact a.host.runtime.heap.released
            (align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) = none ∧
          (UInt32.size ≤ a.host.runtime.heap.heapCursor +
              align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length) ∨
            (b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length)) ∧
              b.memoryCap n 0 < pagesFor (a.host.runtime.heap.heapCursor +
                align8 (headerBytes + naturalLimbBytes * (naturalLimbs value).length))))))
      (hFull : full (setFrontierStore b g oomFrontierMark))
      (hView : view (setFrontierStore b g oomFrontierMark) = view b)
      (hTrap : Trapped)

/-- Factored checked arbitrary-precision path of `ResidentBigNumeric.natAddFunction`
(entered whenever at least one operand is heap-backed, so `hAnd0` and `maxImmediatePayload < x + y`). -/
private theorem natAdd_checked_refines {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (alloc : Allocating n R view full ends start g)
    (inst : NatAddInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemT : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hRepR : NaturalRep t wR y)
    (hLiveL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLiveR : LiveNaturalBlock a.host.runtime.heap wR y)
    (hGlobal : g < b.globals.globals.length)
    (hAnd0 : ((1 : UInt32) &&& UInt32.ofNat wR.value) &&& ((1 : UInt32) &&& UInt32.ofNat wL.value) = 0)
    (hLargeSum : maxImmediatePayload < x + y) :
    NatOpOutcome n R view full g a b (x + y)
      (fun bOut wOut =>
        Wasm.TerminatesWith {} n inst.natAddIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun b' out => b' = bOut ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.natAddIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  obtain ⟨hNP, hNR, hLoc, hBody⟩ := natAdd_adapted_body inst
  have hClosed := inst.big.closed
  have hNotImpAlloc : n.imports[inst.big.allocIdx]? = none := by rw [hClosed]; rfl
  have hFoundAlloc : n.funcs[inst.big.allocIdx - n.imports.length]? = some inst.big.allocFn := by
    rw [hClosed, List.length_nil, Nat.sub_zero]; exact inst.big.allocFound
  set lxLen := (naturalLimbs x).length
  set lyLen := (naturalLimbs y).length
  set count := max lxLen lyLen
  set sumRes := addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0
  have hAddCan := addLimbWords_padded_canonical x y
  dsimp only at hAddCan
  have hLxMax : lxLen < 536870908 := naturalRep_limbCount_lt_max hMemT hRepL
  have hLyMax : lyLen < 536870908 := naturalRep_limbCount_lt_max hMemT hRepR
  have hCntMax : count < 536870908 := by omega
  have hResLenEq : (naturalLimbs (x + y)).length = count + sumRes.2.toNat := hAddCan.2.1
  have hCarry01 : sumRes.2 = 0 ∨ sumRes.2 = 1 := hAddCan.1
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  have hResAdd : (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2 +
      UInt32.ofNat count = UInt32.ofNat (naturalLimbs (x + y)).length := by
    apply UInt32.toNat_inj.mp
    have hCLe : sumRes.2.toNat ≤ 1 := by rcases hCarry01 with hC | hC <;> simp [hC]
    change ((sumRes.2 + UInt32.ofNat count).toNat = (UInt32.ofNat (naturalLimbs (x + y)).length).toNat)
    rw [hResLenEq, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
      UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  have hMaxSel : (if UInt32.ofNat lxLen < UInt32.ofNat lyLen then UInt32.ofNat lyLen else UInt32.ofNat lxLen) =
      UInt32.ofNat count := by
    by_cases hLt : lxLen < lyLen
    · have hLtU : UInt32.ofNat lxLen < UInt32.ofNat lyLen := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega)]; exact hLt
      rw [ite_eq_left hLtU]; congr 1; omega
    · have hNotLtU : ¬ (UInt32.ofNat lxLen < UInt32.ofNat lyLen) := by
        rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega)]; exact hLt
      rw [ite_eq_right hNotLtU]; congr 1; omega
  have hValL := inst.big.core.validateNatural (env := {}) hMemT hRepL (tail := [])
  have hValR := inst.big.core.validateNatural (env := {}) hMemT hRepR (tail := [])
  have hCntL := magnitudeCount_nat_runs inst.big.core hClosed inst.big.intCountCall
    inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (tail := [])
  have hCntR := magnitudeCount_nat_runs inst.big.core hClosed inst.big.intCountCall
    inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (tail := [])
  have hSumCarry := sumCarryFrom_nat_runs (count := count) hClosed inst.sumCarrySame inst.sumCarryAdapted
    inst.sumCarryFound inst.big.magLowCall inst.big.magHighCall (by rw [hU]; omega)
    (fun j hj => magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
      inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
      inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by rw [hU]; omega) (tail := []))
    (fun j hj => magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
      inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
      inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by rw [hU]; omega) (tail := []))
    (fun j hj => magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
      inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
      inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by rw [hU]; omega) (tail := []))
    (fun j hj => magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
      inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
      inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by rw [hU]; omega) (tail := []))
    (tail := [])
  have hPrefixWp : ∀ (Q : Wasm.Assertion Unit),
      Wasm.wp n [
        .localGet 10, .const 1, .eq,
        .iff 0 0
          [.localGet 0, .localGet 5, .const 0, .call inst.big.magLowIdx, .localSet 11,
           .localGet 0, .localGet 5, .const 0, .call inst.big.magHighIdx, .localSet 12,
           .localGet 1, .localGet 6, .const 0, .call inst.big.magLowIdx, .localSet 13,
           .localGet 1, .localGet 6, .const 0, .call inst.big.magHighIdx, .localSet 14,
           .localGet 11, .localGet 12, .localGet 13, .localGet 14, .call inst.natSumIdx,
           .extendUI32, .wrapI64, .ret]
          [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 10,
           .call inst.big.bigAllocIdx, .localSet 2,
           .localGet 0, .localGet 5, .localGet 1, .localGet 6, .localGet 2, .const 0,
           .localGet 9, .const 0, .call inst.writeSumIdx, .localSet 16,
           .localGet 16, .localGet 15, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
           .localGet 15,
           .iff 0 0
             [.localGet 9, .localGet 9, .add, .localSet 17,
              .localGet 17, .localGet 17, .add, .localSet 17,
              .localGet 17, .localGet 17, .add, .localSet 17,
              .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
              .const 1, .store32 0,
              .localGet 9, .localGet 9, .add, .localSet 17,
              .localGet 17, .localGet 17, .add, .localSet 17,
              .localGet 17, .localGet 17, .add, .localSet 17,
              .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
              .const 0, .store32 4]
             [],
           .localGet 2, .extendUI32, .wrapI64, .ret]]
        (iffCont n (FirTalos.functionTerminal sm inst.natAddActual) Q) b
        { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
          locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 (UInt32.ofNat lxLen), .i32 (UInt32.ofNat lyLen),
            .i32 (UInt32.ofNat count), .i32 (UInt32.ofNat (naturalLimbs (x + y)).length),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 sumRes.2, .i32 0, .i32 0, .i32 0],
          values := [] } {} →
      Wasm.wp n inst.natAddFn.body Q b
        (inst.natAddFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
          .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natAddFn.numParams).reverse) {} := by
    intro Q hNext
    rw [hBody]
    have hInitEq : inst.natAddFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
          .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natAddFn.numParams).reverse =
        { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
          locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
      simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
    rw [hInitEq]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      Wasm.wp_and_cons, List.length_cons, List.length_nil,
      show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hAnd0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine (congrArg (fun q => Wasm.wp n _ q _ _ _)
      (show iffCont n (FirTalos.functionTerminal sm inst.natAddActual) Q = _ by
        funext cont; cases cont with | Break k _ _ => cases k <;> rfl | _ => rfl)).mp ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 2 by decide, show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
      show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw hValL ?_
    rintro st1 _ ⟨hEq1, rfl⟩; subst st1
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hValR ?_
    rintro st2 _ ⟨hEq2, rfl⟩; subst st2
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 2 by decide, show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hCntL ?_
    rintro st3 _ ⟨hEq3, rfl⟩; subst st3
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show 1 < 2 by decide, show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
      show ¬ (7 < 2) by decide, show 7 < 2 + 17 by decide, show 7 - 2 = 5 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hCntR ?_
    rintro st4 _ ⟨hEq4, rfl⟩; subst st4
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_ltU_cons, List.length_cons, List.length_nil,
      show ¬ (7 < 2) by decide, show 7 < 2 + 17 by decide, show 7 - 2 = 5 by decide,
      show ¬ (8 < 2) by decide, show 8 < 2 + 17 by decide, show 8 - 2 = 6 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_iff_cons rfl
    have hMaxBranch :
        Wasm.wp n [
          .localGet 0, .localGet 5, .localGet 1, .localGet 6, .const 0, .localGet 9, .const 0,
          .call inst.sumCarryIdx, .localSet 15, .localGet 9, .localGet 15, .add, .localSet 10,
          .localGet 10, .const 1, .eq,
          .iff 0 0
            [.localGet 0, .localGet 5, .const 0, .call inst.big.magLowIdx, .localSet 11,
             .localGet 0, .localGet 5, .const 0, .call inst.big.magHighIdx, .localSet 12,
             .localGet 1, .localGet 6, .const 0, .call inst.big.magLowIdx, .localSet 13,
             .localGet 1, .localGet 6, .const 0, .call inst.big.magHighIdx, .localSet 14,
             .localGet 11, .localGet 12, .localGet 13, .localGet 14, .call inst.natSumIdx,
             .extendUI32, .wrapI64, .ret]
            [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 10,
             .call inst.big.bigAllocIdx, .localSet 2,
             .localGet 0, .localGet 5, .localGet 1, .localGet 6, .localGet 2, .const 0,
             .localGet 9, .const 0, .call inst.writeSumIdx, .localSet 16,
             .localGet 16, .localGet 15, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
             .localGet 15,
             .iff 0 0
               [.localGet 9, .localGet 9, .add, .localSet 17,
                .localGet 17, .localGet 17, .add, .localSet 17,
                .localGet 17, .localGet 17, .add, .localSet 17,
                .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
                .const 1, .store32 0,
                .localGet 9, .localGet 9, .add, .localSet 17,
                .localGet 17, .localGet 17, .add, .localSet 17,
                .localGet 17, .localGet 17, .add, .localSet 17,
                .localGet 2, .const (UInt32.ofNat headerBytes), .add, .localGet 17, .add,
                .const 0, .store32 4]
               [],
             .localGet 2, .extendUI32, .wrapI64, .ret]]
          (iffCont n (FirTalos.functionTerminal sm inst.natAddActual) Q) b
          { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
            locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
              .i32 (UInt32.ofNat lxLen), .i32 (UInt32.ofNat lyLen),
              .i32 (UInt32.ofNat count), .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0],
            values := [] } {} := by
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        List.length_cons, List.length_nil,
        show 0 < 2 by decide, show 1 < 2 by decide,
        show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
        show ¬ (9 < 2) by decide, show 9 < 2 + 17 by decide, show 9 - 2 = 7 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hSumCarry ?_
      rintro st5 _ ⟨hEq5, rfl⟩; subst st5
      rw [Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (15 < 2) by decide, show 15 < 2 + 17 by decide, show 15 - 2 = 13 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      rw [Wasm.wp_localGet_cons]
      simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (9 < 2) by decide, show 9 < 2 + 17 by decide, show 9 - 2 = 7 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [Wasm.wp_localGet_cons]
      simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (15 < 2) by decide, show 15 < 2 + 17 by decide, show 15 - 2 = 13 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [Wasm.wp_add_cons]; dsimp only; rw [hResAdd, Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      exact hNext
    by_cases hLtU : UInt32.ofNat lxLen < UInt32.ofNat lyLen
    · rw [ite_eq_left hLtU, ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [Wasm.wp_localGet_cons]
      simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (8 < 2) by decide, show 8 < 2 + 17 by decide, show 8 - 2 = 6 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (9 < 2) by decide, show 9 < 2 + 17 by decide, show 9 - 2 = 7 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      rw [Wasm.wp_nil]; dsimp only
      have hEqM : UInt32.ofNat lyLen = UInt32.ofNat count := by simpa [hLtU] using hMaxSel
      have hLocM := congrArg (fun v => [Wasm.Value.i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
        .i32 (UInt32.ofNat lxLen), .i32 (UInt32.ofNat lyLen), .i32 v,
        .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0]) hEqM
      exact (congrArg (fun ls => Wasm.wp n _ _ _ { params := _, locals := ls, values := [] } {}) hLocM).mpr hMaxBranch
    · rw [ite_eq_right hLtU, ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      rw [Wasm.wp_localGet_cons]
      simp only [Wasm.Locals.get, List.length_cons, List.length_nil,
        show ¬ (7 < 2) by decide, show 7 < 2 + 17 by decide, show 7 - 2 = 5 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rw [Wasm.wp_localSet_cons]
      simp only [Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (9 < 2) by decide, show 9 < 2 + 17 by decide, show 9 - 2 = 7 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      rw [Wasm.wp_nil]; dsimp only
      have hEqM : UInt32.ofNat lxLen = UInt32.ofNat count := by simpa [hLtU] using hMaxSel
      have hLocM := congrArg (fun v => [Wasm.Value.i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
        .i32 (UInt32.ofNat lxLen), .i32 (UInt32.ofNat lyLen), .i32 v,
        .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0]) hEqM
      exact (congrArg (fun ls => Wasm.wp n _ _ _ { params := _, locals := ls, values := [] } {}) hLocM).mpr hMaxBranch
  by_cases hOne : (naturalLimbs (x + y)).length = 1
  · -- Checked 1-limb sum (`maxImmediatePayload < x + y < 2^64`)
    have hSumLt64 : x + y < UInt64.size := by
      have := naturalLimbs_lt_pow (x + y); rw [hOne, Nat.pow_one] at this; exact this
    have hXLt64 : x < UInt64.size := by omega
    have hYLt64 : y < UInt64.size := by omega
    have hWordsX : naturalLimbWordsAt x 0 =
        ((UInt64.ofNat x).toUInt32, ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32) := by
      simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, naturalLimbs, hXLt64]
    have hWordsY : naturalLimbWordsAt y 0 =
        ((UInt64.ofNat y).toUInt32, ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32) := by
      simp [naturalLimbWordsAt, limbHalves, naturalLimbAt, naturalLimbs, hYLt64]
    have hLLow0 := magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
      inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
      inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by decide : 0 < UInt32.size) (tail := [])
    have hLHigh0 := magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
      inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
      inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by decide : 0 < UInt32.size) (tail := [])
    have hRLow0 := magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
      inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
      inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by decide : 0 < UInt32.size) (tail := [])
    have hRHigh0 := magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
      inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
      inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by decide : 0 < UInt32.size) (tail := [])
    rw [hWordsX] at hLLow0 hLHigh0
    rw [hWordsY] at hRLow0 hRHigh0
    have hBytes40 : headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length =
        headerBytes + naturalLimbBytes := by rw [hOne, Nat.mul_one]
    have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length) =
        headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length := (naturalAllocationBytes_heap_eq hLargeSum).2
    rcases natural_allocBlock_dispatch alloc rel inst.big.allocAdapted hNotImpAlloc hFoundAlloc
        inst.big.memory32 hLargeSum (by rw [hOne]; decide) with
      ⟨s', rest, addr, b1, hAllocIn, hEndLt, hEndIn, _, _, _, _, _, hAllocRun, hR'⟩ |
      ⟨hTakeN, hOomCond, hAllocOom, hFull, hView⟩
    · rw [hAlEq, hBytes40] at hAllocRun hEndLt hEndIn
      have hAddrNat : (UInt32.ofNat addr.value).toNat = addr.value :=
        UInt32.toNat_ofNat_of_lt' addr.isLt
      have hMakeRun := makeNatural_oneLimb_runs hClosed inst.big.oneLimbCall inst.big.allocCall
        inst.big.core.makeNaturalAdapted
        (by have := inst.big.core.makeNaturalAt; rw [hClosed, List.length_nil, Nat.sub_zero] at this; exact this)
        inst.big.oneLimbAdapted inst.big.oneLimbFound hLargeSum hSumLt64 hAllocRun
        (by rw [hAddrNat]; omega) (by rw [hAddrNat]; exact hEndIn) (tail := [])
      have hSumRun := naturalSum_of_makeNatural_runs hClosed inst.big.core.makeNaturalFound
        inst.natSumAdapted inst.natSumFound hSumLt64 hMakeRun (tail := [])
      refine .allocated hLargeSum s' rest addr
        { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x + y) }
        hAllocIn hR' ?_
      refine terminatesWith_of_wp_closed hClosed inst.natAddFound (hPrefixWp _ ?_)
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hOne,
        show UInt32.ofNat 1 = (1 : UInt32) from rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        List.length_cons, List.length_nil, show 0 < 2 by decide,
        show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hLLow0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 0 < 2 by decide,
        show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
        show ¬ (11 < 2) by decide, show 11 < 2 + 17 by decide, show 11 - 2 = 9 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hLHigh0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
        show ¬ (12 < 2) by decide, show 12 < 2 + 17 by decide, show 12 - 2 = 10 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hRLow0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
        show ¬ (13 < 2) by decide, show 13 < 2 + 17 by decide, show 13 - 2 = 11 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hRHigh0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil,
        show ¬ (11 < 2) by decide, show 11 < 2 + 17 by decide, show 11 - 2 = 9 by decide,
        show ¬ (12 < 2) by decide, show 12 < 2 + 17 by decide, show 12 - 2 = 10 by decide,
        show ¬ (13 < 2) by decide, show 13 < 2 + 17 by decide, show 13 - 2 = 11 by decide,
        show ¬ (14 < 2) by decide, show 14 < 2 + 17 by decide, show 14 - 2 = 12 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hSumRun ?_
      rintro b' _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_extend_wrap,
        Wasm.wp_ret_cons, iffCont, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
      exact ⟨trivial, trivial⟩
    · rw [hAlEq, hBytes40] at hAllocOom
      have hMakeOom := makeNatural_oneLimb_oom_runs hClosed inst.big.oneLimbCall inst.big.allocCall
        inst.big.core.makeNaturalAdapted
        (by have := inst.big.core.makeNaturalAt; rw [hClosed, List.length_nil, Nat.sub_zero] at this; exact this)
        inst.big.oneLimbAdapted inst.big.oneLimbFound hLargeSum hSumLt64 hAllocOom (tail := [])
      have hSumOom := naturalSum_oom_runs hClosed inst.big.core.makeNaturalFound
        inst.natSumAdapted inst.natSumFound hSumLt64 hMakeOom (tail := [])
      refine .oom hLargeSum (.inr ⟨hTakeN, hOomCond⟩) hFull hView ?_
      refine run_trap_of_wp_closed hClosed inst.natAddFound (hPrefixWp _ ?_)
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hOne,
        show UInt32.ofNat 1 = (1 : UInt32) from rfl]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        List.length_cons, List.length_nil, show 0 < 2 by decide,
        show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hLLow0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 0 < 2 by decide,
        show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
        show ¬ (11 < 2) by decide, show 11 < 2 + 17 by decide, show 11 - 2 = 9 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hLHigh0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
        show ¬ (12 < 2) by decide, show 12 < 2 + 17 by decide, show 12 - 2 = 10 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hRLow0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_const_cons, List.length_cons, List.length_nil, show 1 < 2 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
        show ¬ (13 < 2) by decide, show 13 < 2 + 17 by decide, show 13 - 2 = 11 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hRHigh0 ?_
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil,
        show ¬ (11 < 2) by decide, show 11 < 2 + 17 by decide, show 11 - 2 = 9 by decide,
        show ¬ (12 < 2) by decide, show 12 < 2 + 17 by decide, show 12 - 2 = 10 by decide,
        show ¬ (13 < 2) by decide, show 13 < 2 + 17 by decide, show 13 - 2 = 11 by decide,
        show ¬ (14 < 2) by decide, show 14 < 2 + 17 by decide, show 14 - 2 = 12 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact wp_call_trap hSumOom rfl
  · -- Checked multi-limb sum (`(naturalLimbs (x + y)).length ≥ 2`)
    have hCLe : sumRes.2.toNat ≤ 1 := by rcases hCarry01 with hC | hC <;> simp [hC]
    have hResLt32 : (naturalLimbs (x + y)).length < UInt32.size := by omega
    have hNe1 : UInt32.ofNat (naturalLimbs (x + y)).length ≠ 1 := by
      intro h; apply hOne
      have := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' hResLt32] at this; exact this
    by_cases hCapBig : 536870908 ≤ (naturalLimbs (x + y)).length
    · have ⟨hFull, hView⟩ := alloc.oom rel
      have hBigOom := bigAllocate_oom_cap_runs hClosed inst.big.oomCall inst.big.allocCall
        inst.big.bigAllocAdapted inst.big.bigAllocFound inst.big.oomAdapted inst.big.oomFound
        hGlobal hCapBig hResLt32 (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
      refine .oom hLargeSum (.inl hCapBig) hFull hView ?_
      refine run_trap_of_wp_closed hClosed inst.natAddFound (hPrefixWp _ ?_)
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNe1]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
        List.length_cons, List.length_nil,
        show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      exact wp_call_trap hBigOom rfl
    · have hResCap : (naturalLimbs (x + y)).length < 536870908 := Nat.lt_of_not_ge hCapBig
      have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length) =
          headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length := (naturalAllocationBytes_heap_eq hLargeSum).2
      rcases natural_allocBlock_dispatch alloc rel inst.big.allocAdapted hNotImpAlloc hFoundAlloc
          inst.big.memory32 hLargeSum hResCap with
        ⟨s', rest, addr, b1, hAllocIn, hEndLt, hEndIn, hP1, hCap1, hLiveUnch, _, hAddrLoc, hAllocRun, hR'⟩ |
        ⟨hTakeN, hOomCond, hAllocOom, hFull, hView⟩
      · rw [hAlEq] at hAllocRun hEndLt hEndIn hLiveUnch hAddrLoc
        have hAddrNat : (UInt32.ofNat addr.value).toNat = addr.value :=
          UInt32.toNat_ofNat_of_lt' addr.isLt
        have hBigRun := bigAllocate_nat_runs hClosed inst.big.oomCall inst.big.allocCall
          inst.big.bigAllocAdapted inst.big.bigAllocFound hResCap hAllocRun
          (by rw [hAddrNat]; unfold wasmPageBytes at hEndIn ⊢; omega) (tail := [])
        let bHdr : Store Unit := { b1 with mem := (writeHeader32 b1.mem (UInt32.ofNat addr.value)
          ObjectKind.natural.code bigNaturalMarker (UInt32.ofNat (naturalLimbs (x + y)).length)
          (UInt32.ofNat (headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length))) }
        have hHdrPages : bHdr.mem.pages = b1.mem.pages := writeHeader32_pages ..
        have hHdrOut : ∀ z, z < addr.value ∨ addr.value + headerBytes ≤ z →
            bHdr.mem.bytes z = b1.mem.bytes z := fun z hz =>
          writeHeader32_outside b1.mem (by rw [hAddrNat]; rw [hB, hL, hU] at hEndLt; rw [hB, hU]; omega)
            (by rw [hAddrNat]; exact hz)
        have hFrameCur : ∀ (cur : Store Unit), cur.mem.pages = bHdr.mem.pages →
            (∀ z, z < addr.value + headerBytes ∨ addr.value + headerBytes + naturalLimbBytes * count ≤ z →
              cur.mem.bytes z = bHdr.mem.bytes z) →
            ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
            NaturalRep (memStateView cur.mem t.heapCursor t.released) wL x ∧
            NaturalRep (memStateView cur.mem t.heapCursor t.released) wR y := by
          intro cur hCurP hCurO
          have hPGe : b1.mem.pages ≤ cur.mem.pages := by omega
          have hCapC : cur.mem.pages * wasmPageBytes ≤ UInt32.size := by rw [hCurP, hHdrPages]; exact hCap1
          have hOutB1 : ∀ z, z < addr.value ∨ addr.value + (headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length) ≤ z →
              cur.mem.bytes z = b1.mem.bytes z := fun z hz => by
            rw [hCurO z (by rw [hB, hL] at hz ⊢; rcases hz with h1 | h2; exact .inl (by omega); exact .inr (by omega))]
            exact hHdrOut z (by rw [hB, hL] at hz; rw [hB]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
          have hLiveUnch' := (hLiveUnch (addr.value + (headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length))).resolve_left (by omega)
          have hAddrLoc' : a.host.runtime.heap.heapCursor ≤ addr.value ∨
              ∃ r ∈ a.host.runtime.heap.released, r.address.value = addr.value ∧
                r.bytes = headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length :=
            hAddrLoc.imp_right fun ⟨blk, hMem, hA, hB'⟩ => ⟨blk, hMem, congrArg Word32.value hA, hB'⟩
          have hFL := liveNaturalBlock_frame_after_alloc hMemT hRepL hLiveL hP1 hPGe hCapC hLiveUnch' hAddrLoc' hOutB1
          have hFR := liveNaturalBlock_frame_after_alloc hMemT hRepR hLiveR hP1 hPGe hCapC hLiveUnch' hAddrLoc' hOutB1
          exact ⟨hFL.1, hFL.2, hFR.2⟩
        have hWriteSum := writeSumFrom_nat_runs hClosed inst.writeSumSame inst.writeSumAdapted
          inst.writeSumFound inst.big.magLowCall inst.big.magHighCall hCntMax
          (by rw [hAddrNat]; rw [hB, hL, hU] at hEndLt ⊢; omega)
          (by rw [hAddrNat, hHdrPages]; unfold wasmPageBytes at hEndIn ⊢; rw [hB, hL] at hEndIn ⊢; omega)
          (fun j cur hj hCP hCO => by
            obtain ⟨hM, hRL, _⟩ := hFrameCur cur hCP (by simpa [hAddrNat] using hCO)
            exact magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
              inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
              inst.big.magCountAdapted inst.big.magCountFound hM hRL (by omega) (tail := []))
          (fun j cur hj hCP hCO => by
            obtain ⟨hM, hRL, _⟩ := hFrameCur cur hCP (by simpa [hAddrNat] using hCO)
            exact magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
              inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
              inst.big.magCountAdapted inst.big.magCountFound hM hRL (by omega) (tail := []))
          (fun j cur hj hCP hCO => by
            obtain ⟨hM, _, hRR⟩ := hFrameCur cur hCP (by simpa [hAddrNat] using hCO)
            exact magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
              inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
              inst.big.magCountAdapted inst.big.magCountFound hM hRR (by omega) (tail := []))
          (fun j cur hj hCP hCO => by
            obtain ⟨hM, _, hRR⟩ := hFrameCur cur hCP (by simpa [hAddrNat] using hCO)
            exact magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
              inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
              inst.big.magCountAdapted inst.big.magCountFound hM hRR (by omega) (tail := []))
          (tail := [])
        have hFullMemEq : writeLimbs32 bHdr.mem (UInt32.ofNat addr.value) 0 (naturalLimbs (x + y)) =
            writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x + y) := by
          have := writeLimbs32_writeHeader32_eq_writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x + y)
            (by rw [hAlEq, hAddrNat]; omega)
          simpa only [bHdr, hAlEq] using this
        refine .allocated hLargeSum s' rest addr
          { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x + y) }
          hAllocIn hR' ?_
        refine terminatesWith_of_wp_closed hClosed inst.natAddFound (hPrefixWp _ ?_)
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hBigRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, List.length_cons, List.length_nil,
          show 0 < 2 by decide, show 1 < 2 by decide,
          show ¬ (2 < 2) by decide, show 2 < 2 + 17 by decide, show 2 - 2 = 0 by decide,
          show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
          show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
          show ¬ (9 < 2) by decide, show 9 < 2 + 17 by decide, show 9 - 2 = 7 by decide,
          ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hWriteSum ?_
        rintro _ _ ⟨rfl, rfl⟩
        have hEqSum : (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2 = sumRes.2 := rfl
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_eq_cons, Wasm.wp_const_cons, List.length_cons, List.length_nil,
          show ¬ (15 < 2) by decide, show 15 < 2 + 17 by decide, show 15 - 2 = 13 by decide,
          show ¬ (16 < 2) by decide, show 16 < 2 + 17 by decide, show 16 - 2 = 14 by decide,
          ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          hEqSum, show (if (1 : UInt32) = 0 then (1 : UInt32) else 0) = 0 by decide]
        refine wp_when_eq ?_
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (15 < 2) by decide, show 15 < 2 + 17 by decide, show 15 - 2 = 13 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        rcases hCarry01 with hC0 | hC1
        · rw [hC0]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons,
            u32_extend_wrap, Wasm.wp_ret_cons, List.length_cons, List.length_nil,
            show ¬ (2 < 2) by decide, show 2 < 2 + 17 by decide, show 2 - 2 = 0 by decide,
            ↓reduceIte, List.getElem?_cons_zero,
            iffCont, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
          have hComp0 : sumRes.1.map limbUInt64OfWords = naturalLimbs (x + y) := by
            have hC0' : (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2 = 0 := hC0
            have := hAddCan.2.2; simpa [completedAddLimbWords, hC0', sumRes, count, lxLen, lyLen] using this
          refine ⟨?_, trivial⟩
          show { b1 with mem := writeLimbs32 bHdr.mem (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords) } = _
          rw [hComp0, hFullMemEq]
        · rw [hC1]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          have hScale8 :
              ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) +
              ((UInt32.ofNat count + UInt32.ofNat count) + (UInt32.ofNat count + UInt32.ofNat count)) =
              UInt32.ofNat (naturalLimbBytes * count) := by
            apply UInt32.toNat_inj.mp
            rw [hL]
            simp only [UInt32.toNat_add,
              UInt32.toNat_ofNat_of_lt' (by omega : count < UInt32.size),
              UInt32.toNat_ofNat_of_lt' (by omega : 8 * count < UInt32.size)]
            omega
          have hBaseComm : UInt32.ofNat (naturalLimbBytes * count) +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
              UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count) := by
            ac_rfl
          have hBaseToNat : (UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * count)).toNat =
              addr.value + headerBytes + naturalLimbBytes * count := by
            rw [UInt32.toNat_add, UInt32.toNat_add, hAddrNat,
              UInt32.toNat_ofNat_of_lt' (by rw [hB, hU]; omega),
              UInt32.toNat_ofNat_of_lt' (by rw [hL, hU]; omega)]
            rw [hB, hL, Nat.mod_eq_of_lt (by rw [hB, hL, hU] at hEndLt; omega),
              Nat.mod_eq_of_lt (by rw [hB, hL, hU] at hEndLt; omega)]
          have hIn0 : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * count)).toNat + (0 : UInt32).toNat + 4 >
              (writeLimbs32 bHdr.mem (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).pages * 65536) := by
            rw [hBaseToNat, writeLimbs32_pages, hHdrPages, hB, hL]
            simp only [UInt32.toNat_zero]
            have hC1Nat : sumRes.2.toNat = 1 := by rw [hC1]; rfl
            unfold wasmPageBytes at hEndIn; rw [hB, hL, hResLenEq, hC1Nat] at hEndIn; omega
          have hIn4 : ¬ ((UInt32.ofNat addr.value + UInt32.ofNat headerBytes +
              UInt32.ofNat (naturalLimbBytes * count)).toNat + (4 : UInt32).toNat + 4 >
              ((writeLimbs32 bHdr.mem (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).write32
                (UInt32.ofNat addr.value + UInt32.ofNat headerBytes + UInt32.ofNat (naturalLimbBytes * count)) 1).pages * 65536) := by
            change ¬ (_ > (writeLimbs32 bHdr.mem (UInt32.ofNat addr.value) 0 (sumRes.1.map limbUInt64OfWords)).pages * 65536)
            rw [hBaseToNat, writeLimbs32_pages, hHdrPages, hB, hL]
            simp only [UInt32.reduceToNat]
            have hC1Nat : sumRes.2.toNat = 1 := by rw [hC1]; rfl
            unfold wasmPageBytes at hEndIn; rw [hB, hL, hResLenEq, hC1Nat] at hEndIn
            have hEq4 : addr.value + 32 + 8 * count + 4 + 4 = addr.value + (32 + 8 * (count + 1)) := by
              rw [Nat.mul_add, Nat.mul_one]; simp only [Nat.add_assoc]
            rw [hEq4]; exact Nat.not_lt.mpr hEndIn
          dsimp only [sumRes] at hIn0 hIn4
          simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_add_cons,
            Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_store32_cons,
            Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_extend_wrap, Wasm.wp_ret_cons,
            List.length_cons, List.length_nil,
            show ¬ (2 < 2) by decide, show 2 < 2 + 17 by decide, show 2 - 2 = 0 by decide,
            show ¬ (9 < 2) by decide, show 9 < 2 + 17 by decide, show 9 - 2 = 7 by decide,
            show ¬ (17 < 2) by decide, show 17 < 2 + 17 by decide, show 17 - 2 = 15 by decide,
            ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
            hScale8, hBaseComm, ite_eq_right hIn0, ite_eq_right hIn4, UInt32.add_zero,
            iffCont, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
          have hComp1 : (sumRes.1.map limbUInt64OfWords) ++ [(1 : UInt64)] = naturalLimbs (x + y) := by
            have hC1' : (addLimbWords (paddedLimbWords x count) (paddedLimbWords y count) 0).2 = 1 := hC1
            have h1 := hAddCan.2.2
            have h2 : limbUInt64OfWords (1, 0) = 1 := by
              apply UInt64.toNat_inj.mp; rw [limbUInt64OfWords_toNat]; decide
            simpa [completedAddLimbWords, hC1', sumRes, count, lxLen, lyLen, h2] using h1
          have hSumLen : (sumRes.1.map limbUInt64OfWords).length = count := by
            rw [List.length_map]
            have := (addLimbWords_value (paddedLimbWords x count) (paddedLimbWords y count) 0
              (by simp) (.inl rfl)).1
            simpa [sumRes] using this
          refine ⟨?_, trivial⟩
          show { b1 with mem := _ } = _
          congr 1
          rw [← hFullMemEq, ← hComp1, writeLimbs32_append, Nat.zero_add, hSumLen]
          simp only [writeLimbs32, show (1 : UInt64).toUInt32 = 1 from rfl,
            show ((1 : UInt64) >>> (32 : UInt64)).toUInt32 = 0 from rfl]
          rfl
      · rw [hAlEq] at hAllocOom
        have hBigOom := bigAllocate_oom_alloc_runs hClosed inst.big.oomCall inst.big.allocCall
          inst.big.bigAllocAdapted inst.big.bigAllocFound hResCap hAllocOom
          (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
        refine .oom hLargeSum (.inr ⟨hTakeN, hOomCond⟩) hFull hView ?_
        refine run_trap_of_wp_closed hClosed inst.natAddFound (hPrefixWp _ ?_)
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        exact wp_call_trap hBigOom rfl

/-- **Full Arbitrary-Precision `Nat.add` Wasm Refinement over `Allocating`**!
Covers ALL pairs `x y : Nat` (immediate + immediate fit, immediate + immediate 1-limb overflow,
heap + 1-limb sum, heap + multi-limb sum with carry 0 or 1), across reuse, bump, AND marked OOM! -/
theorem natAdd_allocating_refines {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (alloc : Allocating n R view full ends start g)
    (inst : NatAddInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemT : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hRepR : NaturalRep t wR y)
    (hLiveL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLiveR : LiveNaturalBlock a.host.runtime.heap wR y)
    (hGlobal : g < b.globals.globals.length) :
    NatOpOutcome n R view full g a b (x + y)
      (fun bOut wOut =>
        Wasm.TerminatesWith {} n inst.natAddIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun b' out => b' = bOut ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.natAddIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  obtain ⟨hNP, hNR, hLoc, hBody⟩ := natAdd_adapted_body inst
  have hClosed := inst.big.closed
  have hNotImpAlloc : n.imports[inst.big.allocIdx]? = none := by rw [hClosed]; rfl
  have hFoundAlloc : n.funcs[inst.big.allocIdx - n.imports.length]? = some inst.big.allocFn := by
    rw [hClosed, List.length_nil, Nat.sub_zero]; exact inst.big.allocFound
  cases hRepL with
  | immediate hFitsL hWL =>
    cases hRepR with
    | immediate hFitsR hWR =>
      have hXLt32 : x < UInt32.size := by unfold maxImmediatePayload at hFitsL; simp [UInt32.size]; omega
      have hYLt32 : y < UInt32.size := by unfold maxImmediatePayload at hFitsR; simp [UInt32.size]; omega
      have hXLt64 : x < UInt64.size := by unfold maxImmediatePayload at hFitsL; simp [UInt64.size]; omega
      have hYLt64 : y < UInt64.size := by unfold maxImmediatePayload at hFitsR; simp [UInt64.size]; omega
      have hSumLt64 : x + y < UInt64.size := by
        unfold maxImmediatePayload at hFitsL hFitsR; simp [UInt64.size]; omega
      have hBitL := NaturalRep.immediate_lowBit hFitsL hWL
      have hBitR := NaturalRep.immediate_lowBit hFitsR hWR
      have hShrL : UInt32.ofNat wL.value >>> ((1 : UInt32) % 32) = (UInt64.ofNat x).toUInt32 := by
        have h1 : (1 : UInt32) % 32 = 1 := rfl
        rw [h1, hWL, NaturalRep.immediate_shr1 hFitsL]
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hXLt64,
          UInt32.toNat_ofNat_of_lt' hXLt32]
        exact (Nat.mod_eq_of_lt (show x < 2 ^ 32 from hXLt32)).symm
      have hShrR : UInt32.ofNat wR.value >>> ((1 : UInt32) % 32) = (UInt64.ofNat y).toUInt32 := by
        have h1 : (1 : UInt32) % 32 = 1 := rfl
        rw [h1, hWR, NaturalRep.immediate_shr1 hFitsR]
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hYLt64,
          UInt32.toNat_ofNat_of_lt' hYLt32]
        exact (Nat.mod_eq_of_lt (show y < 2 ^ 32 from hYLt32)).symm
      have hHiX : ((UInt64.ofNat x) >>> (32 : UInt64)).toUInt32 = 0 := by
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hXLt64]
        simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow,
          UInt32.toNat_zero]
        unfold maxImmediatePayload at hFitsL; omega
      have hHiY : ((UInt64.ofNat y) >>> (32 : UInt64)).toUInt32 = 0 := by
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hYLt64]
        simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow,
          UInt32.toNat_zero]
        unfold maxImmediatePayload at hFitsR; omega
      by_cases hFitSum : x + y ≤ maxImmediatePayload
      · refine .immediate hFitSum ?_
        have hMakeImm : Wasm.TerminatesWith {} n inst.big.core.makeNaturalIdx b
            [.i32 ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32,
             .i32 (UInt64.ofNat (x + y)).toUInt32]
            (fun st' vs => st' = b ∧
              vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate (x + y) hFitSum).value)]) := by
          have hHiS : ((UInt64.ofNat (x + y)) >>> (32 : UInt64)).toUInt32 = 0 := by
            apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hSumLt64]
            simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow,
              UInt32.toNat_zero]
            unfold maxImmediatePayload at hFitSum; omega
          have hLoS : (UInt64.ofNat (x + y)).toUInt32 = UInt32.ofNat (x + y) := by
            apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hSumLt64,
              UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hFitSum; simp [UInt32.size]; omega)]
            unfold maxImmediatePayload at hFitSum; exact Nat.mod_eq_of_lt (by omega)
          rw [hHiS, hLoS]
          exact inst.big.core.makeNatural_immediate hFitSum (tail := [])
        have hSumRun := naturalSum_of_makeNatural_runs hClosed inst.big.core.makeNaturalFound
          inst.natSumAdapted inst.natSumFound hSumLt64 hMakeImm (tail := [])
        rw [hHiX, hHiY] at hSumRun
        refine terminatesWith_of_wp_closed hClosed inst.natAddFound ?_
        rw [hBody]
        have hInitEq : inst.natAddFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
              .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natAddFn.numParams).reverse =
            { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
              locals := List.replicate 17 (.i32 0), values := [] } := by
          simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
        rw [hInitEq]
        simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_and_cons, List.length_cons, List.length_nil,
          show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, hBitL, hBitR]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : ((1 : UInt32) &&& 1) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
          List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
          List.getElem?_cons_zero, List.getElem?_cons_succ, hShrL, hShrR]
        refine Wasm.wp_call_tw hSumRun ?_
        rintro b' _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_extend_wrap,
          Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
        exact ⟨trivial, trivial⟩
      · have hLarge : maxImmediatePayload < x + y := Nat.lt_of_not_ge hFitSum
        have hLimbs1 : (naturalLimbs (x + y)).length = 1 := by rw [naturalLimbs]; simp [hSumLt64]
        have hBytes40 : headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length =
            headerBytes + naturalLimbBytes := by rw [hLimbs1, Nat.mul_one]
        have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length) =
            headerBytes + naturalLimbBytes * (naturalLimbs (x + y)).length := (naturalAllocationBytes_heap_eq hLarge).2
        rcases natural_allocBlock_dispatch alloc rel inst.big.allocAdapted hNotImpAlloc hFoundAlloc
            inst.big.memory32 hLarge (by rw [hLimbs1]; decide) with
          ⟨s', rest, addr, b1, hAllocIn, hEndLt, hEndIn, _, _, _, _, _, hAllocRun, hR'⟩ |
          ⟨hTakeN, hOomCond, hAllocOom, hFull, hView⟩
        · rw [hAlEq, hBytes40] at hAllocRun hEndLt hEndIn
          have hAddrNat : (UInt32.ofNat addr.value).toNat = addr.value :=
            UInt32.toNat_ofNat_of_lt' addr.isLt
          have hMakeRun := makeNatural_oneLimb_runs hClosed inst.big.oneLimbCall inst.big.allocCall
            inst.big.core.makeNaturalAdapted
            (by have := inst.big.core.makeNaturalAt; rw [hClosed, List.length_nil, Nat.sub_zero] at this; exact this)
            inst.big.oneLimbAdapted inst.big.oneLimbFound hLarge hSumLt64 hAllocRun
            (by rw [hAddrNat]; omega) (by rw [hAddrNat]; exact hEndIn) (tail := [])
          have hSumRun := naturalSum_of_makeNatural_runs hClosed inst.big.core.makeNaturalFound
            inst.natSumAdapted inst.natSumFound hSumLt64 hMakeRun (tail := [])
          rw [hHiX, hHiY] at hSumRun
          refine .allocated hLarge s' rest addr
            { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x + y) }
            hAllocIn hR' ?_
          refine terminatesWith_of_wp_closed hClosed inst.natAddFound ?_
          rw [hBody]
          have hInitEq : inst.natAddFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
                .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natAddFn.numParams).reverse =
              { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
                locals := List.replicate 17 (.i32 0), values := [] } := by
            simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
          rw [hInitEq]
          simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
            Wasm.wp_and_cons, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, hBitL, hBitR]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : ((1 : UInt32) &&& 1) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
            List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, hShrL, hShrR]
          refine Wasm.wp_call_tw hSumRun ?_
          rintro b' _ ⟨rfl, rfl⟩
          simp only [Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, u32_extend_wrap,
            Wasm.wp_ret_cons, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
          exact ⟨trivial, trivial⟩
        · rw [hAlEq, hBytes40] at hAllocOom
          have hMakeOom := makeNatural_oneLimb_oom_runs hClosed inst.big.oneLimbCall inst.big.allocCall
            inst.big.core.makeNaturalAdapted
            (by have := inst.big.core.makeNaturalAt; rw [hClosed, List.length_nil, Nat.sub_zero] at this; exact this)
            inst.big.oneLimbAdapted inst.big.oneLimbFound hLarge hSumLt64 hAllocOom (tail := [])
          have hSumOom := naturalSum_oom_runs hClosed inst.big.core.makeNaturalFound
            inst.natSumAdapted inst.natSumFound hSumLt64 hMakeOom (tail := [])
          rw [hHiX, hHiY] at hSumOom
          refine .oom hLarge (.inr ⟨hTakeN, hOomCond⟩) hFull hView ?_
          refine run_trap_of_wp_closed hClosed inst.natAddFound ?_
          rw [hBody]
          have hInitEq : inst.natAddFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
                .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natAddFn.numParams).reverse =
              { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
                locals := List.replicate 17 (.i32 0), values := [] } := by
            simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
          rw [hInitEq]
          simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
            Wasm.wp_and_cons, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, hBitL, hBitR]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : ((1 : UInt32) &&& 1) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, Wasm.wp_shrU_cons,
            List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
            List.getElem?_cons_zero, List.getElem?_cons_succ, hShrL, hShrR]
          exact wp_call_trap hSumOom rfl
    | heap hdrR hAdmR =>
      have ⟨hBitR0, hLargeR⟩ := naturalRep_heap_lowBit_and_large hAdmR
      exact natAdd_checked_refines alloc inst rel hMemT (.immediate hFitsL hWL) (.heap hdrR hAdmR)
        hLiveL hLiveR hGlobal (by rw [hBitR0]; simp) (by omega)
  | heap hdrL hAdmL =>
    have ⟨hBitL0, hLargeL⟩ := naturalRep_heap_lowBit_and_large hAdmL
    exact natAdd_checked_refines alloc inst rel hMemT (.heap hdrL hAdmL) hRepR
      hLiveL hLiveR hGlobal (by rw [hBitL0]; simp) (by omega)

/-- Specialization of `natAdd_allocating_refines` to `HostedStoreRel` (full arbitrary precision,
including reuse, bump, and clean marked OOM). -/
theorem natAdd_hostedStoreRel_refines {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {slots : List Name} {init : TargetInit} {tgt : TargetOracle}
    {start g : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hRepLow : heapBase ≤ (reportDescriptor n).start)
    (hRepHigh : (reportDescriptor n).finish ≤ start)
    (hStartFits : start ≤ UInt32.size)
    (inst : NatAddInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (rel : HostedStoreRel n T start g init.world dispatch descriptors
      (ReportImage n (hostedServices.observe tgt)) a b)
    (hMemT : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hRepR : NaturalRep t wR y)
    (hLiveL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLiveR : LiveNaturalBlock a.host.runtime.heap wR y)
    (hGlobal : g < b.globals.globals.length) :
    NatOpOutcome n
      (HostedStoreRel n T start g init.world dispatch descriptors
        (ReportImage n (hostedServices.observe tgt)))
      (shows (observer n slots init)) (ReadableMarked n g) g a b (x + y)
      (fun bOut wOut =>
        Wasm.TerminatesWith {} n inst.natAddIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun b' out => b' = bOut ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.natAddIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") :=
  natAdd_allocating_refines
    (hostedStoreRel_allocating_observer (T := T) (slots := slots) (init := init)
      (observe := hostedServices.observe tgt) (dispatch := dispatch) (descriptors := descriptors)
      hStartBase hRepLow hRepHigh hStartFits)
    inst rel hMemT hRepL hRepR hLiveL hLiveR hGlobal

/-- **Unconditional Total-Correctness `RoomStore` Refinement for `Nat.add`**!
Under headroom (`a.host.runtime.heap.heapCursor + naturalAllocationBytes (x + y) < wordModulus`),
OOM is completely eliminated (`Nat.add` ALWAYS terminates cleanly, returning either the tagged
immediate or the freshly allocated canonical `Natural` block with `RoomStore` preserved!). -/
theorem natAdd_roomStore_refines {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {init : TargetInit} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHeaderRoom : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size)
    (inst : NatAddInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (rel : RoomStore n T start g init.world dispatch descriptors a b)
    (hRoom : a.host.runtime.heap.heapCursor + naturalAllocationBytes (x + y) < wordModulus)
    (hMemT : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hRepR : NaturalRep t wR y)
    (hLiveL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLiveR : LiveNaturalBlock a.host.runtime.heap wR y)
    (hGlobal : g < b.globals.globals.length) :
    (∃ hFits : x + y ≤ maxImmediatePayload,
      Wasm.TerminatesWith {} n inst.natAddIdx b
        ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
        (fun b' out => b' = b ∧
          out = .i32 (UInt32.ofNat (Word32.encodeImmediate (x + y) hFits).value) :: tail)) ∨
    (maxImmediatePayload < x + y ∧
      ∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit),
        allocateIn (allocateNatural · (x + y)) a.host.runtime.heap.released a.host.runtime.heap =
          .ok (s', rest, addr) ∧
        RoomStore n T start g init.world dispatch descriptors (setHeap (clearFailure a) s' rest) b' ∧
        Wasm.TerminatesWith {} n inst.natAddIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun bOut out => bOut = b' ∧ out = .i32 (UInt32.ofNat addr.value) :: tail)) := by
  have hOut := natAdd_allocating_refines
    (roomAllocating (n := n) (T := T) (init := init) (start := start) (g := g)
      (world0 := init.world) (dispatch := dispatch) (descriptors := descriptors)
      hStartBase hLow hHeaderRoom hHigh hFits)
    inst (tail := tail) rel hMemT hRepL hRepR hLiveL hLiveR hGlobal
  cases hOut with
  | immediate hFits hRun => exact .inl ⟨hFits, hRun⟩
  | allocated hLarge s' rest addr b' hAllocIn hR' hRun =>
    exact .inr ⟨hLarge, s', rest, addr, b', hAllocIn, hR', hRun⟩
  | oom hLarge hNoRoom _ _ _ =>
    exfalso
    have ⟨hLimbsLt, hCurLt, hPagesCap⟩ := roomStore_natural_no_oom rel hLarge hRoom
    rcases hNoRoom with hCapGe | ⟨_, hCurGe | ⟨_, hCapLt⟩⟩ <;> omega

end NatAddRefinement

/-! ## Section 5: Full Arbitrary-Precision `Nat.sub` Refinement (`NatSubInstalled`) -/

section NatSubRefinement

/-- Installed resident `Nat.sub` helper and all of its callees (`Same`-aware!). -/
structure NatSubInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) (g : Nat) where
  big : NatBigCoreInstalled sm n g
  cmpAtIdx : Nat
  cmpIdx : Nat
  diffScanIdx : Nat
  diffLowIdx : Nat
  diffHighIdx : Nat
  writeDiffIdx : Nat
  natSubIdx : Nat
  cmpAtActual : Fir.Wasm.Function
  cmpAtFn : Wasm.Function
  cmpActual : Fir.Wasm.Function
  cmpFn : Wasm.Function
  diffScanActual : Fir.Wasm.Function
  diffScanFn : Wasm.Function
  diffLowActual : Fir.Wasm.Function
  diffLowFn : Wasm.Function
  diffHighActual : Fir.Wasm.Function
  diffHighFn : Wasm.Function
  writeDiffActual : Fir.Wasm.Function
  writeDiffFn : Wasm.Function
  natSubActual : Fir.Wasm.Function
  natSubFn : Wasm.Function
  cmpAtCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareAtName) = some cmpAtIdx
  cmpCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareName) = some cmpIdx
  diffScanCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceScanFromName) = some diffScanIdx
  diffLowCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceLowName) = some diffLowIdx
  diffHighCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceHighName) = some diffHighIdx
  writeDiffCall : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeDifferenceFromName) = some writeDiffIdx
  cmpAtSame : Same ResidentBigNumeric.compareAtFunction cmpAtActual
  cmpAtAdapted : FirTalos.function sm cmpAtActual = .ok cmpAtFn
  cmpAtFound : n.funcs[cmpAtIdx]? = some cmpAtFn
  cmpSame : Same ResidentBigNumeric.compareFunction cmpActual
  cmpAdapted : FirTalos.function sm cmpActual = .ok cmpFn
  cmpFound : n.funcs[cmpIdx]? = some cmpFn
  diffScanSame : Same ResidentBigNumeric.differenceScanFromFunction diffScanActual
  diffScanAdapted : FirTalos.function sm diffScanActual = .ok diffScanFn
  diffScanFound : n.funcs[diffScanIdx]? = some diffScanFn
  diffLowSame : Same ResidentBigNumeric.differenceLowFunction diffLowActual
  diffLowAdapted : FirTalos.function sm diffLowActual = .ok diffLowFn
  diffLowFound : n.funcs[diffLowIdx]? = some diffLowFn
  diffHighSame : Same ResidentBigNumeric.differenceHighFunction diffHighActual
  diffHighAdapted : FirTalos.function sm diffHighActual = .ok diffHighFn
  diffHighFound : n.funcs[diffHighIdx]? = some diffHighFn
  writeDiffSame : Same ResidentBigNumeric.writeDifferenceFromFunction writeDiffActual
  writeDiffAdapted : FirTalos.function sm writeDiffActual = .ok writeDiffFn
  writeDiffFound : n.funcs[writeDiffIdx]? = some writeDiffFn
  natSubSame : Same ResidentBigNumeric.natSubFunction natSubActual
  natSubAdapted : FirTalos.function sm natSubActual = .ok natSubFn
  natSubFound : n.funcs[natSubIdx]? = some natSubFn

/-- Helper: every store related by `Allocating` has `0 < b.mem.pages` (needed by `retypeRawResult`
scratch word 0). -/
private theorem allocating_pages_pos {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (alloc : Allocating n R view full ends start g)
    {a : Store Host} {b : Store Unit} (rel : R a b) :
    0 < b.mem.pages := by
  have sv := alloc.store rel
  obtain ⟨t, hRelT, hMirT⟩ := sv.memory
  have hBase : heapBase ≤ a.host.runtime.heap.heapCursor :=
    Nat.le_trans alloc.startBase (alloc.startLe rel)
  have hCur : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
    rw [← hRelT.size_eq, ← hMirT.cursor]; exact hMirT.frontier.cursorInBounds
  have hHB : heapBase = 1024 := rfl
  have hP : wasmPageBytes = 65536 := rfl
  rw [hHB] at hBase
  rw [hP] at hCur
  omega

/-- One-line closure of `retypeRawResult` (locals `2, 3, 4`) inside `natSubFunction`. -/
private theorem wp_retypeRaw_natSub {n : Wasm.Module}
    {Q : Wasm.Assertion Unit} {st : Store Unit} {p0 p1 : Wasm.Value}
    {ls : List Wasm.Value} {raw : UInt32}
    (hPages : 0 < st.mem.pages) (hLen : ls.length = 17)
    (hQ : Q (.Return st [.i32 raw])) :
    Wasm.wp n (ResidentNat.retypeRawObjectResultProgram 2 3 4) Q st
      { params := [p0, p1], locals := ls, values := [.i32 raw] } {} := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, rfl⟩ :
      ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16,
        ls = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] := by
    match ls, hLen with
    | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16], _ =>
      exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, rfl⟩
  simpa only [List.append_nil] using wp_retypeRaw_append (rest := []) hPages rfl rfl rfl rfl rfl rfl hQ

/-- Exact adapted body of `ResidentBigNumeric.natSubFunction` under `Same`. -/
private theorem natSub_adapted_body {sm : Fir.Wasm.Module} {n : Wasm.Module} {g : Nat}
    (inst : NatSubInstalled sm n g) :
    inst.natSubFn.numParams = 2 ∧
    inst.natSubFn.results.length = 1 ∧
    inst.natSubFn.locals = List.replicate 17 .i32 ∧
    inst.natSubFn.body = [
      .localGet 0, .const 1, .and, .localGet 1, .const 1, .and, .and,
      .iff 0 0
        ([.localGet 0, .localGet 1, .ltU,
          .iff 0 0 [.const 1, .localSet 2]
            [.localGet 0, .localGet 1, .sub, .const 1, .add, .localSet 2],
          .localGet 2] ++ ResidentNat.retypeRawObjectResultProgram 2 3 4)
        [.const 0, .localSet 5, .const 0, .localSet 6,
         .localGet 0, .call inst.big.core.validateNaturalIdx,
         .localGet 1, .call inst.big.core.validateNaturalIdx,
         .localGet 0, .localGet 5, .call inst.big.magCountIdx, .localSet 7,
         .localGet 1, .localGet 6, .call inst.big.magCountIdx, .localSet 8,
         .localGet 0, .const 0, .localGet 1, .const 0, .call inst.cmpIdx, .localSet 18,
         .localGet 18, .const 2, .eq,
         .iff 0 0
           [.localGet 0, .localGet 5, .localGet 1, .localGet 6, .const 0, .localGet 7,
            .const 0, .const 0, .call inst.diffScanIdx, .localSet 10,
            .localGet 10, .const 1, .eq,
            .iff 0 0
              ([.localGet 0, .localGet 5, .localGet 1, .localGet 6, .call inst.diffLowIdx,
                .localGet 0, .localGet 5, .localGet 1, .localGet 6, .call inst.diffHighIdx,
                .call inst.big.core.makeNaturalIdx] ++
                ResidentNat.retypeRawObjectResultProgram 2 3 4)
              ([.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 10,
                .call inst.big.bigAllocIdx, .localSet 2,
                .localGet 0, .localGet 5, .localGet 1, .localGet 6, .localGet 2, .const 0,
                .localGet 7, .localGet 10, .const 0, .call inst.writeDiffIdx,
                .localGet 2] ++
                ResidentNat.retypeRawObjectResultProgram 2 3 4)]
           ([.const 0, .const 0, .call inst.big.core.makeNaturalIdx] ++
             ResidentNat.retypeRawObjectResultProgram 2 3 4)]] ++
      FirTalos.functionTerminal sm inst.natSubActual := by
  have hDec := adapted_body_of_same_map [
    (ResidentBigNumeric.validateNaturalName, inst.big.core.validateNaturalIdx),
    (ResidentBigNumeric.magnitudeCountName, inst.big.magCountIdx),
    (ResidentBigNumeric.compareName, inst.cmpIdx),
    (ResidentBigNumeric.differenceScanFromName, inst.diffScanIdx),
    (ResidentBigNumeric.differenceLowName, inst.diffLowIdx),
    (ResidentBigNumeric.differenceHighName, inst.diffHighIdx),
    (ResidentNumeric.makeNaturalName, inst.big.core.makeNaturalIdx),
    (ResidentBigNumeric.allocateName, inst.big.bigAllocIdx),
    (ResidentBigNumeric.writeDifferenceFromName, inst.writeDiffIdx)]
    inst.natSubSame inst.natSubAdapted
    (by simp [inst.big.core.validateNaturalFound, inst.big.magCountCall, inst.cmpCall,
      inst.diffScanCall, inst.diffLowCall, inst.diffHighCall, inst.big.core.makeNaturalFound,
      inst.big.bigAllocCall, inst.writeDiffCall]) rfl
  refine ⟨by rw [Wasm.Function.numParams, hDec.1]; rfl,
    by rw [hDec.2.2.1]; rfl,
    by rw [hDec.2.1]; rfl,
    hDec.2.2.2⟩

/-- Factored checked arbitrary-precision path of `ResidentBigNumeric.natSubFunction`
(entered whenever at least one operand is heap-backed, so `hAnd0`). -/
private theorem natSub_checked_refines {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (alloc : Allocating n R view full ends start g)
    (inst : NatSubInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemT : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hRepR : NaturalRep t wR y)
    (hLiveL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLiveR : LiveNaturalBlock a.host.runtime.heap wR y)
    (hAnd0 : ((1 : UInt32) &&& UInt32.ofNat wR.value) &&& ((1 : UInt32) &&& UInt32.ofNat wL.value) = 0) :
    NatOpOutcome n R view full g a b (x - y)
      (fun bOut wOut =>
        Wasm.TerminatesWith {} n inst.natSubIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun b' out => b' = bOut ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.natSubIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  obtain ⟨hNP, hNR, hLoc, hBody⟩ := natSub_adapted_body inst
  have hClosed := inst.big.closed
  have hPagesPos : 0 < b.mem.pages := allocating_pages_pos alloc rel
  have hNotImpAlloc : n.imports[inst.big.allocIdx]? = none := by rw [hClosed]; rfl
  have hFoundAlloc : n.funcs[inst.big.allocIdx - n.imports.length]? = some inst.big.allocFn := by
    rw [hClosed, List.length_nil, Nat.sub_zero]; exact inst.big.allocFound
  have hU : UInt32.size = 4294967296 := rfl
  have hB : headerBytes = 32 := rfl
  have hL : naturalLimbBytes = 8 := rfl
  set lxLen := (naturalLimbs x).length
  set lyLen := (naturalLimbs y).length
  have hLxMax : lxLen < 536870908 := naturalRep_limbCount_lt_max hMemT hRepL
  have hLyMax : lyLen < 536870908 := naturalRep_limbCount_lt_max hMemT hRepR
  have hValL := inst.big.core.validateNatural (env := {}) hMemT hRepL (tail := [])
  have hValR := inst.big.core.validateNatural (env := {}) hMemT hRepR (tail := [])
  have hCntL := magnitudeCount_nat_runs inst.big.core hClosed inst.big.intCountCall
    inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (tail := [])
  have hCntR := magnitudeCount_nat_runs inst.big.core hClosed inst.big.intCountCall
    inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (tail := [])
  have hCmpRun := compare_nat_runs hClosed inst.cmpSame inst.cmpAdapted inst.cmpFound
    inst.big.magCountCall inst.cmpAtCall (by omega) (by omega) hCntL hCntR
    (fun _ => compareAt_nat_runs hClosed inst.cmpAtSame inst.cmpAtAdapted inst.cmpAtFound
      inst.big.magLowCall inst.big.magHighCall (by omega)
      (fun j hj => magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
        inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
        inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by omega) (tail := []))
      (fun j hj => magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
        inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
        inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by omega) (tail := []))
      (fun j hj => magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
        inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
        inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by omega) (tail := []))
      (fun j hj => magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
        inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
        inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by omega) (tail := []))
      (tail := []))
    (tail := [])
  -- Step the common checked prefix of `natSubFunction` up to `compareLocal == 2`
  have hPrefixWp : ∀ (Q : Wasm.Assertion Unit),
      Wasm.wp n [
        .localGet 18, .const 2, .eq,
        .iff 0 0
          [.localGet 0, .localGet 5, .localGet 1, .localGet 6, .const 0, .localGet 7,
           .const 0, .const 0, .call inst.diffScanIdx, .localSet 10,
           .localGet 10, .const 1, .eq,
           .iff 0 0
             ([.localGet 0, .localGet 5, .localGet 1, .localGet 6, .call inst.diffLowIdx,
               .localGet 0, .localGet 5, .localGet 1, .localGet 6, .call inst.diffHighIdx,
               .call inst.big.core.makeNaturalIdx] ++
                ResidentNat.retypeRawObjectResultProgram 2 3 4)
              ([.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 10,
                .call inst.big.bigAllocIdx, .localSet 2,
                .localGet 0, .localGet 5, .localGet 1, .localGet 6, .localGet 2, .const 0,
                .localGet 7, .localGet 10, .const 0, .call inst.writeDiffIdx,
                .localGet 2] ++
                ResidentNat.retypeRawObjectResultProgram 2 3 4)]
          ([.const 0, .const 0, .call inst.big.core.makeNaturalIdx] ++
            ResidentNat.retypeRawObjectResultProgram 2 3 4)]
        (iffCont n (FirTalos.functionTerminal sm inst.natSubActual) Q) b
        { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
          locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 (UInt32.ofNat lxLen), .i32 (UInt32.ofNat lyLen),
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 (natOrderWord x y)],
          values := [] } {} →
      Wasm.wp n inst.natSubFn.body Q b
        (inst.natSubFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
          .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natSubFn.numParams).reverse) {} := by
    intro Q hNext
    rw [hBody]
    have hInitEq : inst.natSubFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
          .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natSubFn.numParams).reverse =
        { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
          locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
            .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0], values := [] } := by
      simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
    rw [hInitEq]
    simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      Wasm.wp_and_cons, List.length_cons, List.length_nil,
      show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, hAnd0]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    refine (congrArg (fun q => Wasm.wp n _ q _ _ _)
      (show iffCont n (FirTalos.functionTerminal sm inst.natSubActual) Q = _ by
        funext cont; cases cont with | Break k _ _ => cases k <;> rfl | _ => rfl)).mp ?_
    simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons,
      Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 2 by decide, show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
      show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero]
    refine Wasm.wp_call_tw hValL ?_
    rintro st1 _ ⟨hEq1, rfl⟩; subst st1
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 1 < 2 by decide, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hValR ?_
    rintro st2 _ ⟨hEq2, rfl⟩; subst st2
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      show 0 < 2 by decide, show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hCntL ?_
    rintro st3 _ ⟨hEq3, rfl⟩; subst st3
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil,
      show 1 < 2 by decide, show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
      show ¬ (7 < 2) by decide, show 7 < 2 + 17 by decide, show 7 - 2 = 5 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hCntR ?_
    rintro st4 _ ⟨hEq4, rfl⟩; subst st4
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, List.length_cons, List.length_nil,
      show 0 < 2 by decide, show 1 < 2 by decide,
      show ¬ (8 < 2) by decide, show 8 < 2 + 17 by decide, show 8 - 2 = 6 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    refine Wasm.wp_call_tw hCmpRun ?_
    rintro st5 _ ⟨hEq5, rfl⟩; subst st5
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      show ¬ (18 < 2) by decide, show 18 < 2 + 17 by decide, show 18 - 2 = 16 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
    simp only [List.cons_append] at hNext
    exact hNext
  by_cases hGt : y < x
  · -- `y < x`: `natOrderWord x y = 2`, enters `finishNaturalDifference`!
    have hOrd2 : natOrderWord x y = 2 := by
      unfold natOrderWord
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hDiffScan := differenceScanFrom_nat_runs hClosed inst.diffScanSame inst.diffScanAdapted
      inst.diffScanFound inst.big.magLowCall inst.big.magHighCall hGt hLxMax
      (fun j hj => magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
        inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
        inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by omega) (tail := []))
      (fun j hj => magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
        inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
        inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by omega) (tail := []))
      (fun j hj => magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
        inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
        inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by omega) (tail := []))
      (fun j hj => magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
        inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
        inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by omega) (tail := []))
      (tail := [])
    have hScanWp : ∀ (Q : Wasm.Assertion Unit),
        Wasm.wp n [
          .localGet 10, .const 1, .eq,
          .iff 0 0
            ([.localGet 0, .localGet 5, .localGet 1, .localGet 6, .call inst.diffLowIdx,
              .localGet 0, .localGet 5, .localGet 1, .localGet 6, .call inst.diffHighIdx,
              .call inst.big.core.makeNaturalIdx] ++
              ResidentNat.retypeRawObjectResultProgram 2 3 4)
            ([.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 10,
              .call inst.big.bigAllocIdx, .localSet 2,
              .localGet 0, .localGet 5, .localGet 1, .localGet 6, .localGet 2, .const 0,
              .localGet 7, .localGet 10, .const 0, .call inst.writeDiffIdx,
              .localGet 2] ++
              ResidentNat.retypeRawObjectResultProgram 2 3 4)]
          (iffCont n [] (iffCont n (FirTalos.functionTerminal sm inst.natSubActual) Q)) b
          { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
            locals := [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0,
              .i32 (UInt32.ofNat lxLen), .i32 (UInt32.ofNat lyLen),
              .i32 0, .i32 (UInt32.ofNat (naturalLimbs (x - y)).length),
              .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 2],
            values := [] } {} →
        Wasm.wp n inst.natSubFn.body Q b
          (inst.natSubFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
            .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natSubFn.numParams).reverse) {} := by
      intro Q hNext
      refine hPrefixWp Q ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_eq_cons, List.length_cons, List.length_nil,
        show ¬ (18 < 2) by decide, show 18 < 2 + 17 by decide, show 18 - 2 = 16 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hOrd2]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append]
      refine (congrArg (fun q => Wasm.wp n _ q _ _ _)
        (show iffCont n [] (iffCont n (FirTalos.functionTerminal sm inst.natSubActual) Q) = _ by
          funext cont; cases cont with | Break k _ _ => cases k <;> rfl | _ => rfl)).mp ?_
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show 0 < 2 by decide, show 1 < 2 by decide,
        show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
        show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
        show ¬ (7 < 2) by decide, show 7 < 2 + 17 by decide, show 7 - 2 = 5 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      refine Wasm.wp_call_tw hDiffScan ?_
      rintro st6 _ ⟨hEq6, rfl⟩; subst st6
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
        show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero]
      exact hNext
    by_cases hOne : (naturalLimbs (x - y)).length = 1
    · -- `0 < x - y < 2^64`
      have hDiffLt64 : x - y < UInt64.size := by
        have := naturalLimbs_lt_pow (x - y); rw [hOne, Nat.pow_one] at this; exact this
      have hDiffLo := differenceLow_nat_runs hClosed inst.diffLowSame inst.diffLowAdapted inst.diffLowFound
        inst.big.magLowCall hGt hDiffLt64
        (magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
          inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
          inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by decide : 0 < UInt32.size) (tail := []))
        (magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
          inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
          inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by decide : 0 < UInt32.size) (tail := []))
        (tail := [])
      have hDiffHi := differenceHigh_nat_runs hClosed inst.diffHighSame inst.diffHighAdapted inst.diffHighFound
        inst.big.magLowCall inst.big.magHighCall hGt hDiffLt64
        (magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
          inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
          inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by decide : 0 < UInt32.size) (tail := []))
        (magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
          inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
          inst.big.magCountAdapted inst.big.magCountFound hMemT hRepL (by decide : 0 < UInt32.size) (tail := []))
        (magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
          inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
          inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by decide : 0 < UInt32.size) (tail := []))
        (magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
          inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
          inst.big.magCountAdapted inst.big.magCountFound hMemT hRepR (by decide : 0 < UInt32.size) (tail := []))
        (tail := [.i32 (UInt64.ofNat (x - y)).toUInt32])
      by_cases hFitsD : x - y ≤ maxImmediatePayload
      · -- Subcase A: `0 < x - y ≤ maxImmediatePayload` (immediate result, ZERO allocation!)
        refine .immediate hFitsD ?_
        have hHiD : ((UInt64.ofNat (x - y)) >>> (32 : UInt64)).toUInt32 = 0 := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hDiffLt64]
          simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, Nat.reducePow,
            UInt32.toNat_zero]
          unfold maxImmediatePayload at hFitsD; omega
        have hLoD : (UInt64.ofNat (x - y)).toUInt32 = UInt32.ofNat (x - y) := by
          apply UInt32.toNat_inj.mp
          rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hDiffLt64,
            UInt32.toNat_ofNat_of_lt' (by unfold maxImmediatePayload at hFitsD; simp [UInt32.size]; omega)]
          unfold maxImmediatePayload at hFitsD; exact Nat.mod_eq_of_lt (by omega)
        have hMakeImm : Wasm.TerminatesWith {} n inst.big.core.makeNaturalIdx b
            [.i32 ((UInt64.ofNat (x - y)) >>> (32 : UInt64)).toUInt32,
             .i32 (UInt64.ofNat (x - y)).toUInt32]
            (fun st' vs => st' = b ∧
              vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) hFitsD).value)]) := by
          rw [hHiD, hLoD]; exact inst.big.core.makeNatural_immediate hFitsD (tail := [])
        refine terminatesWith_of_wp_closed hClosed inst.natSubFound (hScanWp _ ?_)
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hOne,
          show UInt32.ofNat 1 = (1 : UInt32) from rfl]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 2 by decide, show 1 < 2 by decide,
          show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
          show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hDiffLo ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show 0 < 2 by decide, show 1 < 2 by decide,
          show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
          show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hDiffHi ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine Wasm.wp_call_tw hMakeImm ?_
        rintro _ _ ⟨rfl, rfl⟩
        refine wp_retypeRaw_natSub hPagesPos rfl ?_
        simp only [iffCont, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
        exact ⟨trivial, trivial⟩
      · -- Subcase B: `maxImmediatePayload < x - y < 2^64` (1-limb heap `Natural`, 40 bytes!)
        have hLargeD : maxImmediatePayload < x - y := Nat.lt_of_not_ge hFitsD
        have hBytes40 : headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length =
            headerBytes + naturalLimbBytes := by rw [hOne, Nat.mul_one]
        have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length) =
            headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length := (naturalAllocationBytes_heap_eq hLargeD).2
        rcases natural_allocBlock_dispatch alloc rel inst.big.allocAdapted hNotImpAlloc hFoundAlloc
            inst.big.memory32 hLargeD (by rw [hOne]; decide) with
          ⟨s', rest, addr, b1, hAllocIn, hEndLt, hEndIn, hP1, _, _, _, _, hAllocRun, hR'⟩ |
          ⟨hTakeN, hOomCond, hAllocOom, hFull, hView⟩
        · rw [hAlEq, hBytes40] at hAllocRun hEndLt hEndIn
          have hAddrNat : (UInt32.ofNat addr.value).toNat = addr.value :=
            UInt32.toNat_ofNat_of_lt' addr.isLt
          have hMakeRun := makeNatural_oneLimb_runs hClosed inst.big.oneLimbCall inst.big.allocCall
            inst.big.core.makeNaturalAdapted
            (by have := inst.big.core.makeNaturalAt; rw [hClosed, List.length_nil, Nat.sub_zero] at this; exact this)
            inst.big.oneLimbAdapted inst.big.oneLimbFound hLargeD hDiffLt64 hAllocRun
            (by rw [hAddrNat]; omega) (by rw [hAddrNat]; exact hEndIn) (tail := [])
          refine .allocated hLargeD s' rest addr
            { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x - y) }
            hAllocIn hR' ?_
          refine terminatesWith_of_wp_closed hClosed inst.natSubFound (hScanWp _ ?_)
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
            Wasm.wp_eq_cons, List.length_cons, List.length_nil,
            show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hOne,
            show UInt32.ofNat 1 = (1 : UInt32) from rfl]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show 1 < 2 by decide,
            show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
            show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
          refine Wasm.wp_call_tw hDiffLo ?_
          rintro _ _ ⟨rfl, rfl⟩
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show 1 < 2 by decide,
            show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
            show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
          refine Wasm.wp_call_tw hDiffHi ?_
          rintro _ _ ⟨rfl, rfl⟩
          refine Wasm.wp_call_tw hMakeRun ?_
          rintro _ _ ⟨rfl, rfl⟩
          refine wp_retypeRaw_natSub (by show 0 < (writeNaturalBytes ..).pages; rw [writeNaturalBytes_pages]; omega) rfl ?_
          simp only [iffCont, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
          exact ⟨trivial, trivial⟩
        · rw [hAlEq, hBytes40] at hAllocOom
          have hMakeOom := makeNatural_oneLimb_oom_runs hClosed inst.big.oneLimbCall inst.big.allocCall
            inst.big.core.makeNaturalAdapted
            (by have := inst.big.core.makeNaturalAt; rw [hClosed, List.length_nil, Nat.sub_zero] at this; exact this)
            inst.big.oneLimbAdapted inst.big.oneLimbFound hLargeD hDiffLt64 hAllocOom (tail := [])
          refine .oom hLargeD (.inr ⟨hTakeN, hOomCond⟩) hFull hView ?_
          refine run_trap_of_wp_closed hClosed inst.natSubFound (hScanWp _ ?_)
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
            Wasm.wp_eq_cons, List.length_cons, List.length_nil,
            show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, hOne,
            show UInt32.ofNat 1 = (1 : UInt32) from rfl]
          apply Wasm.wp_iff_cons rfl
          rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
          simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show 1 < 2 by decide,
            show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
            show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
          refine Wasm.wp_call_tw hDiffLo ?_
          rintro _ _ ⟨rfl, rfl⟩
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
            show 0 < 2 by decide, show 1 < 2 by decide,
            show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
            show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
            ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
          refine Wasm.wp_call_tw hDiffHi ?_
          rintro _ _ ⟨rfl, rfl⟩
          exact wp_call_trap hMakeOom rfl
    · -- Subcase C: multi-limb difference (`(naturalLimbs (x - y)).length ≥ 2`)
      have hCanon := subLimbWords_padded_canonical hGt
      dsimp only at hCanon
      have hResLeX : (naturalLimbs (x - y)).length ≤ lxLen := by
        have h1 := hCanon.2.2.1; have h2 := hCanon.2.2.2.2.1; omega
      have hResCap : (naturalLimbs (x - y)).length < 536870908 := by omega
      have hResGe2 : 2 ≤ (naturalLimbs (x - y)).length := by
        have := naturalLimbs_length_pos (x - y); omega
      have hLargeD : maxImmediatePayload < x - y := by
        have hPow := naturalLimbs_ge_pow_pred (x - y) hResGe2
        have hGe64 : UInt64.size ≤ x - y := by
          have h1 : UInt64.size ^ 1 ≤ UInt64.size ^ ((naturalLimbs (x - y)).length - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          simpa using Nat.le_trans h1 hPow
        unfold maxImmediatePayload; simp [UInt64.size] at hGe64; omega
      have hNe1 : UInt32.ofNat (naturalLimbs (x - y)).length ≠ 1 := by
        intro h; apply hOne
        have := congrArg UInt32.toNat h
        rw [UInt32.toNat_ofNat_of_lt' (by omega)] at this; exact this
      have hAlEq : align8 (headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length) =
          headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length := (naturalAllocationBytes_heap_eq hLargeD).2
      rcases natural_allocBlock_dispatch alloc rel inst.big.allocAdapted hNotImpAlloc hFoundAlloc
          inst.big.memory32 hLargeD hResCap with
        ⟨s', rest, addr, b1, hAllocIn, hEndLt, hEndIn, hP1, hCap1, hLiveUnch, _, hAddrLoc, hAllocRun, hR'⟩ |
        ⟨hTakeN, hOomCond, hAllocOom, hFull, hView⟩
      · rw [hAlEq] at hAllocRun hEndLt hEndIn hLiveUnch hAddrLoc
        have hAddrNat : (UInt32.ofNat addr.value).toNat = addr.value :=
          UInt32.toNat_ofNat_of_lt' addr.isLt
        have hBigRun := bigAllocate_nat_runs hClosed inst.big.oomCall inst.big.allocCall
          inst.big.bigAllocAdapted inst.big.bigAllocFound hResCap hAllocRun
          (by rw [hAddrNat]; unfold wasmPageBytes at hEndIn ⊢; omega) (tail := [])
        let bHdr : Store Unit := { b1 with mem := (writeHeader32 b1.mem (UInt32.ofNat addr.value)
          ObjectKind.natural.code bigNaturalMarker (UInt32.ofNat (naturalLimbs (x - y)).length)
          (UInt32.ofNat (headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length))) }
        have hHdrPages : bHdr.mem.pages = b1.mem.pages := writeHeader32_pages ..
        have hHdrOut : ∀ z, z < addr.value ∨ addr.value + headerBytes ≤ z →
            bHdr.mem.bytes z = b1.mem.bytes z := fun z hz =>
          writeHeader32_outside b1.mem (by rw [hAddrNat]; rw [hB, hL, hU] at hEndLt; rw [hB, hU]; omega)
            (by rw [hAddrNat]; exact hz)
        have hFrameCur : ∀ (cur : Store Unit), cur.mem.pages = bHdr.mem.pages →
            (∀ z, z < addr.value + headerBytes ∨
              addr.value + headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length ≤ z →
              cur.mem.bytes z = bHdr.mem.bytes z) →
            ResidentMemoryRel (memStateView cur.mem t.heapCursor t.released) cur.mem ∧
            NaturalRep (memStateView cur.mem t.heapCursor t.released) wL x ∧
            NaturalRep (memStateView cur.mem t.heapCursor t.released) wR y := by
          intro cur hCurP hCurO
          have hPGe : b1.mem.pages ≤ cur.mem.pages := by omega
          have hCapC : cur.mem.pages * wasmPageBytes ≤ UInt32.size := by rw [hCurP, hHdrPages]; exact hCap1
          have hOutB1 : ∀ z, z < addr.value ∨ addr.value + (headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length) ≤ z →
              cur.mem.bytes z = b1.mem.bytes z := fun z hz => by
            rw [hCurO z (by rw [hB, hL] at hz ⊢; rcases hz with h1 | h2; exact .inl (by omega); exact .inr (by omega))]
            exact hHdrOut z (by rw [hB, hL] at hz; rw [hB]; rcases hz with h1 | h2; exact .inl h1; exact .inr (by omega))
          have hLiveUnch' := (hLiveUnch (addr.value + (headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length))).resolve_left (by omega)
          have hAddrLoc' : a.host.runtime.heap.heapCursor ≤ addr.value ∨
              ∃ r ∈ a.host.runtime.heap.released, r.address.value = addr.value ∧
                r.bytes = headerBytes + naturalLimbBytes * (naturalLimbs (x - y)).length :=
            hAddrLoc.imp_right fun ⟨blk, hMem, hA, hB'⟩ => ⟨blk, hMem, congrArg Word32.value hA, hB'⟩
          have hFL := liveNaturalBlock_frame_after_alloc hMemT hRepL hLiveL hP1 hPGe hCapC hLiveUnch' hAddrLoc' hOutB1
          have hFR := liveNaturalBlock_frame_after_alloc hMemT hRepR hLiveR hP1 hPGe hCapC hLiveUnch' hAddrLoc' hOutB1
          exact ⟨hFL.1, hFL.2, hFR.2⟩
        have hWriteDiff := writeDifferenceFrom_nat_runs hClosed inst.writeDiffSame inst.writeDiffAdapted
          inst.writeDiffFound inst.big.magLowCall inst.big.magHighCall hGt hLxMax
          (by rw [hAddrNat]; rw [hB, hL, hU] at hEndLt ⊢; omega)
          (by rw [hAddrNat, hHdrPages]; unfold wasmPageBytes at hEndIn ⊢; rw [hB, hL] at hEndIn ⊢; omega)
          (fun j cur hj hCP hCO => by
            obtain ⟨hM, hRL, _⟩ := hFrameCur cur hCP (by simpa [hAddrNat] using hCO)
            exact magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
              inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
              inst.big.magCountAdapted inst.big.magCountFound hM hRL (by omega) (tail := []))
          (fun j cur hj hCP hCO => by
            obtain ⟨hM, hRL, _⟩ := hFrameCur cur hCP (by simpa [hAddrNat] using hCO)
            exact magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
              inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
              inst.big.magCountAdapted inst.big.magCountFound hM hRL (by omega) (tail := []))
          (fun j cur hj hCP hCO => by
            obtain ⟨hM, _, hRR⟩ := hFrameCur cur hCP (by simpa [hAddrNat] using hCO)
            exact magnitudeLow_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
              inst.big.intLowCall inst.big.magLowSame inst.big.magLowAdapted inst.big.magLowFound
              inst.big.magCountAdapted inst.big.magCountFound hM hRR (by omega) (tail := []))
          (fun j cur hj hCP hCO => by
            obtain ⟨hM, _, hRR⟩ := hFrameCur cur hCP (by simpa [hAddrNat] using hCO)
            exact magnitudeHigh_nat_runs inst.big.core hClosed inst.big.magCountCall inst.big.intCountCall
              inst.big.intHighCall inst.big.magHighSame inst.big.magHighAdapted inst.big.magHighFound
              inst.big.magCountAdapted inst.big.magCountFound hM hRR (by omega) (tail := []))
          (tail := [])
        have hFullMemEq : writeLimbs32 bHdr.mem (UInt32.ofNat addr.value) 0 (naturalLimbs (x - y)) =
            writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x - y) := by
          have := writeLimbs32_writeHeader32_eq_writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x - y)
            (by rw [hAlEq, hAddrNat]; omega)
          simpa only [bHdr, hAlEq] using this
        refine .allocated hLargeD s' rest addr
          { b1 with mem := writeNaturalBytes b1.mem (UInt32.ofNat addr.value) (x - y) }
          hAllocIn hR' ?_
        refine terminatesWith_of_wp_closed hClosed inst.natSubFound (hScanWp _ ?_)
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hBigRun ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
          Wasm.wp_const_cons, List.length_cons, List.length_nil,
          show 0 < 2 by decide, show 1 < 2 by decide,
          show ¬ (2 < 2) by decide, show 2 < 2 + 17 by decide, show 2 - 2 = 0 by decide,
          show ¬ (5 < 2) by decide, show 5 < 2 + 17 by decide, show 5 - 2 = 3 by decide,
          show ¬ (6 < 2) by decide, show 6 < 2 + 17 by decide, show 6 - 2 = 4 by decide,
          show ¬ (7 < 2) by decide, show 7 < 2 + 17 by decide, show 7 - 2 = 5 by decide,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        refine Wasm.wp_call_tw hWriteDiff ?_
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (2 < 2) by decide, show 2 < 2 + 17 by decide, show 2 - 2 = 0 by decide,
          ↓reduceIte, List.getElem?_cons_zero]
        refine wp_retypeRaw_natSub (by show 0 < (writeLimbs32 ..).pages; rw [writeLimbs32_pages, hHdrPages]; omega) rfl ?_
        simp only [iffCont, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
        refine ⟨?_, trivial⟩
        show { b1 with mem := writeLimbs32 bHdr.mem (UInt32.ofNat addr.value) 0 (naturalLimbs (x - y)) } = _
        rw [hFullMemEq]
      · rw [hAlEq] at hAllocOom
        have hBigOom := bigAllocate_oom_alloc_runs hClosed inst.big.oomCall inst.big.allocCall
          inst.big.bigAllocAdapted inst.big.bigAllocFound hResCap hAllocOom
          (k := ObjectKind.natural.code) (mk := bigNaturalMarker) (sg := 0) (tail := [])
        refine .oom hLargeD (.inr ⟨hTakeN, hOomCond⟩) hFull hView ?_
        refine run_trap_of_wp_closed hClosed inst.natSubFound (hScanWp _ ?_)
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
          Wasm.wp_eq_cons, List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hNe1]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append,
          Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_cons, List.length_nil,
          show ¬ (10 < 2) by decide, show 10 < 2 + 17 by decide, show 10 - 2 = 8 by decide,
          ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
        exact wp_call_trap hBigOom rfl
  · -- `x ≤ y`: `x - y = 0`, `natOrderWord x y ≠ 2`, returns immediate `0` with ZERO allocation!
    have hDiff0 : x - y = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hGt)
    have hFits0 : x - y ≤ maxImmediatePayload := by rw [hDiff0]; exact Nat.zero_le _
    have hOrdNe2 : natOrderWord x y ≠ 2 := by
      unfold natOrderWord
      by_cases hEq : x = y
      · rw [ite_eq_left hEq]; decide
      · rw [ite_eq_right hEq, ite_eq_left (by omega)]; decide
    refine .immediate hFits0 ?_
    have hMake0 : Wasm.TerminatesWith {} n inst.big.core.makeNaturalIdx b [.i32 0, .i32 0]
        (fun st' vs => st' = b ∧
          vs = [.i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) hFits0).value)]) := by
      have hEnc0 : Word32.encodeImmediate (x - y) hFits0 = Word32.encodeImmediate 0 (Nat.zero_le _) := by
        simp [Word32.encodeImmediate, hDiff0]
      rw [hEnc0]
      exact inst.big.core.makeNatural_immediate (Nat.zero_le _) (tail := [])
    refine terminatesWith_of_wp_closed hClosed inst.natSubFound (hPrefixWp _ ?_)
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
      Wasm.wp_eq_cons, List.length_cons, List.length_nil,
      show ¬ (18 < 2) by decide, show 18 < 2 + 17 by decide, show 18 - 2 = 16 by decide,
      ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ, ite_eq_right hOrdNe2]
    apply Wasm.wp_iff_cons rfl
    rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append, List.cons_append, Wasm.wp_const_cons]
    refine Wasm.wp_call_tw hMake0 ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine wp_retypeRaw_natSub hPagesPos rfl ?_
    simp only [iffCont, FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
    exact ⟨trivial, trivial⟩

/-- **Full Arbitrary-Precision `Nat.sub` Wasm Refinement over `Allocating`**!
Covers ALL pairs `x y : Nat` (2-immediate fast path, heap `x ≤ y`, heap `0 < x - y ≤ maxImmediatePayload`,
heap `maxImmediatePayload < x - y < 2^64`, and heap multi-limb `x - y ≥ 2^64`), across reuse,
bump, AND marked OOM! -/
theorem natSub_allocating_refines {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    (alloc : Allocating n R view full ends start g)
    (inst : NatSubInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (rel : R a b)
    (hMemT : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hRepR : NaturalRep t wR y)
    (hLiveL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLiveR : LiveNaturalBlock a.host.runtime.heap wR y) :
    NatOpOutcome n R view full g a b (x - y)
      (fun bOut wOut =>
        Wasm.TerminatesWith {} n inst.natSubIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun b' out => b' = bOut ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.natSubIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") := by
  obtain ⟨hNP, hNR, hLoc, hBody⟩ := natSub_adapted_body inst
  have hClosed := inst.big.closed
  have hPagesPos : 0 < b.mem.pages := allocating_pages_pos alloc rel
  cases hRepL with
  | immediate hFitsL hWL =>
    cases hRepR with
    | immediate hFitsR hWR =>
      -- FAST PATH: both operands are immediate → `x - y ≤ x ≤ maxImmediatePayload`, ZERO allocation!
      have hFitsDiff : x - y ≤ maxImmediatePayload := Nat.le_trans (Nat.sub_le x y) hFitsL
      refine .immediate hFitsDiff ?_
      have hBitL := NaturalRep.immediate_lowBit hFitsL hWL
      have hBitR := NaturalRep.immediate_lowBit hFitsR hWR
      have hWLNat : (UInt32.ofNat wL.value).toNat = x * 2 + 1 := by
        rw [hWL]; exact Word32.encodeImmediate_uint32_toNat x hFitsL
      have hWRNat : (UInt32.ofNat wR.value).toNat = y * 2 + 1 := by
        rw [hWR]; exact Word32.encodeImmediate_uint32_toNat y hFitsR
      refine terminatesWith_of_wp_closed hClosed inst.natSubFound ?_
      rw [hBody]
      have hInitEq : inst.natSubFn.toLocals (([Wasm.Value.i32 (UInt32.ofNat wR.value),
            .i32 (UInt32.ofNat wL.value)] ++ tail).take inst.natSubFn.numParams).reverse =
          { params := [.i32 (UInt32.ofNat wL.value), .i32 (UInt32.ofNat wR.value)],
            locals := List.replicate 17 (.i32 0), values := [] } := by
        simp [Wasm.Function.toLocals, hNP, hLoc, Wasm.ValueType.zero]
      rw [hInitEq]
      simp only [List.cons_append, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons,
        Wasm.wp_and_cons, List.length_cons, List.length_nil,
        show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ, hBitL, hBitR]
      apply Wasm.wp_iff_cons rfl
      rw [ite_eq_left (by decide : ((1 : UInt32) &&& 1) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons,
        List.length_cons, List.length_nil, show 0 < 2 by decide, show 1 < 2 by decide, ↓reduceIte,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      by_cases hLtXY : x < y
      · have hLtU : UInt32.ofNat wL.value < UInt32.ofNat wR.value := by
          rw [UInt32.lt_iff_toNat_lt, hWLNat, hWRNat]; omega
        rw [ite_eq_left hLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_left (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons,
          Wasm.Locals.get, List.length_cons, List.length_nil,
          show ¬ (2 < 2) by decide, show 2 < 2 + 17 by decide, show 2 - 2 = 0 by decide,
          ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.replicate]
        refine wp_retypeRaw_natSub hPagesPos rfl ?_
        have hEnc0 : UInt32.ofNat (Word32.encodeImmediate (x - y) hFitsDiff).value = 1 := by
          simp [Word32.encodeImmediate, Nat.sub_eq_zero_of_le (Nat.le_of_lt hLtXY)]
        simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, hEnc0]
        exact ⟨trivial, trivial⟩
      · have hNotLtU : ¬ (UInt32.ofNat wL.value < UInt32.ofNat wR.value) := by
          rw [UInt32.lt_iff_toNat_lt, hWLNat, hWRNat]; omega
        rw [ite_eq_right hNotLtU]
        apply Wasm.wp_iff_cons rfl
        rw [ite_eq_right (by decide : ¬ (0 : UInt32) ≠ 0)]
        have hSubEnc : (1 : UInt32) + (UInt32.ofNat wL.value - UInt32.ofNat wR.value) =
            UInt32.ofNat (Word32.encodeImmediate (x - y) hFitsDiff).value := by
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_add, UInt32.toNat_sub, hWLNat, hWRNat,
            Word32.encodeImmediate_uint32_toNat (x - y) hFitsDiff]
          simp only [UInt32.reduceToNat]
          unfold maxImmediatePayload at hFitsL hFitsR; omega
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_sub_cons, Wasm.wp_const_cons,
          Wasm.wp_add_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
          show 0 < 2 by decide, show 1 < 2 by decide,
          show ¬ (2 < 2) by decide, show 2 < 2 + 17 by decide, show 2 - 2 = 0 by decide,
          ↓reduceIte, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ,
          List.replicate, hSubEnc]
        refine wp_retypeRaw_natSub hPagesPos rfl ?_
        simp only [FunctionBodyPost, hNP, hNR, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
        exact ⟨trivial, trivial⟩
    | heap hdrR hAdmR =>
      have ⟨hBitR0, _⟩ := naturalRep_heap_lowBit_and_large hAdmR
      exact natSub_checked_refines alloc inst rel hMemT (.immediate hFitsL hWL) (.heap hdrR hAdmR)
        hLiveL hLiveR (by rw [hBitR0]; simp)
  | heap hdrL hAdmL =>
    have ⟨hBitL0, _⟩ := naturalRep_heap_lowBit_and_large hAdmL
    exact natSub_checked_refines alloc inst rel hMemT (.heap hdrL hAdmL) hRepR
      hLiveL hLiveR (by rw [hBitL0]; simp)

/-- Specialization of `natSub_allocating_refines` to `HostedStoreRel` (full arbitrary precision,
including reuse, bump, and clean marked OOM). -/
theorem natSub_hostedStoreRel_refines {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {slots : List Name} {init : TargetInit} {tgt : TargetOracle}
    {start g : Nat} {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hRepLow : heapBase ≤ (reportDescriptor n).start)
    (hRepHigh : (reportDescriptor n).finish ≤ start)
    (hStartFits : start ≤ UInt32.size)
    (inst : NatSubInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (rel : HostedStoreRel n T start g init.world dispatch descriptors
      (ReportImage n (hostedServices.observe tgt)) a b)
    (hMemT : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hRepR : NaturalRep t wR y)
    (hLiveL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLiveR : LiveNaturalBlock a.host.runtime.heap wR y) :
    NatOpOutcome n
      (HostedStoreRel n T start g init.world dispatch descriptors
        (ReportImage n (hostedServices.observe tgt)))
      (shows (observer n slots init)) (ReadableMarked n g) g a b (x - y)
      (fun bOut wOut =>
        Wasm.TerminatesWith {} n inst.natSubIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun b' out => b' = bOut ∧ out = .i32 (UInt32.ofNat wOut.value) :: tail))
      (∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n inst.natSubIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail) {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") :=
  natSub_allocating_refines
    (hostedStoreRel_allocating_observer (T := T) (slots := slots) (init := init)
      (observe := hostedServices.observe tgt) (dispatch := dispatch) (descriptors := descriptors)
      hStartBase hRepLow hRepHigh hStartFits)
    inst rel hMemT hRepL hRepR hLiveL hLiveR

/-- **Unconditional Total-Correctness `RoomStore` Refinement for `Nat.sub`**!
Under headroom (`a.host.runtime.heap.heapCursor + naturalAllocationBytes (x - y) < wordModulus`),
OOM is completely eliminated (`Nat.sub` ALWAYS terminates cleanly, returning either the tagged
immediate or the freshly allocated canonical `Natural` block with `RoomStore` preserved!). -/
theorem natSub_roomStore_refines {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {T : Table} {init : TargetInit} {start g : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHeaderRoom : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size)
    (inst : NatSubInstalled sm n g)
    {a : Store Host} {b : Store Unit} {t : MemoryState}
    {wL wR : Word32} {x y : Nat} {tail : List Wasm.Value}
    (rel : RoomStore n T start g init.world dispatch descriptors a b)
    (hRoom : a.host.runtime.heap.heapCursor + naturalAllocationBytes (x - y) < wordModulus)
    (hMemT : ResidentMemoryRel t b.mem)
    (hRepL : NaturalRep t wL x)
    (hRepR : NaturalRep t wR y)
    (hLiveL : LiveNaturalBlock a.host.runtime.heap wL x)
    (hLiveR : LiveNaturalBlock a.host.runtime.heap wR y) :
    (∃ hFits : x - y ≤ maxImmediatePayload,
      Wasm.TerminatesWith {} n inst.natSubIdx b
        ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
        (fun b' out => b' = b ∧
          out = .i32 (UInt32.ofNat (Word32.encodeImmediate (x - y) hFits).value) :: tail)) ∨
    (maxImmediatePayload < x - y ∧
      ∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b' : Store Unit),
        allocateIn (allocateNatural · (x - y)) a.host.runtime.heap.released a.host.runtime.heap =
          .ok (s', rest, addr) ∧
        RoomStore n T start g init.world dispatch descriptors (setHeap (clearFailure a) s' rest) b' ∧
        Wasm.TerminatesWith {} n inst.natSubIdx b
          ([.i32 (UInt32.ofNat wR.value), .i32 (UInt32.ofNat wL.value)] ++ tail)
          (fun bOut out => bOut = b' ∧ out = .i32 (UInt32.ofNat addr.value) :: tail)) := by
  have hOut := natSub_allocating_refines
    (roomAllocating (n := n) (T := T) (init := init) (start := start) (g := g)
      (world0 := init.world) (dispatch := dispatch) (descriptors := descriptors)
      hStartBase hLow hHeaderRoom hHigh hFits)
    inst (tail := tail) rel hMemT hRepL hRepR hLiveL hLiveR
  cases hOut with
  | immediate hFits hRun => exact .inl ⟨hFits, hRun⟩
  | allocated hLarge s' rest addr b' hAllocIn hR' hRun =>
    exact .inr ⟨hLarge, s', rest, addr, b', hAllocIn, hR', hRun⟩
  | oom hLarge hNoRoom _ _ _ =>
    exfalso
    have ⟨hLimbsLt, hCurLt, hPagesCap⟩ := roomStore_natural_no_oom rel hLarge hRoom
    rcases hNoRoom with hCapGe | ⟨_, hCurGe | ⟨_, hCapLt⟩⟩ <;> omega

end NatSubRefinement

/-! ## Section 6: Linker `Same`-Aware Installation Constructors (`NatAddInstalled` / `NatSubInstalled`) -/

section InstalledFromSame

/-- Helper: `Same`-aware exact adaptation for `ResidentNumeric.allocateOneLimbFunction`
(ends in `.ret`). -/
theorem allocateOneLimb_adapt_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {gf : Wasm.Function}
    (hSame : Same ResidentNumeric.allocateOneLimbFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf) :
    FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok gf := by
  rwa [function_eq_of_same_ret hSame rfl] at hAdapt

/-- Helper: `Same`-aware exact adaptation for `ResidentNumeric.naturalSumFunction`
(ends in `.ret`). -/
theorem naturalSum_adapt_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {gf : Wasm.Function}
    (hSame : Same ResidentNumeric.naturalSumFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf) :
    FirTalos.function sm ResidentNumeric.naturalSumFunction = .ok gf := by
  rwa [function_eq_of_same_ret hSame rfl] at hAdapt

/-- Helper: `Same`-aware exact adaptation for `ResidentBigNumeric.allocateFunction`
(ends in `.ret`). -/
theorem bigAllocate_adapt_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {gf : Wasm.Function}
    (hSame : Same ResidentBigNumeric.allocateFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf) :
    FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok gf := by
  rwa [function_eq_of_same_ret hSame rfl] at hAdapt

/-- Helper: `Same`-aware exact adaptation for `ResidentBigNumeric.magnitudeCountFunction`
(empty `locals = #[]`). -/
theorem magnitudeCount_adapt_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {gf : Wasm.Function}
    (hSame : Same ResidentBigNumeric.magnitudeCountFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf) :
    FirTalos.function sm ResidentBigNumeric.magnitudeCountFunction = .ok gf := by
  rw [same_eq_of_locals_empty hSame rfl] at hAdapt; exact hAdapt

/-- Helper: `Same`-aware exact adaptation for `ResidentNumeric.makeNaturalFunction`
(empty `locals = #[]`). -/
theorem makeNatural_adapt_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {gf : Wasm.Function}
    (hSame : Same ResidentNumeric.makeNaturalFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf) :
    FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok gf := by
  rw [same_eq_of_locals_empty hSame rfl] at hAdapt; exact hAdapt

/-- Helper: `Same`-aware exact adaptation for `ResidentBigNumeric.naturalCountFunction`
(empty `locals = #[]`). -/
theorem naturalCount_adapt_of_same {sm : Fir.Wasm.Module} {actual : Fir.Wasm.Function}
    {gf : Wasm.Function}
    (hSame : Same ResidentBigNumeric.naturalCountFunction actual)
    (hAdapt : FirTalos.function sm actual = .ok gf) :
    FirTalos.function sm ResidentBigNumeric.naturalCountFunction = .ok gf := by
  rw [same_eq_of_locals_empty hSame rfl] at hAdapt; exact hAdapt

end InstalledFromSame

end FirTalos.Binary.LinkerNatAddSubAlloc
