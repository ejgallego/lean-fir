module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.PrimitiveHost
public import Fir.Compiler.PrimitiveTable
public import Fir.Wasm.Concrete.IntegerAllocationCorrectness
public import Fir.Wasm.Emit.ResidentBigNumeric
public import Fir.Wasm.Emit.ResidentNatArithmetic
public import FirTalos.Binary.HelperStays
public import FirTalos.Binary.HostedStoreRel
public import FirTalos.Binary.LinkerAllocBlock
public import FirTalos.Binary.LinkerSameMemory
public import FirTalos.ConcreteResidentBigNumeric
public import FirTalos.ConcreteResidentBigNumericAllocator
public import FirTalos.ConcreteResidentNat
public import FirTalos.ConcreteResidentNatDecision
public import FirTalos.ConcreteResidentNatMul
public import FirTalos.HostedExternalServiceBridge
import all Fir.Wasm.Emit.ResidentBigNumeric

/-! Shared physical `Nat` / `Int` word representations and comparison proof. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.NumericWords

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.LeanIR Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps
open Fir.Wasm.Concrete.SpecHeap (exactWords_of_bytes_eq)

open private u32 valueParam leftParam rightParam flavorParam leftFlavorParam rightFlavorParam
  indexParam countLocal leftCountLocal rightCountLocal scaledLocal rawLocal savedScratchLocal
  decisionResultLocal leftLowLocal leftHighLocal rightLowLocal rightHighLocal compareLocal
  leftSignLocal rightSignLocal compareAtLoop equalsConst trapWhenTrue trapUnlessTrue
  requireHeapAddress scale8 limbAddress dynamicLimbLoad requireOrdinaryOrPersistent
  requireReservedZero loadTopLow loadTopHigh requireTopNonzero requireCanonicalIntegerOneLimb
  integerHeapValidation integerLimbFunction loadMagnitude retypeRawResult retypeDecisionResult
  immediateNaturalDecision checkedNaturalDecision naturalDecisionBody naturalDecisionLocals
  decisionResultLocals
  from Fir.Wasm.Emit.ResidentBigNumeric
open Fir.Wasm.Emit.ResidentBigNumeric (load32)

open FirTalos.Concrete.ResidentBigNumeric (equalsConstProgram loadHeaderProgram)
open FirTalos.Concrete.ResidentBigNumeric (requireOrdinaryOrPersistentProgram)
abbrev DecisionKind := ResidentBigNumeric.DecisionKind

private theorem ifTrue {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem ifFalse {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]
/-- Canonical physical boundary required by `ResidentBigNumeric.validateIntegerFunction`
for a heap-backed arbitrary-precision `Int`. Exact mirror of `NaturalValidatorAdmission`
in `Fir/Wasm/Concrete/HeapRefinement.lean`. -/
structure IntegerValidatorAdmission (state : MemoryState) (address : Word32)
    (value : Int) (header : Header) : Prop where
  headerRead : state.readLiveHeader address = .ok header
  rawHeader : Header.ExactWords state.memory address header
  addressBase : heapBase ≤ address.value
  headerKind : header.kind = .integer
  marker : header.aux0 = integerSignMagnitudeMarker
  limbCount : header.aux1.toNat = (naturalLimbs (integerMagnitude value)).length
  sign : header.aux2 = integerSign value
  reserved3 : header.aux3 = 0
  allocationBytes : header.allocationBytes.toNat =
    headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude value)).length
  limbAt : ∀ offset limb, (naturalLimbs (integerMagnitude value))[offset]? = some limb →
    state.memory.readUInt64
      (address.value + headerBytes + naturalLimbBytes * offset) = .ok limb
  heapBacked : WordSize.bits32.isSmallInt value = false
  ownership : if header.persistent then header.refCount = 0
    else header.refCount ≠ 0
  extent : address.value + header.allocationBytes.toNat ≤ state.heapCursor
/-- A canonical Wasm32 `i32` representation of a natural number `n` in memory `s`:
either an odd immediate tagged word (`n ≤ maxTaggedPayload`) or a live canonical
arbitrary-limb heap `Natural` (`maxTaggedPayload < n`). -/
inductive NatWordRel (s : MemoryState) : UInt32 → Nat → Prop where
  | immediate (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
      NatWordRel s (UInt32.ofNat (Word32.encodeImmediate n h).value) n
  | heap (addr : Word32) (n : Nat) (hdr : Header)
      (adm : NaturalValidatorAdmission s addr n hdr) :
      NatWordRel s (UInt32.ofNat addr.value) n
/-- A canonical Wasm32 `i32` representation of an integer `i` in memory `s`:
either an odd immediate two's-complement tagged word (`-2^30 ≤ i < 2^30`) or a live
canonical arbitrary-limb heap `Integer` (`i < -2^30 ∨ 2^30 ≤ i`). -/
inductive IntWordRel (s : MemoryState) : UInt32 → Int → Prop where
  | immediate (i : Int) (small : WordSize.bits32.isSmallInt i = true) :
      IntWordRel s
        (UInt32.ofNat
          (Word32.encodeImmediate
            (WordSize.bits32.encodeSmallIntPayload i)
            (smallInt_bound i)).value) i
  | heap (addr : Word32) (i : Int) (hdr : Header)
      (adm : IntegerValidatorAdmission s addr i hdr) :
      IntWordRel s (UInt32.ofNat addr.value) i
theorem integerSign_lt_two (x : Int) : integerSign x < 2 := by
  cases x <;> simp [integerSign]
/-- Exact 3-way magnitude comparison code emitted by `ResidentBigNumeric.compareFunction`:
`0` for equal, `1` for strictly less, `2` for strictly greater. -/
def cmpCode (a b : Nat) : UInt32 :=
  if a = b then 0 else if a < b then 1 else 2
/-- Low 32 bits of a 64-bit limb. -/
def limbLow (u : UInt64) : UInt32 := u.toUInt32

/-- High 32 bits of a 64-bit limb. -/
def limbHigh (u : UInt64) : UInt32 := (u >>> 32).toUInt32

theorem limb_toNat_decomp (u : UInt64) :
    u.toNat = (limbHigh u).toNat * 2 ^ 32 + (limbLow u).toNat := by
  unfold limbHigh limbLow
  have hLt : u.toNat < 2 ^ 64 := u.toBitVec.isLt
  have h1 : (u >>> 32).toUInt32.toNat = u.toNat / 2 ^ 32 := by
    have hShr : (u >>> (32 : UInt64)).toNat = u.toNat / 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]
      change u.toNat >>> (32 % 64) = u.toNat / 2 ^ 32
      rw [Nat.shiftRight_eq_div_pow]
    have hDivLt : u.toNat / 2 ^ 32 < 2 ^ 32 := by omega
    rw [UInt64.toNat_toUInt32, hShr]
    exact Nat.mod_eq_of_lt hDivLt
  have h2 : u.toUInt32.toNat = u.toNat % 2 ^ 32 := UInt64.toNat_toUInt32 u
  rw [h1, h2]
  omega

theorem limb_lt_iff_parts (u v : UInt64) :
    u.toNat < v.toNat ↔
      (limbHigh u < limbHigh v) ∨ (limbHigh u = limbHigh v ∧ limbLow u < limbLow v) := by
  have hu := limb_toNat_decomp u
  have hv := limb_toNat_decomp v
  have hlu : (limbLow u).toNat < 2 ^ 32 := (limbLow u).toBitVec.isLt
  have hlv : (limbLow v).toNat < 2 ^ 32 := (limbLow v).toBitVec.isLt
  simp only [UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
  omega

theorem limb_eq_iff_parts (u v : UInt64) :
    u = v ↔ limbHigh u = limbHigh v ∧ limbLow u = limbLow v := by
  have hu := limb_toNat_decomp u
  have hv := limb_toNat_decomp v
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨hH, hL⟩
    apply UInt64.toNat_inj.mp
    rw [hu, hv, hH, hL]

theorem naturalLimbsValue_lt_pow : ∀ (ls : List UInt64),
    naturalLimbsValue ls < (2 ^ 64) ^ ls.length
  | [] => by simp [naturalLimbsValue]
  | x :: xs => by
    simp only [naturalLimbsValue, List.length_cons, Nat.pow_succ]
    have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
    have ih := naturalLimbsValue_lt_pow xs
    have hSize : UInt64.size = 2 ^ 64 := rfl
    rw [hSize]
    have h1 : naturalLimbsValue xs + 1 ≤ (2 ^ 64) ^ xs.length := ih
    calc x.toNat + 2 ^ 64 * naturalLimbsValue xs
        < 2 ^ 64 + 2 ^ 64 * naturalLimbsValue xs := Nat.add_lt_add_right hx _
      _ = 2 ^ 64 * (naturalLimbsValue xs + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ 2 ^ 64 * (2 ^ 64) ^ xs.length := Nat.mul_le_mul_left _ h1
      _ = (2 ^ 64) ^ xs.length * 2 ^ 64 := Nat.mul_comm _ _

theorem naturalLimbsValue_ge_of_last_ne_zero : ∀ (ls : List UInt64) (hne : ls ≠ []),
    ls.getLast hne ≠ 0 → (2 ^ 64) ^ (ls.length - 1) ≤ naturalLimbsValue ls
  | [], hne, _ => (hne rfl).elim
  | [x], _, hLast => by
    simp only [List.getLast_singleton] at hLast
    have hPos : 0 < x.toNat := by
      by_contra h0
      have hx0 : x.toNat = 0 := by omega
      exact hLast (UInt64.toNat_inj.mp hx0)
    simp [naturalLimbsValue]
    omega
  | x :: y :: ys, _, hLast => by
    have hNe' : y :: ys ≠ [] := List.cons_ne_nil _ _
    have hLast' : (y :: ys).getLast hNe' ≠ 0 := by
      simpa [List.getLast_cons hNe'] using hLast
    have ih := naturalLimbsValue_ge_of_last_ne_zero (y :: ys) hNe' hLast'
    simp only [naturalLimbsValue, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    have hSize : UInt64.size = 2 ^ 64 := rfl
    rw [hSize, Nat.pow_succ]
    calc (2 ^ 64) ^ ys.length * 2 ^ 64
        = 2 ^ 64 * (2 ^ 64) ^ ys.length := Nat.mul_comm _ _
      _ ≤ 2 ^ 64 * (y.toNat + 2 ^ 64 * naturalLimbsValue ys) := Nat.mul_le_mul_left _ ih
      _ ≤ x.toNat + 2 ^ 64 * (y.toNat + 2 ^ 64 * naturalLimbsValue ys) := Nat.le_add_left _ _

theorem naturalLimbs_length_lt_imp_lt {a b : Nat}
    (hLen : (naturalLimbs a).length < (naturalLimbs b).length) : a < b := by
  have hBne := naturalLimbs_ne_nil b
  have hBge2 : 2 ≤ (naturalLimbs b).length := by
    have hApos : 1 ≤ (naturalLimbs a).length := List.length_pos_of_ne_nil (naturalLimbs_ne_nil a)
    omega
  have hBpos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    subst hb0
    have hZeroLen : (naturalLimbs 0).length = 1 := by unfold naturalLimbs; simp
    omega
  have hLastNe : (naturalLimbs b).getLast hBne ≠ 0 :=
    naturalLimbs_getLast_ne_zero b hBpos _ (List.getLast?_eq_some_getLast hBne)
  have hUpper : a < (2 ^ 64) ^ (naturalLimbs a).length := by
    have h := naturalLimbsValue_lt_pow (naturalLimbs a)
    rwa [naturalLimbs_value a] at h
  have hLower : (2 ^ 64) ^ ((naturalLimbs b).length - 1) ≤ b := by
    have h := naturalLimbsValue_ge_of_last_ne_zero (naturalLimbs b) hBne hLastNe
    rwa [naturalLimbs_value b] at h
  have hPow : (2 ^ 64) ^ (naturalLimbs a).length ≤ (2 ^ 64) ^ ((naturalLimbs b).length - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Value of the first `k` limbs of `ls`. -/
def prefixValue (ls : List UInt64) (k : Nat) : Nat :=
  naturalLimbsValue (ls.take k)

theorem prefixValue_full {ls : List UInt64} {k : Nat} (h : ls.length ≤ k) :
    prefixValue ls k = naturalLimbsValue ls := by
  simp [prefixValue, List.take_of_length_le h]

theorem naturalLimbsValue_append (xs ys : List UInt64) :
    naturalLimbsValue (xs ++ ys) =
      naturalLimbsValue xs + (2 ^ 64) ^ xs.length * naturalLimbsValue ys := by
  induction xs with
  | nil => simp [naturalLimbsValue]
  | cons x xs ih =>
    simp only [List.cons_append, naturalLimbsValue, List.length_cons, ih]
    have hSize : UInt64.size = 2 ^ 64 := rfl
    rw [hSize, Nat.mul_add]
    have hAssoc : (2 ^ 64) * ((2 ^ 64) ^ xs.length * naturalLimbsValue ys) =
        (2 ^ 64) ^ (xs.length + 1) * naturalLimbsValue ys := by
      calc (2 ^ 64) * ((2 ^ 64) ^ xs.length * naturalLimbsValue ys)
          = ((2 ^ 64) * (2 ^ 64) ^ xs.length) * naturalLimbsValue ys := (Nat.mul_assoc _ _ _).symm
        _ = ((2 ^ 64) ^ xs.length * (2 ^ 64)) * naturalLimbsValue ys := by rw [Nat.mul_comm (2 ^ 64)]
        _ = (2 ^ 64) ^ (xs.length + 1) * naturalLimbsValue ys := by rw [← Nat.pow_succ]
    rw [hAssoc, Nat.add_assoc]

theorem prefixValue_succ {ls : List UInt64} {k : Nat} {u : UInt64}
    (hAt : ls[k]? = some u) :
    prefixValue ls (k + 1) = prefixValue ls k + (2 ^ 64) ^ k * u.toNat := by
  have hLt : k < ls.length := (List.getElem?_eq_some_iff.mp hAt).1
  have hTake : ls.take (k + 1) = ls.take k ++ [u] := by
    rw [List.take_add_one, hAt]; rfl
  simp only [prefixValue, hTake, naturalLimbsValue_append, naturalLimbsValue,
    Nat.mul_zero, Nat.add_zero, List.length_take, Nat.min_eq_left (Nat.le_of_lt hLt)]

theorem cmpCode_prefix_step {ls rs : List UInt64} {k : Nat} {lu ru : UInt64}
    (hL : ls[k]? = some lu) (hR : rs[k]? = some ru) :
    cmpCode (prefixValue ls (k + 1)) (prefixValue rs (k + 1)) =
      if lu = ru then cmpCode (prefixValue ls k) (prefixValue rs k)
      else if lu.toNat < ru.toNat then 1 else 2 := by
  have hLtL : k < ls.length := (List.getElem?_eq_some_iff.mp hL).1
  have hLtR : k < rs.length := (List.getElem?_eq_some_iff.mp hR).1
  have hPL : prefixValue ls k < (2 ^ 64) ^ k := by
    have h := naturalLimbsValue_lt_pow (ls.take k)
    simpa [prefixValue, List.length_take, Nat.min_eq_left (Nat.le_of_lt hLtL)] using h
  have hPR : prefixValue rs k < (2 ^ 64) ^ k := by
    have h := naturalLimbsValue_lt_pow (rs.take k)
    simpa [prefixValue, List.length_take, Nat.min_eq_left (Nat.le_of_lt hLtR)] using h
  rw [prefixValue_succ hL, prefixValue_succ hR]
  by_cases hEq : lu = ru
  · subst hEq
    simp only [↓reduceIte, cmpCode]
    have h1 : (prefixValue ls k + (2 ^ 64) ^ k * lu.toNat =
        prefixValue rs k + (2 ^ 64) ^ k * lu.toNat) ↔
        (prefixValue ls k = prefixValue rs k) := by omega
    have h2 : (prefixValue ls k + (2 ^ 64) ^ k * lu.toNat <
        prefixValue rs k + (2 ^ 64) ^ k * lu.toNat) ↔
        (prefixValue ls k < prefixValue rs k) := by omega
    by_cases hE : prefixValue ls k = prefixValue rs k
    · rw [ifTrue hE, ifTrue (h1.mpr hE)]
    · by_cases hL : prefixValue ls k < prefixValue rs k
      · rw [ifFalse hE, ifTrue hL, ifFalse (mt h1.mp hE), ifTrue (h2.mpr hL)]
      · rw [ifFalse hE, ifFalse hL, ifFalse (mt h1.mp hE), ifFalse (mt h2.mp hL)]
  · simp only [hEq, ↓reduceIte, cmpCode]
    have hPowPos : 0 < (2 ^ 64) ^ k := Nat.pow_pos (by decide)
    by_cases hLt : lu.toNat < ru.toNat
    · have hMul : (2 ^ 64) ^ k * (lu.toNat + 1) ≤ (2 ^ 64) ^ k * ru.toNat :=
        Nat.mul_le_mul_left _ hLt
      have hLess : prefixValue ls k + (2 ^ 64) ^ k * lu.toNat <
          prefixValue rs k + (2 ^ 64) ^ k * ru.toNat := by
        calc prefixValue ls k + (2 ^ 64) ^ k * lu.toNat
            < (2 ^ 64) ^ k + (2 ^ 64) ^ k * lu.toNat := Nat.add_lt_add_right hPL _
          _ = (2 ^ 64) ^ k * (lu.toNat + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ (2 ^ 64) ^ k * ru.toNat := hMul
          _ ≤ prefixValue rs k + (2 ^ 64) ^ k * ru.toNat := Nat.le_add_left _ _
      have hNe : prefixValue ls k + (2 ^ 64) ^ k * lu.toNat ≠
          prefixValue rs k + (2 ^ 64) ^ k * ru.toNat := Nat.ne_of_lt hLess
      rw [ifTrue hLt, ifFalse hNe, ifTrue hLess]
    · have hGt : ru.toNat < lu.toNat := by
        have hNeN : lu.toNat ≠ ru.toNat := fun h => hEq (UInt64.toNat_inj.mp h)
        omega
      have hMul : (2 ^ 64) ^ k * (ru.toNat + 1) ≤ (2 ^ 64) ^ k * lu.toNat :=
        Nat.mul_le_mul_left _ hGt
      have hGreater : prefixValue rs k + (2 ^ 64) ^ k * ru.toNat <
          prefixValue ls k + (2 ^ 64) ^ k * lu.toNat := by
        calc prefixValue rs k + (2 ^ 64) ^ k * ru.toNat
            < (2 ^ 64) ^ k + (2 ^ 64) ^ k * ru.toNat := Nat.add_lt_add_right hPR _
          _ = (2 ^ 64) ^ k * (ru.toNat + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
          _ ≤ (2 ^ 64) ^ k * lu.toNat := hMul
          _ ≤ prefixValue ls k + (2 ^ 64) ^ k * lu.toNat := Nat.le_add_left _ _
      have hNe : prefixValue ls k + (2 ^ 64) ^ k * lu.toNat ≠
          prefixValue rs k + (2 ^ 64) ^ k * ru.toNat := Nat.ne_of_gt hGreater
      have hNotLt : ¬ (prefixValue ls k + (2 ^ 64) ^ k * lu.toNat <
          prefixValue rs k + (2 ^ 64) ^ k * ru.toNat) := Nat.not_lt_of_gt hGreater
      rw [ifFalse hLt, ifFalse hNe, ifFalse hNotLt]

theorem cmpCode_prefix_zero (ls rs : List UInt64) :
    cmpCode (prefixValue ls 0) (prefixValue rs 0) = 0 := by
  simp [prefixValue, naturalLimbsValue, cmpCode]

/-! ### 1b. Immediate `Nat` and `Int` word arithmetic -/

theorem immediate_word_odd (p : Nat) (h : p ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    1 &&& UInt32.ofNat (Word32.encodeImmediate p h).value = 1 := by
  have hVal : (Word32.encodeImmediate p h).value = p * 2 + 1 := rfl
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have hLt : p * 2 + 1 < UInt32.size := by omega
  rw [hVal]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hLt]
  change 1 &&& (p * 2 + 1) = 1
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod (p * 2 + 1) 1]
  omega

theorem immediate_word_shr1 (p : Nat) (h : p ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    UInt32.ofNat (Word32.encodeImmediate p h).value >>> 1 = UInt32.ofNat p := by
  have hVal : (Word32.encodeImmediate p h).value = p * 2 + 1 := rfl
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have hLt : p * 2 + 1 < UInt32.size := by omega
  have hPLt : p < UInt32.size := by omega
  rw [hVal]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat_of_lt' hLt, UInt32.toNat_ofNat_of_lt' hPLt]
  change (p * 2 + 1) >>> (1 % 32) = p
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (1 % 32) = 2 from rfl]
  omega

theorem immediate_nat_limbs (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    naturalLimbs n = [UInt64.ofNat n] := by
  unfold naturalLimbs
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  have h64 : UInt64.size = 2 ^ 64 := rfl
  have hLt : n < UInt64.size := by omega
  simp [hLt]

theorem immediate_int_limbs (i : Int) (small : WordSize.bits32.isSmallInt i = true) :
    naturalLimbs (integerMagnitude i) = [UInt64.ofNat (integerMagnitude i)] := by
  have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true small
  have h64 : UInt64.size = 2 ^ 64 := rfl
  have hMagLt : integerMagnitude i < UInt64.size := by
    cases i with
    | ofNat n => rw [Int.ofNat_eq_natCast] at hRange; simp [integerMagnitude]; omega
    | negSucc n => rw [Int.negSucc_eq] at hRange; simp [integerMagnitude]; omega
  unfold naturalLimbs
  simp [hMagLt]

theorem immediate_int_sign (i : Int) (small : WordSize.bits32.isSmallInt i = true) :
    let w := UInt32.ofNat (Word32.encodeImmediate
      (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)).value
    w >>> 31 = integerSign i := by
  intro w
  have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true small
  have hBnd := smallInt_bound i
  have hMax : WordSize.bits32.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have hVal : (Word32.encodeImmediate
      (WordSize.bits32.encodeSmallIntPayload i) hBnd).value =
      WordSize.bits32.encodeSmallIntPayload i * 2 + 1 := rfl
  have hLt : WordSize.bits32.encodeSmallIntPayload i * 2 + 1 < UInt32.size := by omega
  have hW : w.toNat = WordSize.bits32.encodeSmallIntPayload i * 2 + 1 := by
    simp only [w, hVal]
    exact UInt32.toNat_ofNat_of_lt' hLt
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, hW]
  change (WordSize.bits32.encodeSmallIntPayload i * 2 + 1) >>> (31 % 32) = (integerSign i).toNat
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (31 % 32) = 2 ^ 31 from rfl]
  cases i with
  | ofNat n =>
    have hn : n < 2 ^ 30 := by rw [Int.ofNat_eq_natCast] at hRange; omega
    have hEnc : WordSize.bits32.encodeSmallIntPayload (Int.ofNat n) = n := by
      simp only [WordSize.encodeSmallIntPayload]
      change ((n : Int) % (2 ^ 31 : Int)).toNat = n
      omega
    rw [hEnc]; simp [integerSign]; omega
  | negSucc n =>
    have hn : n < 2 ^ 30 := by rw [Int.negSucc_eq] at hRange; omega
    have hEnc : WordSize.bits32.encodeSmallIntPayload (Int.negSucc n) = 2 ^ 31 - (n + 1) := by
      simp only [WordSize.encodeSmallIntPayload]
      rw [Int.negSucc_eq]
      omega
    rw [hEnc]; simp [integerSign]; omega

theorem immediate_int_magnitude (i : Int) (small : WordSize.bits32.isSmallInt i = true) :
    let w := UInt32.ofNat (Word32.encodeImmediate
      (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)).value
    (if w < 2147483648 then w >>> 1 else (1 - w) >>> 1) =
      UInt32.ofNat (integerMagnitude i) := by
  intro w
  have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true small
  have hBnd := smallInt_bound i
  have hMax : WordSize.bits32.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have hVal : (Word32.encodeImmediate
      (WordSize.bits32.encodeSmallIntPayload i) hBnd).value =
      WordSize.bits32.encodeSmallIntPayload i * 2 + 1 := rfl
  have hLt : WordSize.bits32.encodeSmallIntPayload i * 2 + 1 < UInt32.size := by omega
  have hW : w.toNat = WordSize.bits32.encodeSmallIntPayload i * 2 + 1 := by
    simp only [w, hVal]
    exact UInt32.toNat_ofNat_of_lt' hLt
  cases i with
  | ofNat n =>
    have hn : n < 2 ^ 30 := by rw [Int.ofNat_eq_natCast] at hRange; omega
    have hEnc : WordSize.bits32.encodeSmallIntPayload (Int.ofNat n) = n := by
      simp only [WordSize.encodeSmallIntPayload]
      change ((n : Int) % (2 ^ 31 : Int)).toNat = n
      omega
    have hWLt : w < 2147483648 := by
      rw [UInt32.lt_iff_toNat_lt, hW, hEnc]; change n * 2 + 1 < 2147483648; omega
    rw [ifTrue hWLt]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, hW, hEnc]
    change (n * 2 + 1) >>> (1 % 32) = (UInt32.ofNat n).toNat
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (1 % 32) = 2 from rfl,
      UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
  | negSucc n =>
    have hn : n < 2 ^ 30 := by rw [Int.negSucc_eq] at hRange; omega
    have hEnc : WordSize.bits32.encodeSmallIntPayload (Int.negSucc n) = 2 ^ 31 - (n + 1) := by
      simp only [WordSize.encodeSmallIntPayload]
      rw [Int.negSucc_eq]
      omega
    have hWGe : ¬ w < 2147483648 := by
      rw [UInt32.lt_iff_toNat_lt, hW, hEnc]; change ¬ ((2 ^ 31 - (n + 1)) * 2 + 1 < 2147483648); omega
    rw [ifFalse hWGe]
    have hSub : (1 - w).toNat = 2 * (n + 1) := by
      rw [UInt32.toNat_sub, hW, hEnc]
      change (2 ^ 32 - ((2 ^ 31 - (n + 1)) * 2 + 1) + 1) % 2 ^ 32 = 2 * (n + 1)
      omega
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, hSub]
    change (2 * (n + 1)) >>> (1 % 32) = (UInt32.ofNat (n + 1)).toNat
    rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (1 % 32) = 2 from rfl,
      UInt32.toNat_ofNat_of_lt' (by omega)]
    omega
theorem IntegerValidatorAdmission.headerOwned {s : MemoryState} {addr : Word32}
    {i : Int} {hdr : Header} (adm : IntegerValidatorAdmission s addr i hdr) :
    addr.value + headerBytes ≤ s.heapCursor := by
  have h := adm.extent; rw [adm.allocationBytes] at h; omega

theorem IntegerValidatorAdmission.topLimb {s : MemoryState} {addr : Word32}
    {i : Int} {hdr : Header} (adm : IntegerValidatorAdmission s addr i hdr) :
    ∃ limb,
      (naturalLimbs (integerMagnitude i))[hdr.aux1.toNat - 1]? = some limb ∧
      limb ≠ 0 ∧
      s.memory.readUInt64
        (addr.value + headerBytes + naturalLimbBytes * (hdr.aux1.toNat - 1)) = .ok limb := by
  have hNe := naturalLimbs_ne_nil (integerMagnitude i)
  let limb := (naturalLimbs (integerMagnitude i)).getLast hNe
  have hLastEq : (naturalLimbs (integerMagnitude i)).getLast? = some limb :=
    List.getLast?_eq_some_getLast hNe
  have hAtLast : (naturalLimbs (integerMagnitude i))[(naturalLimbs (integerMagnitude i)).length - 1]? =
      some limb := by
    rw [← List.getLast?_eq_getElem?]; exact hLastEq
  have hPos : 0 < integerMagnitude i := by
    have hBig := adm.heapBacked
    unfold WordSize.isSmallInt at hBig
    have hMin : WordSize.bits32.smallIntMin = -(2 ^ 30 : Int) := rfl
    have hMax : WordSize.bits32.smallIntMax = (2 ^ 30 : Int) - 1 := rfl
    rw [hMin, hMax] at hBig
    cases i with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast] at hBig
      simp only [decide_eq_false_iff_not] at hBig
      simp [integerMagnitude]; omega
    | negSucc n => simp [integerMagnitude]
  have hNz : limb ≠ 0 :=
    naturalLimbs_getLast_ne_zero (integerMagnitude i) hPos limb hLastEq
  have hRd := adm.limbAt ((naturalLimbs (integerMagnitude i)).length - 1) limb hAtLast
  refine ⟨limb, ?_, hNz, ?_⟩ <;> rw [adm.limbCount] <;> assumption

theorem IntegerValidatorAdmission.oneLimb_exceeds_smallInt {s : MemoryState} {addr : Word32}
    {i : Int} {hdr : Header} (adm : IntegerValidatorAdmission s addr i hdr)
    (one : hdr.aux1.toNat = 1) :
    ∃ limb, naturalLimbs (integerMagnitude i) = [limb] ∧
      (limbHigh limb = 0 → ¬ limbLow limb < 1073741824 + integerSign i) := by
  have hLen1 : (naturalLimbs (integerMagnitude i)).length = 1 := by
    rw [← adm.limbCount]; exact one
  obtain ⟨limb, hEq⟩ := List.length_eq_one_iff.mp hLen1
  refine ⟨limb, hEq, ?_⟩
  intro hHigh0 hLowLt
  have hVal : integerMagnitude i = limb.toNat := by
    have hv := naturalLimbs_value (integerMagnitude i)
    rw [hEq] at hv
    simpa [naturalLimbsValue] using hv.symm
  have hDecomp := limb_toNat_decomp limb
  rw [hHigh0] at hDecomp
  simp only [UInt32.toNat_zero, Nat.zero_mul, Nat.zero_add] at hDecomp
  have hLowNat : (limbLow limb).toNat < 1073741824 + (integerSign i).toNat := by
    have hSignLt := integerSign_lt_two i
    have hSum : (1073741824 + integerSign i).toNat = 1073741824 + (integerSign i).toNat := by
      rw [UInt32.toNat_add]
      have hS : (integerSign i).toNat < 2 := by simpa [UInt32.lt_iff_toNat_lt] using hSignLt
      change (1073741824 + (integerSign i).toNat) % 2 ^ 32 = 1073741824 + (integerSign i).toNat
      omega
    rw [UInt32.lt_iff_toNat_lt, hSum] at hLowLt
    exact hLowLt
  have hBig := adm.heapBacked
  unfold WordSize.isSmallInt at hBig
  have hMin : WordSize.bits32.smallIntMin = -(2 ^ 30 : Int) := rfl
  have hMax : WordSize.bits32.smallIntMax = (2 ^ 30 : Int) - 1 := rfl
  rw [hMin, hMax] at hBig
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hBig
    simp only [decide_eq_false_iff_not] at hBig
    simp [integerMagnitude, integerSign] at hVal hLowNat
    omega
  | negSucc n =>
    rw [Int.negSucc_eq] at hBig
    simp only [decide_eq_false_iff_not] at hBig
    simp [integerMagnitude, integerSign] at hVal hLowNat
    omega

theorem pages_pos_of_frontier {s : MemoryState} {mem : Wasm.Mem}
    (memRel : ResidentMemoryRel s mem) (hFront : s.FrontierInvariant) (hPos : 0 < s.heapCursor) :
    0 < mem.pages := by
  have h2 : s.heapCursor ≤ s.memory.size := hFront.cursorInBounds
  have h3 : s.memory.size = mem.pages * wasmPageBytes := memRel.size_eq
  have hPage : wasmPageBytes = 65536 := rfl
  rw [hPage] at h3
  omega

private theorem u64_pack_toNat (lo hi : UInt32) :
    (lo.toUInt64 + hi.toUInt64 * 4294967296).toNat = lo.toNat + hi.toNat * 2 ^ 32 := by
  have hLo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
  have hHi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64]
  change (lo.toNat + (hi.toNat * 4294967296) % 2 ^ 64) % 2 ^ 64 = lo.toNat + hi.toNat * 2 ^ 32
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rfl

private theorem u64_pack_low (lo hi : UInt32) :
    limbLow (lo.toUInt64 + hi.toUInt64 * 4294967296) = lo := by
  unfold limbLow
  apply UInt32.toNat_inj.mp
  have hLo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
  rw [UInt64.toNat_toUInt32, u64_pack_toNat]
  omega

private theorem u64_pack_high (lo hi : UInt32) :
    limbHigh (lo.toUInt64 + hi.toUInt64 * 4294967296) = hi := by
  unfold limbHigh
  apply UInt32.toNat_inj.mp
  have hLo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
  have hHi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, u64_pack_toNat]
  change ((lo.toNat + hi.toNat * 2 ^ 32) >>> (32 % 64)) % 2 ^ 32 = hi.toNat
  rw [Nat.shiftRight_eq_div_pow]
  have hDiv : (lo.toNat + hi.toNat * 2 ^ 32) / 2 ^ 32 = hi.toNat := by omega
  rw [hDiv, Nat.mod_eq_of_lt hHi]

/-- Split a `readUInt64` into its two `readUInt32` halves (low at `+0`, high at `+4`). -/
theorem readUInt64_to_parts {mem : LinearMemory} {addr : Nat} {limb : UInt64}
    (h : mem.readUInt64 addr = .ok limb) :
    mem.readUInt32 addr = .ok (limbLow limb) ∧
    mem.readUInt32 (addr + 4) = .ok (limbHigh limb) ∧
    addr + 8 ≤ mem.size := by
  unfold LinearMemory.readUInt64 at h
  cases hLo : mem.readUInt32 addr with
  | error e => rw [hLo] at h; cases h
  | ok lo =>
    rw [hLo] at h
    cases hHi : mem.readUInt32 (addr + 4) with
    | error e => rw [hHi] at h; cases h
    | ok hi =>
      rw [hHi] at h
      simp only [Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst limb
      have hBnd : addr + 8 ≤ mem.size := by
        unfold LinearMemory.readUInt32 at hHi
        simp only [Bind.bind, Except.bind] at hHi
        cases h0 : mem.readByte (addr + 4) <;> rw [h0] at hHi
        · cases hHi
        cases h1 : mem.readByte (addr + 4 + 1) <;> rw [h1] at hHi
        · cases hHi
        cases h2 : mem.readByte (addr + 4 + 2) <;> rw [h2] at hHi
        · cases hHi
        cases h3 : mem.readByte (addr + 4 + 3) <;> rw [h3] at hHi
        · cases hHi
        unfold LinearMemory.readByte at h3
        split at h3
        · next hSome => have := (Array.getElem?_eq_some_iff.mp hSome).1; omega
        · cases h3
      exact ⟨by rw [u64_pack_low], by rw [u64_pack_high], hBnd⟩

/-! ## 2. Installed `ResidentBigNumeric` comparison & validation helpers -/

/-- Bundled installation of the 12 shared comparison/accessor helpers from
`ResidentBigNumeric` inside a closed Talos module `n` adapted from `sm`. -/
structure CompareCoreInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) where
  validateCommonIdx : Nat
  validateCommonFn : Wasm.Function
  validateCommonAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIdx
  validateCommonAdapted : FirTalos.function sm ResidentBigNumeric.validateCommonFunction = .ok validateCommonFn
  validateCommonNotImport : n.imports[validateCommonIdx]? = none
  validateCommonInstalled : n.funcs[validateCommonIdx - n.imports.length]? = some validateCommonFn

  naturalCountIdx : Nat
  naturalCountFn : Wasm.Function
  naturalCountAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some naturalCountIdx
  naturalCountAdapted : FirTalos.function sm ResidentBigNumeric.naturalCountFunction = .ok naturalCountFn
  naturalCountNotImport : n.imports[naturalCountIdx]? = none
  naturalCountInstalled : n.funcs[naturalCountIdx - n.imports.length]? = some naturalCountFn

  naturalLowIdx : Nat
  naturalLowFn : Wasm.Function
  naturalLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIdx
  naturalLowAdapted : FirTalos.function sm ResidentBigNumeric.naturalLowFunction = .ok naturalLowFn
  naturalLowNotImport : n.imports[naturalLowIdx]? = none
  naturalLowInstalled : n.funcs[naturalLowIdx - n.imports.length]? = some naturalLowFn

  naturalHighIdx : Nat
  naturalHighFn : Wasm.Function
  naturalHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIdx
  naturalHighAdapted : FirTalos.function sm ResidentBigNumeric.naturalHighFunction = .ok naturalHighFn
  naturalHighNotImport : n.imports[naturalHighIdx]? = none
  naturalHighInstalled : n.funcs[naturalHighIdx - n.imports.length]? = some naturalHighFn

  integerCountIdx : Nat
  integerCountFn : Wasm.Function
  integerCountAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCountName) = some integerCountIdx
  integerCountAdapted : FirTalos.function sm ResidentBigNumeric.integerCountFunction = .ok integerCountFn
  integerCountNotImport : n.imports[integerCountIdx]? = none
  integerCountInstalled : n.funcs[integerCountIdx - n.imports.length]? = some integerCountFn

  integerLowIdx : Nat
  integerLowFn : Wasm.Function
  integerLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerLowName) = some integerLowIdx
  integerLowAdapted : FirTalos.function sm ResidentBigNumeric.integerLowFunction = .ok integerLowFn
  integerLowNotImport : n.imports[integerLowIdx]? = none
  integerLowInstalled : n.funcs[integerLowIdx - n.imports.length]? = some integerLowFn

  integerHighIdx : Nat
  integerHighFn : Wasm.Function
  integerHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerHighName) = some integerHighIdx
  integerHighAdapted : FirTalos.function sm ResidentBigNumeric.integerHighFunction = .ok integerHighFn
  integerHighNotImport : n.imports[integerHighIdx]? = none
  integerHighInstalled : n.funcs[integerHighIdx - n.imports.length]? = some integerHighFn

  magnitudeCountIdx : Nat
  magnitudeCountFn : Wasm.Function
  magnitudeCountAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magnitudeCountIdx
  magnitudeCountAdapted : FirTalos.function sm ResidentBigNumeric.magnitudeCountFunction = .ok magnitudeCountFn
  magnitudeCountNotImport : n.imports[magnitudeCountIdx]? = none
  magnitudeCountInstalled : n.funcs[magnitudeCountIdx - n.imports.length]? = some magnitudeCountFn

  magnitudeLowIdx : Nat
  magnitudeLowFn : Wasm.Function
  magnitudeLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magnitudeLowIdx
  magnitudeLowAdapted : FirTalos.function sm ResidentBigNumeric.magnitudeLowFunction = .ok magnitudeLowFn
  magnitudeLowNotImport : n.imports[magnitudeLowIdx]? = none
  magnitudeLowInstalled : n.funcs[magnitudeLowIdx - n.imports.length]? = some magnitudeLowFn

  magnitudeHighIdx : Nat
  magnitudeHighFn : Wasm.Function
  magnitudeHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magnitudeHighIdx
  magnitudeHighAdapted : FirTalos.function sm ResidentBigNumeric.magnitudeHighFunction = .ok magnitudeHighFn
  magnitudeHighNotImport : n.imports[magnitudeHighIdx]? = none
  magnitudeHighInstalled : n.funcs[magnitudeHighIdx - n.imports.length]? = some magnitudeHighFn

  compareAtIdx : Nat
  compareAtFn : Wasm.Function
  compareAtAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareAtName) = some compareAtIdx
  compareAtAdapted : FirTalos.function sm ResidentBigNumeric.compareAtFunction = .ok compareAtFn
  compareAtNotImport : n.imports[compareAtIdx]? = none
  compareAtInstalled : n.funcs[compareAtIdx - n.imports.length]? = some compareAtFn

  compareIdx : Nat
  compareFn : Wasm.Function
  compareAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareName) = some compareIdx
  compareAdapted : FirTalos.function sm ResidentBigNumeric.compareFunction = .ok compareFn
  compareNotImport : n.imports[compareIdx]? = none
  compareInstalled : n.funcs[compareIdx - n.imports.length]? = some compareFn

/-- Exact 13-helper transitive closure required by `natDecEq`/`natDecLt`/`natDecLe`
(survives dead-code pruning even when `Int.dec*` is absent). -/
structure NatDecisionCoreInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module)
    extends CompareCoreInstalled sm n where
  validateNaturalIdx : Nat
  validateNaturalFn : Wasm.Function
  validateNaturalAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some validateNaturalIdx
  validateNaturalAdapted : FirTalos.function sm ResidentBigNumeric.validateNaturalFunction = .ok validateNaturalFn
  validateNaturalNotImport : n.imports[validateNaturalIdx]? = none
  validateNaturalInstalled : n.funcs[validateNaturalIdx - n.imports.length]? = some validateNaturalFn

/-- Exact 14-helper transitive closure required by `intDecEq`/`intDecLt`/`intDecLe`
(survives dead-code pruning even when `Nat.dec*` is absent). -/
structure IntDecisionCoreInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module)
    extends CompareCoreInstalled sm n where
  integerSignIdx : Nat
  integerSignFn : Wasm.Function
  integerSignAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerSignName) = some integerSignIdx
  integerSignAdapted : FirTalos.function sm ResidentBigNumeric.integerSignFunction = .ok integerSignFn
  integerSignNotImport : n.imports[integerSignIdx]? = none
  integerSignInstalled : n.funcs[integerSignIdx - n.imports.length]? = some integerSignFn

  validateIntegerIdx : Nat
  validateIntegerFn : Wasm.Function
  validateIntegerAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateIntegerName) = some validateIntegerIdx
  validateIntegerAdapted : FirTalos.function sm ResidentBigNumeric.validateIntegerFunction = .ok validateIntegerFn
  validateIntegerNotImport : n.imports[validateIntegerIdx]? = none
  validateIntegerInstalled : n.funcs[validateIntegerIdx - n.imports.length]? = some validateIntegerFn

/-- Bundled installation of all 15 internal comparison/validation/accessor helpers
from `ResidentBigNumeric` inside a closed Talos module `n` adapted from `sm`. -/
structure DecisionCoreInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module)
    extends NatDecisionCoreInstalled sm n where
  integerSignIdx : Nat
  integerSignFn : Wasm.Function
  integerSignAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerSignName) = some integerSignIdx
  integerSignAdapted : FirTalos.function sm ResidentBigNumeric.integerSignFunction = .ok integerSignFn
  integerSignNotImport : n.imports[integerSignIdx]? = none
  integerSignInstalled : n.funcs[integerSignIdx - n.imports.length]? = some integerSignFn

  validateIntegerIdx : Nat
  validateIntegerFn : Wasm.Function
  validateIntegerAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateIntegerName) = some validateIntegerIdx
  validateIntegerAdapted : FirTalos.function sm ResidentBigNumeric.validateIntegerFunction = .ok validateIntegerFn
  validateIntegerNotImport : n.imports[validateIntegerIdx]? = none
  validateIntegerInstalled : n.funcs[validateIntegerIdx - n.imports.length]? = some validateIntegerFn

def DecisionCoreInstalled.toIntDecisionCoreInstalled {sm : Fir.Wasm.Module} {n : Wasm.Module}
    (core : DecisionCoreInstalled sm n) : IntDecisionCoreInstalled sm n where
  toCompareCoreInstalled := core.toCompareCoreInstalled
  integerSignIdx := core.integerSignIdx
  integerSignFn := core.integerSignFn
  integerSignAt := core.integerSignAt
  integerSignAdapted := core.integerSignAdapted
  integerSignNotImport := core.integerSignNotImport
  integerSignInstalled := core.integerSignInstalled
  validateIntegerIdx := core.validateIntegerIdx
  validateIntegerFn := core.validateIntegerFn
  validateIntegerAt := core.validateIntegerAt
  validateIntegerAdapted := core.validateIntegerAdapted
  validateIntegerNotImport := core.validateIntegerNotImport
  validateIntegerInstalled := core.validateIntegerInstalled

/-! ### 2a. `validateNatural` (unified immediate + heap) -/

theorem terminatesWith_validateNatural_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatDecisionCoreInstalled sm n) {store : Wasm.Store host}
    {word : UInt32} {tail : List Value} (odd : 1 &&& word = 1) :
    TerminatesWith env n core.validateNaturalIdx store (.i32 word :: tail)
      (fun final values => final = store ∧ values = tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.validateNaturalAdapted
  have hBody := ResidentBigNumeric.adaptedValidateNaturalFunction_body
    core.validateNaturalAdapted core.validateCommonAt core.naturalLowAt core.naturalHighAt
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    core.validateNaturalNotImport core.validateNaturalInstalled
  rw [hBody]
  have hParams : core.validateNaturalFn.params.length = 1 := by
    rw [paramsEq, ResidentBigNumeric.validateNaturalFunction_params]; rfl
  have hLocals : core.validateNaturalFn.locals.map Wasm.ValueType.zero = [.i32 0] := by
    rw [localsEq, ResidentBigNumeric.validateNaturalFunction_locals]; rfl
  have hResults : core.validateNaturalFn.results.length = 0 := by
    rw [resultsEq, ResidentBigNumeric.validateNaturalFunction_results]; rfl
  simp only [Wasm.Function.numParams, hParams, Wasm.Function.toLocals, hLocals,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [ResidentBigNumeric.validateNaturalProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [odd, ifTrue (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hParams, hResults, List.take_zero, List.nil_append,
    List.drop_succ_cons, List.drop_zero, and_self]

theorem terminatesWith_validateNatural
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatDecisionCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {v : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : NatWordRel s word v) :
    TerminatesWith env n core.validateNaturalIdx store (.i32 word :: tail)
      (fun final values => final = store ∧ values = tail) := by
  cases rel with
  | immediate v h =>
    exact terminatesWith_validateNatural_immediate core (immediate_word_odd v h)
  | heap addr v hdr adm =>
    simpa using ResidentBigNumeric.terminatesWith_validateNatural_of_naturalAdmission
      core.validateNaturalAdapted core.validateCommonAt core.naturalLowAt core.naturalHighAt
      core.validateNaturalNotImport core.validateNaturalInstalled
      core.validateCommonAdapted core.validateCommonNotImport core.validateCommonInstalled
      core.naturalLowAdapted core.naturalLowNotImport core.naturalLowInstalled
      core.naturalHighAdapted core.naturalHighNotImport core.naturalHighInstalled
      memRel adm

/-! ### 2b. `naturalCount`, `naturalLow`, `naturalHigh` (unified immediate + heap) -/

theorem terminatesWith_naturalCount
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {v : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : NatWordRel s word v) :
    TerminatesWith env n core.naturalCountIdx store (.i32 word :: tail)
      (fun final values =>
        final = store ∧ values = .i32 (UInt32.ofNat (naturalLimbs v).length) :: tail) := by
  cases rel with
  | immediate v h =>
    have hLen : (naturalLimbs v).length = 1 := by rw [immediate_nat_limbs v h]; rfl
    rw [hLen]
    simpa using ResidentBigNumeric.terminatesWith_naturalCountImmediate_of_adapted
      (env := env) (tail := tail)
      core.naturalCountAdapted core.naturalCountNotImport core.naturalCountInstalled
      (immediate_word_odd v h)
  | heap addr v hdr adm =>
    have hRun := ResidentBigNumeric.terminatesWith_naturalCount_of_liveHeader
      (env := env) (tail := tail)
      core.naturalCountAdapted core.naturalCountNotImport core.naturalCountInstalled
      memRel adm.headerRead
    have hAux : hdr.aux1 = UInt32.ofNat (naturalLimbs v).length := by
      apply UInt32.toNat_inj.mp
      rw [adm.limbCount]
      have hLt : (naturalLimbs v).length < UInt32.size := by
        rw [← adm.limbCount]; exact hdr.aux1.toBitVec.isLt
      exact (UInt32.toNat_ofNat_of_lt' hLt).symm
    simpa [hAux] using hRun

theorem terminatesWith_naturalLimb_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {store : Wasm.Store host}
    {v : Nat} (hv : v ≤ Fir.LeanIR.Impure.maxTaggedPayload)
    {part : ResidentBigNumeric.NaturalLimbPart} {idx : UInt32} {tail : List Value}
    (hIdx : idx = 0) :
    TerminatesWith env n
      (match part with | .low => core.naturalLowIdx | .high => core.naturalHighIdx) store
      (.i32 idx :: .i32 (UInt32.ofNat (Word32.encodeImmediate v hv).value) :: tail)
      (fun final values =>
        final = store ∧
          values = .i32 (match part with | .low => UInt32.ofNat v | .high => 0) :: tail) := by
  subst hIdx
  let word := UInt32.ofNat (Word32.encodeImmediate v hv).value
  have hOdd : 1 &&& word = 1 := immediate_word_odd v hv
  have hShr : word >>> 1 = UInt32.ofNat v := immediate_word_shr1 v hv
  cases part with
  | low =>
    dsimp only
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature core.naturalLowAdapted
    have hBody := ResidentBigNumeric.adaptedSourceFunction_body (part := .low) core.naturalLowAdapted
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at
      core.naturalLowNotImport core.naturalLowInstalled
    rw [hBody]
    have hP : core.naturalLowFn.params.length = 2 := by rw [paramsEq]; rfl
    have hL : core.naturalLowFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
    have hR : core.naturalLowFn.results.length = 1 := by rw [resultsEq]; rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    simp only [ResidentBigNumeric.naturalLimbProgram, ResidentBigNumeric.immediateLimbProgram,
      List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,Nat.zero_lt_succ, ite_true,
      List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rw [hOdd, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
      Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
    rw [show (1 % 32 : UInt32) = 1 from rfl, hShr]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | high =>
    dsimp only
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature core.naturalHighAdapted
    have hBody := ResidentBigNumeric.adaptedSourceFunction_body (part := .high) core.naturalHighAdapted
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at
      core.naturalHighNotImport core.naturalHighInstalled
    rw [hBody]
    have hP : core.naturalHighFn.params.length = 2 := by rw [paramsEq]; rfl
    have hL : core.naturalHighFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
    have hR : core.naturalHighFn.results.length = 1 := by rw [resultsEq]; rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    simp only [ResidentBigNumeric.naturalLimbProgram, ResidentBigNumeric.immediateLimbProgram,
      List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,Nat.zero_lt_succ, ite_true,
      List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rw [hOdd, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

theorem terminatesWith_naturalLimb
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {v : Nat} {idx : UInt32} {limb : UInt64}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : NatWordRel s word v)
    (hAt : (naturalLimbs v)[idx.toNat]? = some limb) :
    TerminatesWith env n
      (match part with | .low => core.naturalLowIdx | .high => core.naturalHighIdx) store
      (.i32 idx :: .i32 word :: tail)
      (fun final values =>
        final = store ∧
          values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
  cases rel with
  | immediate v hv =>
    rw [immediate_nat_limbs v hv] at hAt
    cases hIdxN : idx.toNat with
    | succ k => simp [hIdxN] at hAt
    | zero =>
      simp only [hIdxN, List.getElem?_cons_zero, Option.some.injEq] at hAt
      subst limb
      have hIdx0 : idx = 0 := UInt32.toNat_inj.mp hIdxN
      have hVlt32 : v < UInt32.size := by
        unfold Fir.LeanIR.Impure.maxTaggedPayload at hv; simp [UInt32.size]; omega
      have hVlt64 : v < UInt64.size := by
        unfold Fir.LeanIR.Impure.maxTaggedPayload at hv; simp [UInt64.size]; omega
      have hLowEq : limbLow (UInt64.ofNat v) = UInt32.ofNat v := by
        unfold limbLow; apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hVlt64,
          UInt32.toNat_ofNat_of_lt' hVlt32, Nat.mod_eq_of_lt hVlt32]
      have hHighEq : limbHigh (UInt64.ofNat v) = 0 := by
        unfold limbHigh; apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hVlt64]
        change ((v >>> (32 % 64)) % 2 ^ 32) = 0
        rw [Nat.shiftRight_eq_div_pow]
        have h32 : UInt32.size = 2 ^ 32 := rfl
        have : v < 2 ^ 32 := h32 ▸ hVlt32
        have hDiv : v / 2 ^ 32 = 0 := Nat.div_eq_of_lt this
        rw [hDiv]
      cases part with
      | low => simpa [hLowEq] using terminatesWith_naturalLimb_immediate core hv (part := .low) hIdx0
      | high => simpa [hHighEq] using terminatesWith_naturalLimb_immediate core hv (part := .high) hIdx0
  | heap addr v hdr adm =>
    have hRd64 := adm.limbAt idx.toNat limb hAt
    have ⟨hRdLo, hRdHi, hBnd⟩ := readUInt64_to_parts hRd64
    have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead).1
    have hLimbB : naturalLimbBytes = 8 := rfl
    rw [hLimbB] at hBnd
    cases part with
    | low =>
      dsimp only
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .low) core.naturalLowAdapted core.naturalLowNotImport core.naturalLowInstalled
        memRel hHeap
        (by change addr.value + headerBytes + 8 * idx.toNat + 0 + 4 ≤ s.memory.size; omega)
        (by simpa [ResidentBigNumeric.byteOffset, hLimbB] using hRdLo)
    | high =>
      dsimp only
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .high) core.naturalHighAdapted core.naturalHighNotImport core.naturalHighInstalled
        memRel hHeap
        (by change addr.value + headerBytes + 8 * idx.toNat + 4 + 4 ≤ s.memory.size; omega)
        (by simpa [ResidentBigNumeric.byteOffset, hLimbB] using hRdHi)

/-! ### 2c. `integerCount`, `integerSign`, `integerLow`, `integerHigh`, `validateInteger` -/

private def integerCountProgram : Wasm.Program := [
  .localGet 0, .const 1, .and,
  .iff 0 0
    [.const 1, .ret]
    [.localGet 0, .load32 (UInt32.ofNat headerAux1Offset), .ret]]

private theorem instructions_integerCount {sm : Fir.Wasm.Module} :
    FirTalos.instructions sm ResidentBigNumeric.integerCountFunction []
      ResidentBigNumeric.integerCountFunction.body = .ok integerCountProgram := by
  have hVal : FirTalos.findFVar? [(valueParam, AbiKind.tobject)] valueParam = some 0 := by simp [FirTalos.findFVar?]
  simp [ResidentBigNumeric.integerCountFunction, load32, u32, integerCountProgram,
    FirTalos.instructions, FirTalos.instruction, hVal, Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_integerCount
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {i : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : IntWordRel s word i) :
    TerminatesWith env n core.integerCountIdx store (.i32 word :: tail)
      (fun final values =>
        final = store ∧
          values = .i32 (UInt32.ofNat (naturalLimbs (integerMagnitude i)).length) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.integerCountAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact
    core.integerCountAdapted instructions_integerCount
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    core.integerCountNotImport core.integerCountInstalled
  rw [hBody]
  have hP : core.integerCountFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : core.integerCountFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : core.integerCountFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [integerCountProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases rel with
  | immediate i small =>
    have hLen : (naturalLimbs (integerMagnitude i)).length = 1 := by
      rw [immediate_int_limbs i small]; rfl
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd _ (smallInt_bound i), ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons, hLen]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr i hdr adm =>
    obtain ⟨hHeap, _, _, hMin, _, hExt⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
    have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
      ResidentBigNumeric.heapWord_selected addr hHeap
    obtain ⟨hBnd, hRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel
      (by omega) (by decide) adm.rawHeader.readAux1
    have hAux : hdr.aux1 = UInt32.ofNat (naturalLimbs (integerMagnitude i)).length := by
      apply UInt32.toNat_inj.mp
      rw [adm.limbCount]
      exact (UInt32.toNat_ofNat_of_lt' (by rw [← adm.limbCount]; exact hdr.aux1.toBitVec.isLt)).symm
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ifFalse (by simpa [wasmPageBytes] using hBnd), hRd, hAux]
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

private def integerSignProgram : Wasm.Program := [
  .localGet 0, .const 1, .and,
  .iff 0 0
    [.localGet 0, .const 31, .shrU, .ret]
    [.localGet 0, .load32 (UInt32.ofNat headerAux2Offset), .ret]]

private theorem instructions_integerSign {sm : Fir.Wasm.Module} :
    FirTalos.instructions sm ResidentBigNumeric.integerSignFunction []
      ResidentBigNumeric.integerSignFunction.body = .ok integerSignProgram := by
  have hVal : FirTalos.findFVar? [(valueParam, AbiKind.tobject)] valueParam = some 0 := by simp [FirTalos.findFVar?]
  simp [ResidentBigNumeric.integerSignFunction, ResidentNumeric.immediateIntegerSign, load32, u32,
    integerSignProgram, FirTalos.instructions, FirTalos.instruction, hVal,
    Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_integerSign
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntDecisionCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {i : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : IntWordRel s word i) :
    TerminatesWith env n core.integerSignIdx store (.i32 word :: tail)
      (fun final values => final = store ∧ values = .i32 (integerSign i) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.integerSignAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact
    core.integerSignAdapted instructions_integerSign
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    core.integerSignNotImport core.integerSignInstalled
  rw [hBody]
  have hP : core.integerSignFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : core.integerSignFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : core.integerSignFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [integerSignProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases rel with
  | immediate i small =>
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd _ (smallInt_bound i), ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
    rw [show (31 % 32 : UInt32) = 31 from rfl, immediate_int_sign i small]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr i hdr adm =>
    obtain ⟨hHeap, _, _, hMin, _, hExt⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
    have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
      ResidentBigNumeric.heapWord_selected addr hHeap
    obtain ⟨hBnd, hRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel
      (by omega) (by decide) adm.rawHeader.readAux2
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ifFalse (by simpa [wasmPageBytes] using hBnd), hRd, adm.sign]
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

private def integerImmediateLimbProgram : ResidentBigNumeric.NaturalLimbPart → Wasm.Program
  | .low => [
      .localGet 0, .const 2147483648, .ltU,
      .iff 0 0
        [.localGet 0, .const 1, .shrU, .ret]
        [.const 1, .localGet 0, .sub, .const 1, .shrU, .ret]]
  | .high => [.const 0, .ret]

private def integerLimbProgram (part : ResidentBigNumeric.NaturalLimbPart) : Wasm.Program := [
  .localGet 0, .const 1, .and,
  .iff 0 0
    [.localGet 1, .const 0, .eq,
      .iff 0 0 (integerImmediateLimbProgram part) [.const 0, .ret]]
    (ResidentBigNumeric.heapLimbProgram part)]

private def integerLimbSourceFn : ResidentBigNumeric.NaturalLimbPart → Fir.Wasm.Function
  | .low => ResidentBigNumeric.integerLowFunction
  | .high => ResidentBigNumeric.integerHighFunction

set_option maxRecDepth 8000 in
private theorem instructions_integerLimb {sm : Fir.Wasm.Module}
    (part : ResidentBigNumeric.NaturalLimbPart) :
    FirTalos.instructions sm (integerLimbSourceFn part) [] (integerLimbSourceFn part).body =
      .ok (integerLimbProgram part) := by
  have hV : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (indexParam, AbiKind.uint32), (scaledLocal, AbiKind.uint32)]
      valueParam = some 0 := by simp [FirTalos.findFVar?]
  have hI : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (indexParam, AbiKind.uint32), (scaledLocal, AbiKind.uint32)]
      indexParam = some 1 := by simp [FirTalos.findFVar?, valueParam, indexParam]
  have hS : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (indexParam, AbiKind.uint32), (scaledLocal, AbiKind.uint32)]
      scaledLocal = some 2 := by simp [FirTalos.findFVar?, valueParam, indexParam, scaledLocal]
  cases part with
  | low =>
    simp [integerLimbSourceFn, ResidentBigNumeric.integerLowFunction, integerLimbFunction,
      dynamicLimbLoad, limbAddress, scale8, u32, ResidentNumeric.immediateIntegerMagnitude,
      integerLimbProgram, integerImmediateLimbProgram, ResidentBigNumeric.heapLimbProgram,
      ResidentPrimitives.scale8Program, ResidentBigNumeric.byteOffset,
      FirTalos.instructions, FirTalos.instruction,
      hV, hI, hS, Bind.bind, Except.bind, pure, Except.pure]
  | high =>
    simp [integerLimbSourceFn, ResidentBigNumeric.integerHighFunction, integerLimbFunction,
      dynamicLimbLoad, limbAddress, scale8, u32, integerLimbProgram, integerImmediateLimbProgram,
      ResidentBigNumeric.heapLimbProgram, ResidentPrimitives.scale8Program,
      ResidentBigNumeric.byteOffset, FirTalos.instructions, FirTalos.instruction, hV, hI, hS,
      Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_integerLimb
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {i : Int} {idx : UInt32} {limb : UInt64}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : IntWordRel s word i)
    (hAt : (naturalLimbs (integerMagnitude i))[idx.toNat]? = some limb) :
    TerminatesWith env n
      (match part with | .low => core.integerLowIdx | .high => core.integerHighIdx) store
      (.i32 idx :: .i32 word :: tail)
      (fun final values =>
        final = store ∧
          values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
  have hCommon : ∀ (fnIdx : Nat) (fn : Wasm.Function)
      (adapted : FirTalos.function sm (integerLimbSourceFn part) = .ok fn)
      (notImp : n.imports[fnIdx]? = none)
      (found : n.funcs[fnIdx - n.imports.length]? = some fn),
      TerminatesWith env n fnIdx store (.i32 idx :: .i32 word :: tail)
        (fun final values =>
          final = store ∧
            values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
    intro fnIdx fn adapted notImp found
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature adapted
    have hBody := ResidentPrimitives.adaptedFunction_body_of_exact adapted (instructions_integerLimb part)
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImp found
    rw [hBody]
    have hP : fn.params.length = 2 := by rw [paramsEq]; cases part <;> rfl
    have hL : fn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; cases part <;> rfl
    have hR : fn.results.length = 1 := by rw [resultsEq]; cases part <;> rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    simp only [integerLimbProgram, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
    cases rel with
    | immediate i small =>
      rw [immediate_int_limbs i small] at hAt
      cases hIdxN : idx.toNat with
      | succ k => simp [hIdxN] at hAt
      | zero =>
        simp only [hIdxN, List.getElem?_cons_zero, Option.some.injEq] at hAt
        subst limb
        have hIdx0 : idx = 0 := UInt32.toNat_inj.mp hIdxN
        subst hIdx0
        have hRange : -(2 ^ 30 : Int) ≤ i ∧ i ≤ (2 ^ 30 : Int) - 1 := of_decide_eq_true small
        have hMagLt : integerMagnitude i < UInt32.size := by
          cases i with
          | ofNat n => rw [Int.ofNat_eq_natCast] at hRange; simp [integerMagnitude, UInt32.size]; omega
          | negSucc n => rw [Int.negSucc_eq] at hRange; simp [integerMagnitude, UInt32.size]; omega
        have hMagLt64 : integerMagnitude i < UInt64.size := by
          cases i with
          | ofNat n => rw [Int.ofNat_eq_natCast] at hRange; simp [integerMagnitude, UInt64.size]; omega
          | negSucc n => rw [Int.negSucc_eq] at hRange; simp [integerMagnitude, UInt64.size]; omega
        apply Wasm.wp_iff_cons rfl
        rw [immediate_word_odd _ (smallInt_bound i), ifTrue (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
         List.getElem?_cons_succ, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        rw [ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
        cases part with
        | low =>
          have hLowEq : limbLow (UInt64.ofNat (integerMagnitude i)) = UInt32.ofNat (integerMagnitude i) := by
            unfold limbLow; apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' hMagLt64,
              UInt32.toNat_ofNat_of_lt' hMagLt, Nat.mod_eq_of_lt hMagLt]
          have hMagEq := immediate_int_magnitude i small
          dsimp only at hMagEq
          simp only [integerImmediateLimbProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
            List.length_cons,Nat.zero_lt_succ, ite_true,
            List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_ltU_cons]
          apply Wasm.wp_iff_cons rfl
          by_cases hLt : UInt32.ofNat (Word32.encodeImmediate
              (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)).value < 2147483648
          · rw [ifTrue hLt] at hMagEq ⊢
            rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
            simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
              Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero, Wasm.wp_const_cons,
              Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
            rw [show (1 % 32 : UInt32) = 1 from rfl, hMagEq, ← hLowEq]
            simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
          · rw [ifFalse hLt] at hMagEq ⊢
            rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
            simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
              List.length_cons,Nat.zero_lt_succ, ite_true,
              List.getElem?_cons_zero, Wasm.wp_sub_cons, Wasm.wp_shrU_cons, Wasm.wp_ret_cons]
            rw [show (1 % 32 : UInt32) = 1 from rfl, hMagEq, ← hLowEq]
            simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
        | high =>
          have hHighEq : limbHigh (UInt64.ofNat (integerMagnitude i)) = 0 := by
            unfold limbHigh; apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_ofNat_of_lt' hMagLt64]
            change ((integerMagnitude i >>> (32 % 64)) % 2 ^ 32) = 0
            rw [Nat.shiftRight_eq_div_pow]
            have h32 : UInt32.size = 2 ^ 32 := rfl
            have : integerMagnitude i < 2 ^ 32 := h32 ▸ hMagLt
            have hDiv : integerMagnitude i / 2 ^ 32 = 0 := Nat.div_eq_of_lt this
            rw [hDiv]
          simp only [integerImmediateLimbProgram, Wasm.wp_const_cons, Wasm.wp_ret_cons, hHighEq]
          simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
    | heap addr i hdr adm =>
      have hRd64 := adm.limbAt idx.toNat limb hAt
      have ⟨hRdLo, hRdHi, hBnd⟩ := readUInt64_to_parts hRd64
      have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead).1
      have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
        ResidentBigNumeric.heapWord_selected addr hHeap
      let baseAddress := addr.value + headerBytes + 8 * idx.toNat
      have hBaseLt : baseAddress < UInt32.size := by
        have hSizeLe := memRel.size_le
        dsimp [baseAddress]; simp only [naturalLimbBytes] at hBnd; omega
      have hBaseWord :
          ResidentPrimitives.scale8Word idx +
            (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) =
          UInt32.ofNat baseAddress := by
        simpa [baseAddress] using ResidentBigNumeric.limbBaseAddress_eq_ofNat addr idx
      have hBaseToNat :
          (ResidentPrimitives.scale8Word idx +
            (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat = baseAddress := by
        rw [hBaseWord]; exact UInt32.toNat_ofNat_of_lt' hBaseLt
      have hMemSize : s.memory.size = store.mem.pages * 65536 := by
        simpa [wasmPageBytes] using memRel.size_eq
      have hInBnd :
          ¬((ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)).toNat +
            (ResidentBigNumeric.byteOffset part).toNat + 4 > store.mem.pages * 65536) := by
        rw [hBaseToNat, ← hMemSize]
        dsimp [baseAddress]; simp only [naturalLimbBytes] at hBnd
        cases part <;> simp [ResidentBigNumeric.byteOffset] <;> omega
      have hTargetRd :
          store.mem.read32
            (ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) +
              ResidentBigNumeric.byteOffset part) =
            (match part with | .low => limbLow limb | .high => limbHigh limb) := by
        let cAddr := baseAddress + (ResidentBigNumeric.byteOffset part).toNat
        have cIn : cAddr + 3 < s.memory.size := by
          dsimp [cAddr, baseAddress]; simp only [naturalLimbBytes] at hBnd
          cases part <;> simp [ResidentBigNumeric.byteOffset] <;> omega
        have hTr := memRel.readUInt32_eq_read32 cIn
        have hAddrEq : UInt32.ofNat cAddr =
            ResidentPrimitives.scale8Word idx +
              (UInt32.ofNat headerBytes + UInt32.ofNat addr.value) +
              ResidentBigNumeric.byteOffset part := by
          dsimp [cAddr]; rw [UInt32.ofNat_add, ← hBaseWord]; simp
        rw [← hAddrEq]
        cases part with
        | low =>
          have hRd : s.memory.readUInt32 cAddr = .ok (limbLow limb) := by
            simpa [cAddr, baseAddress, ResidentBigNumeric.byteOffset, naturalLimbBytes] using hRdLo
          rw [hRd] at hTr; simpa using hTr.symm
        | high =>
          have hRd : s.memory.readUInt32 cAddr = .ok (limbHigh limb) := by
            simpa [cAddr, baseAddress, ResidentBigNumeric.byteOffset, naturalLimbBytes] using hRdHi
          rw [hRd] at hTr; simpa using hTr.symm
      apply Wasm.wp_iff_cons rfl
      rw [hEven, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      rw [← List.append_nil (ResidentBigNumeric.heapLimbProgram part)]
      exact ResidentBigNumeric.wp_heapLimbProgram
        (module := n) (env := env) (store := store)
        (initial := ⟨[.i32 (UInt32.ofNat addr.value), .i32 idx], [.i32 0], []⟩)
        (part := part) (tail := []) (rest := [])
        (by rfl) (by rfl)
        (by simp [Wasm.Locals.set?]; rfl) (by simp [Wasm.Locals.set?]; rfl) (by simp [Wasm.Locals.set?]; rfl)
        hInBnd hTargetRd
        (by cases part <;> simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR])
  cases part with
  | low => exact hCommon core.integerLowIdx core.integerLowFn core.integerLowAdapted core.integerLowNotImport core.integerLowInstalled
  | high => exact hCommon core.integerHighIdx core.integerHighFn core.integerHighAdapted core.integerHighNotImport core.integerHighInstalled

/-! ### 2d. `validateInteger` (unified immediate + heap) -/

def validateIntegerProgram (validateCommonIdx naturalLowIdx naturalHighIdx : Nat) :
    Wasm.Program := [
  .localGet 0, .const 1, .and,
  .iff 0 0
    [.ret]
    ([.localGet 0, .call validateCommonIdx, .localSet 1] ++
      ResidentBigNumericAllocator.trapUnlessTrueProgram
        [.localGet 0, .load32 (UInt32.ofNat headerKindOffset),
         .const ObjectKind.integer.code, .eq] ++
      requireOrdinaryOrPersistentProgram ++
      ResidentBigNumericAllocator.trapUnlessTrueProgram
        [.localGet 0, .load32 (UInt32.ofNat headerAux0Offset),
         .const integerSignMagnitudeMarker, .eq] ++
      ResidentBigNumericAllocator.trapUnlessTrueProgram
        [.localGet 0, .load32 (UInt32.ofNat headerAux2Offset),
         .const 2, .ltU] ++
      ResidentAllocator.trapWhenTrueProgram
        [.localGet 0, .load32 (UInt32.ofNat headerAux3Offset)] ++
      ResidentBigNumericAllocator.trapUnlessTrueProgram
        ([.localGet 0, .localGet 1, .const 1, .sub, .call naturalLowIdx,
          .const 0, .eq,
          .localGet 0, .localGet 1, .const 1, .sub, .call naturalHighIdx,
          .const 0, .eq, .and, .const 0, .eq]) ++ [
      .localGet 1, .const 1, .eq,
      .iff 0 0
        [.localGet 0, .localGet 1, .const 1, .sub, .call naturalHighIdx,
          .const 0, .eq,
          .iff 0 0
            (ResidentAllocator.trapWhenTrueProgram
              [.localGet 0, .localGet 1, .const 1, .sub, .call naturalLowIdx,
               .const 1073741824,
               .localGet 0, .load32 (UInt32.ofNat headerAux2Offset),
               .add, .ltU])
            []]
        [],
      .ret])]

set_option maxRecDepth 20000 in
theorem instructions_validateInteger {sm : Fir.Wasm.Module}
    {validateCommonIdx naturalLowIdx naturalHighIdx : Nat}
    (hVC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIdx)
    (hNL : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIdx)
    (hNH : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIdx) :
    FirTalos.instructions sm ResidentBigNumeric.validateIntegerFunction []
      ResidentBigNumeric.validateIntegerFunction.body =
      .ok (validateIntegerProgram validateCommonIdx naturalLowIdx naturalHighIdx) := by
  have hV : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (countLocal, AbiKind.uint32)] valueParam = some 0 := by simp [FirTalos.findFVar?]
  have hC : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (countLocal, AbiKind.uint32)] countLocal = some 1 := by simp [FirTalos.findFVar?, valueParam, countLocal]
  simp [ResidentBigNumeric.validateIntegerFunction, integerHeapValidation,
    requireOrdinaryOrPersistent, requireTopNonzero, requireCanonicalIntegerOneLimb,
    loadTopLow, loadTopHigh, trapWhenTrue, trapUnlessTrue, load32, u32, equalsConst,
    validateIntegerProgram, requireOrdinaryOrPersistentProgram,
    loadHeaderProgram, equalsConstProgram,
    ResidentAllocator.trapWhenTrueProgram, ResidentBigNumericAllocator.trapUnlessTrueProgram,
    FirTalos.instructions, FirTalos.instruction, hV, hC, hVC, hNL, hNH,
    Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_validateInteger
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntDecisionCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {word : UInt32} {i : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : IntWordRel s word i) :
    TerminatesWith env n core.validateIntegerIdx store (.i32 word :: tail)
      (fun final values => final = store ∧ values = tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.validateIntegerAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.validateIntegerAdapted
    (instructions_validateInteger core.validateCommonAt core.naturalLowAt core.naturalHighAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    core.validateIntegerNotImport core.validateIntegerInstalled
  rw [hBody]
  have hP : core.validateIntegerFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : core.validateIntegerFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have hR : core.validateIntegerFn.results.length = 0 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append]
  simp only [validateIntegerProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
    List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases rel with
  | immediate i small =>
    apply Wasm.wp_iff_cons rfl
    rw [immediate_word_odd _ (smallInt_bound i), ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr i hdr adm =>
    obtain ⟨hHeap, _, hLive, hMin, _, hExt⟩ :=
      MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
    have hEven : 1 &&& UInt32.ofNat addr.value = 0 :=
      ResidentBigNumeric.heapWord_selected addr hHeap
    have hHdrIn : addr.value + headerBytes ≤ s.memory.size := by omega
    obtain ⟨hKindBnd, hKindRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readKind
    obtain ⟨hFlagsBnd, hFlagsRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readFlags
    obtain ⟨hRcBnd, hRcRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readRefCount
    obtain ⟨hAllocBnd, hAllocRd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAllocationBytes
    obtain ⟨hAux0Bnd, hAux0Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux0
    obtain ⟨hAux1Bnd, hAux1Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux1
    obtain ⟨hAux2Bnd, hAux2Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux2
    obtain ⟨hAux3Bnd, hAux3Rd⟩ := ResidentBigNumeric.residentHeaderUInt32 memRel hHdrIn (by decide) adm.rawHeader.readAux3
    -- 1. `validateCommon` succeeds and returns `hdr.aux1`
    have hAddrGe : ¬ UInt32.ofNat addr.value < UInt32.ofNat heapBase := by
      have hAddrLt : addr.value < UInt32.size := by simpa [wordModulus] using addr.isLt
      have hBaseLt : heapBase < UInt32.size := by decide
      rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hAddrLt, UInt32.toNat_ofNat_of_lt' hBaseLt]
      exact Nat.not_lt.mpr adm.addressBase
    have hAddrAlign : UInt32.ofNat addr.value &&& UInt32.ofNat (target.heapAlignment - 1) = 0 := by
      have hChecks := heapWord_checks (bits := UInt32.ofNat addr.value) (by simpa using hHeap)
      exact hChecks.2.2
    have hLiveFlag : hdr.flags &&& liveFlag ≠ 0 := by
      cases hp : hdr.persistent <;> simp [Header.flags, hLive, hp, liveFlag]
    have hCountPos : hdr.aux1 ≠ 0 := by
      intro h0
      have hLen0 : (naturalLimbs (integerMagnitude i)).length = 0 := by
        rw [← adm.limbCount, h0]; rfl
      exact naturalLimbs_ne_nil (integerMagnitude i) (List.eq_nil_of_length_eq_zero hLen0)
    have hCountFits : hdr.aux1 < 536870908 := by
      have hSizeLe := memRel.size_le
      have hAlloc := adm.allocationBytes
      have hLen := adm.limbCount
      have hBase := adm.addressBase
      rw [UInt32.lt_iff_toNat_lt]
      change hdr.aux1.toNat < 536870908
      simp only [headerBytes, naturalLimbBytes, heapBase, UInt32.size] at hAlloc hBase hExt hSizeLe
      omega
    have hAllocExact : hdr.allocationBytes = UInt32.ofNat headerBytes +
        ResidentBigNumericAllocator.scale8Word hdr.aux1 := by
      apply UInt32.toNat_inj.mp
      have hCF : hdr.aux1.toNat < 536870908 := by simpa [UInt32.lt_iff_toNat_lt] using hCountFits
      have hS8 : (ResidentBigNumericAllocator.scale8Word hdr.aux1).toNat = 8 * hdr.aux1.toNat := by
        simp only [ResidentBigNumericAllocator.scale8Word, UInt32.toNat_add]
        omega
      rw [UInt32.toNat_add, hS8, UInt32.toNat_ofNat_of_lt' (by decide), adm.allocationBytes, ← adm.limbCount]
      simp only [headerBytes, naturalLimbBytes]
      omega
    have hCommonCall :
        TerminatesWith env n core.validateCommonIdx store [.i32 (UInt32.ofNat addr.value)]
          (fun final values => final = store ∧ values = [.i32 hdr.aux1]) := by
      simpa using ResidentBigNumeric.terminatesWith_validateCommon_of_adapted
        (tail := []) core.validateCommonAdapted core.validateCommonNotImport
        core.validateCommonInstalled hAddrGe hAddrAlign hFlagsBnd hAux1Bnd hAllocBnd
        hFlagsRd hAux1Rd hAllocRd hLiveFlag hCountPos hCountFits hAllocExact
    -- 2. Top limb calls (`naturalLow` and `naturalHigh` on `hdr.aux1 - 1`)
    obtain ⟨topLimb, hTopAt, hTopNz, hTopRd64⟩ := adm.topLimb
    have ⟨hTopLo, hTopHi, hTopBnd⟩ := readUInt64_to_parts hTopRd64
    have hLimbB : naturalLimbBytes = 8 := rfl
    rw [hLimbB] at hTopBnd
    have hSubNat : (hdr.aux1 - 1).toNat = hdr.aux1.toNat - 1 := by
      have hPos : 0 < hdr.aux1.toNat := by
        by_contra h0; exact hCountPos (UInt32.toNat_inj.mp (by change hdr.aux1.toNat = 0; omega))
      have hGe : (1 : UInt32) ≤ hdr.aux1 := by
        rw [UInt32.le_iff_toNat_le]; change 1 ≤ hdr.aux1.toNat; omega
      rw [UInt32.toNat_sub_of_le hdr.aux1 1 hGe]; rfl
    have hTopLowCall : ∀ (vs : List Value),
        TerminatesWith env n core.naturalLowIdx store
          (.i32 (hdr.aux1 - 1) :: .i32 (UInt32.ofNat addr.value) :: vs)
          (fun final values => final = store ∧ values = .i32 (limbLow topLimb) :: vs) := by
      intro vs
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .low) (tail := vs) core.naturalLowAdapted core.naturalLowNotImport core.naturalLowInstalled
        memRel hHeap
        (by rw [hSubNat]; change addr.value + headerBytes + 8 * (hdr.aux1.toNat - 1) + 0 + 4 ≤ s.memory.size; omega)
        (by rw [hSubNat]; simpa [ResidentBigNumeric.byteOffset, hLimbB] using hTopLo)
    have hTopHighCall : ∀ (vs : List Value),
        TerminatesWith env n core.naturalHighIdx store
          (.i32 (hdr.aux1 - 1) :: .i32 (UInt32.ofNat addr.value) :: vs)
          (fun final values => final = store ∧ values = .i32 (limbHigh topLimb) :: vs) := by
      intro vs
      simpa using ResidentBigNumeric.terminatesWith_naturalLimb_of_concreteRead
        (part := .high) (tail := vs) core.naturalHighAdapted core.naturalHighNotImport core.naturalHighInstalled
        memRel hHeap
        (by rw [hSubNat]; change addr.value + headerBytes + 8 * (hdr.aux1.toNat - 1) + 4 + 4 ≤ s.memory.size; omega)
        (by rw [hSubNat]; simpa [ResidentBigNumeric.byteOffset, hLimbB] using hTopHi)
    -- 3. Run through `validateIntegerProgram`
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [List.take_zero, List.drop_zero, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw hCommonCall
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, show (1 : Nat) < 2 by decide, Nat.sub_self,
      List.set_cons_zero]
    -- kind == ObjectKind.integer.code
    simp only [ResidentBigNumericAllocator.trapUnlessTrueProgram,
      ResidentAllocator.trapWhenTrueProgram, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one, ite_true,
      List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ifFalse (by simpa [wasmPageBytes] using hKindBnd), hKindRd, adm.headerKind]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true,
      ifFalse (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    -- requireOrdinaryOrPersistent
    have hOwn : (hdr.flags = liveFlag + persistentFlag ∧ hdr.refCount = 0) ∨
        (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) := by
      cases hp : hdr.persistent with
      | true => left; exact ⟨by simp [Header.flags, hp, hLive, liveFlag, persistentFlag], by simpa [hp] using adm.ownership⟩
      | false => right; exact ⟨by simp [Header.flags, hp, hLive, liveFlag], by simpa [hp] using adm.ownership⟩
    apply ResidentBigNumeric.wp_requireOrdinaryOrPersistentProgram
      (locals := ⟨[.i32 (UInt32.ofNat addr.value)], [.i32 hdr.aux1], []⟩)
      (word := UInt32.ofNat addr.value) (flags := hdr.flags) (refCount := hdr.refCount)
      (tail := []) rfl (by simpa [wasmPageBytes] using hFlagsBnd)
      (by simpa [wasmPageBytes] using hRcBnd) hFlagsRd hRcRd hOwn
    -- aux0 == integerSignMagnitudeMarker
    simp only [List.append_eq, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ifFalse (by simpa [wasmPageBytes] using hAux0Bnd), hAux0Rd, adm.marker]
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, ite_true,
      ifFalse (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    -- aux2 <u 2
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ifFalse (by simpa [wasmPageBytes] using hAux2Bnd), hAux2Rd, adm.sign]
    simp only [Wasm.wp_const_cons, Wasm.wp_ltU_cons, ifTrue (integerSign_lt_two i),
      Wasm.wp_eq_cons, ifFalse (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    -- aux3 == 0
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      ite_true, List.getElem?_cons_zero, Wasm.wp_load32_cons]
    rw [ifFalse (by simpa [wasmPageBytes] using hAux3Bnd), hAux3Rd, adm.reserved3]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    -- requireTopNonzero
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte,
      Nat.sub_self, Wasm.wp_const_cons, Wasm.wp_sub_cons]
    apply Wasm.wp_call_tw (hTopLowCall [])
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
      List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
      Wasm.wp_sub_cons]
    apply Wasm.wp_call_tw (hTopHighCall [_])
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
    have hTopPairNz :
        ((if limbHigh topLimb = 0 then (1 : UInt32) else 0) &&&
          (if limbLow topLimb = 0 then (1 : UInt32) else 0)) = 0 := by
      by_cases hH : limbHigh topLimb = 0
      · by_cases hL : limbLow topLimb = 0
        · exfalso; apply hTopNz
          exact (limb_eq_iff_parts topLimb 0).mpr ⟨hH, hL⟩
        · simp [hH, hL]
      · simp [hH]
    rw [hTopPairNz, ifTrue rfl, ifFalse (by decide : (1 : UInt32) ≠ 0)]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append]
    -- requireCanonicalIntegerOneLimb
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton,
      Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hOne : hdr.aux1 = 1
    · rw [ifTrue hOne, ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
        List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
        Wasm.wp_const_cons, Wasm.wp_sub_cons]
      apply Wasm.wp_call_tw (hTopHighCall [])
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hH0 : limbHigh topLimb = 0
      · rw [ifTrue hH0, ifTrue (by decide : (1 : UInt32) ≠ 0)]
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_singleton, Nat.zero_lt_one,
          List.getElem?_cons_zero, Nat.not_lt.mpr (Nat.le_refl 1), ↓reduceIte, Nat.sub_self,
          Wasm.wp_const_cons, Wasm.wp_sub_cons]
        apply Wasm.wp_call_tw (hTopLowCall [])
        rintro _ _ ⟨rfl, rfl⟩
        simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
          List.length_singleton, Nat.zero_lt_one, ite_true, List.getElem?_cons_zero,
          Wasm.wp_load32_cons]
        rw [ifFalse (by simpa [wasmPageBytes] using hAux2Bnd), hAux2Rd, adm.sign]
        simp only [Wasm.wp_add_cons, Wasm.wp_ltU_cons]
        have hNotSmall : ¬ limbLow topLimb < integerSign i + 1073741824 := by
          obtain ⟨l1, hL1, hBound⟩ := adm.oneLimb_exceeds_smallInt (by rw [hOne]; rfl)
          have hEqTop : topLimb = l1 := by
            rw [hOne, hL1] at hTopAt; simpa using hTopAt.symm
          rw [hEqTop] at hH0 ⊢
          rw [UInt32.add_comm]
          exact hBound hH0
        rw [ifFalse hNotSmall]
        apply Wasm.wp_iff_cons rfl
        rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
      · rw [ifFalse hH0, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
        simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
    · rw [ifFalse hOne, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_nil, List.take_zero, List.drop_zero, List.nil_append, Wasm.wp_ret_cons]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-! ### 2e. `magnitudeCount`, `magnitudeLow`, `magnitudeHigh` (both `flavor = 0` Nat and `flavor = 1` Int) -/

/-- Unified magnitude-word relation indexed by `flavor : UInt32` (`0` = Nat, `1` = Int). -/
def MagWordRel (s : MemoryState) (flavor word : UInt32) (mag : Nat) : Prop :=
  (flavor = 0 ∧ NatWordRel s word mag) ∨
  (flavor = 1 ∧ ∃ i : Int, integerMagnitude i = mag ∧ IntWordRel s word i)

theorem MagWordRel.ofNat {s : MemoryState} {word : UInt32} {v : Nat} (h : NatWordRel s word v) :
    MagWordRel s 0 word v := .inl ⟨rfl, h⟩

theorem MagWordRel.ofInt {s : MemoryState} {word : UInt32} {i : Int} (h : IntWordRel s word i) :
    MagWordRel s 1 word (integerMagnitude i) := .inr ⟨rfl, i, rfl, h⟩

theorem MagWordRel.limbs_length_lt_u32 {s : MemoryState} {flavor word : UInt32} {mag : Nat}
    (rel : MagWordRel s flavor word mag) : (naturalLimbs mag).length < UInt32.size := by
  rcases rel with ⟨_, h⟩ | ⟨_, i, rfl, h⟩
  · cases h with
    | immediate _ hv => rw [immediate_nat_limbs _ hv]; simp [UInt32.size]
    | heap _ _ hdr adm => rw [← adm.limbCount]; exact hdr.aux1.toBitVec.isLt
  · cases h with
    | immediate i sm => rw [immediate_int_limbs i sm]; simp [UInt32.size]
    | heap _ _ hdr adm => rw [← adm.limbCount]; exact hdr.aux1.toBitVec.isLt

theorem terminatesWith_magnitudeCount
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {flavor word : UInt32} {mag : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : MagWordRel s flavor word mag) :
    TerminatesWith env n core.magnitudeCountIdx store (.i32 flavor :: .i32 word :: tail)
      (fun final values =>
        final = store ∧ values = .i32 (UInt32.ofNat (naturalLimbs mag).length) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.magnitudeCountAdapted
  have hBody := ResidentBigNumeric.adaptedMagnitudeCountSourceFunction_body
    core.magnitudeCountAdapted core.integerCountAt core.naturalCountAt
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    core.magnitudeCountNotImport core.magnitudeCountInstalled
  rw [hBody]
  have hP : core.magnitudeCountFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : core.magnitudeCountFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : core.magnitudeCountFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  simp only [ResidentBigNumeric.magnitudeCountProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
   List.getElem?_cons_succ, List.getElem?_cons_zero]
  apply Wasm.wp_iff_cons rfl
  rcases rel with ⟨rfl, hNat⟩ | ⟨rfl, i, rfl, hInt⟩
  · rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_naturalCount core memRel hNat)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  · rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_integerCount core memRel hInt)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

theorem terminatesWith_magnitudeLimb
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {flavor word idx : UInt32} {mag : Nat} {limb : UInt64}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : MagWordRel s flavor word mag)
    (hAt : (naturalLimbs mag)[idx.toNat]? = some limb) :
    TerminatesWith env n
      (match part with | .low => core.magnitudeLowIdx | .high => core.magnitudeHighIdx) store
      (.i32 idx :: .i32 flavor :: .i32 word :: tail)
      (fun final values =>
        final = store ∧
          values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
  have hLenLt : (naturalLimbs mag).length < UInt32.size := rel.limbs_length_lt_u32
  have hIdxLt : idx < UInt32.ofNat (naturalLimbs mag).length := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt]
    exact (List.getElem?_eq_some_iff.mp hAt).1
  have hCommon : ∀ (fnIdx : Nat) (fn : Wasm.Function) (intIdx natIdx : Nat)
      (adapted : FirTalos.function sm (ResidentBigNumeric.magnitudeLimbSourceFunction part) = .ok fn)
      (hIntAt : FirTalos.callIndex? sm (ResidentBigNumeric.integerLimbCallTarget part) = some intIdx)
      (hNatAt : FirTalos.callIndex? sm (ResidentBigNumeric.naturalLimbCallTarget part) = some natIdx)
      (notImp : n.imports[fnIdx]? = none)
      (found : n.funcs[fnIdx - n.imports.length]? = some fn)
      (hNatCall : ∀ (hN : NatWordRel s word mag),
        TerminatesWith env n natIdx store (.i32 idx :: .i32 word :: [])
          (fun final values =>
            final = store ∧ values = [.i32 (match part with | .low => limbLow limb | .high => limbHigh limb)]))
      (hIntCall : ∀ (i : Int) (hM : integerMagnitude i = mag) (hI : IntWordRel s word i),
        TerminatesWith env n intIdx store (.i32 idx :: .i32 word :: [])
          (fun final values =>
            final = store ∧ values = [.i32 (match part with | .low => limbLow limb | .high => limbHigh limb)])),
      TerminatesWith env n fnIdx store (.i32 idx :: .i32 flavor :: .i32 word :: tail)
        (fun final values =>
          final = store ∧
            values = .i32 (match part with | .low => limbLow limb | .high => limbHigh limb) :: tail) := by
    intro fnIdx fn intIdx natIdx adapted hIntAt hNatAt notImp found hNatCall hIntCall
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature adapted
    have hBody := ResidentBigNumeric.adaptedMagnitudeLimbSourceFunction_body
      (part := part) adapted core.magnitudeCountAt hIntAt hNatAt
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImp found
    rw [hBody]
    have hP : fn.params.length = 3 := by rw [paramsEq]; cases part <;> rfl
    have hL : fn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; cases part <;> rfl
    have hR : fn.results.length = 1 := by rw [resultsEq]; cases part <;> rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    simp only [ResidentBigNumeric.magnitudeLimbProgram, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      Nat.zero_lt_succ,ite_true,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_call_tw (terminatesWith_magnitudeCount core memRel rel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,

     Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue hIdxLt, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_iff_cons rfl
    rcases rel with ⟨rfl, hNat⟩ | ⟨rfl, i, rfl, hInt⟩
    · rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
        Nat.zero_lt_succ,ite_true,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_call_tw (hNatCall hNat)
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_ret_cons]
      cases part <;> simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
    · rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
        Nat.zero_lt_succ,ite_true,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_call_tw (hIntCall i rfl hInt)
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_ret_cons]
      cases part <;> simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  cases part with
  | low =>
    exact hCommon core.magnitudeLowIdx core.magnitudeLowFn core.integerLowIdx core.naturalLowIdx
      core.magnitudeLowAdapted core.integerLowAt core.naturalLowAt
      core.magnitudeLowNotImport core.magnitudeLowInstalled
      (fun hN => terminatesWith_naturalLimb (part := .low) core memRel hN hAt)
      (fun i hM hI => by subst hM; exact terminatesWith_integerLimb (part := .low) core memRel hI hAt)
  | high =>
    exact hCommon core.magnitudeHighIdx core.magnitudeHighFn core.integerHighIdx core.naturalHighIdx
      core.magnitudeHighAdapted core.integerHighAt core.naturalHighAt
      core.magnitudeHighNotImport core.magnitudeHighInstalled
      (fun hN => terminatesWith_naturalLimb (part := .high) core memRel hN hAt)
      (fun i hM hI => by subst hM; exact terminatesWith_integerLimb (part := .high) core memRel hI hAt)

/-! ### 2f. `compareAtFunction` (structured loop) and `compareFunction` -/

private def compareAtLoopBody (magLowIdx magHighIdx : Nat) : Wasm.Program := [
  .localGet 0, .localGet 1, .localGet 4, .call magLowIdx, .localSet 5,
  .localGet 0, .localGet 1, .localGet 4, .call magHighIdx, .localSet 6,
  .localGet 2, .localGet 3, .localGet 4, .call magLowIdx, .localSet 7,
  .localGet 2, .localGet 3, .localGet 4, .call magHighIdx, .localSet 8,
  .localGet 6, .localGet 8, .eq,
  .iff 0 0
    [.localGet 5, .localGet 7, .eq,
      .iff 0 0
        [.localGet 4, .const 0, .eq,
          .iff 0 0
            [.const 0, .ret]
            [.localGet 4, .const 1, .sub, .localSet 4, .br 3]]
        [.localGet 5, .localGet 7, .ltU,
          .iff 0 0 [.const 1, .ret] [.const 2, .ret]]]
    [.localGet 6, .localGet 8, .ltU,
      .iff 0 0 [.const 1, .ret] [.const 2, .ret]]]

private def compareAtProgram (magLowIdx magHighIdx : Nat) : Wasm.Program :=
  [.loop 0 0 (compareAtLoopBody magLowIdx magHighIdx)]

set_option maxRecDepth 12000 in
private theorem instructions_compareAt {sm : Fir.Wasm.Module} {magLowIdx magHighIdx : Nat}
    (hML : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hMH : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx) :
    FirTalos.instructions sm ResidentBigNumeric.compareAtFunction []
      ResidentBigNumeric.compareAtFunction.body =
      .ok (compareAtProgram magLowIdx magHighIdx) := by
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] leftParam = some 0 := by simp [FirTalos.findFVar?]
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] leftFlavorParam = some 1 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam]
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] rightParam = some 2 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam]
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] rightFlavorParam = some 3 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam]
  have h4 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] indexParam = some 4 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam, indexParam]
  have h5 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] leftLowLocal = some 5 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam, indexParam, leftLowLocal]
  have h6 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] leftHighLocal = some 6 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam, indexParam, leftLowLocal, leftHighLocal]
  have h7 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] rightLowLocal = some 7 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam, indexParam, leftLowLocal, leftHighLocal, rightLowLocal]
  have h8 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] rightHighLocal = some 8 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam, indexParam, leftLowLocal, leftHighLocal, rightLowLocal, rightHighLocal]
  simp [ResidentBigNumeric.compareAtFunction, loadMagnitude, compareAtProgram, compareAtLoopBody,
    FirTalos.instructions, FirTalos.instruction, FirTalos.findLabel?,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, hML, hMH, Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_compareAt
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {lf lw rf rw idx : UInt32} {lm rm : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : MagWordRel s lf lw lm) (rRel : MagWordRel s rf rw rm)
    (hIdxL : idx.toNat < (naturalLimbs lm).length)
    (hIdxR : idx.toNat < (naturalLimbs rm).length) :
    TerminatesWith env n core.compareAtIdx store
      (.i32 idx :: .i32 rf :: .i32 rw :: .i32 lf :: .i32 lw :: tail)
      (fun final values =>
        final = store ∧
          values = .i32 (cmpCode (prefixValue (naturalLimbs lm) (idx.toNat + 1))
            (prefixValue (naturalLimbs rm) (idx.toNat + 1))) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.compareAtAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.compareAtAdapted
    (instructions_compareAt core.magnitudeLowAt core.magnitudeHighAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    core.compareAtNotImport core.compareAtInstalled
  rw [hBody]
  have hP : core.compareAtFn.params.length = 5 := by rw [paramsEq]; rfl
  have hL : core.compareAtFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hR : core.compareAtFn.results.length = 1 := by rw [resultsEq]; rfl
  let expected := cmpCode (prefixValue (naturalLimbs lm) (idx.toNat + 1))
    (prefixValue (naturalLimbs rm) (idx.toNat + 1))
  have hRet : ∀ (c : UInt32), c = expected →
      FirTalos.Correctness.FunctionBodyPost core.compareAtFn
        (.i32 idx :: .i32 rf :: .i32 rw :: .i32 lf :: .i32 lw :: tail)
        (fun final values => final = store ∧ values = .i32 expected :: tail)
        (.Return store [.i32 c]) := by
    rintro c rfl
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  unfold compareAtProgram
  simp only [List.cons_append, List.nil_append]
  let Inv : Wasm.Store host → Wasm.Locals → Prop := fun st loc =>
    st = store ∧ ∃ (k ll lh rl rh : UInt32),
      loc = ⟨[.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 k], [.i32 ll, .i32 lh, .i32 rl, .i32 rh], []⟩ ∧
      k.toNat < (naturalLimbs lm).length ∧
      k.toNat < (naturalLimbs rm).length ∧
      cmpCode (prefixValue (naturalLimbs lm) (k.toNat + 1))
        (prefixValue (naturalLimbs rm) (k.toNat + 1)) = expected
  let μ : Wasm.Store host → Wasm.Locals → Nat := fun _ loc =>
    match loc.params[4]? with
    | some (Value.i32 k) => k.toNat
    | _ => 0
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · exact ⟨rfl, idx, 0, 0, 0, 0, rfl, hIdxL, hIdxR, rfl⟩
  · rintro _ _ ⟨rfl, k, ll, lh, rl, rh, rfl, hkL, hkR, hCmpEq⟩
    let lu := (naturalLimbs lm)[k.toNat]'hkL
    let ru := (naturalLimbs rm)[k.toNat]'hkR
    have hLu : (naturalLimbs lm)[k.toNat]? = some lu := List.getElem?_eq_getElem hkL
    have hRu : (naturalLimbs rm)[k.toNat]? = some ru := List.getElem?_eq_getElem hkR
    have hStepEq := cmpCode_prefix_step hLu hRu
    rw [hCmpEq] at hStepEq
    unfold compareAtLoopBody
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,


     List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_call_tw (terminatesWith_magnitudeLimb (part := .low) core memRel lRel hLu)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_magnitudeLimb (part := .high) core memRel lRel hLu)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_magnitudeLimb (part := .low) core memRel rRel hRu)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_magnitudeLimb (part := .high) core memRel rRel hRu)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,


     Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hH : limbHigh lu = limbHigh ru
    · rw [ifTrue hH, ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,


       List.getElem?_cons_succ,Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hL : limbLow lu = limbLow ru
      · have hLimbEq : lu = ru := (limb_eq_iff_parts lu ru).mpr ⟨hH, hL⟩
        rw [ifTrue hLimbEq] at hStepEq
        rw [ifTrue hL, ifTrue (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
         List.getElem?_cons_succ, List.getElem?_cons_zero,
          Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hk0 : k = 0
        · rw [ifTrue hk0, ifTrue (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
          have hExp0 : expected = 0 := by
            rw [hStepEq, hk0]; exact cmpCode_prefix_zero _ _
          exact hRet 0 hExp0.symm
        · rw [ifFalse hk0, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
          have hkPos : 0 < k.toNat := by
            by_contra h0; exact hk0 (UInt32.toNat_inj.mp (by change k.toNat = 0; omega))
          have hkGe : (1 : UInt32) ≤ k := by
            rw [UInt32.le_iff_toNat_le]; change 1 ≤ k.toNat; omega
          have hkSub : (k - 1).toNat = k.toNat - 1 := by
            rw [UInt32.toNat_sub_of_le k 1 hkGe]; rfl
          simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
           List.getElem?_cons_succ, List.getElem?_cons_zero,
            Wasm.wp_const_cons, Wasm.wp_sub_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,
            List.set_cons_succ, List.set_cons_zero, Wasm.wp_br_cons]
          refine ⟨⟨rfl, k - 1, limbLow lu, limbHigh lu, limbLow ru, limbHigh ru, rfl,
            by rw [hkSub]; omega, by rw [hkSub]; omega, ?_⟩, ?_⟩
          · rw [hkSub, show k.toNat - 1 + 1 = k.toNat by omega]; exact hStepEq.symm
          · simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero]; rw [hkSub]; omega
      · have hLimbNe : lu ≠ ru := fun h => hL (congrArg limbLow h)
        rw [ifFalse hLimbNe] at hStepEq
        rw [ifFalse hL, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,


         List.getElem?_cons_succ,Wasm.wp_ltU_cons]
        apply Wasm.wp_iff_cons rfl
        by_cases hLtL : limbLow lu < limbLow ru
        · have hLt : lu.toNat < ru.toNat := (limb_lt_iff_parts lu ru).mpr (.inr ⟨hH, hLtL⟩)
          rw [ifTrue hLt] at hStepEq
          rw [ifTrue hLtL, ifTrue (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
          exact hRet 1 hStepEq.symm
        · have hNotLt : ¬ lu.toNat < ru.toNat := by
            intro h; rcases (limb_lt_iff_parts lu ru).mp h with h1 | ⟨_, h2⟩
            · exact UInt32.lt_irrefl _ (hH ▸ h1)
            · exact hLtL h2
          rw [ifFalse hNotLt] at hStepEq
          rw [ifFalse hLtL, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
          simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
          exact hRet 2 hStepEq.symm
    · have hLimbNe : lu ≠ ru := fun h => hH (congrArg limbHigh h)
      rw [ifFalse hLimbNe] at hStepEq
      rw [ifFalse hH, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,


       List.getElem?_cons_succ,Wasm.wp_ltU_cons]
      apply Wasm.wp_iff_cons rfl
      by_cases hLtH : limbHigh lu < limbHigh ru
      · have hLt : lu.toNat < ru.toNat := (limb_lt_iff_parts lu ru).mpr (.inl hLtH)
        rw [ifTrue hLt] at hStepEq
        rw [ifTrue hLtH, ifTrue (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
        exact hRet 1 hStepEq.symm
      · have hNotLt : ¬ lu.toNat < ru.toNat := by
          intro h; rcases (limb_lt_iff_parts lu ru).mp h with h1 | ⟨hEqH, _⟩
          · exact hLtH h1
          · exact hH hEqH
        rw [ifFalse hNotLt] at hStepEq
        rw [ifFalse hLtH, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
        simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
        exact hRet 2 hStepEq.symm

private def compareProgram (magCountIdx compareAtIdx : Nat) : Wasm.Program := [
  .localGet 0, .localGet 1, .call magCountIdx, .localSet 4,
  .localGet 2, .localGet 3, .call magCountIdx, .localSet 5,
  .localGet 4, .localGet 5, .eq,
  .iff 0 0
    [.localGet 0, .localGet 1, .localGet 2, .localGet 3,
      .localGet 4, .const 1, .sub, .call compareAtIdx, .ret]
    [.localGet 4, .localGet 5, .ltU,
      .iff 0 0 [.const 1, .ret] [.const 2, .ret]]]

set_option maxRecDepth 8000 in
private theorem instructions_compare {sm : Fir.Wasm.Module} {magCountIdx compareAtIdx : Nat}
    (hMC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magCountIdx)
    (hCA : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareAtName) = some compareAtIdx) :
    FirTalos.instructions sm ResidentBigNumeric.compareFunction []
      ResidentBigNumeric.compareFunction.body =
      .ok (compareProgram magCountIdx compareAtIdx) := by
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] leftParam = some 0 := by simp [FirTalos.findFVar?]
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] leftFlavorParam = some 1 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam]
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] rightParam = some 2 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam]
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] rightFlavorParam = some 3 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam]
  have h4 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] leftCountLocal = some 4 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam, leftCountLocal]
  have h5 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] rightCountLocal = some 5 := by simp [FirTalos.findFVar?, leftParam, leftFlavorParam, rightParam, rightFlavorParam, leftCountLocal, rightCountLocal]
  simp [ResidentBigNumeric.compareFunction, compareProgram,
    FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h4, h5, hMC, hCA,
    Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_compare
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {lf lw rf rw : UInt32} {lm rm : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : MagWordRel s lf lw lm) (rRel : MagWordRel s rf rw rm) :
    TerminatesWith env n core.compareIdx store
      (.i32 rf :: .i32 rw :: .i32 lf :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 (cmpCode lm rm) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature core.compareAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact core.compareAdapted
    (instructions_compare core.magnitudeCountAt core.compareAtAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at
    core.compareNotImport core.compareInstalled
  rw [hBody]
  have hP : core.compareFn.params.length = 4 := by rw [paramsEq]; rfl
  have hL : core.compareFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : core.compareFn.results.length = 1 := by rw [resultsEq]; rfl
  have hRet : ∀ (c : UInt32), c = cmpCode lm rm →
      FirTalos.Correctness.FunctionBodyPost core.compareFn
        (.i32 rf :: .i32 rw :: .i32 lf :: .i32 lw :: tail)
        (fun final values => final = store ∧ values = .i32 (cmpCode lm rm) :: tail)
        (.Return store [.i32 c]) := by
    rintro c rfl
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  have hLenLLt := lRel.limbs_length_lt_u32
  have hLenRLt := rRel.limbs_length_lt_u32
  have hLenLPos : 0 < (naturalLimbs lm).length := List.length_pos_of_ne_nil (naturalLimbs_ne_nil lm)
  let lc := UInt32.ofNat (naturalLimbs lm).length
  let rc := UInt32.ofNat (naturalLimbs rm).length
  have hLcNat : lc.toNat = (naturalLimbs lm).length := UInt32.toNat_ofNat_of_lt' hLenLLt
  have hRcNat : rc.toNat = (naturalLimbs rm).length := UInt32.toNat_ofNat_of_lt' hLenRLt
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  simp only [compareProgram, List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw (terminatesWith_magnitudeCount core memRel lRel)
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_call_tw (terminatesWith_magnitudeCount core memRel rRel)
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

   List.set_cons_succ]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,


   Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hEq : lc = rc
  · have hLenEq : (naturalLimbs lm).length = (naturalLimbs rm).length := by
      rw [← hLcNat, ← hRcNat, hEq]
    rw [ifTrue hEq, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,



     List.getElem?_cons_zero, List.getElem?_cons_succ,
      Wasm.wp_const_cons, Wasm.wp_sub_cons]
    have hSubNat : (lc - 1).toNat = (naturalLimbs lm).length - 1 := by
      have h1 : (1 : UInt32) ≤ lc := by rw [UInt32.le_iff_toNat_le, hLcNat]; exact hLenLPos
      rw [UInt32.toNat_sub_of_le lc 1 h1, hLcNat]; rfl
    apply Wasm.wp_call_tw
      (terminatesWith_compareAt core memRel lRel rRel (idx := lc - 1)
        (by rw [hSubNat]; omega) (by rw [hSubNat, ← hLenEq]; omega))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_ret_cons]
    apply hRet
    rw [hSubNat, show (naturalLimbs lm).length - 1 + 1 = (naturalLimbs lm).length by omega,
      prefixValue_full (Nat.le_refl _), prefixValue_full (by rw [hLenEq]),
      naturalLimbs_value, naturalLimbs_value]
  · rw [ifFalse hEq, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,


     List.getElem?_cons_succ, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    by_cases hLt : lc < rc
    · have hLenLt : (naturalLimbs lm).length < (naturalLimbs rm).length := by
        rwa [UInt32.lt_iff_toNat_lt, hLcNat, hRcNat] at hLt
      have hValLt : lm < rm := naturalLimbs_length_lt_imp_lt hLenLt
      rw [ifTrue hLt, ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
      apply hRet; simp [cmpCode, Nat.ne_of_lt hValLt, hValLt]
    · have hLenGt : (naturalLimbs rm).length < (naturalLimbs lm).length := by
        have hNe : (naturalLimbs lm).length ≠ (naturalLimbs rm).length := by
          intro h; exact hEq (UInt32.toNat_inj.mp (by rw [hLcNat, hRcNat, h]))
        have hNotLt : ¬ (naturalLimbs lm).length < (naturalLimbs rm).length := by
          intro h; exact hLt (by rwa [UInt32.lt_iff_toNat_lt, hLcNat, hRcNat])
        omega
      have hValGt : rm < lm := naturalLimbs_length_lt_imp_lt hLenGt
      rw [ifFalse hLt, ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [Wasm.wp_const_cons, Wasm.wp_ret_cons]
      apply hRet; simp [cmpCode, Nat.ne_of_gt hValGt, Nat.not_lt_of_gt hValGt]

private theorem readUInt64_of_bytes_eq {m₁ m₂ : LinearMemory} {off : Nat} {v : UInt64}
    (hRead : m₁.readUInt64 off = .ok v)
    (hEq : ∀ k, k < 8 → m₂.readByte (off + k) = m₁.readByte (off + k)) :
    m₂.readUInt64 off = .ok v := by
  have hU32 : ∀ d w, m₁.readUInt32 (off + d) = .ok w → d + 4 ≤ 8 →
      m₂.readUInt32 (off + d) = .ok w := by
    intro d w hr hd
    simp only [LinearMemory.readUInt32, bind, Except.bind, pure, Except.pure] at hr ⊢
    have e0 := hEq d (by omega)
    have e1 := hEq (d + 1) (by omega)
    have e2 := hEq (d + 2) (by omega)
    have e3 := hEq (d + 3) (by omega)
    rw [show off + d + 1 = off + (d + 1) by omega,
        show off + d + 2 = off + (d + 2) by omega,
        show off + d + 3 = off + (d + 3) by omega] at hr ⊢
    rw [e0, e1, e2, e3]; exact hr
  simp only [LinearMemory.readUInt64, bind, Except.bind, pure, Except.pure] at hRead ⊢
  cases h0 : m₁.readUInt32 off with
  | error e => rw [h0] at hRead; cases hRead
  | ok lo =>
    rw [h0] at hRead
    cases h1 : m₁.readUInt32 (off + 4) with
    | error e => rw [h1] at hRead; cases hRead
    | ok hi =>
      rw [h1] at hRead
      have h0' : m₂.readUInt32 off = .ok lo := by simpa using hU32 0 lo (by simpa using h0) (by omega)
      have h1' : m₂.readUInt32 (off + 4) = .ok hi := hU32 4 hi h1 (by omega)
      rw [h0', h1']; exact hRead

/-- Transport `NaturalValidatorAdmission` across `Mirrors start s t` when the block's
bytes lie in `Own start s.released`. -/
theorem NaturalValidatorAdmission.of_mirrors {start : Nat} {s t : MemoryState}
    {addr : Word32} {x : Nat} {hdr : Header}
    (mir : Mirrors start s t)
    (adm : NaturalValidatorAdmission s addr x hdr)
    (hOwn : ∀ p, addr.value ≤ p → p < addr.value + hdr.allocationBytes.toNat → Own start s.released p) :
    NaturalValidatorAdmission t addr x hdr := by
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
  have hExt : addr.value + hdr.allocationBytes.toNat ≤ s.memory.size := hFacts.2.2.2.2.2
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat := hFacts.2.2.2.1
  have hBytes : ∀ p, addr.value ≤ p → p < addr.value + hdr.allocationBytes.toNat →
      t.memory.readByte p = s.memory.readByte p := fun p hLo hHi =>
    readByte_of_get (mir.bytes p (hOwn p hLo hHi) (by omega)) (by omega)
  refine
    { headerRead := readLiveHeader_of_bytes_eq mir.size adm.headerRead
        (fun p hLo hHi => hBytes p hLo (by omega))
      rawHeader := exactWords_of_bytes_eq adm.rawHeader
        (fun p hLo hHi => hBytes p hLo (by omega))
      addressBase := adm.addressBase
      headerKind := adm.headerKind
      marker := adm.marker
      limbCount := adm.limbCount
      reserved2 := adm.reserved2
      reserved3 := adm.reserved3
      allocationBytes := adm.allocationBytes
      limbAt := fun offset limb hAt => by
        have hLt : offset < (naturalLimbs x).length := (List.getElem?_eq_some_iff.mp hAt).1
        have hAlloc := adm.allocationBytes
        exact readUInt64_of_bytes_eq (adm.limbAt offset limb hAt) fun k hk =>
          hBytes _ (by omega) (by simp only [naturalLimbBytes] at hAlloc ⊢; omega)
      heapBacked := adm.heapBacked
      ownership := adm.ownership
      extent := by rw [mir.cursor]; exact adm.extent }

/-- Transport `IntegerValidatorAdmission` across `Mirrors start s t` when the block's
bytes lie in `Own start s.released`. -/
theorem IntegerValidatorAdmission.of_mirrors {start : Nat} {s t : MemoryState}
    {addr : Word32} {i : Int} {hdr : Header}
    (mir : Mirrors start s t)
    (adm : IntegerValidatorAdmission s addr i hdr)
    (hOwn : ∀ p, addr.value ≤ p → p < addr.value + hdr.allocationBytes.toNat → Own start s.released p) :
    IntegerValidatorAdmission t addr i hdr := by
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead
  have hExt : addr.value + hdr.allocationBytes.toNat ≤ s.memory.size := hFacts.2.2.2.2.2
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat := hFacts.2.2.2.1
  have hBytes : ∀ p, addr.value ≤ p → p < addr.value + hdr.allocationBytes.toNat →
      t.memory.readByte p = s.memory.readByte p := fun p hLo hHi =>
    readByte_of_get (mir.bytes p (hOwn p hLo hHi) (by omega)) (by omega)
  refine
    { headerRead := readLiveHeader_of_bytes_eq mir.size adm.headerRead
        (fun p hLo hHi => hBytes p hLo (by omega))
      rawHeader := exactWords_of_bytes_eq adm.rawHeader
        (fun p hLo hHi => hBytes p hLo (by omega))
      addressBase := adm.addressBase
      headerKind := adm.headerKind
      marker := adm.marker
      limbCount := adm.limbCount
      sign := adm.sign
      reserved3 := adm.reserved3
      allocationBytes := adm.allocationBytes
      limbAt := fun offset limb hAt => by
        have hLt : offset < (naturalLimbs (integerMagnitude i)).length :=
          (List.getElem?_eq_some_iff.mp hAt).1
        have hAlloc := adm.allocationBytes
        exact readUInt64_of_bytes_eq (adm.limbAt offset limb hAt) fun k hk =>
          hBytes _ (by omega) (by simp only [naturalLimbBytes] at hAlloc ⊢; omega)
      heapBacked := adm.heapBacked
      ownership := adm.ownership
      extent := by rw [mir.cursor]; exact adm.extent }


end FirTalos.Linking.NumericWords
