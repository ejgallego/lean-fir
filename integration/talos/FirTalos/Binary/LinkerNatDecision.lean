import Batteries.Tactic.OpenPrivate
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.PrimitiveTable
import Fir.Wasm.Concrete.IntegerAllocationCorrectness
import Fir.Wasm.Emit.ResidentBigNumeric
import FirTalos.Binary.HelperStays
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.LinkerSameMemory
import FirTalos.ConcreteResidentBigNumeric
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentNatDecision
import FirTalos.HostedExternalServiceBridge

/-!
# Resident `Nat`/`Int` decision external linking

Audits and proves end-to-end Talos Wasm execution refinement (`Wasm.TerminatesWith`
and `Linking.Operation`) plus `ResidentLinker` shipping/placement (`Kept`, `Group`,
`Still`, `Free`) for all six non-allocating `Nat`/`Int` comparison externals in
`ResidentNumeric` / `ResidentBigNumeric`:

- `Nat.decEq`, `Nat.decLt`, `Nat.decLe` (both direct `fir_big_ext_Nat_dec*` helper
  calls AND `ResidentBigNumeric.callSiteRewrites` inline call-site rewrites)
- `Int.decEq`, `Int.decLt`, `Int.decLe` (direct `fir_big_ext_Int_dec*` helper calls)

over BOTH canonical immediate tagged values AND canonical arbitrary-limb heap
`BigNat`/`BigInt` objects, matching `Fir.Compiler.Primitives.natTable` and
`Fir.Compiler.Primitives.intTable` with zero traps and unchanged memory/globals.

## Audit summary (`natTable` / `intTable` non-allocating boundary)

1. All 6 decision externals (`Nat.decEq`, `Nat.decLt`, `Nat.decLe`, `Int.decEq`,
   `Int.decLt`, `Int.decLe`) are non-allocating and semantically exact on every
   canonical immediate and arbitrary-limb heap operand (including the `-2^30`
   small-`Int` boundary `2147483649`, zero, multi-limb magnitudes, and both
   ordinary counted and persistent heap headers). Zero semantic discrepancies
   were found against `natTable` / `intTable`.
2. `Int.decEq`, `Int.decLt`, `Int.decLe` use `retypeRawResult` (temporary
   save/store/load/restore at linear-memory scratch word `0`), requiring only
   `0 < store.mem.pages` (automatic from `ResidentMemoryRel` + `FrontierInvariant`
   + `0 < heapCursor`) and restoring `store.mem` byte-for-byte on return.
3. Other `natTable`/`intTable` operations are allocating in general:
   - `Int.natAbs` allocates a heap `Natural` for every `|i| > 2^31 - 1`.
   - `Nat.log2` (`ResidentNatShift.log2Function`) calls `makeNatural` and allocates
     a 1-limb `Natural` whenever `limbCount > 2^25` (`log2 n ≥ 2^31`, which fits
     in ~268 MB of Wasm32 linear memory).
-/

set_option autoImplicit false

namespace FirTalos.Linking.NatDecision

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.LeanIR Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps

open private u32 valueParam leftParam rightParam flavorParam leftFlavorParam rightFlavorParam
  indexParam countLocal leftCountLocal rightCountLocal scaledLocal rawLocal savedScratchLocal
  decisionResultLocal leftLowLocal leftHighLocal rightLowLocal rightHighLocal
  compareLocal leftSignLocal rightSignLocal compareAtLoop
  equalsConst trapWhenTrue trapUnlessTrue load32 requireHeapAddress scale8 limbAddress
  dynamicLimbLoad requireOrdinaryOrPersistent requireReservedZero loadTopLow loadTopHigh
  requireTopNonzero requireCanonicalIntegerOneLimb integerHeapValidation integerLimbFunction
  loadMagnitude retypeRawResult retypeDecisionResult immediateNaturalDecision
  checkedNaturalDecision naturalDecisionBody naturalDecisionLocals decisionResultLocals
  from Fir.Wasm.Emit.ResidentBigNumeric

open private equalsConstProgram loadHeaderProgram requireOrdinaryOrPersistentProgram
  from FirTalos.ConcreteResidentBigNumeric

abbrev DecisionKind := ResidentBigNumeric.DecisionKind

private theorem ifTrue {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem ifFalse {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

/-! ## 1. Canonical `Nat` / `Int` value relations & `PrimitiveTable` bridge -/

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

/-- Exact boolean result of a `Nat` decision operation. -/
def natDecisionBool : DecisionKind → Nat → Nat → Bool
  | .eq, x, y => decide (x = y)
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)

/-- Exact boolean result of an `Int` decision operation. -/
def intDecisionBool : DecisionKind → Int → Int → Bool
  | .eq, x, y => decide (x = y)
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)

/-- Exact Wasm `i32` return lane (`1` for `true`, `0` for `false`). -/
def boolWord (b : Bool) : UInt32 := if b then 1 else 0

/-- Source declaration name for each `Nat` decision kind. -/
def natDecisionDecl : DecisionKind → Name
  | .eq => ``Nat.decEq
  | .lt => ``Nat.decLt
  | .le => ``Nat.decLe

/-- Source declaration name for each `Int` decision kind. -/
def intDecisionDecl : DecisionKind → Name
  | .eq => ``Int.decEq
  | .lt => ``Int.decLt
  | .le => ``Int.decLe

/-- Generated `ResidentBigNumeric` function for each `Nat` decision kind. -/
def natDecisionFunction : DecisionKind → Fir.Wasm.Function
  | .eq => ResidentBigNumeric.natDecEqFunction
  | .lt => ResidentBigNumeric.natDecLtFunction
  | .le => ResidentBigNumeric.natDecLeFunction

/-- Generated `ResidentBigNumeric` function for each `Int` decision kind. -/
def intDecisionFunction : DecisionKind → Fir.Wasm.Function
  | .eq => ResidentBigNumeric.intDecEqFunction
  | .lt => ResidentBigNumeric.intDecLtFunction
  | .le => ResidentBigNumeric.intDecLeFunction

/-- `natTable` agrees identically with `natDecisionBool` on canonical `Leaf.give` inputs. -/
theorem natTable_decision (kind : DecisionKind) (x y : Nat) :
    (natTable (natDecisionDecl kind)).bind (· [Leaf.give x, Leaf.give y]) =
      some (.scalar (.uint8 (if natDecisionBool kind x y then 1 else 0))) := by
  cases kind <;>
    simp only [natTable, natDecisionDecl, natDecisionBool, Option.bind_some] <;>
    rw [fn2_give] <;>
    rfl

/-- `intTable` agrees identically with `intDecisionBool` on canonical `Leaf.give` inputs. -/
theorem intTable_decision (kind : DecisionKind) (x y : Int) :
    (intTable (intDecisionDecl kind)).bind (· [Leaf.give x, Leaf.give y]) =
      some (.scalar (.uint8 (if intDecisionBool kind x y then 1 else 0))) := by
  cases kind <;>
    simp only [intTable, intDecisionDecl, intDecisionBool, Option.bind_some] <;>
    rw [fn2_give] <;>
    rfl

/-! ### 1a. Pure arithmetic & limb-comparison lemmas -/

/-- Exact 3-way magnitude comparison code emitted by `ResidentBigNumeric.compareFunction`:
`0` for equal, `1` for strictly less, `2` for strictly greater. -/
def cmpCode (a b : Nat) : UInt32 :=
  if a = b then 0 else if a < b then 1 else 2

theorem cmpCode_natDecision (kind : DecisionKind) (a b : Nat) :
    (match kind with
     | .eq => if cmpCode a b = 0 then (1 : UInt32) else 0
     | .lt => if cmpCode a b = 1 then 1 else 0
     | .le => if cmpCode a b < 2 then 1 else 0) =
      boolWord (natDecisionBool kind a b) := by
  cases kind <;> unfold cmpCode natDecisionBool boolWord
  · by_cases hEq : a = b
    · simp [hEq]
    · by_cases hLt : a < b <;> simp [hEq, hLt]
  · by_cases hEq : a = b
    · subst hEq; simp
    · by_cases hLt : a < b <;> simp [hEq, hLt]
  · by_cases hEq : a = b
    · subst hEq; simp
    · by_cases hLt : a < b
      · simp [hEq, hLt, Nat.le_of_lt hLt]
      · have hNotLe : ¬ a ≤ b := by omega
        simp [hEq, hLt, hNotLe]

theorem integerSign_lt_two (x : Int) : integerSign x < 2 := by
  cases x <;> simp [integerSign]

theorem int_eq_decision_word (x y : Int) :
    ((if cmpCode (integerMagnitude x) (integerMagnitude y) = 0 then (1 : UInt32) else 0) &&&
      (if integerSign x = integerSign y then 1 else 0)) =
      boolWord (intDecisionBool .eq x y) := by
  unfold cmpCode intDecisionBool boolWord
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      by_cases h : a = b
      · subst h; simp [integerSign, integerMagnitude]
      · by_cases hLt : a < b <;> simp [integerSign, integerMagnitude, h, hLt]
    | negSucc b =>
      simp only [integerSign, integerMagnitude]
      have hNe : (0 : UInt32) ≠ 1 := by decide
      simp [hNe]
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [integerSign, integerMagnitude]
      have hNe : (1 : UInt32) ≠ 0 := by decide
      simp [hNe]
    | negSucc b =>
      by_cases h : a = b
      · subst h; simp [integerSign, integerMagnitude]
      · have hNe1 : a + 1 ≠ b + 1 := by omega
        by_cases hLt : a + 1 < b + 1 <;> simp [integerSign, integerMagnitude, h,hLt]

theorem int_lt_decision_word (x y : Int) :
    (if integerSign x = integerSign y then
       if integerSign x ≠ 0 then
         if cmpCode (integerMagnitude x) (integerMagnitude y) = 2 then (1 : UInt32) else 0
       else
         if cmpCode (integerMagnitude x) (integerMagnitude y) = 1 then 1 else 0
     else integerSign x) =
      boolWord (intDecisionBool .lt x y) := by
  unfold cmpCode intDecisionBool boolWord
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      by_cases hEq : a = b
      · subst hEq; simp [integerSign, integerMagnitude]
      · by_cases hLt : a < b <;> simp [integerSign, integerMagnitude, hEq, hLt]
    | negSucc b =>
      have hNot : ¬ Int.ofNat a < Int.negSucc b := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      simp only [integerSign, decide_eq_false hNot]; rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have hLt : Int.negSucc a < Int.ofNat b := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      simp only [integerSign, decide_eq_true hLt]; rfl
    | negSucc b =>
      by_cases hEq : a = b
      · subst hEq; simp [integerSign, integerMagnitude]
      · have hNe1 : a + 1 ≠ b + 1 := by omega
        by_cases hLt : a + 1 < b + 1
        · have hNot : ¬ Int.negSucc a < Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [integerSign, integerMagnitude, hNe1, hLt, decide_eq_false hNot, ↓reduceIte]; rfl
        · have hYes : Int.negSucc a < Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [integerSign, integerMagnitude, hNe1, hLt, decide_eq_true hYes, ↓reduceIte]; rfl

theorem int_le_decision_word (x y : Int) :
    (if integerSign x = integerSign y then
       if integerSign x ≠ 0 then
         if (if cmpCode (integerMagnitude x) (integerMagnitude y) = 1 then (1 : UInt32) else 0) = 0 then 1 else 0
       else
         if cmpCode (integerMagnitude x) (integerMagnitude y) < 2 then 1 else 0
     else integerSign x) =
      boolWord (intDecisionBool .le x y) := by
  unfold cmpCode intDecisionBool boolWord
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      by_cases hEq : a = b
      · subst hEq; simp [integerSign, integerMagnitude]
      · by_cases hLt : a < b
        · have hLe : Int.ofNat a ≤ Int.ofNat b := by
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          simp only [integerSign, integerMagnitude, hEq, hLt, decide_eq_true hLe, ↓reduceIte]; rfl
        · have hNotLe : ¬ Int.ofNat a ≤ Int.ofNat b := by
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
          simp only [integerSign, integerMagnitude, hEq, hLt, decide_eq_false hNotLe, ↓reduceIte]; rfl
    | negSucc b =>
      have hNot : ¬ Int.ofNat a ≤ Int.negSucc b := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      simp only [integerSign, decide_eq_false hNot]; rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      have hLe : Int.negSucc a ≤ Int.ofNat b := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      simp only [integerSign, decide_eq_true hLe]; rfl
    | negSucc b =>
      by_cases hEq : a = b
      · subst hEq; simp [integerSign, integerMagnitude]
      · have hNe1 : a + 1 ≠ b + 1 := by omega
        by_cases hLt : a + 1 < b + 1
        · have hNot : ¬ Int.negSucc a ≤ Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [integerSign, integerMagnitude, hNe1, hLt, decide_eq_false hNot, ↓reduceIte]; rfl
        · have hYes : Int.negSucc a ≤ Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [integerSign, integerMagnitude, hNe1, hLt, decide_eq_true hYes, ↓reduceIte]; rfl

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
  simp only [UInt32.lt_iff_toNat_lt, UInt32.ext_iff]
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

theorem immediate_nat_decision_eq_semantic (kind : DecisionKind) (a b : Nat)
    (ha : a ≤ Fir.LeanIR.Impure.maxTaggedPayload)
    (hb : b ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    let wa := UInt32.ofNat (Word32.encodeImmediate a ha).value
    let wb := UInt32.ofNat (Word32.encodeImmediate b hb).value
    (match kind with
     | .eq => if wa = wb then (1 : UInt32) else 0
     | .lt => if wa < wb then 1 else 0
     | .le => if wa ≤ wb then 1 else 0) = boolWord (natDecisionBool kind a b) := by
  intro wa wb
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  have h32 : UInt32.size = 2 ^ 32 := rfl
  have hWaV : (Word32.encodeImmediate a ha).value = a * 2 + 1 := rfl
  have hWbV : (Word32.encodeImmediate b hb).value = b * 2 + 1 := rfl
  have hWa : wa.toNat = a * 2 + 1 := by
    simp only [wa, hWaV]; exact UInt32.toNat_ofNat_of_lt' (by omega)
  have hWb : wb.toNat = b * 2 + 1 := by
    simp only [wb, hWbV]; exact UInt32.toNat_ofNat_of_lt' (by omega)
  cases kind <;> simp only [natDecisionBool, boolWord, UInt32.ext_iff, UInt32.lt_iff_toNat_lt,
    UInt32.le_iff_toNat_le, hWa, hWb]
  · by_cases h : a = b <;> simp [h]
  · by_cases h : a < b <;> simp [h]
  · by_cases h : a ≤ b <;> simp [h]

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
  have hVal : FirTalos.findFVar? [(valueParam, AbiKind.tobject)] valueParam = some 0 := by decide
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
  have hVal : FirTalos.findFVar? [(valueParam, AbiKind.tobject)] valueParam = some 0 := by decide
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
      valueParam = some 0 := by decide
  have hI : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (indexParam, AbiKind.uint32), (scaledLocal, AbiKind.uint32)]
      indexParam = some 1 := by decide
  have hS : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (indexParam, AbiKind.uint32), (scaledLocal, AbiKind.uint32)]
      scaledLocal = some 2 := by decide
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

private def validateIntegerProgram (validateCommonIdx naturalLowIdx naturalHighIdx : Nat) :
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
private theorem instructions_validateInteger {sm : Fir.Wasm.Module}
    {validateCommonIdx naturalLowIdx naturalHighIdx : Nat}
    (hVC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateCommonName) = some validateCommonIdx)
    (hNL : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalLowName) = some naturalLowIdx)
    (hNH : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalHighName) = some naturalHighIdx) :
    FirTalos.instructions sm ResidentBigNumeric.validateIntegerFunction []
      ResidentBigNumeric.validateIntegerFunction.body =
      .ok (validateIntegerProgram validateCommonIdx naturalLowIdx naturalHighIdx) := by
  have hV : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (countLocal, AbiKind.uint32)] valueParam = some 0 := by decide
  have hC : FirTalos.findFVar?
      [(valueParam, AbiKind.tobject), (countLocal, AbiKind.uint32)] countLocal = some 1 := by decide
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
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] leftFlavorParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] rightParam = some 2 := by decide
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] rightFlavorParam = some 3 := by decide
  have h4 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] indexParam = some 4 := by decide
  have h5 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] leftLowLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] leftHighLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] rightLowLocal = some 7 := by decide
  have h8 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (indexParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32)] rightHighLocal = some 8 := by decide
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
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] leftFlavorParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] rightParam = some 2 := by decide
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] rightFlavorParam = some 3 := by decide
  have h4 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] leftCountLocal = some 4 := by decide
  have h5 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftCountLocal, AbiKind.uint32), (rightCountLocal, AbiKind.uint32)] rightCountLocal = some 5 := by decide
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

/-! ## 3. Top-level `*_runs` and `Linking.Operation` for all 6 `Nat`/`Int` decisions -/

/-! ### 3a. `Nat.decEq`, `Nat.decLt`, `Nat.decLe` (`natDecision_runs`) -/

private def natDecisionFallbackProgram (validateNatIdx compareIdx : Nat) (kind : DecisionKind) :
    Wasm.Program :=
  [.localGet 0, .call validateNatIdx,
   .localGet 1, .call validateNatIdx,
   .localGet 0, .const 0, .localGet 1, .const 0, .call compareIdx, .localSet 3] ++
  (match kind with
   | .eq => [.localGet 3, .const 0, .eq]
   | .lt => [.localGet 3, .const 1, .eq]
   | .le => [.localGet 3, .const 2, .ltU]) ++
  [.localSet 2]

private def natDecisionProgram (validateNatIdx compareIdx : Nat) (kind : DecisionKind) :
    Wasm.Program :=
  ResidentPrimitives.immediateNaturalPairDispatch 0 1
    (ResidentNatDecision.immediateDecisionProgram kind 0 1 2)
    (natDecisionFallbackProgram validateNatIdx compareIdx kind) ++
  ResidentNatDecision.decisionResultProgram 2

set_option maxRecDepth 12000 in
private theorem instructions_natDecision {sm : Fir.Wasm.Module}
    {validateNatIdx compareIdx : Nat} (kind : DecisionKind)
    (hVN : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some validateNatIdx)
    (hCmp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareName) = some compareIdx) :
    FirTalos.instructions sm (natDecisionFunction kind) [] (natDecisionFunction kind).body =
      .ok (natDecisionProgram validateNatIdx compareIdx kind) := by
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rawLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] compareLocal = some 3 := by decide
  cases kind <;>
    simp [natDecisionFunction, ResidentBigNumeric.natDecEqFunction,
      ResidentBigNumeric.natDecLtFunction, ResidentBigNumeric.natDecLeFunction,
      naturalDecisionBody, naturalDecisionLocals, ResidentBigNumeric.withImmediateNaturalPair,
      ResidentBigNumeric.bothImmediateNaturals, immediateNaturalDecision,
      checkedNaturalDecision, retypeDecisionResult, natDecisionProgram,
      natDecisionFallbackProgram, ResidentPrimitives.immediateNaturalPairDispatch,
      ResidentPrimitives.immediateNaturalPairTest,
      ResidentNatDecision.immediateDecisionProgram, ResidentPrimitives.immediateNaturalDecision,
      ResidentNatDecision.decisionResultProgram,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, hVN, hCmp,
      Bind.bind, Except.bind, pure, Except.pure]

/-- Executing any of `ResidentBigNumeric.natDecEqFunction`, `natDecLtFunction`,
`natDecLeFunction` on canonical `NatWordRel`-related operands (immediate or
arbitrary-limb heap `BigNat`) terminates deterministically, preserves memory and
globals (`final = store`), and returns `boolWord (natDecisionBool kind x y)`. -/
theorem natDecision_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : NatDecisionCoreInstalled sm n) {kind : DecisionKind}
    {g : Wasm.Function} {i : Nat} {s : MemoryState} {store : Wasm.Store host}
    {lw rw : UInt32} {x y : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (lRel : NatWordRel s lw x) (rRel : NatWordRel s rw y) :
    TerminatesWith env n i store (.i32 rw :: .i32 lw :: tail)
      (fun final values =>
        final = store ∧ values = .i32 (boolWord (natDecisionBool kind x y)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact adapted
    (instructions_natDecision kind core.validateNaturalAt core.compareAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  have hP : g.params.length = 2 := by rw [paramsEq]; cases kind <;> rfl
  have hL : g.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [localsEq]; cases kind <;> rfl
  have hR : g.results.length = 1 := by rw [resultsEq]; cases kind <;> rfl
  have hSuffix : ∀ (c : UInt32) (res : UInt32), res = boolWord (natDecisionBool kind x y) →
      Wasm.wp n (ResidentNatDecision.decisionResultProgram 2 ++
          FirTalos.functionTerminal sm (natDecisionFunction kind))
        (FirTalos.Correctness.FunctionBodyPost g (.i32 rw :: .i32 lw :: tail)
          (fun final values =>
            final = store ∧ values = .i32 (boolWord (natDecisionBool kind x y)) :: tail))
        store ⟨[.i32 lw, .i32 rw], [.i32 res, .i32 c], []⟩ env := by
    rintro c res rfl
    simp only [ResidentNatDecision.decisionResultProgram, List.cons_append, List.nil_append,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons]
    change Wasm.wp n (ResidentPrimitives.unsignedI32RoundTrip ++
        (.ret :: FirTalos.functionTerminal sm (natDecisionFunction kind))) _ store _ env
    apply ResidentPrimitives.wp_unsignedI32RoundTrip
      (locals := ⟨[.i32 lw, .i32 rw], [.i32 (boolWord (natDecisionBool kind x y)), .i32 c], []⟩)
      (tail := [])
    simp only [Wasm.wp_ret_cons]
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  unfold natDecisionProgram ResidentPrimitives.immediateNaturalPairDispatch
    ResidentPrimitives.immediateNaturalPairTest
  simp only [List.cons_append, List.nil_append,
    Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons,
   List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hBoth : ((1 &&& rw) &&& (1 &&& lw)) ≠ 0
  · rw [ifTrue hBoth]
    cases lRel with
    | heap addr _ hdr adm =>
      have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead).1
      rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth
      simp at hBoth
    | immediate x hx =>
      cases rRel with
      | heap addr _ hdr adm =>
        have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts s addr hdr adm.headerRead).1
        rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth
        simp at hBoth
      | immediate y hy =>
        have hImm := immediate_nat_decision_eq_semantic kind x y hx hy
        dsimp only at hImm
        cases kind <;>
          simp only [ResidentNatDecision.immediateDecisionProgram,
            ResidentPrimitives.immediateNaturalDecision, List.cons_append, List.nil_append,
            Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

            List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_eq_cons, Wasm.wp_ltU_cons,
            Wasm.wp_leU_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,

           Wasm.wp_nil, List.take_zero, List.drop_zero]
        · exact hSuffix 0 _ hImm
        · exact hSuffix 0 _ hImm
        · exact hSuffix 0 _ hImm
  · rw [ifFalse hBoth]
    unfold natDecisionFallbackProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateNatural core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

      List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons]
    apply Wasm.wp_call_tw (terminatesWith_compare core.toCompareCoreInstalled memRel (MagWordRel.ofNat lRel) (MagWordRel.ofNat rRel))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    have hCmpDec := cmpCode_natDecision kind x y
    cases kind <;>
      simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,


       Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_ltU_cons,
        Wasm.wp_localSet_cons, Wasm.Locals.set?,

        Wasm.wp_nil, List.take_zero, List.drop_zero]
    · exact hSuffix _ _ hCmpDec
    · exact hSuffix _ _ hCmpDec
    · exact hSuffix _ _ hCmpDec

private theorem wp_retypeRaw_append
    {α : Type} {module : Wasm.Module} {env : Wasm.HostEnv α}
    {Q : Wasm.Assertion α} {store : Wasm.Store α}
    {initial afterRaw afterSaved afterResult : Wasm.Locals}
    {rawIndex savedIndex resultIndex : Nat} {rawValue : UInt32}
    {tail : List Value} {rest : Wasm.Program}
    (pagesPositive : 0 < store.mem.pages)
    (rawNeSaved : rawIndex ≠ savedIndex)
    (savedNeResult : savedIndex ≠ resultIndex)
    (rawSet :
      ({ initial with values := .i32 rawValue :: tail }).set?
          rawIndex (.i32 rawValue) = some afterRaw)
    (savedSet :
      ({ afterRaw with values := .i32 (store.mem.read32 0) :: tail }).set?
          savedIndex (.i32 (store.mem.read32 0)) = some afterSaved)
    (resultSet :
      ({ afterSaved with values := .i32 rawValue :: tail }).set?
          resultIndex (.i32 rawValue) = some afterResult)
    (returned : Q (.Return store (.i32 rawValue :: tail))) :
    Wasm.wp module
      (ResidentNat.retypeRawObjectResultProgram rawIndex savedIndex resultIndex ++ rest) Q store
      { initial with values := .i32 rawValue :: tail } env := by
  have scratchInBounds :
      ¬((0 : UInt32).toNat + (0 : UInt32).toNat + 4 > store.mem.pages * 65536) := by
    simp; omega
  have scratchAfterWriteInBounds :
      ¬((0 : UInt32).toNat + (0 : UInt32).toNat + 4 >
        (store.mem.write32 0 rawValue).pages * 65536) := by
    simpa [Wasm.Mem.write32] using scratchInBounds
  have rawUpdate := FirTalos.Correctness.localUpdate_of_set? rawSet
  have savedUpdate := FirTalos.Correctness.localUpdate_of_set? savedSet
  have resultUpdate := FirTalos.Correctness.localUpdate_of_set? resultSet
  have rawGet : ({ afterSaved with values := .i32 0 :: tail }).get rawIndex =
      some (.i32 rawValue) := by
    simpa using (savedUpdate.2 rawNeSaved).trans rawUpdate.1
  have savedGet : ({ afterResult with values := .i32 0 :: tail }).get savedIndex =
      some (.i32 (store.mem.read32 0)) := by
    simpa using (resultUpdate.2 savedNeResult).trans savedUpdate.1
  have resultGet : ({ afterResult with values := tail }).get resultIndex =
      some (.i32 rawValue) := by
    simpa using resultUpdate.1
  unfold ResidentNat.retypeRawObjectResultProgram
  simp only [List.cons_append, List.nil_append, Wasm.wp_localSet_cons, rawSet,
    Wasm.wp_const_cons, Wasm.wp_load32_cons, UInt32.add_zero, scratchInBounds, ↓reduceIte,
    Wasm.wp_localGet_cons, savedSet, rawGet, Wasm.wp_store32_cons, scratchAfterWriteInBounds,
    ResidentMemoryRel.read32_write32_self, resultSet, savedGet, resultGet, Wasm.wp_ret_cons]
  simpa only [ResidentMemoryRel.write32_restore] using returned

/-! ### 3b. `Int.decEq`, `Int.decLt`, `Int.decLe` (`intDecision_runs`) -/

private def intDecEqProgram (validateIntIdx intSignIdx compareIdx : Nat) : Wasm.Program := [
  .localGet 0, .call validateIntIdx,
  .localGet 1, .call validateIntIdx,
  .localGet 0, .call intSignIdx, .localSet 5,
  .localGet 1, .call intSignIdx, .localSet 6,
  .localGet 0, .const 1, .localGet 1, .const 1, .call compareIdx, .localSet 7,
  .localGet 5, .localGet 6, .eq,
  .localGet 7, .eqz, .and] ++
  ResidentNat.retypeRawObjectResultProgram 2 3 4

private def intDecLtProgram (validateIntIdx intSignIdx compareIdx : Nat) : Wasm.Program := [
  .localGet 0, .call validateIntIdx,
  .localGet 1, .call validateIntIdx,
  .localGet 0, .call intSignIdx, .localSet 5,
  .localGet 1, .call intSignIdx, .localSet 6,
  .localGet 5, .localGet 6, .eq,
  .iff 0 0
    [.localGet 0, .const 1, .localGet 1, .const 1, .call compareIdx, .localSet 7,
      .localGet 5,
      .iff 0 0
        [.localGet 7, .const 2, .eq, .localSet 2]
        [.localGet 7, .const 1, .eq, .localSet 2]]
    [.localGet 5, .localSet 2],
  .localGet 2] ++
  ResidentNat.retypeRawObjectResultProgram 2 3 4

private def intDecLeProgram (validateIntIdx intSignIdx compareIdx : Nat) : Wasm.Program := [
  .localGet 0, .call validateIntIdx,
  .localGet 1, .call validateIntIdx,
  .localGet 0, .call intSignIdx, .localSet 5,
  .localGet 1, .call intSignIdx, .localSet 6,
  .localGet 5, .localGet 6, .eq,
  .iff 0 0
    [.localGet 0, .const 1, .localGet 1, .const 1, .call compareIdx, .localSet 7,
      .localGet 5,
      .iff 0 0
        [.localGet 7, .const 1, .eq, .eqz, .localSet 2]
        [.localGet 7, .const 2, .ltU, .localSet 2]]
    [.localGet 5, .localSet 2],
  .localGet 2] ++
  ResidentNat.retypeRawObjectResultProgram 2 3 4

private def intDecisionProgram (validateIntIdx intSignIdx compareIdx : Nat) :
    DecisionKind → Wasm.Program
  | .eq => intDecEqProgram validateIntIdx intSignIdx compareIdx
  | .lt => intDecLtProgram validateIntIdx intSignIdx compareIdx
  | .le => intDecLeProgram validateIntIdx intSignIdx compareIdx

set_option maxRecDepth 16000 in
private theorem instructions_intDecision {sm : Fir.Wasm.Module}
    {validateIntIdx intSignIdx compareIdx : Nat} (kind : DecisionKind)
    (hVI : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateIntegerName) = some validateIntIdx)
    (hIS : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerSignName) = some intSignIdx)
    (hCmp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.compareName) = some compareIdx) :
    FirTalos.instructions sm (intDecisionFunction kind) [] (intDecisionFunction kind).body =
      .ok (intDecisionProgram validateIntIdx intSignIdx compareIdx kind) := by
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rawLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] savedScratchLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] decisionResultLocal = some 4 := by decide
  have h5 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] leftSignLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] rightSignLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (rightParam, AbiKind.tobject), (rawLocal, AbiKind.uint32), (savedScratchLocal, AbiKind.uint32), (decisionResultLocal, AbiKind.uint8), (leftSignLocal, AbiKind.uint32), (rightSignLocal, AbiKind.uint32), (compareLocal, AbiKind.uint32)] compareLocal = some 7 := by decide
  cases kind <;>
    simp [intDecisionFunction, ResidentBigNumeric.intDecEqFunction,
      ResidentBigNumeric.intDecLtFunction, ResidentBigNumeric.intDecLeFunction,
      retypeRawResult, decisionResultLocals, intDecisionProgram,
      intDecEqProgram, intDecLtProgram, intDecLeProgram,
      ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h4, h5, h6, h7,
      hVI, hIS, hCmp, Bind.bind, Except.bind, pure, Except.pure]

/-- Executing any of `ResidentBigNumeric.intDecEqFunction`, `intDecLtFunction`,
`intDecLeFunction` on canonical `IntWordRel`-related operands (immediate or
arbitrary-limb heap `BigInt`, with `0 < store.mem.pages` for scratch retype)
terminates deterministically, restores linear memory byte-for-byte (`final = store`),
and returns `boolWord (intDecisionBool kind x y)`. -/
theorem intDecision_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntDecisionCoreInstalled sm n) {kind : DecisionKind}
    {g : Wasm.Function} {i : Nat} {s : MemoryState} {store : Wasm.Store host}
    {lw rw : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (pagesPos : 0 < store.mem.pages)
    (adapted : FirTalos.function sm (intDecisionFunction kind) = .ok g)
    (notImport : n.imports[i]? = none)
    (found : n.funcs[i - n.imports.length]? = some g)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y) :
    TerminatesWith env n i store (.i32 rw :: .i32 lw :: tail)
      (fun final values =>
        final = store ∧ values = .i32 (boolWord (intDecisionBool kind x y)) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature adapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact adapted
    (instructions_intDecision kind core.validateIntegerAt core.integerSignAt core.compareAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImport found
  rw [hBody]
  have hP : g.params.length = 2 := by rw [paramsEq]; cases kind <;> rfl
  have hL : g.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; cases kind <;> rfl
  have hR : g.results.length = 1 := by rw [resultsEq]; cases kind <;> rfl
  have hRetype : ∀ (l2 l3 l4 l5 l6 l7 rawVal : UInt32),
      rawVal = boolWord (intDecisionBool kind x y) →
      Wasm.wp n (ResidentNat.retypeRawObjectResultProgram 2 3 4 ++
          FirTalos.functionTerminal sm (intDecisionFunction kind))
        (FirTalos.Correctness.FunctionBodyPost g (.i32 rw :: .i32 lw :: tail)
          (fun final values =>
            final = store ∧ values = .i32 (boolWord (intDecisionBool kind x y)) :: tail))
        store ⟨[.i32 lw, .i32 rw], [.i32 l2, .i32 l3, .i32 l4, .i32 l5, .i32 l6, .i32 l7], [.i32 rawVal]⟩ env := by
    rintro l2 l3 l4 l5 l6 l7 rawVal rfl
    apply wp_retypeRaw_append
      (module := n) (env := env) (store := store)
      (initial := ⟨[.i32 lw, .i32 rw], [.i32 l2, .i32 l3, .i32 l4, .i32 l5, .i32 l6, .i32 l7], []⟩)
      (rawIndex := 2) (savedIndex := 3) (resultIndex := 4)
      (rawValue := boolWord (intDecisionBool kind x y)) (tail := [])
      pagesPos (by decide) (by decide)
      (by simp [Wasm.Locals.set?]; rfl) (by simp [Wasm.Locals.set?]; rfl) (by simp [Wasm.Locals.set?]; rfl)
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  cases kind with
  | eq =>
    unfold intDecisionProgram intDecEqProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,

     Wasm.wp_const_cons]
    apply Wasm.wp_call_tw (terminatesWith_compare core.toCompareCoreInstalled memRel (MagWordRel.ofInt lRel) (MagWordRel.ofInt rRel))
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,



      Wasm.wp_eq_cons, Wasm.wp_eqz_cons, Wasm.wp_and_cons]
    exact hRetype _ _ _ _ _ _ _ (int_eq_decision_word x y)
  | lt =>
    unfold intDecisionProgram intDecLtProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,


     Wasm.wp_eq_cons]
    have hDec := int_lt_decision_word x y
    apply Wasm.wp_iff_cons rfl
    by_cases hSign : integerSign x = integerSign y
    · rw [ifTrue hSign] at hDec ⊢
      rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (terminatesWith_compare core.toCompareCoreInstalled memRel (MagWordRel.ofInt lRel) (MagWordRel.ofInt rRel))
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

       List.set_cons_succ]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
      apply Wasm.wp_iff_cons rfl
      by_cases hNeg : integerSign x ≠ 0
      · rw [ifTrue hNeg] at hDec ⊢
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

          List.getElem?_cons_succ,Wasm.wp_const_cons, Wasm.wp_eq_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?,
         Wasm.wp_nil]
        exact hRetype _ _ _ _ _ _ _ hDec
      · rw [ifFalse hNeg] at hDec ⊢
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

          List.getElem?_cons_succ,Wasm.wp_const_cons, Wasm.wp_eq_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?,
         Wasm.wp_nil]
        exact hRetype _ _ _ _ _ _ _ hDec
    · rw [ifFalse hSign] at hDec ⊢
      rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

        List.getElem?_cons_succ,
        Wasm.wp_localSet_cons, Wasm.Locals.set?,
       Wasm.wp_nil]
      exact hRetype _ _ _ _ _ _ _ hDec
  | le =>
    unfold intDecisionProgram intDecLeProgram
    simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons,
      List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_validateInteger core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
     List.getElem?_cons_zero]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel lRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
    apply Wasm.wp_call_tw (terminatesWith_integerSign core memRel rRel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

     List.set_cons_succ]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get,


     Wasm.wp_eq_cons]
    have hDec := int_le_decision_word x y
    apply Wasm.wp_iff_cons rfl
    by_cases hSign : integerSign x = integerSign y
    · rw [ifTrue hSign] at hDec ⊢
      rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

        List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw (terminatesWith_compare core.toCompareCoreInstalled memRel (MagWordRel.ofInt lRel) (MagWordRel.ofInt rRel))
      rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,

       List.set_cons_succ]
      simp only [Wasm.wp_localGet_cons, Wasm.Locals.get]
      apply Wasm.wp_iff_cons rfl
      by_cases hNeg : integerSign x ≠ 0
      · rw [ifTrue hNeg] at hDec ⊢
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

          List.getElem?_cons_succ,Wasm.wp_const_cons, Wasm.wp_eq_cons,
          Wasm.wp_eqz_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?,

         Wasm.wp_nil]
        exact hRetype _ _ _ _ _ _ _ hDec
      · rw [ifFalse hNeg] at hDec ⊢
        simp only [List.take_zero, List.drop_zero, List.nil_append,
          Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

          List.getElem?_cons_succ,Wasm.wp_const_cons, Wasm.wp_ltU_cons,
          Wasm.wp_localSet_cons, Wasm.Locals.set?,
         Wasm.wp_nil]
        exact hRetype _ _ _ _ _ _ _ hDec
    · rw [ifFalse hSign] at hDec ⊢
      rw [ifFalse (by decide : ¬ (0 : UInt32) ≠ 0)]
      simp only [List.take_zero, List.drop_zero, List.nil_append,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,

        List.getElem?_cons_succ,
        Wasm.wp_localSet_cons, Wasm.Locals.set?,
       Wasm.wp_nil]
      exact hRetype _ _ _ _ _ _ _ hDec

/-! ### 3c. `Linking.Operation` for all 6 decisions (direct call + inline Nat call-site rewrite) -/

/-- Specification of a hosted external `HostFn Host` implementing `natTable (natDecisionDecl kind)`
on canonical `NatWordRel` arguments (preserving store up to `clearFailure` or any `R`-preserving
metadata step). -/
def NatDecisionHostSpec (R : Store Host → Store Unit → Prop)
    (kind : DecisionKind) (hf : HostFn Host) : Prop :=
  ∀ {a a' : Store Host} {b : Store Unit} {args vs : List Value},
    R a b → hf.invoke a args = .Return vs a' →
    ∃ lw rw x y,
      args = [.i32 lw, .i32 rw] ∧
      NatWordRel a.host.runtime.heap lw x ∧
      NatWordRel a.host.runtime.heap rw y ∧
      vs = [.i32 (boolWord (natDecisionBool kind x y))] ∧
      R a' b

/-- Specification of a hosted external `HostFn Host` implementing `intTable (intDecisionDecl kind)`
on canonical `IntWordRel` arguments. -/
def IntDecisionHostSpec (R : Store Host → Store Unit → Prop)
    (kind : DecisionKind) (hf : HostFn Host) : Prop :=
  ∀ {a a' : Store Host} {b : Store Unit} {args vs : List Value},
    R a b → hf.invoke a args = .Return vs a' →
    ∃ lw rw x y,
      args = [.i32 lw, .i32 rw] ∧
      IntWordRel a.host.runtime.heap lw x ∧
      IntWordRel a.host.runtime.heap rw y ∧
      vs = [.i32 (boolWord (intDecisionBool kind x y))] ∧
      R a' b

/-- Direct-call `Linking.Operation` for `Nat.decEq`, `Nat.decLt`, and `Nat.decLe`
(`ResidentBigNumeric.natDecEqFunction` / `natDecLtFunction` / `natDecLeFunction`). -/
theorem operation_natDecision {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {kind : DecisionKind} {imp : ImportDecl} {hf : HostFn Host}
    {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (spec : NatDecisionHostSpec R kind hf)
    (fault : ReadFault R ends hf)
    (closed : n.imports = []) (emitted : Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some hf) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  obtain ⟨lw, rw, x, y, rfl, hL, hR, rfl, rel'⟩ := spec rel ran
  refine .inl ?_
  have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := g) (i := i) (tail := tail)
    (memory rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, rel'⟩
  simp [hOut, resultsLen]

/-- Direct-call `Linking.Operation` for `Int.decEq`, `Int.decLt`, and `Int.decLe`
(`ResidentBigNumeric.intDecEqFunction` / `intDecLtFunction` / `intDecLeFunction`). -/
theorem operation_intDecision {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i : Nat} {kind : DecisionKind} {imp : ImportDecl} {hf : HostFn Host}
    {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (pages : ∀ {a b}, R a b → 0 < b.mem.pages)
    (spec : IntDecisionHostSpec R kind hf)
    (fault : ReadFault R ends hf)
    (closed : n.imports = []) (emitted : Emitted n)
    (core : IntDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (intDecisionFunction kind) = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some hf) :
    Operation m n env R view full ends z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended (fault rel trap))
  intro a a' b args vs tail rel ran
  obtain ⟨lw, rw, x, y, rfl, hL, hR, rfl, rel'⟩ := spec rel ran
  refine .inl ?_
  have hRuns := intDecision_runs (env := {}) core (kind := kind) (g := g) (i := i) (tail := tail)
    (memory rel) (pages rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, rel'⟩
  simp [hOut, resultsLen]

/-- Adapted Talos program for `ResidentBigNumeric.natDecisionCallSiteBody` in a caller
with 3 scratch locals `(leftIdx, rightIdx, resIdx)` and fallback helper index `fallbackIdx`. -/
def natDecisionCallSiteProgram (fallbackIdx leftIdx rightIdx resIdx : Nat)
    (kind : DecisionKind) : Wasm.Program := [
  .localSet rightIdx,
  .localSet leftIdx,
  .localGet leftIdx, .const 1, .and,
  .localGet rightIdx, .const 1, .and,
  .and,
  .iff 0 0
    [.localGet leftIdx, .localGet rightIdx,
      (match kind with | .eq => .eq | .lt => .ltU | .le => .leU),
      .extendUI32, .wrapI64, .localSet resIdx]
    [.localGet leftIdx, .localGet rightIdx, .call fallbackIdx, .localSet resIdx],
  .localGet resIdx]

private theorem walk_step {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {depth : Nat} {b : Store Unit} {x y z : StructuredWasmState Unit}
    (step : StructuredWasmStep n {} x y) (hStore : y.store = b)
    (rest : Walk n (Quiet view depth b) (Quiet view depth b) y z) :
    Walk n (Quiet view depth b) (Quiet view depth b) x z :=
  .before step (.inr (congrArg view hStore)) rest

private theorem walk_call_same {V : Type} {n : Wasm.Module} {view : Store Unit → V}
    {b : Store Unit} {i fuel : Nat} {s : Locals} {vs' : List Value}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (closed : n.imports = []) (emitted : Emitted n)
    (ran : Wasm.run fuel n i b s.values {} = .Success vs' b) :
    Walk n (Quiet view (Binary.Endless.callDepth frames) b)
      (Quiet view (Binary.Endless.callDepth frames) b)
      ⟨b, .running s (.call i :: rest), frames⟩
      ⟨b, .running { s with values := vs' } rest, frames⟩ := by
  obtain ⟨count, path⟩ := run_steps (rest := []) (frames := []) emitted ran
  generalize e : (⟨b, .running { s with values := vs' } [], []⟩ : StructuredWasmState Unit) = y at path
  have store : y.store = b := by rw [← e]
  cases path with
  | refl => exact absurd (congrArg StructuredWasmState.control e) (by simp)
  | cons first tail =>
    cases first with
    | atomic atom => exact atom.elim
    | importedCall imp => rw [closed] at imp; simp at imp
    | enterCall none' found' =>
      have := lift_path tail (by rw [← e]) rest frames
        (old := Quiet view (Binary.Endless.callDepth frames) b)
        (new := Quiet view (Binary.Endless.callDepth frames) b)
        (fun z h => .inl h) (fs := []) rfl
      rw [store] at this
      exact .before (.enterCall none' found') (.inl (by simp [Binary.Endless.callDepth])) this

/-- Inline call-site `Linking.Operation` for `ResidentBigNumeric.callSiteRewrites`
(`Nat.decEq`, `Nat.decLt`, `Nat.decLe`): handles the fast two-immediate branch inline
and falls back to `.call i` (`natDecisionFunction kind`) for any heap operand. -/
theorem operation_natDecision_inline {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {R : Store Host → Store Unit → Prop}
    {view : Store Unit → V} {full : Store Unit → Prop} {ends : Store Host → Prop}
    {z : Shape} {k i leftIdx rightIdx resIdx : Nat} {kind : DecisionKind}
    {imp : ImportDecl} {hf : HostFn Host} {sm : Fir.Wasm.Module} {g : Wasm.Function}
    (memory : ∀ {a b}, R a b → ResidentMemoryRel a.host.runtime.heap b.mem)
    (spec : NatDecisionHostSpec R kind hf)
    (fault : ReadFault R ends hf)
    (closed : n.imports = []) (emitted : Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok g)
    (found : n.funcs[i]? = some g)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some hf)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hLeftNeRight : leftIdx ≠ rightIdx) :
    Operation m n env R view full ends z k
      (natDecisionCallSiteProgram i leftIdx rightIdx resIdx kind) where
  returns {a a' b s s' t fuel} rel more done := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_1 vs' st ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        · next out st0 invoked =>
          cases ran
          obtain ⟨lw, rw, x, y, hArgs, hL, hR, hOutEq, rel'⟩ := spec rel invoked
          let tail := s.values.drop 2
          have hVals : s.values = .i32 rw :: .i32 lw :: tail := by
            have hRev := congrArg List.reverse hArgs
            simp only [List.reverse_reverse, List.reverse_cons, List.reverse_nil,
              List.nil_append, paramsLen] at hRev
            rw [← List.take_append_drop 2 s.values, hRev]
            rfl
          have hTvals : t.values = .i32 rw :: .i32 lw :: tail := more.values.trans hVals
          let res := boolWord (natDecisionBool kind x y)
          obtain ⟨t1, hSetRight, hGetRight1, _, hMore1⟩ :=
            more.setExtra (v := .i32 rw) hRightLo hRightHi
          obtain ⟨t2, hSetLeft, hGetLeft, hOtherLeft, hMore2⟩ :=
            hMore1.setExtra (v := .i32 lw) hLeftLo hLeftHi
          obtain ⟨t3, hSetRes, hGetRes, _, hMore3⟩ :=
            hMore2.setExtra (v := .i32 res) hResLo hResHi
          have hGetRight : t2.get rightIdx = some (.i32 rw) :=
            (hOtherLeft rightIdx hLeftNeRight.symm).trans hGetRight1
          have hSetWith : ∀ {u u' : Locals} {idx : Nat} {v : Value} (vs : List Value),
              u.set? idx v = some u' →
              ({ u with values := vs } : Locals).set? idx v = some { u' with values := vs } := by
            intro u u' idx v vs hSet
            unfold Wasm.Locals.set? at hSet ⊢
            split at hSet
            · cases hSet; simp_all
            · split at hSet
              · cases hSet; simp_all
              · cases hSet
          have hSetLeft' := hSetWith (.i32 lw :: tail) hSetLeft
          have hSetRes' := hSetWith (.i32 res :: tail) hSetRes
          refine .inl ⟨b, { t3 with values := .i32 res :: tail }, rel', ?_, fun rest frames => ?_⟩
          · have hTakeOut : out.take imp.results.length ++ s.values.drop imp.params.length =
                .i32 res :: tail := by
              rw [hOutEq]; simp [resultsLen, paramsLen, tail, res]
            rw [hTakeOut]
            exact hMore3.withValues (.i32 res :: tail)
          · unfold natDecisionCallSiteProgram
            simp only [List.cons_append, List.nil_append]
            have hStepSetR : execOne 1 n b t (.localSet rightIdx) {} =
                .Fallthrough b { t1 with values := .i32 lw :: tail } := by
              rw [execOne.eq_def]; simp only [hTvals]; rw [hSetRight]
            have hStepSetL : execOne 1 n b { t1 with values := .i32 lw :: tail } (.localSet leftIdx) {} =
                .Fallthrough b { t2 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetLeft']
            have hStepGetL : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet leftIdx) {} =
                .Fallthrough b { t2 with values := .i32 lw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Locals).get leftIdx = some (.i32 lw) from hGetLeft]
            have hStepGetR : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet rightIdx) {} =
                .Fallthrough b { t2 with values := .i32 rw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Locals).get rightIdx = some (.i32 rw) from hGetRight]
            have hStepConst : ∀ c vs, execOne 1 n b { t2 with values := vs } (.const c) {} =
                .Fallthrough b { t2 with values := .i32 c :: vs } := fun c vs => by
              rw [execOne.eq_def]
            have hStepAnd : ∀ u v vs, execOne 1 n b { t2 with values := .i32 v :: .i32 u :: vs } .and {} =
                .Fallthrough b { t2 with values := .i32 (v &&& u) :: vs } := fun u v vs => by
              rw [execOne.eq_def]
            have hStepSetRes : execOne 1 n b { t2 with values := .i32 res :: tail } (.localSet resIdx) {} =
                .Fallthrough b { t3 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetRes']
            have hStepGetRes : execOne 1 n b { t3 with values := tail } (.localGet resIdx) {} =
                .Fallthrough b { t3 with values := .i32 res :: tail } := by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t3 with values := tail } : Locals).get resIdx = some (.i32 res) from hGetRes]
            have hAfterIf :
                Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running { t3 with values := tail } [],
                    .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                  ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
              apply walk_step .leaveLabel rfl
              exact .one (.atomic (by trivial) hStepGetRes)
            apply walk_step (.atomic (by trivial) hStepSetR) rfl
            apply walk_step (.atomic (by trivial) hStepSetL) rfl
            apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 lw :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd lw 1 tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepGetR (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 rw :: .i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd rw 1 (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd (1 &&& lw) (1 &&& rw) tail)) rfl
            by_cases hBoth : ((1 &&& rw) &&& (1 &&& lw)) ≠ 0
            · apply walk_step (.enterIffThen hBoth) rfl
              simp only [List.drop_zero]
              cases hL with
              | heap addr _ hdr adm =>
                have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
              | immediate x hx =>
                cases hR with
                | heap addr _ hdr adm =>
                  have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                  rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
                | immediate y hy =>
                  have hImm := immediate_nat_decision_eq_semantic kind x y hx hy
                  dsimp only at hImm
                  apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
                  apply walk_step (.atomic (by trivial)
                    (hStepGetR (.i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail))) rfl
                  have hAfterCmp :
                      Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                        (Quiet view (Binary.Endless.callDepth frames) b)
                        ⟨b, .running { t2 with values := .i32 res :: tail }
                          [.extendUI32, .wrapI64, .localSet resIdx],
                          .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                        ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
                    have hExtStep : execOne 1 n b { t2 with values := .i32 res :: tail } .extendUI32 {} =
                        .Fallthrough b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } := by
                      rw [execOne.eq_def]
                    have hWrapStep : execOne 1 n b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } .wrapI64 {} =
                        .Fallthrough b { t2 with values := .i32 res :: tail } := by
                      rw [execOne.eq_def]; dsimp only
                      have hEq : UInt32.ofNat ((UInt64.ofNat res.toNat).toNat % 2 ^ 32) = res := by
                        apply UInt32.toNat_inj.mp
                        have hLt : res.toNat < 2 ^ 32 := res.toBitVec.isLt
                        rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega),
                          Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hLt)]
                      rw [hEq]
                    apply walk_step (.atomic (by trivial) hExtStep) rfl
                    apply walk_step (.atomic (by trivial) hWrapStep) rfl
                    apply walk_step (.atomic (by trivial) hStepSetRes) rfl
                    exact hAfterIf
                  cases kind with
                  | eq =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .eq {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .eq x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | lt =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .ltU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .lt x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | le =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .leU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .le x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
            · have hZero : ((1 &&& rw) &&& (1 &&& lw)) = 0 := Classical.byContradiction hBoth
              rw [hZero]
              apply walk_step .enterIffElse rfl
              simp only [List.drop_zero]
              apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
              apply walk_step (.atomic (by trivial) (hStepGetR (.i32 lw :: tail))) rfl
              have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := g) (i := i) (tail := tail)
                (memory rel) adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
              obtain ⟨N, hRuns⟩ := hRuns
              obtain ⟨out', st', hRun, rfl, hOut'⟩ := hRuns N (Nat.le_refl _)
              rw [hOut'] at hRun
              have hCallWalk := walk_call_same (view := view)
                (s := { t2 with values := .i32 rw :: .i32 lw :: tail })
                (rest := [.localSet resIdx])
                (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                closed emitted hRun
              refine Walk.trans_same hCallWalk (.inr rfl) ?_
              apply walk_step (.atomic (by trivial) hStepSetRes) rfl
              exact hAfterIf
        all_goals cases ran
      all_goals cases done
  traps {a a' b s t fuel msg} rel more done ended rest frames := by
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_2 st msg' ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        case h_2 st0 msg0 invoked =>
          cases ran
          exact absurd ended (fault rel invoked)
        all_goals cases ran
      all_goals cases done

/-! ### 3d. `Pinned` `HostedStoreRel` + `hostedServices.externals` interface (Astra consumer) -/

section PinnedHostedStore

open FirTalos.HostedSteps (hostedServices ExternalOracleReply)
open Fir.Compiler.Contract (TargetOracle Observed)
open Fir.Wasm.Concrete.SpecHeap (exactWords_of_bytes_eq)

/-- Pin the hosted store's external implementation (`a.host.externals = ext`)
on top of any store relation `R`. -/
def Pinned (ext : ConcreteExternalImpl) (R : Store Host → Store Unit → Prop)
    (a : Store Host) (b : Store Unit) : Prop :=
  R a b ∧ a.host.externals = ext

/-- The concrete target oracle for private `scalarTable` primitives with no public host. -/
def scalarTargetOracle (mod : Spec.Module) : TargetOracle :=
  withPublicHost mod scalarTable (fun _ _ _ _ => .refuse "no public host")

/-- A hosted heap word readable by `readNatural` is canonically admitted in `s`
and lies in the mirrored (`Own start s.released`) portion of memory.
Immediate words satisfy this trivially. -/
def CanonicalNatOperand (start : Nat) (s : MemoryState) (w : Word32) : Prop :=
  ∀ n, readNatural s w = .ok n →
    ∃ hdr, NaturalValidatorAdmission s w n hdr ∧
      ∀ p, w.value ≤ p → p < w.value + hdr.allocationBytes.toNat → Own start s.released p

/-- Symmetric canonicality predicate for `readInteger`. Immediate words satisfy this trivially. -/
def CanonicalIntOperand (start : Nat) (s : MemoryState) (w : Word32) : Prop :=
  ∀ i, readInteger s w = .ok i →
    ∃ hdr, IntegerValidatorAdmission s w i hdr ∧
      ∀ p, w.value ≤ p → p < w.value + hdr.allocationBytes.toNat → Own start s.released p

/-- Every heap `Natural`/`Integer` readable in `s` is canonically admitted and
disjoint from `s.released` link words. Preserved automatically across every
non-allocating call (heap unchanged). -/
def CanonicalBigNums (start : Nat) (s : MemoryState) : Prop :=
  (∀ w, CanonicalNatOperand start s w) ∧ (∀ w, CanonicalIntOperand start s w)

/-- `HostedStoreRel` with `ReportImage` is preserved when a private external call
appends a hidden event (`observe e = none`) without changing heap, world, or globals. -/
theorem hostedStoreRel_silent_event
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed}
    {a : Store Host} {b : Store Unit} {e : ConcreteExternalEvent}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (hSilent : observe e = none) :
    HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
      (replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e }) b where
  store := ⟨rel.store.memory, rel.store.lists, rel.store.frontier⟩
  startBase := rel.startBase
  startLe := rel.startLe
  releasedAbove := rel.releasedAbove
  frontier := rel.frontier
  pageAlign := rel.pageAlign
  zeroTail := rel.zeroTail
  cap := rel.cap
  separate := rel.separate
  distinct := rel.distinct
  globals := rel.globals
  world := rel.world
  low := rel.low.silent hSilent
  dispatchEq := rel.dispatchEq
  descriptorsEq := rel.descriptorsEq
  noFailure := rfl

theorem pinned_hostedStoreRel_silent_event
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {ext : ConcreteExternalImpl} {observe : ConcreteExternalEvent → Option Observed}
    {a : Store Host} {b : Store Unit} {e : ConcreteExternalEvent}
    (rel : Pinned ext (HostedStoreRel n T start g world0 dispatch descriptors
      (ReportImage n observe)) a b)
    (hSilent : observe e = none) :
    Pinned ext (HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe))
      (replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e }) b :=
  ⟨hostedStoreRel_silent_event rel.1 hSilent, rel.2⟩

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

private theorem decodeWord_tagged_eq {s : MemoryState} {w : Word32} {n : Nat}
    {hBnd : n ≤ WordSize.bits32.maxTaggedPayload}
    (hDec : decodeWord s w = some (.tagged n hBnd)) :
    UInt32.ofNat w.value = UInt32.ofNat (Word32.encodeImmediate n hBnd).value := by
  unfold decodeWord at hDec
  cases hC : w.classify with
  | immediate =>
    rw [hC] at hDec
    unfold Word32.decodeImmediate? at hDec
    rw [hC] at hDec
    simp only [↓reduceIte, Option.bind_some] at hDec
    by_cases hIn : w.value / 2 ≤ WordSize.bits32.maxTaggedPayload
    · rw [dite_eq_left hIn] at hDec
      have hN : w.value / 2 = n := Content.tagged.inj (Option.some.inj hDec)
      have hOdd : w.value % 2 = 1 := by
        unfold Word32.classify at hC
        by_contra hNot
        have hEven : w.value % 2 = 0 := by omega
        simp only [hEven] at hC
        by_cases hZ : w.value = 0 <;> by_cases hA : w.value % target.heapAlignment = 0 <;>
          simp [hZ, hA] at hC
      have hEq : w.value = n * 2 + 1 := by omega
      change UInt32.ofNat w.value = UInt32.ofNat (n * 2 + 1)
      rw [← hEq]
    · rw [dite_eq_right hIn] at hDec; cases hDec
  | heap => rw [hC] at hDec; cases hR : readObject s w <;> simp [hR] at hDec
  | sentinel => rw [hC] at hDec; cases hDec
  | invalid => rw [hC] at hDec; cases hDec

private theorem decodeSmallInt_small {n : Nat} (hBnd : n ≤ WordSize.bits32.maxTaggedPayload) :
    WordSize.bits32.isSmallInt (WordSize.bits32.decodeSmallIntPayload n) = true := by
  have hMax : WordSize.bits32.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  simp only [WordSize.decodeSmallIntPayload, WordSize.isSmallInt,
    WordSize.smallIntMin, WordSize.smallIntMax]
  split <;> simp only [Int.ofNat_eq_natCast, decide_eq_true_eq] <;> omega

private theorem encodeSmallInt_decodeSmallInt {n : Nat}
    (hBnd : n ≤ WordSize.bits32.maxTaggedPayload) :
    WordSize.bits32.encodeSmallIntPayload (WordSize.bits32.decodeSmallIntPayload n) = n := by
  have hMax : WordSize.bits32.maxTaggedPayload = 2 ^ 31 - 1 := rfl
  simp only [WordSize.decodeSmallIntPayload, WordSize.encodeSmallIntPayload]
  split
  · simp only [Int.ofNat_eq_natCast]; omega
  · simp only [Int.ofNat_eq_natCast]; omega

private theorem decode_natWordRel {start : Nat} {s t : MemoryState} {ty : ImpureType}
    {w : Word32} {c : Content} {x : Nat}
    (mir : Mirrors start s t) (hCanon : CanonicalNatOperand start s w)
    (hDec : decode s ty (.word32 w) = some c)
    (hRead : Leaf.read (α := Nat) c = some x) :
    NatWordRel t (UInt32.ofNat w.value) x := by
  have hWord : decodeWord s w = some c := by
    cases ty with
    | scalar sc => cases sc <;> simp [decode] at hDec <;> subst c <;> simp [Leaf.read] at hRead
    | _ => simpa [decode] using hDec
  cases c with
  | tagged n hBnd =>
    simp only [Leaf.read, Option.some.injEq] at hRead; subst x
    rw [decodeWord_tagged_eq hWord]
    exact .immediate n hBnd
  | leaf o =>
    cases o with
    | natural m =>
      simp only [Leaf.read, Option.some.injEq] at hRead; subst x
      unfold decodeWord at hWord
      cases hC : w.classify with
      | heap =>
        rw [hC] at hWord
        cases hObj : readObject s w with
        | none => simp [hObj] at hWord
        | some obj =>
          simp only [hObj, Option.map_some, Option.some.injEq, Content.leaf.injEq] at hWord
          subst obj
          unfold readObject at hObj
          cases hHdr : s.readLiveHeader w with
          | error => simp [hHdr] at hObj
          | ok hdr =>
            rw [hHdr] at hObj
            dsimp only at hObj
            cases hK : hdr.kind with
            | natural =>
              rw [hK] at hObj
              cases hRN : readNatural s w with
              | error => simp [hRN, Except.toOption] at hObj
              | ok val =>
                simp only [hRN, Except.toOption, Option.map_some, Option.some.injEq,
                  Spec.HeapObject.natural.injEq] at hObj
                rw [hObj] at hRN
                obtain ⟨hdr', hAdm, hOwn⟩ := hCanon m hRN
                exact .heap w m hdr' (NaturalValidatorAdmission.of_mirrors mir hAdm hOwn)
            | _ =>
              rw [hK] at hObj
              simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hObj
      | immediate =>
        rw [hC] at hWord
        cases hI : w.decodeImmediate? with
        | none => simp [hI] at hWord
        | some n => simp only [hI, Option.bind_some] at hWord; split at hWord <;> cases hWord
      | sentinel => rw [hC] at hWord; cases hWord
      | invalid => rw [hC] at hWord; cases hWord
    | _ => simp [Leaf.read] at hRead
  | _ => simp [Leaf.read] at hRead

private theorem decode_intWordRel {start : Nat} {s t : MemoryState} {ty : ImpureType}
    {w : Word32} {c : Content} {i : Int}
    (mir : Mirrors start s t) (hCanon : CanonicalIntOperand start s w)
    (hDec : decode s ty (.word32 w) = some c)
    (hRead : Leaf.read (α := Int) c = some i) :
    IntWordRel t (UInt32.ofNat w.value) i := by
  have hWord : decodeWord s w = some c := by
    cases ty with
    | scalar sc => cases sc <;> simp [decode] at hDec <;> subst c <;> simp [Leaf.read] at hRead
    | _ => simpa [decode] using hDec
  cases c with
  | tagged n hBnd =>
    simp only [Leaf.read, Option.some.injEq] at hRead; subst i
    rw [decodeWord_tagged_eq hWord]
    have hSmall := decodeSmallInt_small hBnd
    have hEnc := encodeSmallInt_decodeSmallInt hBnd
    have hValEq : (Word32.encodeImmediate n hBnd).value =
        (Word32.encodeImmediate
          (WordSize.bits32.encodeSmallIntPayload (WordSize.bits32.decodeSmallIntPayload n))
          (smallInt_bound (WordSize.bits32.decodeSmallIntPayload n))).value := by
      simp only [Word32.encodeImmediate, hEnc]
    rw [hValEq]
    exact .immediate (WordSize.bits32.decodeSmallIntPayload n) hSmall
  | leaf o =>
    cases o with
    | integer val =>
      simp only [Leaf.read, Option.some.injEq] at hRead; subst i
      unfold decodeWord at hWord
      cases hC : w.classify with
      | heap =>
        rw [hC] at hWord
        cases hObj : readObject s w with
        | none => simp [hObj] at hWord
        | some obj =>
          simp only [hObj, Option.map_some, Option.some.injEq, Content.leaf.injEq] at hWord
          subst obj
          unfold readObject at hObj
          cases hHdr : s.readLiveHeader w with
          | error => simp [hHdr] at hObj
          | ok hdr =>
            rw [hHdr] at hObj
            dsimp only at hObj
            cases hK : hdr.kind with
            | integer =>
              rw [hK] at hObj
              cases hRI : readInteger s w with
              | error => simp [hRI, Except.toOption] at hObj
              | ok val' =>
                simp only [hRI, Except.toOption, Option.map_some, Option.some.injEq,
                  Spec.HeapObject.integer.injEq] at hObj
                rw [hObj] at hRI
                obtain ⟨hdr', hAdm, hOwn⟩ := hCanon val hRI
                exact .heap w val hdr' (hAdm.of_mirrors mir hOwn)
            | _ =>
              rw [hK] at hObj
              simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hObj
      | immediate =>
        rw [hC] at hWord
        cases hI : w.decodeImmediate? with
        | none => simp [hI] at hWord
        | some n => simp only [hI, Option.bind_some] at hWord; split at hWord <;> cases hWord
      | sentinel => rw [hC] at hWord; cases hWord
      | invalid => rw [hC] at hWord; cases hWord
    | _ => simp [Leaf.read] at hRead
  | _ => simp [Leaf.read] at hRead

private theorem scalarTable_natDecision_some {kind : DecisionKind} {cs : List Content} {c : Content}
    (hTab : scalarTable (natDecisionDecl kind) cs = some c) :
    ∃ cL cR x y, cs = [cL, cR] ∧
      Leaf.read (α := Nat) cL = some x ∧ Leaf.read (α := Nat) cR = some y ∧
      c = .scalar (.uint8 (if natDecisionBool kind x y then 1 else 0)) := by
  have hLT : leafTable (natDecisionDecl kind) = natTable (natDecisionDecl kind) := by
    cases kind <;> rfl
  simp only [scalarTable, hLT, Option.bind_eq_bind] at hTab
  cases kind <;>
    (simp only [natDecisionDecl, natTable, fn2, fn2?, Option.bind_some] at hTab
     rcases cs with _ | ⟨cL, _ | ⟨cR, _ | _⟩⟩ <;> try cases hTab
     cases hL : Leaf.read (α := Nat) cL with
     | none => simp [hL] at hTab
     | some x =>
       cases hR : Leaf.read (α := Nat) cR with
       | none => simp [hL, hR] at hTab
       | some y =>
         simp only [hL, hR, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTab
         exact ⟨cL, cR, x, y, rfl, hL, hR, by rw [← hTab]; rfl⟩)

private theorem scalarTable_intDecision_some {kind : DecisionKind} {cs : List Content} {c : Content}
    (hTab : scalarTable (intDecisionDecl kind) cs = some c) :
    ∃ cL cR x y, cs = [cL, cR] ∧
      Leaf.read (α := Int) cL = some x ∧ Leaf.read (α := Int) cR = some y ∧
      c = .scalar (.uint8 (if intDecisionBool kind x y then 1 else 0)) := by
  have hLT : leafTable (intDecisionDecl kind) = intTable (intDecisionDecl kind) := by
    cases kind <;> rfl
  simp only [scalarTable, hLT, Option.bind_eq_bind] at hTab
  cases kind <;>
    (simp only [intDecisionDecl, intTable, fn2, fn2?, Option.bind_some] at hTab
     rcases cs with _ | ⟨cL, _ | ⟨cR, _ | _⟩⟩ <;> try cases hTab
     cases hL : Leaf.read (α := Int) cL with
     | none => simp [hL] at hTab
     | some x =>
       cases hR : Leaf.read (α := Int) cR with
       | none => simp [hL, hR] at hTab
       | some y =>
         simp only [hL, hR, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hTab
         exact ⟨cL, cR, x, y, rfl, hL, hR, by rw [← hTab]; rfl⟩)

private theorem contentsAt_two_eq {s : MemoryState} {ps : Array Spec.Param}
    {a0 a1 : ConcreteValue} {c0 c1 : Content}
    (h : contentsAt s ps #[a0, a1] = some [c0, c1]) :
    ∃ p0 p1, decode s (paramType p0) a0 = some c0 ∧ decode s (paramType p1) a1 = some c1 := by
  unfold contentsAt at h
  rcases hPs : ps.toList with _ | ⟨p0, _ | ⟨p1, _⟩⟩
  · simp [hPs] at h
  · simp [hPs] at h
    cases hd0 : decode s (paramType p0) a0 <;> simp [hd0] at h
  · simp only [hPs, List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, Pure.pure] at h
    cases hd0 : decode s (paramType p0) a0 with
    | none => simp [hd0] at h
    | some x0 =>
      rw [hd0] at h
      cases hd1 : decode s (paramType p1) a1 with
      | none => simp [hd1] at h
      | some x1 =>
        simp only [hd1, Option.some.injEq, List.cons.injEq] at h
        exact ⟨p0, p1, by rw [hd0, h.1], by rw [hd1, h.2.1]⟩

private theorem decodePhysicalLanes_two_i32 {k0 k1 : AbiKind}
    {args : List Value} {lanes : List LaneValue}
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hOk : decodePhysicalLanes 0 [k0, k1] args = .ok lanes) :
    ∃ lw rw : UInt32, args = [.i32 lw, .i32 rw] ∧
      lanes = [.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] := by
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · simp [decodePhysicalLanes] at hOk
  · simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hOk
    cases h0 : decodePhysicalLane k0 v0 with
    | error e => cases e <;> simp [h0] at hOk
    | ok l0 => simp [h0] at hOk
  · cases v0 <;> cases v1 <;>
      simp [decodePhysicalLanes, decodePhysicalLane, hK0, hK1,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    exact ⟨_, _, rfl, hOk.symm⟩
  · simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hOk
    cases h0 : decodePhysicalLane k0 v0 with
    | error e => cases e <;> simp [h0] at hOk
    | ok l0 =>
      rw [h0] at hOk
      cases h1 : decodePhysicalLane k1 v1 with
      | error e => cases e <;> simp [h1] at hOk
      | ok l1 => simp [h1] at hOk

private theorem leafHost_decision_reply
    {mod : Spec.Module} {opName : Name} {args : Array ConcreteValue} {s : MemoryState} {w : Nat}
    (hIsDec : (∃ kind, opName = natDecisionDecl kind) ∨ (∃ kind, opName = intDecisionDecl kind)) :
    (∃ r, leafHost mod scalarTable opName args s w = .refuse r) ∨
    (∃ b : UInt8, leafHost mod scalarTable opName args s w = .ok (.word32 (.ofUInt8 b)) s w none) := by
  unfold leafHost
  cases hFind : mod.program.findDecl? opName with
  | none => exact .inl ⟨_, rfl⟩
  | some d =>
    dsimp only
    split
    swap
    · exact .inl ⟨_, rfl⟩
    cases hCs : contentsAt s d.params args with
    | none => exact .inl ⟨_, rfl⟩
    | some cs =>
      simp only [Option.bind_some]
      cases hTab : scalarTable opName cs with
      | none => exact .inl ⟨_, rfl⟩
      | some c =>
        dsimp only
        split
        swap
        · exact .inl ⟨_, rfl⟩
        have hScalar : ∃ b : UInt8, c = .scalar (.uint8 b) := by
          rcases hIsDec with ⟨kind, hName⟩ | ⟨kind, hName⟩
          · rw [hName] at hTab
            obtain ⟨_, _, _, _, _, _, _, rfl⟩ := scalarTable_natDecision_some hTab
            exact ⟨_, rfl⟩
          · rw [hName] at hTab
            obtain ⟨_, _, _, _, _, _, _, rfl⟩ := scalarTable_intDecision_some hTab
            exact ⟨_, rfl⟩
        obtain ⟨b, rfl⟩ := hScalar
        exact .inr ⟨b, rfl⟩

/-- Exact return characterization of `externalStep` for any `Nat` decision external
under `Pinned (hostedServices.externals (scalarTargetOracle mod))`: returns
`[.i32 (boolWord (natDecisionBool kind x y))]`, keeps heap/world/globals unchanged,
appends a single silent (`observe = none`) event, and produces `NatWordRel` in the
mirrored linked memory `t`. -/
theorem externalStep_pinned_natDecision
    {mod : Spec.Module} {start : Nat} {t : MemoryState}
    {op : ExternalOperation} {resultKind k0 k1 : AbiKind} {kind : DecisionKind}
    {a a' : Store Host} {args out : List Value}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hMir : Mirrors start a.host.runtime.heap t)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hName : op.name = natDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (x y : Nat) (e : ConcreteExternalEvent),
      args = [.i32 lw, .i32 rw] ∧
      NatWordRel t lw x ∧ NatWordRel t rw y ∧
      out = [.i32 (boolWord (natDecisionBool kind x y))] ∧
      a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e } ∧
      hostedServices.observe (scalarTargetOracle mod) e = none := by
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hDec] at hRet
    dsimp only at hRet
    rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest op resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with hReqDef
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable op.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
          a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest, ConcreteValue.ofLaneValue]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
    unfold leafHost at hRet
    cases hFind : mod.program.findDecl? op.name with
    | none => rw [hFind] at hRet; simp [trap] at hRet
    | some d =>
      rw [hFind] at hRet
      dsimp only at hRet
      cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false => rw [hLent] at hRet; simp [trap] at hRet
      | true =>
        rw [hLent] at hRet
        simp only [↓reduceIte] at hRet
        cases hCs : contentsAt a.host.runtime.heap d.params
            #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with
        | none => rw [hCs] at hRet; simp [trap] at hRet
        | some cs =>
          rw [hCs] at hRet
          simp only [Option.bind_some] at hRet
          cases hTab : scalarTable op.name cs with
          | none => rw [hTab] at hRet; simp [trap] at hRet
          | some c =>
            rw [hTab] at hRet
            dsimp only at hRet
            cases hAnsOk : (answerable c && (ImpureType.ofExpr? d.type).any (hasType c)) with
            | false => rw [hAnsOk] at hRet; simp [trap] at hRet
            | true =>
              rw [hAnsOk] at hRet
              rw [hName] at hTab
              obtain ⟨cL, cR, x, y, rfl, hRL, hRR, rfl⟩ := scalarTable_natDecision_some hTab
              obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
              have hLW : NatWordRel t lw x := by
                have h := decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 lw)) hDecL hRL
                simpa [Word32.ofUInt32] using h
              have hRW : NatWordRel t rw y := by
                have h := decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 rw)) hDecR hRR
                simpa [Word32.ofUInt32] using h
              simp only [answer, lane, ConcreteValue.toLaneValue, ↓reduceIte] at hRet
              cases hTy : ((LaneValue.word32 (Word32.ofUInt8
                  (if natDecisionBool kind x y then 1 else 0))).valueType ==
                  resultKind.valueType) with
              | false => rw [hTy] at hRet; simp [trap] at hRet
              | true =>
                rw [hTy] at hRet
                simp only [↓reduceIte, Wasm.HostResult.Return.injEq] at hRet
                obtain ⟨rfl, rfl⟩ := hRet
                refine ⟨lw, rw, x, y,
                  req.event a.host.runtime.heap a.host.runtime.world
                    (.word32 (.ofUInt8 (if natDecisionBool kind x y then 1 else 0))) a.host.runtime.world,
                  rfl, hLW, hRW, ?_, ?_, ?_⟩
                · simp only [physicalOfLane, List.cons.injEq, and_true, Value.i32.injEq]
                  cases natDecisionBool kind x y <;> rfl
                · simp [ConcreteRuntimeState.applyExternalResponse]
                · simp only [hostedServices, ConcreteExternalRequest.event, req, concreteExternalRequest,
                    hNotPanic, Bool.false_eq_true, ↓reduceIte, scalarTargetOracle, withPublicHost, hPriv]
                  rcases leafHost_decision_reply (mod := mod)
                      (args := Array.map ConcreteValue.ofLaneValue
                        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)])
                      (s := a.host.runtime.heap) (w := a.host.runtime.world) (.inl ⟨kind, hName⟩)
                    with ⟨_, hRef⟩ | ⟨_, hOk⟩
                  · rw [hRef]
                  · rw [hOk]

/-- Exact return characterization of `externalStep` for any `Int` decision external
under `Pinned (hostedServices.externals (scalarTargetOracle mod))`. -/
theorem externalStep_pinned_intDecision
    {mod : Spec.Module} {start : Nat} {t : MemoryState}
    {op : ExternalOperation} {resultKind k0 k1 : AbiKind} {kind : DecisionKind}
    {a a' : Store Host} {args out : List Value}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hMir : Mirrors start a.host.runtime.heap t)
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hName : op.name = intDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (x y : Int) (e : ConcreteExternalEvent),
      args = [.i32 lw, .i32 rw] ∧
      IntWordRel t lw x ∧ IntWordRel t rw y ∧
      out = [.i32 (boolWord (intDecisionBool kind x y))] ∧
      a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e } ∧
      hostedServices.observe (scalarTargetOracle mod) e = none := by
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hDec] at hRet
    dsimp only at hRet
    rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest op resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with hReqDef
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable op.name
          #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
          a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest, ConcreteValue.ofLaneValue]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
    unfold leafHost at hRet
    cases hFind : mod.program.findDecl? op.name with
    | none => rw [hFind] at hRet; simp [trap] at hRet
    | some d =>
      rw [hFind] at hRet
      dsimp only at hRet
      cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false => rw [hLent] at hRet; simp [trap] at hRet
      | true =>
        rw [hLent] at hRet
        simp only [↓reduceIte] at hRet
        cases hCs : contentsAt a.host.runtime.heap d.params
            #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with
        | none => rw [hCs] at hRet; simp [trap] at hRet
        | some cs =>
          rw [hCs] at hRet
          simp only [Option.bind_some] at hRet
          cases hTab : scalarTable op.name cs with
          | none => rw [hTab] at hRet; simp [trap] at hRet
          | some c =>
            rw [hTab] at hRet
            dsimp only at hRet
            cases hAnsOk : (answerable c && (ImpureType.ofExpr? d.type).any (hasType c)) with
            | false => rw [hAnsOk] at hRet; simp [trap] at hRet
            | true =>
              rw [hAnsOk] at hRet
              rw [hName] at hTab
              obtain ⟨cL, cR, x, y, rfl, hRL, hRR, rfl⟩ := scalarTable_intDecision_some hTab
              obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
              have hLW : IntWordRel t lw x := by
                have h := decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 lw)) hDecL hRL
                simpa [Word32.ofUInt32] using h
              have hRW : IntWordRel t rw y := by
                have h := decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 rw)) hDecR hRR
                simpa [Word32.ofUInt32] using h
              simp only [answer, lane, ConcreteValue.toLaneValue, ↓reduceIte] at hRet
              cases hTy : ((LaneValue.word32 (Word32.ofUInt8
                  (if intDecisionBool kind x y then 1 else 0))).valueType ==
                  resultKind.valueType) with
              | false => rw [hTy] at hRet; simp [trap] at hRet
              | true =>
                rw [hTy] at hRet
                simp only [↓reduceIte, Wasm.HostResult.Return.injEq] at hRet
                obtain ⟨rfl, rfl⟩ := hRet
                refine ⟨lw, rw, x, y,
                  req.event a.host.runtime.heap a.host.runtime.world
                    (.word32 (.ofUInt8 (if intDecisionBool kind x y then 1 else 0))) a.host.runtime.world,
                  rfl, hLW, hRW, ?_, ?_, ?_⟩
                · simp only [physicalOfLane, List.cons.injEq, and_true, Value.i32.injEq]
                  cases intDecisionBool kind x y <;> rfl
                · simp [ConcreteRuntimeState.applyExternalResponse]
                · simp only [hostedServices, ConcreteExternalRequest.event, req, concreteExternalRequest,
                    hNotPanic, Bool.false_eq_true, ↓reduceIte, scalarTargetOracle, withPublicHost, hPriv]
                  rcases leafHost_decision_reply (mod := mod)
                      (args := Array.map ConcreteValue.ofLaneValue
                        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)])
                      (s := a.host.runtime.heap) (w := a.host.runtime.world) (.inr ⟨kind, hName⟩)
                    with ⟨_, hRef⟩ | ⟨_, hOk⟩
                  · rw [hRef]
                  · rw [hOk]

private theorem trap_not_hostedExhausted_of_decode {a a' : Store Host} {f : HostFailure} {msg : String}
    (hTrap : trap (clearFailure a) f = .Trap a' msg)
    (hNotEx : ∀ r, f ≠ .runtime (.target (.memory (.addressSpaceExhausted r))))
    (hNotHost : ∀ w, f ≠ .runtime (.target (.hostExhausted w))) :
    ¬ HostedExhausted a' := by
  simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
  obtain ⟨rfl, _⟩ := hTrap
  rintro (⟨r, hEq⟩ | ⟨w, hEq⟩)
  · simp only [Option.some.injEq] at hEq
    exact hNotEx r hEq
  · simp only [Option.some.injEq] at hEq
    exact hNotHost w hEq

private theorem decodePhysicalLane_not_runtime {k : AbiKind} {v : Value} {f : HostFailure}
    (hErr : decodePhysicalLane k v = .error f) :
    ∀ t, f ≠ .runtime t := by
  unfold decodePhysicalLane at hErr
  split at hErr <;> cases hErr
  intro _ h; cases h

private theorem decodePhysicalLanes_not_runtime :
    ∀ {idx : Nat} {ks : List AbiKind} {vs : List Value} {f : HostFailure},
    decodePhysicalLanes idx ks vs = .error f → ∀ t, f ≠ .runtime t
  | _, [], [], _, hErr, _ => by simp [decodePhysicalLanes] at hErr
  | _, [], _ :: _, _, hErr, _ => by
      simp [decodePhysicalLanes] at hErr; subst hErr; intro h; cases h
  | _, _ :: _, [], _, hErr, _ => by
      simp [decodePhysicalLanes] at hErr; subst hErr; intro h; cases h
  | idx, k :: ks, v :: vs, f, hErr, t => by
      simp only [decodePhysicalLanes, Bind.bind, Except.bind, Pure.pure, Except.pure] at hErr
      cases hOne : decodePhysicalLane k v with
      | error e =>
        rw [hOne] at hErr
        have hNotRt := decodePhysicalLane_not_runtime hOne
        cases e with
        | laneMismatch _ _ => cases hErr; intro h; cases h
        | _ => cases hErr; exact hNotRt t
      | ok l =>
        rw [hOne] at hErr
        cases hRest : decodePhysicalLanes (idx + 1) ks vs with
        | error e => rw [hRest] at hErr; cases hErr; exact decodePhysicalLanes_not_runtime hRest t
        | ok ls => rw [hRest] at hErr; cases hErr

/-- A pinned private `Nat`/`Int` decision external NEVER traps with `HostedExhausted`:
`scalarTable` produces only scalar `.uint8` booleans, so `answer` never exhausts. -/
theorem externalStep_pinned_decision_not_exhausted
    {mod : Spec.Module} {op : ExternalOperation} {resultKind : AbiKind}
    {a a' : Store Host} {args : List Value} {msg : String}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hIsDec : (∃ kind, op.name = natDecisionDecl kind) ∨ (∃ kind, op.name = intDecisionDecl kind))
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hTrap : externalStep op resultKind a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  unfold externalStep at hTrap
  cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
  | error f =>
    rw [hDec] at hTrap
    have hNotRt := decodePhysicalLanes_not_runtime hDec
    exact trap_not_hostedExhausted_of_decode hTrap (fun _ => hNotRt _) (fun _ => hNotRt _)
  | ok lanes =>
    rw [hDec] at hTrap
    dsimp only at hTrap
    rw [hPin] at hTrap
    unfold ConcreteExternalImpl.invoke at hTrap
    set req := concreteExternalRequest op resultKind lanes.toArray
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable op.name
          (req.args.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hTrap
    rcases leafHost_decision_reply (mod := mod) (args := req.args.map ConcreteValue.ofLaneValue)
        (s := a.host.runtime.heap) (w := a.host.runtime.world) hIsDec with ⟨r, hRef⟩ | ⟨b, hOk⟩
    · rw [hRef] at hTrap
      exact trap_not_hostedExhausted_of_decode hTrap
        (fun _ h => by simp [ConcreteError.toTrap] at h)
        (fun _ h => by simp [ConcreteError.toTrap] at h)
    · rw [hOk] at hTrap
      dsimp only at hTrap
      split at hTrap
      · cases hTrap
      · exact trap_not_hostedExhausted_of_decode hTrap
          (fun _ h => by cases h) (fun _ h => by cases h)

/-- `Linking.Operation` for direct `Nat.decEq` / `Nat.decLt` / `Nat.decLe` calls
on Astra's exact `Pinned (hostedServices.externals (scalarTargetOracle mod))`
`HostedStoreRel` (preserving `ReportImage` across the hidden private event and
transporting canonical heap `BigNat`s across `Mirrors`). -/
theorem operation_natDecision_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {kind : DecisionKind}
    {imp : ImportDecl} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    (closed : n.imports = [])
    (emitted : Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = natDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended
      (externalStep_pinned_decision_not_exhausted rel.1.2 (.inl ⟨kind, hName⟩)
        hNotPanic hPriv trap))
  intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
  obtain ⟨lw, rw, x, y, e, rfl, hL, hR, rfl, rfl, hSilent⟩ :=
    externalStep_pinned_natDecision hPin hMir hCanon hName hNotPanic hPriv
      hParams hK0 hK1 ran
  refine .inl ?_
  have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := fn) (i := i) (tail := tail)
    hMemRel adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  simp [hOut, resultsLen]

/-- `Linking.Operation` for inline `ResidentBigNumeric.callSiteRewrites` of
`Nat.decEq` / `Nat.decLt` / `Nat.decLe` on Astra's exact `Pinned` `HostedStoreRel`. -/
theorem operation_natDecision_inline_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i leftIdx rightIdx resIdx : Nat} {kind : DecisionKind}
    {imp : ImportDecl} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    (closed : n.imports = [])
    (emitted : Emitted n)
    (core : NatDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (natDecisionFunction kind) = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp)
    (paramsLen : imp.params.length = 2)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = natDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hLeftLo : z.own ≤ leftIdx) (hLeftHi : leftIdx < z.own + z.extra)
    (hRightLo : z.own ≤ rightIdx) (hRightHi : rightIdx < z.own + z.extra)
    (hResLo : z.own ≤ resIdx) (hResHi : resIdx < z.own + z.extra)
    (hLeftNeRight : leftIdx ≠ rightIdx) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k
      (natDecisionCallSiteProgram i leftIdx rightIdx resIdx kind) where
  returns {a a' b s s' t fuel} rel more done := by
    obtain ⟨⟨hRel, hPin⟩, hCanon⟩ := rel
    obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_1 out st ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        case h_1 out0 st0 invoked =>
          cases ran
          obtain ⟨lw, rw, x, y, e, hArgs, hL, hR, hOutEq, rfl, hSilent⟩ :=
            externalStep_pinned_natDecision hPin hMir hCanon hName hNotPanic hPriv
              hParams hK0 hK1 invoked
          let tail := s.values.drop 2
          let res := boolWord (natDecisionBool kind x y)
          have hVals : s.values = .i32 rw :: .i32 lw :: tail := by
            have hTake : s.values.take 2 = [.i32 rw, .i32 lw] := by
              rw [paramsLen] at hArgs
              have := congrArg List.reverse hArgs
              simpa using this
            have hSplit := (List.take_append_drop 2 s.values).symm
            rw [hTake] at hSplit
            simpa [tail] using hSplit
          have hTvals : t.values = .i32 rw :: .i32 lw :: tail := by
            rw [more.values, hVals]
          obtain ⟨t1, hSetRight, hGetRight1, _, hMore1⟩ :=
            more.setExtra (v := .i32 rw) hRightLo hRightHi
          obtain ⟨t2, hSetLeft, hGetLeft, hOtherLeft, hMore2⟩ :=
            hMore1.setExtra (v := .i32 lw) hLeftLo hLeftHi
          obtain ⟨t3, hSetRes, hGetRes, _, hMore3⟩ :=
            hMore2.setExtra (v := .i32 res) hResLo hResHi
          have hGetRight : t2.get rightIdx = some (.i32 rw) :=
            (hOtherLeft rightIdx hLeftNeRight.symm).trans hGetRight1
          have hSetWith : ∀ {u u' : Locals} {idx : Nat} {v : Value} (vs : List Value),
              u.set? idx v = some u' →
              ({ u with values := vs } : Locals).set? idx v = some { u' with values := vs } := by
            intro u u' idx v vs hSet
            unfold Wasm.Locals.set? at hSet ⊢
            split at hSet
            · cases hSet; simp_all
            · split at hSet
              · cases hSet; simp_all
              · cases hSet
          have hSetLeft' := hSetWith (.i32 lw :: tail) hSetLeft
          have hSetRes' := hSetWith (.i32 res :: tail) hSetRes
          refine .inl ⟨b, { t3 with values := .i32 res :: tail },
            ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩,
            ?_, fun rest frames => ?_⟩
          · have hTakeOut : out0.take imp.results.length ++ s.values.drop imp.params.length =
                .i32 res :: tail := by
              rw [hOutEq]; simp [resultsLen, paramsLen, tail, res]
            rw [hTakeOut]
            exact hMore3.withValues (.i32 res :: tail)
          · unfold natDecisionCallSiteProgram
            simp only [List.cons_append, List.nil_append]
            have hStepSetR : execOne 1 n b t (.localSet rightIdx) {} =
                .Fallthrough b { t1 with values := .i32 lw :: tail } := by
              rw [execOne.eq_def]; simp only [hTvals]; rw [hSetRight]
            have hStepSetL : execOne 1 n b { t1 with values := .i32 lw :: tail } (.localSet leftIdx) {} =
                .Fallthrough b { t2 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetLeft']
            have hStepGetL : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet leftIdx) {} =
                .Fallthrough b { t2 with values := .i32 lw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Locals).get leftIdx = some (.i32 lw) from hGetLeft]
            have hStepGetR : ∀ vs, execOne 1 n b { t2 with values := vs } (.localGet rightIdx) {} =
                .Fallthrough b { t2 with values := .i32 rw :: vs } := fun vs => by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t2 with values := vs } : Locals).get rightIdx = some (.i32 rw) from hGetRight]
            have hStepConst : ∀ c vs, execOne 1 n b { t2 with values := vs } (.const c) {} =
                .Fallthrough b { t2 with values := .i32 c :: vs } := fun c vs => by
              rw [execOne.eq_def]
            have hStepAnd : ∀ u v vs, execOne 1 n b { t2 with values := .i32 v :: .i32 u :: vs } .and {} =
                .Fallthrough b { t2 with values := .i32 (v &&& u) :: vs } := fun u v vs => by
              rw [execOne.eq_def]
            have hStepSetRes : execOne 1 n b { t2 with values := .i32 res :: tail } (.localSet resIdx) {} =
                .Fallthrough b { t3 with values := tail } := by
              rw [execOne.eq_def]; dsimp only; rw [hSetRes']
            have hStepGetRes : execOne 1 n b { t3 with values := tail } (.localGet resIdx) {} =
                .Fallthrough b { t3 with values := .i32 res :: tail } := by
              rw [execOne.eq_def]; dsimp only
              rw [show ({ t3 with values := tail } : Locals).get resIdx = some (.i32 res) from hGetRes]
            have hAfterIf :
                Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                  (Quiet view (Binary.Endless.callDepth frames) b)
                  ⟨b, .running { t3 with values := tail } [],
                    .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                  ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
              apply walk_step .leaveLabel rfl
              exact .one (.atomic (by trivial) hStepGetRes)
            apply walk_step (.atomic (by trivial) hStepSetR) rfl
            apply walk_step (.atomic (by trivial) hStepSetL) rfl
            apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 lw :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd lw 1 tail)) rfl
            apply walk_step (.atomic (by trivial) (hStepGetR (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepConst 1 (.i32 rw :: .i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd rw 1 (.i32 (1 &&& lw) :: tail))) rfl
            apply walk_step (.atomic (by trivial) (hStepAnd (1 &&& lw) (1 &&& rw) tail)) rfl
            by_cases hBoth : ((1 &&& rw) &&& (1 &&& lw)) ≠ 0
            · apply walk_step (.enterIffThen hBoth) rfl
              simp only [List.drop_zero]
              cases hL with
              | heap addr _ hdr adm =>
                have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
              | immediate x hx =>
                cases hR with
                | heap addr _ hdr adm =>
                  have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
                  rw [ResidentBigNumeric.heapWord_selected addr hHeap] at hBoth; simp at hBoth
                | immediate y hy =>
                  have hImm := immediate_nat_decision_eq_semantic kind x y hx hy
                  dsimp only at hImm
                  apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
                  apply walk_step (.atomic (by trivial)
                    (hStepGetR (.i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail))) rfl
                  have hAfterCmp :
                      Walk n (Quiet view (Binary.Endless.callDepth frames) b)
                        (Quiet view (Binary.Endless.callDepth frames) b)
                        ⟨b, .running { t2 with values := .i32 res :: tail }
                          [.extendUI32, .wrapI64, .localSet resIdx],
                          .label 0 tail (.localGet resIdx :: rest) :: frames⟩
                        ⟨b, .running { t3 with values := .i32 res :: tail } rest, frames⟩ := by
                    have hExtStep : execOne 1 n b { t2 with values := .i32 res :: tail } .extendUI32 {} =
                        .Fallthrough b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } := by
                      rw [execOne.eq_def]
                    have hWrapStep : execOne 1 n b { t2 with values := .i64 (UInt64.ofNat res.toNat) :: tail } .wrapI64 {} =
                        .Fallthrough b { t2 with values := .i32 res :: tail } := by
                      rw [execOne.eq_def]; dsimp only
                      have hEq : UInt32.ofNat ((UInt64.ofNat res.toNat).toNat % 2 ^ 32) = res := by
                        apply UInt32.toNat_inj.mp
                        have hLt : res.toNat < 2 ^ 32 := res.toBitVec.isLt
                        rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega),
                          Nat.mod_eq_of_lt hLt, UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hLt)]
                      rw [hEq]
                    apply walk_step (.atomic (by trivial) hExtStep) rfl
                    apply walk_step (.atomic (by trivial) hWrapStep) rfl
                    apply walk_step (.atomic (by trivial) hStepSetRes) rfl
                    exact hAfterIf
                  cases kind with
                  | eq =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .eq {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .eq x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | lt =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .ltU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .lt x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
                  | le =>
                    dsimp only [res] at hImm hAfterCmp ⊢
                    have hCmp : execOne 1 n b
                        { t2 with values := (.i32 (UInt32.ofNat (Word32.encodeImmediate y hy).value) ::
                            .i32 (UInt32.ofNat (Word32.encodeImmediate x hx).value) :: tail) } .leU {} =
                        .Fallthrough b { t2 with values := .i32 (boolWord (natDecisionBool .le x y)) :: tail } := by
                      rw [execOne.eq_def]; dsimp only; rw [hImm]
                    apply walk_step (.atomic (by trivial) hCmp) rfl
                    exact hAfterCmp
            · have hZero : ((1 &&& rw) &&& (1 &&& lw)) = 0 := Classical.byContradiction hBoth
              rw [hZero]
              apply walk_step .enterIffElse rfl
              simp only [List.drop_zero]
              apply walk_step (.atomic (by trivial) (hStepGetL tail)) rfl
              apply walk_step (.atomic (by trivial) (hStepGetR (.i32 lw :: tail))) rfl
              have hRuns := natDecision_runs (env := {}) core (kind := kind) (g := fn) (i := i)
                (tail := tail) hMemRel adapted
                (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
              obtain ⟨N, hRuns⟩ := hRuns
              obtain ⟨out', st', hRun, rfl, hOut'⟩ := hRuns N (Nat.le_refl _)
              rw [hOut'] at hRun
              have hCallWalk := walk_call_same (view := view)
                (s := { t2 with values := .i32 rw :: .i32 lw :: tail })
                (rest := [.localSet resIdx])
                (frames := .label 0 tail (.localGet resIdx :: rest) :: frames)
                closed emitted hRun
              refine Walk.trans_same hCallWalk (.inr rfl) ?_
              apply walk_step (.atomic (by trivial) hStepSetRes) rfl
              exact hAfterIf
        all_goals cases ran
      all_goals cases done
  traps {a a' b s t fuel msg} rel more done ended rest frames := by
    obtain ⟨⟨_, hPin⟩, _⟩ := rel
    cases fuel with
    | zero => rw [execOne.eq_def] at done; cases done
    | succ fuel =>
      rw [execOne_call_eq] at done
      split at done
      case h_2 st msg' ran =>
        cases done
        simp only [run, imported, host] at ran
        split at ran
        case h_2 st0 msg0 invoked =>
          cases ran
          exact absurd ended
            (externalStep_pinned_decision_not_exhausted hPin (.inl ⟨kind, hName⟩)
              hNotPanic hPriv invoked)
        all_goals cases ran
      all_goals cases done

/-- `Linking.Operation` for `Int.decEq` / `Int.decLt` / `Int.decLe` on Astra's exact
`Pinned (hostedServices.externals (scalarTargetOracle mod))` `HostedStoreRel`
(deriving `0 < b.mem.pages` automatically from `rel.store`, `rel.startBase`, and
`rel.startLe`, preserving `ReportImage` across the hidden private event, and
transporting canonical heap `BigInt`s across `Mirrors`). -/
theorem operation_intDecision_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module}
    {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {kind : DecisionKind}
    {imp : ImportDecl} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    (closed : n.imports = [])
    (emitted : Emitted n)
    (core : IntDecisionCoreInstalled sm n)
    (adapted : FirTalos.function sm (intDecisionFunction kind) = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp)
    (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = intDecisionDecl kind)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  refine operation_helper closed emitted found imported host ?_
    (fun rel trap ended => absurd ended
      (externalStep_pinned_decision_not_exhausted rel.1.2 (.inr ⟨kind, hName⟩)
        hNotPanic hPriv trap))
  intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
  obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
  have hPagesPos : 0 < b.mem.pages := by
    have hCurPos : 0 < tMem.heapCursor := by
      rw [hMir.cursor]
      have hHB : 0 < heapBase := by decide
      have := hRel.startBase; have := hRel.startLe; omega
    exact pages_pos_of_frontier hMemRel hMir.frontier hCurPos
  obtain ⟨lw, rw, x, y, e, rfl, hL, hR, rfl, rfl, hSilent⟩ :=
    externalStep_pinned_intDecision hPin hMir hCanon hName hNotPanic hPriv
      hParams hK0 hK1 ran
  refine .inl ?_
  have hRuns := intDecision_runs (env := {}) core (kind := kind) (g := fn) (i := i) (tail := tail)
    hMemRel hPagesPos adapted (by rw [closed]; rfl) (by rw [closed]; exact found) hL hR
  obtain ⟨N, hRuns⟩ := hRuns
  refine ⟨N, fun fuel hle => ?_⟩
  obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
  subst st
  refine ⟨out, b, hRun, ?_, ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  simp [hOut, resultsLen]

end PinnedHostedStore

/-! ## 4. Helper Shipping, `Still`, `Free`, `Group`, and Placement (Step 3) -/

section Shipping

open FirTalos.Binary.HelperStays
open FirTalos.Linker (Free bind_ok prune_shape place regl reglOne
  installBounds_keeps installBounds_names reserveRange_keeps reserveRange_names)
open private applyStep applySteps applyStepsPlanned applyPersistentPlan
  sourceTailCalls helperTailCalls isTailCallStep requiresMaterializedBodies
  availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

/-- All 15 internal comparison/validation/accessor helpers from `ResidentBigNumeric`. -/
def decisionInternalHelpers : List Fir.Wasm.Function := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.integerCountFunction,
  ResidentBigNumeric.integerSignFunction,
  ResidentBigNumeric.integerLowFunction,
  ResidentBigNumeric.integerHighFunction,
  ResidentBigNumeric.validateIntegerFunction,
  ResidentBigNumeric.magnitudeCountFunction,
  ResidentBigNumeric.magnitudeLowFunction,
  ResidentBigNumeric.magnitudeHighFunction,
  ResidentBigNumeric.compareAtFunction,
  ResidentBigNumeric.compareFunction]

/-- All 6 external decision helpers from `ResidentBigNumeric`. -/
def decisionExternalHelpers : List Fir.Wasm.Function := [
  ResidentBigNumeric.natDecEqFunction,
  ResidentBigNumeric.natDecLtFunction,
  ResidentBigNumeric.natDecLeFunction,
  ResidentBigNumeric.intDecEqFunction,
  ResidentBigNumeric.intDecLtFunction,
  ResidentBigNumeric.intDecLeFunction]

/-- The complete self-contained 21-function group of `Nat`/`Int` comparison & decision helpers. -/
def decisionHelpers : List Fir.Wasm.Function :=
  decisionInternalHelpers ++ decisionExternalHelpers

/-- Every one of the 21 decision helpers is a linker helper (`isHelper f.name = true`). -/
theorem decisionHelpers_isHelper : ∀ f ∈ decisionHelpers, isHelper f.name = true := by
  have hAll : decisionHelpers.all (fun f => isHelper f.name) = true := by decide +kernel
  intro f hf
  exact List.all_eq_true.mp hAll f hf

/-- Every one of the 21 decision helpers has a non-empty body. -/
theorem decisionHelpers_nonempty : ∀ f ∈ decisionHelpers, f.body ≠ [] := by
  have hAll : decisionHelpers.all (fun f => !f.body.isEmpty) = true := by decide
  intro f hf
  have h := List.all_eq_true.mp hAll f hf
  cases hb : f.body <;> simp [hb] at h ⊢

/-- Every one of the 21 decision helpers has a name untouched by `ResidentPanicReport` (`Free`). -/
theorem decisionHelpers_free : ∀ f ∈ decisionHelpers, Free f.name := by
  have h1 : decisionHelpers.all (fun f => f.name != ResidentAllocator.rewindName) = true := by decide +kernel
  have h2 : decisionHelpers.all (fun f => f.name != ResidentPanicReport.appendBoundsName) = true := by decide +kernel
  have h3 : decisionHelpers.all (fun f => ResidentArray.boundsFunctions.toList.all (·.name != f.name)) = true := by decide +kernel
  intro f hf
  refine ⟨bne_iff_ne.mp (List.all_eq_true.mp h1 f hf),
    bne_iff_ne.mp (List.all_eq_true.mp h2 f hf), fun h mh eq => ?_⟩
  have hB := List.all_eq_true.mp (List.all_eq_true.mp h3 f hf) h (Array.mem_def.mp mh)
  simp [eq] at hB

private def isStillList : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => isStillOne i && isStillList is
where
  isStillOne : Fir.Wasm.Instruction → Bool
    | .globalGet .. | .globalSet .. => false
    | .block _ b | .loop _ b => isStillList b
    | .ifElse a b => isStillList a && isStillList b
    | _ => true

private theorem still_of_isStillList : ∀ p, isStillList p = true → Still p
  | [], _ => Still.nil
  | i :: is, h => by
    simp only [isStillList, Bool.and_eq_true] at h
    exact Still.cons (still_of_isStillOne i h.1) (still_of_isStillList is h.2)
where
  still_of_isStillOne (i : Fir.Wasm.Instruction) (h : isStillList.isStillOne i = true) :
      ∀ ρ, reglOne ρ i = i := by
    cases i <;> first
      | (simp [isStillList.isStillOne] at h; done)
      | (intro ρ; unfold reglOne; rfl)
      | (rename_i l b; intro ρ; rw [reglOne, still_of_isStillList b h])
      | (rename_i a b; simp only [isStillList.isStillOne, Bool.and_eq_true] at h;
          exact Still.ifElse (still_of_isStillList a h.1) (still_of_isStillList b h.2))

/-- Every one of the 21 decision helpers touches ZERO globals (`Still f.body`). -/
theorem decisionHelpers_still : ∀ f ∈ decisionHelpers, Still f.body := by
  have hAll : decisionHelpers.all (fun f => isStillList f.body) = true := by decide +kernel
  intro f hf
  exact still_of_isStillList f.body (List.all_eq_true.mp hAll f hf)

private def callsWithinNames (allowed : List Name) : List Fir.Wasm.Instruction → Bool
  | [] => true
  | i :: is => callsWithinOne allowed i && callsWithinNames allowed is
where
  callsWithinOne (allowed : List Name) : Fir.Wasm.Instruction → Bool
    | .call (.declaration n) => allowed.contains n
    | .call (.runtime _) => false
    | .block _ b | .loop _ b => callsWithinNames allowed b
    | .ifElse a b => callsWithinNames allowed a && callsWithinNames allowed b
    | _ => true

private theorem calls_of_callsWithinNames (allowed : List Name) :
    ∀ p, callsWithinNames allowed p = true → Calls (fun n => n ∈ allowed) p
  | [], _ => by rw [Calls]; trivial
  | i :: is, h => by
    simp only [callsWithinNames, Bool.and_eq_true] at h
    rw [Calls]
    exact ⟨callsOne_of_callsWithinOne allowed i h.1, calls_of_callsWithinNames allowed is h.2⟩
where
  callsOne_of_callsWithinOne (allowed : List Name) (i : Fir.Wasm.Instruction)
      (h : callsWithinNames.callsWithinOne allowed i = true) :
      CallsOne (fun n => n ∈ allowed) i := by
    cases i <;> first
      | (rename_i t; cases t with
          | declaration n => unfold CallsOne; simp only [callsWithinNames.callsWithinOne] at h; exact List.mem_of_elem_eq_true h
          | runtime _ => simp [callsWithinNames.callsWithinOne] at h)
      | (rename_i l b; unfold CallsOne; exact calls_of_callsWithinNames allowed b h)
      | (rename_i a b; simp only [callsWithinNames.callsWithinOne, Bool.and_eq_true] at h; unfold CallsOne;
          exact ⟨calls_of_callsWithinNames allowed a h.1, calls_of_callsWithinNames allowed b h.2⟩)
      | (unfold CallsOne; trivial)

/-- All 21 decision helpers form a completely self-contained `HelperStays.Group`:
each is `Settled` (no `rewindName`, helper-only calls, no direct self-tail calls)
and calls only members of `decisionHelpers`. -/
theorem decisionHelpers_group : Group decisionHelpers := by
  let names := decisionHelpers.map (·.name)
  have hClosed : decisionHelpers.all (fun f => callsWithinNames names f.body) = true := by decide +kernel
  have hTail : decisionHelpers.all (fun f => !containsDirectSelfTailCall f f.body) = true := by decide +kernel
  intro f hf
  have hCallsNames : Calls (fun n => n ∈ names) f.body :=
    calls_of_callsWithinNames names f.body (List.all_eq_true.mp hClosed f hf)
  have hCallsIn : Calls (fun n => ∃ g ∈ decisionHelpers, g.name = n) f.body :=
    Calls.imp (fun n hn => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hn
      exact ⟨g, hg, rfl⟩) f.body hCallsNames
  have hCallsHelper : Calls (fun n => isHelper n = true) f.body :=
    Calls.imp (fun n ⟨g, hg, hEq⟩ => hEq ▸ decisionHelpers_isHelper g hg) f.body hCallsIn
  have hTailF : containsDirectSelfTailCall f f.body = false := by
    have := List.all_eq_true.mp hTail f hf
    simpa using this
  have hNeRewind : f.name ≠ ResidentAllocator.rewindName := (decisionHelpers_free f hf).1
  exact ⟨⟨hNeRewind, hCallsHelper, hTailF⟩, hCallsIn⟩

/-- `ResidentBigNumeric.internalize` installs all 21 decision helpers verbatim. -/
theorem bigNumeric_has_decisionHelpers {m out : Fir.Wasm.Module}
    (ok : ResidentBigNumeric.internalize m false = .ok out) :
    Has out.functions decisionHelpers := by
  have hSub : ∀ f ∈ decisionHelpers,
      f ∈ (ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions).toList := by
    intro f hf
    simp only [decisionHelpers, decisionInternalHelpers, decisionExternalHelpers,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions,
        ResidentBigNumeric.limbFunctions, ResidentBigNumeric.externalFunctions]
  have hApp : ∃ prefixFns, out.functions =
      prefixFns ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions := by
    unfold ResidentBigNumeric.internalize at ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at ok
    split at ok; swap; · cases ok
    split at ok; swap; · cases ok
    split at ok; · cases ok
    split at ok; · cases ok
    split at ok; · cases ok
    cases ok; exact ⟨_, rfl⟩
  obtain ⟨pre, hOut⟩ := hApp
  intro f hf
  refine ⟨f, ?_, Same.refl f⟩
  rw [hOut, Array.append_assoc]
  exact Array.mem_append_right _ (Array.mem_def.mpr (hSub f hf))

/-- Every other `ResidentLinker.Step` preserves `Has · decisionHelpers`. -/
theorem step_keeps_decisionHelpers {s : ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (has : Has m.functions decisionHelpers)
    (ok : applyStep false s m = .ok out) :
    Has out.functions decisionHelpers :=
  has.stay decisionHelpers_group (FirTalos.Binary.HelperStays.step s m out ok)

/-- Any sequence of `ResidentLinker.Step`s preserves `Has · decisionHelpers`. -/
theorem steps_keeps_decisionHelpers {xs : List ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (has : Has m.functions decisionHelpers)
    (ok : applySteps false xs m = .ok out) :
    Has out.functions decisionHelpers :=
  has.stay decisionHelpers_group (FirTalos.Binary.HelperStays.steps xs m out ok)

/-- `ResidentDeadCode.pruneToExports` keeps every reachable decision helper unchanged (using `Still`). -/
theorem prune_keeps_decisionHelpers {m out : Fir.Wasm.Module} {exports : Array Name}
    (has : Has m.functions decisionHelpers)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    Kept out.functions decisionHelpers := by
  obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape ok
  generalize place names at_ old new _ = ρ at pruned
  intro f hf ⟨h, hThere, hName⟩
  obtain ⟨k, hIn, hSame⟩ := has f hf
  have hThereList : h ∈ out.functions.toList := by simpa using hThere
  rw [pruned.functions] at hThereList
  obtain ⟨h', hMem', rfl⟩ := List.mem_map.mp hThereList
  have hAlive := (List.mem_filter.mp hMem').2
  refine ⟨{ k with body := regl ρ k.body }, ?_, hSame.name, hSame.params, hSame.results, hSame.locals, ?_⟩
  · have hInOut : { k with body := regl ρ k.body } ∈ out.functions.toList := by
      rw [pruned.functions]
      refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨by simpa using hIn, ?_⟩, rfl⟩
      rw [hSame.name, ← hName]; exact hAlive
    simpa using hInOut
  · rw [hSame.body, decisionHelpers_still f hf ρ]

private theorem applySteps_has_decisionHelpers : ∀ (xs : List ResidentLinker.Step) (m out : Fir.Wasm.Module),
    .bigNumeric ∈ xs → applySteps false xs m = .ok out → Has out.functions decisionHelpers
  | [], _, _, hMem, _ => by cases hMem
  | s :: xs, m, out, hMem, ok => by
    rw [applySteps] at ok
    obtain ⟨mid, hFirst, hRest⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hTail
    · have hBig : ResidentBigNumeric.internalize m false = .ok mid :=
        FirTalos.Binary.CompiledAbi.mapError_ok hFirst
      exact steps_keeps_decisionHelpers (bigNumeric_has_decisionHelpers hBig) hRest
    · exact applySteps_has_decisionHelpers xs mid out hTail hRest

private theorem plan_has_decisionHelpers {pending : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (hIn : .bigNumeric ∈ pending.toList) (ok : applyPersistentPlan pending m = .ok out) :
    Has out.functions decisionHelpers := by
  rcases FirTalos.Linker.persistentPlan pending m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
  · cases pending with
    | mk l =>
      cases l with
      | nil => cases hIn
      | cons _ _ => simp [Array.isEmpty] at hEmpty
  · have hInP := applySteps_has_decisionHelpers pending.toList (FirTalos.Linker.probeModule m) p hIn r.steps
    exact plan_new r hInP fun f hf =>
      ⟨decisionHelpers_nonempty f hf, decisionHelpers_isHelper f hf⟩

private theorem planned_has_decisionHelpers (base : Nat) :
    ∀ (xs : List ResidentLinker.Step) (pending : Array ResidentLinker.Step)
      (m out : Fir.Wasm.Module),
    applyStepsPlanned base xs pending m = .ok out →
    (.bigNumeric ∈ pending.toList ∨ .bigNumeric ∈ xs) →
    Has out.functions decisionHelpers
  | [], pending, m, out, ok, hIn => by
    have hPend : .bigNumeric ∈ pending.toList := hIn.resolve_right (by simp)
    rw [applyStepsPlanned] at ok
    exact plan_has_decisionHelpers hPend ok
  | s :: xs, pending, m, out, ok, hIn => by
    rw [applyStepsPlanned] at ok
    split at ok
    · next hTail =>
      obtain ⟨a, hPlan, hRun⟩ := bind_ok ok
      rcases hIn with hPend | hMem
      · have hHasA := plan_has_decisionHelpers hPend hPlan
        have hHasB := hHasA.stay decisionHelpers_group (tails_stay base a)
        exact planned_keeps base decisionHelpers_group xs #[] _ out hRun hHasB
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · cases hTail
        · exact planned_has_decisionHelpers base xs #[] _ out hRun (.inr hRest)
    · split at ok
      · next hMat =>
        obtain ⟨a, hPlan, hMore⟩ := bind_ok ok
        obtain ⟨b, hStep, hRun⟩ := bind_ok hMore
        rcases hIn with hPend | hMem
        · have hHasA := plan_has_decisionHelpers hPend hPlan
          have hHasB := step_keeps_decisionHelpers hHasA hStep
          exact planned_keeps base decisionHelpers_group xs #[] b out hRun hHasB
        · rcases List.mem_cons.mp hMem with rfl | hRest
          · cases hMat
          · exact planned_has_decisionHelpers base xs #[] b out hRun (.inr hRest)
      · refine planned_has_decisionHelpers base xs (pending.push s) m out ok ?_
        rcases hIn with hPend | hMem
        · exact .inl (by simp [hPend])
        · rcases List.mem_cons.mp hMem with rfl | hRest
          · exact .inl (by simp)
          · exact .inr hRest

/-- `ResidentLinker.linkModule` ships all 21 decision helpers unchanged (`Kept`) whenever
`.bigNumeric ∈ policy.steps.toList` and `policy.validateEachStep = false`. -/
theorem linkModule_natDecision_ships {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    (once : policy.validateEachStep = false)
    (hasBig : .bigNumeric ∈ policy.steps.toList)
    (ok : ResidentLinker.linkModule policy m = .ok out) :
    Kept out.functions decisionHelpers := by
  unfold ResidentLinker.linkModule at ok
  rw [once] at ok
  simp only [Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  split at ok
  case h_2 => cases ok
  cases pub : policy.publicExports with
  | none =>
    simp only [pub] at ok
    obtain ⟨_, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, _, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, hSteps, ok⟩ := bind_ok ok
    obtain ⟨_, h, ok⟩ := bind_ok ok; cases h
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact Kept.of_has (planned_has_decisionHelpers _ _ #[] s _ hSteps (.inr hasBig))
  | some exports =>
    simp only [pub] at ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    obtain ⟨s, _, ok⟩ := bind_ok ok
    split at ok
    case h_2 => cases ok
    obtain ⟨x, hSteps, ok⟩ := bind_ok ok
    obtain ⟨y, hPruned, ok⟩ := bind_ok ok
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact prune_keeps_decisionHelpers
      (planned_has_decisionHelpers _ _ #[] s x hSteps (.inr hasBig))
      (FirTalos.Binary.CompiledAbi.transform_ok hPruned)

/-- `ResidentPanicReport.link` ships all 21 decision helpers unchanged (`Kept`). -/
theorem link_natDecision_ships {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (once : policy.validateEachStep = false)
    (hasBig : .bigNumeric ∈ policy.steps.toList)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    Kept out.functions decisionHelpers := by
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, _, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, hLinked, ok⟩ := bind_ok ok
  obtain ⟨r, hLast, ok⟩ := bind_ok ok
  cases ok
  have hLinked' : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert hLinked
    cases ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  have hKept := linkModule_natDecision_ships
    (policy := { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) })
    once hasBig hLinked'
  intro f hf ⟨h, hAt, hName⟩
  have hFree : Free f.name := decisionHelpers_free f hf
  have hThere : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, hMemK, hEq⟩ := reserveRange_names hLast hAt
    rcases installBounds_names hMemK with hBad | ⟨k', hMemK', hEq'⟩
    · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hFree.2.1
    · exact ⟨k', hMemK', hEq'.trans (hEq.trans hName)⟩
  obtain ⟨k, hAtK, hSame⟩ := hKept f hf hThere
  have hNamed : Free k.name := hSame.name ▸ hFree
  exact ⟨k, reserveRange_keeps hLast (installBounds_keeps _ _ hAtK hNamed) hNamed.1, hSame⟩

/-- **Compiled binary shipping theorem (`compiled_natDecision_ships`):**
For EVERY binary artifact produced by `compileBinaryArtifact program entries = .ok art`,
ALL 21 `Nat`/`Int` comparison & decision helpers (`decisionHelpers`: all 15 internal
validation/accessor/comparison helpers + all 6 external `Nat.decEq`/`Nat.decLt`/`Nat.decLe`/
`Int.decEq`/`Int.decLt`/`Int.decLe` helpers) ship unchanged (up to `HelperStays.Same`)
in `art.linked.functions`, with `Still` (no globals) and `Free` (names disjoint from
user/panic-report names). -/
theorem compiled_natDecision_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions decisionHelpers := by
  unfold Fir.Compiler.Contract.compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hMade' := FirTalos.Binary.CompiledAbi.mapError_ok hMade
  have hHasBig : .bigNumeric ∈ (ResidentLinker.closedApplicationAvailablePolicy
      (BinaryNames.prepare source) (entries.map Fir.Wasm.Symbol.binaryName)).steps.toList := by
    unfold ResidentLinker.closedApplicationAvailablePolicy ResidentLinker.closedApplicationFamilySteps
    simp
  have hKept := link_natDecision_ships rfl hHasBig hMade'
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first
      | split at ok
      | cases ok
    rfl
  rw [hLinkedEq]
  exact hKept

end Shipping

end FirTalos.Linking.NatDecision
