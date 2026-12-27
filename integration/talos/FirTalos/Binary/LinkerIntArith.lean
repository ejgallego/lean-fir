import Batteries.Tactic.OpenPrivate
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.PrimitiveTable
import Fir.Wasm.Concrete.IntegerAllocationCorrectness
import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Wasm.Emit.ResidentNatArithmetic
import FirTalos.Binary.HelperStays
import FirTalos.Binary.HostedStoreRel
import FirTalos.Binary.LinkerAllocBlock
import FirTalos.Binary.LinkerSameMemory
import FirTalos.ConcreteResidentBigNumeric
import FirTalos.ConcreteResidentBigNumericAllocator
import FirTalos.ConcreteResidentNat
import FirTalos.ConcreteResidentNatMul
import FirTalos.HostedExternalServiceBridge

/-!
# Resident `Int` arithmetic external linking (`intTable` completion)

Covers all seven remaining `intTable` primitives in `Fir.Compiler.Primitives.intTable`:
1. `Int.ofNat` (`ResidentBigNumeric.intOfNatFunction`)
2. `Int.negSucc` (`ResidentBigNumeric.intNegSuccFunction`)
3. `Int.natAbs` (`ResidentBigNumeric.intNatAbsFunction`)
4. `Int.neg` (`ResidentBigNumeric.intNegFunction`)
5. `Int.add` (`ResidentBigNumeric.intAddFunction`)
6. `Int.sub` (`ResidentBigNumeric.intSubFunction`)
7. `Int.mul` (`ResidentNatArithmetic.intMulFunction`)

Together with the three `Int` decision primitives (`Int.decEq`, `Int.decLt`,
`Int.decLe`), this completes 10/10 (100%) coverage of `intTable`.
-/

set_option autoImplicit false

namespace FirTalos.Linking.IntArith

open Lean Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.LeanIR Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.ExecSteps

/-! ## 1. Canonical Value Relations, `IntArithKind`, and `intTable` Bridges -/

/-- The seven arithmetic primitives completing `Fir.Compiler.Primitives.intTable`. -/
inductive IntArithKind where
  | fromNat
  | negSucc
  | natAbs
  | neg
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Source Lean declaration name for each `Int` arithmetic primitive. -/
def intArithDecl : IntArithKind → Name
  | .fromNat => ``Int.ofNat
  | .negSucc => ``Int.negSucc
  | .natAbs => ``Int.natAbs
  | .neg => ``Int.neg
  | .add => ``Int.add
  | .sub => ``Int.sub
  | .mul => ``Int.mul

/-- Emitted resident helper function for each `Int` arithmetic primitive. -/
def intArithFunction : IntArithKind → Fir.Wasm.Function
  | .fromNat => ResidentBigNumeric.intOfNatFunction
  | .negSucc => ResidentBigNumeric.intNegSuccFunction
  | .natAbs => ResidentBigNumeric.intNatAbsFunction
  | .neg => ResidentBigNumeric.intNegFunction
  | .add => ResidentBigNumeric.intAddFunction
  | .sub => ResidentBigNumeric.intSubFunction
  | .mul => ResidentNatArithmetic.intMulFunction

/-- Whether an `Int` arithmetic primitive is unary (`true`) or binary (`false`). -/
def IntArithKind.isUnary : IntArithKind → Bool
  | .fromNat | .negSucc | .natAbs | .neg => true
  | .add | .sub | .mul => false

/-- Canonical physical boundary required by `ResidentBigNumeric.validateIntegerFunction`
for a heap-backed arbitrary-precision `Int`. -/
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

/-- A canonical Wasm32 `i32` representation of a natural number `n` in memory `s`. -/
inductive NatWordRel (s : MemoryState) : UInt32 → Nat → Prop where
  | immediate (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
      NatWordRel s (UInt32.ofNat (Word32.encodeImmediate n h).value) n
  | heap (addr : Word32) (n : Nat) (hdr : Header)
      (adm : NaturalValidatorAdmission s addr n hdr) :
      NatWordRel s (UInt32.ofNat addr.value) n

/-- A canonical Wasm32 `i32` representation of an integer `i` in memory `s`. -/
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

/-- Exact `intTable` evaluation lemmas on `Leaf.give` for all 7 arithmetic ops. -/
theorem intTable_ofNat (n : Nat) :
    (intTable ``Int.ofNat).bind (· [Leaf.give n]) = some (Leaf.give (Int.ofNat n)) := by
  simp only [intTable, Option.bind_some]; rw [fn1_give]

theorem intTable_negSucc (n : Nat) :
    (intTable ``Int.negSucc).bind (· [Leaf.give n]) = some (Leaf.give (Int.negSucc n)) := by
  simp only [intTable, Option.bind_some]; rw [fn1_give]

theorem intTable_natAbs (i : Int) :
    (intTable ``Int.natAbs).bind (· [Leaf.give i]) = some (Leaf.give (Int.natAbs i)) := by
  simp only [intTable, Option.bind_some]; rw [fn1_give]

theorem intTable_neg (i : Int) :
    (intTable ``Int.neg).bind (· [Leaf.give i]) = some (Leaf.give (Int.neg i)) := by
  simp only [intTable, Option.bind_some]; rw [fn1_give]

theorem intTable_add (x y : Int) :
    (intTable ``Int.add).bind (· [Leaf.give x, Leaf.give y]) = some (Leaf.give (Int.add x y)) := by
  simp only [intTable, Option.bind_some]; rw [fn2_give]

theorem intTable_sub (x y : Int) :
    (intTable ``Int.sub).bind (· [Leaf.give x, Leaf.give y]) = some (Leaf.give (Int.sub x y)) := by
  simp only [intTable, Option.bind_some]; rw [fn2_give]

theorem intTable_mul (x y : Int) :
    (intTable ``Int.mul).bind (· [Leaf.give x, Leaf.give y]) = some (Leaf.give (Int.mul x y)) := by
  simp only [intTable, Option.bind_some]; rw [fn2_give]

/-! ### Immediate word encoding & arithmetic identities -/

/-- Exact 32-bit word for an immediate small `Int`. -/
def smallIntWord (i : Int) (_small : WordSize.bits32.isSmallInt i = true) : UInt32 :=
  UInt32.ofNat
    (Word32.encodeImmediate
      (WordSize.bits32.encodeSmallIntPayload i)
      (smallInt_bound i)).value

/-- Exact 32-bit word for an immediate small `Nat`. -/
def smallNatWord (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) : UInt32 :=
  UInt32.ofNat (Word32.encodeImmediate n h).value

theorem smallInt_bounds {i : Int} (h : WordSize.bits32.isSmallInt i = true) :
    -(2 ^ 30 : Int) ≤ i ∧ i < (2 ^ 30 : Int) := by
  unfold WordSize.isSmallInt at h
  have h' := of_decide_eq_true h
  simp only [WordSize.smallIntMin, WordSize.smallIntMax] at h'
  omega

theorem isSmallInt_iff (i : Int) :
    WordSize.bits32.isSmallInt i = true ↔ -(2 ^ 30 : Int) ≤ i ∧ i < (2 ^ 30 : Int) := by
  unfold WordSize.isSmallInt
  rw [decide_eq_true_eq]
  simp only [WordSize.smallIntMin, WordSize.smallIntMax]
  omega

theorem smallNatWord_toNat (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    (smallNatWord n h).toNat = 2 * n + 1 := by
  have hLe : n ≤ 2 ^ 31 - 1 := h
  simp only [smallNatWord, Word32.encodeImmediate]
  rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
  omega

theorem smallNatWord_and_one (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    smallNatWord n h &&& (1 : UInt32) = 1 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, smallNatWord_toNat n h]
  change (2 * n + 1) &&& 1 = 1
  rw [Nat.and_one_is_mod]; omega

theorem smallNatWord_shr_one (n : Nat) (h : n ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    smallNatWord n h >>> (1 : UInt32) = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  have hLe : n ≤ 2 ^ 31 - 1 := h
  rw [UInt32.toNat_shiftRight, smallNatWord_toNat n h,
    UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
  change (2 * n + 1) >>> (1 % 32) = n
  rw [Nat.shiftRight_eq_div_pow]
  change (2 * n + 1) / 2 = n
  omega

theorem smallIntWord_toNat (i : Int) (h : WordSize.bits32.isSmallInt i = true) :
    (smallIntWord i h).toNat = 2 * WordSize.bits32.encodeSmallIntPayload i + 1 := by
  have hLe : WordSize.bits32.encodeSmallIntPayload i ≤ 2 ^ 31 - 1 := smallInt_bound i
  simp only [smallIntWord, Word32.encodeImmediate]
  rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
  omega

theorem smallIntWord_toNat_nonneg {i : Int} (h : WordSize.bits32.isSmallInt i = true)
    (hNonneg : 0 ≤ i) :
    (smallIntWord i h).toNat = 2 * i.natAbs + 1 := by
  rw [smallIntWord_toNat i h]
  have ⟨_, hHi⟩ := smallInt_bounds h
  simp only [WordSize.encodeSmallIntPayload]
  have hMod : (i % (2 ^ (32 - 1) : Int)).toNat = i.natAbs := by omega
  rw [hMod]

theorem smallIntWord_toNat_neg {i : Int} (h : WordSize.bits32.isSmallInt i = true)
    (hNeg : i < 0) :
    (smallIntWord i h).toNat = 2 ^ 32 - 2 * i.natAbs + 1 := by
  rw [smallIntWord_toNat i h]
  have ⟨hLo, _⟩ := smallInt_bounds h
  simp only [WordSize.encodeSmallIntPayload]
  have hMod : (i % (2 ^ (32 - 1) : Int)).toNat = 2 ^ 31 - i.natAbs := by omega
  rw [hMod]; omega

theorem smallIntWord_and_one (i : Int) (h : WordSize.bits32.isSmallInt i = true) :
    smallIntWord i h &&& (1 : UInt32) = 1 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, smallIntWord_toNat i h]
  change (2 * WordSize.bits32.encodeSmallIntPayload i + 1) &&& 1 = 1
  rw [Nat.and_one_is_mod]; omega

theorem smallIntWord_zero :
    smallIntWord 0 (by decide) = (1 : UInt32) := by
  apply UInt32.toNat_inj.mp
  rw [smallIntWord_toNat_nonneg _ (by omega)]
  rfl

theorem smallIntWord_minInt :
    smallIntWord (-(2 ^ 30 : Int)) (by decide) = (2147483649 : UInt32) := by
  apply UInt32.toNat_inj.mp
  rw [smallIntWord_toNat_neg _ (by omega)]
  decide

theorem smallIntWord_eq_minInt_iff {i : Int} (h : WordSize.bits32.isSmallInt i = true) :
    smallIntWord i h = (2147483649 : UInt32) ↔ i = -(2 ^ 30 : Int) := by
  have ⟨hLo, hHi⟩ := smallInt_bounds h
  constructor
  · intro hEq
    have hNat := congrArg UInt32.toNat hEq
    by_cases hN : 0 ≤ i
    · rw [smallIntWord_toNat_nonneg h hN] at hNat; change 2 * i.natAbs + 1 = 2147483649 at hNat; omega
    · rw [smallIntWord_toNat_neg h (by omega)] at hNat; change 2 ^ 32 - 2 * i.natAbs + 1 = 2147483649 at hNat; omega
  · rintro rfl; exact smallIntWord_minInt

/-- Exact formula for `ResidentBigNumeric.intNegFunction` on every immediate
`Int` except `-2^30`: `(2 : UInt32) - smallIntWord i h = smallIntWord (-i) h'`. -/
theorem immediate_intNeg_word {i : Int} (h : WordSize.bits32.isSmallInt i = true)
    (hNe : i ≠ -(2 ^ 30 : Int)) :
    ∃ h' : WordSize.bits32.isSmallInt (-i) = true,
      (2 : UInt32) - smallIntWord i h = smallIntWord (-i) h' := by
  have ⟨hLo, hHi⟩ := smallInt_bounds h
  have h' : WordSize.bits32.isSmallInt (-i) = true := (isSmallInt_iff (-i)).mpr (by omega)
  refine ⟨h', UInt32.toNat_inj.mp ?_⟩
  rw [UInt32.toNat_sub]
  change (UInt32.size - (smallIntWord i h).toNat + 2) % UInt32.size = (smallIntWord (-i) h').toNat
  by_cases hZero : i = 0
  · subst hZero; simp [smallIntWord_zero, UInt32.size]
  · by_cases hPos : 0 < i
    · rw [smallIntWord_toNat_nonneg h (by omega), smallIntWord_toNat_neg h' (by omega)]
      have hAbs : (-i).natAbs = i.natAbs := Int.natAbs_neg i
      rw [hAbs]
      have hSize : UInt32.size = 2 ^ 32 := rfl
      rw [hSize]; omega
    · have hNeg : i < 0 := by omega
      rw [smallIntWord_toNat_neg h hNeg, smallIntWord_toNat_nonneg h' (by omega)]
      have hAbs : (-i).natAbs = i.natAbs := Int.natAbs_neg i
      rw [hAbs]
      have hSize : UInt32.size = 2 ^ 32 := rfl
      rw [hSize]; omega

/-- Exact formula for `ResidentNumeric.makeIntegerFunction` immediate positive branch:
`low + low + 1 = smallIntWord (Int.ofNat low.toNat) h` when `low.toNat < 2^30`. -/
theorem makeInteger_immediate_pos_word {low : UInt32} (hLt : low.toNat < 2 ^ 30) :
    ∃ h : WordSize.bits32.isSmallInt (Int.ofNat low.toNat) = true,
      low + low + (1 : UInt32) = smallIntWord (Int.ofNat low.toNat) h := by
  have hOf : Int.ofNat low.toNat = (low.toNat : Int) := rfl
  have h : WordSize.bits32.isSmallInt (Int.ofNat low.toNat) = true :=
    (isSmallInt_iff _).mpr (by rw [hOf]; omega)
  refine ⟨h, UInt32.toNat_inj.mp ?_⟩
  rw [smallIntWord_toNat_nonneg h (by rw [hOf]; omega), UInt32.toNat_add, UInt32.toNat_add]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have hAbs : (Int.ofNat low.toNat).natAbs = low.toNat := rfl
  rw [h1, hAbs]; omega

/-- Exact formula for `ResidentNumeric.makeIntegerFunction` immediate negative branch:
`1 - low - low = smallIntWord (-(Int.ofNat low.toNat)) h` when `low.toNat ≤ 2^30`. -/
theorem makeInteger_immediate_neg_word {low : UInt32} (hLe : low.toNat ≤ 2 ^ 30) :
    ∃ h : WordSize.bits32.isSmallInt (-(Int.ofNat low.toNat)) = true,
      (1 : UInt32) - low - low = smallIntWord (-(Int.ofNat low.toNat)) h := by
  have hOf : Int.ofNat low.toNat = (low.toNat : Int) := rfl
  have h : WordSize.bits32.isSmallInt (-(Int.ofNat low.toNat)) = true :=
    (isSmallInt_iff _).mpr (by rw [hOf]; omega)
  refine ⟨h, UInt32.toNat_inj.mp ?_⟩
  by_cases hZ : low.toNat = 0
  · have hLowZ : low = 0 := UInt32.toNat_inj.mp hZ
    subst hLowZ
    simp [smallIntWord_zero]
  · rw [smallIntWord_toNat_neg h (by rw [hOf]; omega), UInt32.toNat_sub, UInt32.toNat_sub]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hAbs : (-(Int.ofNat low.toNat)).natAbs = low.toNat := by
      rw [Int.natAbs_neg]; rfl
    rw [h1, hAbs]; omega

/-- Exact formula for `ResidentNumeric.makeNaturalFunction` immediate branch:
`low + low + 1 = smallNatWord low.toNat h` when `low.toNat < 2^31`. -/
theorem makeNatural_immediate_word {low : UInt32} (hLt : low.toNat < 2 ^ 31) :
    ∃ h : low.toNat ≤ Fir.LeanIR.Impure.maxTaggedPayload,
      low + low + (1 : UInt32) = smallNatWord low.toNat h := by
  have h : low.toNat ≤ Fir.LeanIR.Impure.maxTaggedPayload := by
    change low.toNat ≤ 2 ^ 31 - 1; omega
  refine ⟨h, UInt32.toNat_inj.mp ?_⟩
  rw [smallNatWord_toNat low.toNat h, UInt32.toNat_add, UInt32.toNat_add]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1]; omega

theorem intNegSucc_eq_neg_succ (n : Nat) :
    Int.negSucc n = -(Int.ofNat (n + 1)) := by
  rfl

/-! ## 2. Resident Linker Helper Shipping (`compiled_intArithCore_ships`, `compiled_intArithMul_ships`) -/

section Shipping

open FirTalos.Binary.HelperStays
open FirTalos.Linker (Free bind_ok regl reglOne reserveRange_names reserveRange_keeps
  installBounds_names installBounds_keeps prune_shape place)
open private applyStep applySteps applyStepsPlanned applyPersistentPlan
  isTailCallStep requiresMaterializedBodies from Fir.Wasm.Emit.ResidentLinker
open private requiredHelpers from Fir.Wasm.Emit.ResidentNatArithmetic
open private containsDirectSelfTailCall from Fir.Wasm.Emit.TailCall

/-! ### Pure-kernel `String.replace` & `Name.toString` evaluation for `ResidentNumeric.externalName` -/

private theorem slice!_copy_bytes (s : String) (p1 p2 : s.toSlice.Pos) (hle : p1 ≤ p2) :
    (s.toSlice.slice! p1 p2).copy.toByteArray =
      s.toByteArray.extract p1.offset.byteIdx p2.offset.byteIdx := by
  simp [String.Slice.slice!, String.Slice.slice, hle, String.Slice.toByteArray_copy,
    String.toSlice, String.Slice.Pos.str, String.Pos.Raw.offsetBy]

private theorem isValid_of_ascii (s : String)
    (hAscii : ∀ i (hi : i < s.toByteArray.size), (s.toByteArray[i]'hi).toNat < 128)
    {idx : Nat} (hLt : idx < s.toByteArray.size) :
    String.Pos.Raw.IsValid s ⟨idx⟩ := by
  rw [String.Pos.Raw.isValid_iff_isUTF8FirstByte]
  right
  refine ⟨hLt, ?_⟩
  have h128 : (s.getUTF8Byte ⟨idx⟩ hLt).toNat < 128 := hAscii idx hLt
  unfold UInt8.IsUTF8FirstByte
  have hAnd : (s.getUTF8Byte ⟨idx⟩ hLt &&& 0x80) = 0 := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and]
    change (s.getUTF8Byte ⟨idx⟩ hLt).toNat &&& 128 = 0
    have hBit : ∀ n < 2 ^ 7, n &&& 128 = 0 := by
      intro n hn
      have : Nat.testBit (n &&& 128) = fun _ => false := by
        funext k
        rw [Nat.testBit_and]
        by_cases hk : k = 7
        · subst hk; simp [Nat.testBit_lt_two_pow hn]
        · have : Nat.testBit 128 k = false := by
            change Nat.testBit (2 ^ 7) k = false
            rw [Nat.testBit_two_pow]; exact decide_eq_false (Ne.symm hk)
          simp [this]
      exact Nat.eq_of_testBit_eq fun k => by rw [congrFun this k, Nat.zero_testBit]
    exact hBit _ h128
  simp [hAnd]

private theorem toSlice_copy (s : String) : s.toSlice.copy = s := by
  have h := String.Slice.toByteArray_copy (s := s.toSlice)
  have hEx : s.toByteArray.extract 0 s.toByteArray.size = s.toByteArray := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    exact Array.extract_eq_self_of_le (Nat.le_refl _)
  have hEq : s.toSlice.copy.toByteArray = s.toByteArray := by
    change s.toSlice.copy.toByteArray = s.toByteArray.extract 0 s.toByteArray.size at h
    exact h.trans hEx
  cases h1 : s.toSlice.copy; cases s
  rw [h1] at hEq
  congr

private theorem string_eq_of_data {s t : String}
    (h : s.toByteArray.data = t.toByteArray.data) : s = t := by
  have hb : s.toByteArray = t.toByteArray := ByteArray.ext h
  cases s; cases t; congr

private theorem replace_dot_bytes (s : String)
    (hAscii : ∀ i (hi : i < s.toByteArray.size), (s.toByteArray[i]'hi).toNat < 128) :
    (s.replace "." "_").toByteArray.data =
      s.toByteArray.data.map (fun b => if b == 46 then 95 else b) := by
  have hPatNE : (".".toSlice).isEmpty = false := by decide
  have hDotSz : ".".toByteArray.size = 1 := by decide
  have hDotData : ".".toByteArray.data = #[46] := by decide
  have hDot0 : ".".toByteArray[0]'(by decide) = 46 := by decide
  have hUnderData : ((String.ToSlice.toSlice "_").copy).toByteArray.data = #[95] := by decide
  have hCopy : s.toSlice.copy = s := toSlice_copy s
  have hValid := @String.Slice.Pattern.Model.LawfulToForwardSearcherModel.isValidSearchFrom_toList
    String.Slice ".".toSlice _ _ _ _ _
    (String.Slice.Pattern.Model.ForwardSliceSearcher.lawfulToForwardSearcherModel hPatNE) s.toSlice
  simp only [String.replace, String.Slice.replace]
  change (Std.Iter.fold _ "" (String.Slice.Pattern.ToForwardSearcher.toSearcher ".".toSlice s.toSlice)).toByteArray.data = _
  rw [← Std.Iter.foldl_toList]
  have hAppendSlice : ∀ (a : String) (sl : String.Slice), a ++ sl = a ++ sl.copy := by
    intro a sl; simp [HAppend.hAppend, Append.append]
  have hFold : ∀ (pos : s.toSlice.Pos) (l : List (String.Slice.Pattern.SearchStep s.toSlice))
      (acc : String),
      String.Slice.Pattern.Model.IsValidSearchFrom ".".toSlice pos l →
      (l.foldl (fun x x_1 => match x, x_1 with
        | sofar, .matched _ _ => sofar ++ String.ToSlice.toSlice "_"
        | sofar, .rejected a b => sofar ++ s.toSlice.slice! a b) acc).toByteArray.data =
      acc.toByteArray.data ++
        (s.toByteArray.data.extract pos.offset.byteIdx s.toByteArray.size).map
          (fun b => if b == 46 then 95 else b) := by
    intro pos l acc hv
    induction hv generalizing acc with
    | endPos =>
      have hEnd : s.toSlice.endPos.offset.byteIdx = s.toByteArray.size := rfl
      have hEmpEx : s.toByteArray.data.extract s.toByteArray.size s.toByteArray.size = #[] :=
        Array.extract_eq_empty_iff.mpr (Nat.min_le_left _ _)
      rw [List.foldl_nil, hEnd, hEmpEx, Array.map_empty, Array.append_empty]
    | @matched l p1 p2 hLong hRest ih =>
      rw [List.foldl_cons, ih]
      dsimp only
      rw [hAppendSlice]
      have hEx := (String.Slice.Pattern.Model.ForwardSliceSearcher.isLongestMatchAt_iff_extract hPatNE).mp hLong
      rw [hCopy, toSlice_copy] at hEx
      have hP2Le : p2.offset.byteIdx ≤ s.toByteArray.size := p2.isValidForSlice.le_utf8ByteSize
      have hLe : p1.offset.byteIdx ≤ p2.offset.byteIdx := by
        have hSz := congrArg ByteArray.size hEx
        rw [ByteArray.size_extract, hDotSz] at hSz
        omega
      rw [String.toByteArray_append, ByteArray.data_append, Array.append_assoc]
      congr 1
      rw [hUnderData]
      have hExData : s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx = #[46] := by
        have := congrArg ByteArray.data hEx
        rwa [ByteArray.data_extract, hDotData] at this
      have hSplit : s.toByteArray.data.extract p1.offset.byteIdx s.toByteArray.size =
          s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx ++
          s.toByteArray.data.extract p2.offset.byteIdx s.toByteArray.size := by
        have := Array.extract_append_extract (as := s.toByteArray.data)
          (i := p1.offset.byteIdx) (j := p2.offset.byteIdx) (k := s.toByteArray.size)
        rw [Nat.min_eq_left hLe, Nat.max_eq_right hP2Le] at this
        exact this.symm
      rw [hSplit, hExData, Array.map_append]
      simp
    | @mismatched l p1 p2 hLt hNo hRest ih =>
      rw [List.foldl_cons, ih]
      dsimp only
      rw [hAppendSlice]
      have hLtOff : p1.offset.byteIdx < p2.offset.byteIdx := String.Slice.Pos.lt_iff.mp hLt
      have hLe : p1 ≤ p2 := String.Slice.Pos.le_iff.mpr (Nat.le_of_lt hLtOff)
      have hP2Le : p2.offset.byteIdx ≤ s.toByteArray.size := p2.isValidForSlice.le_utf8ByteSize
      rw [String.toByteArray_append, ByteArray.data_append, Array.append_assoc]
      congr 1
      rw [slice!_copy_bytes s p1 p2 hLe, ByteArray.data_extract]
      have hSplit : s.toByteArray.data.extract p1.offset.byteIdx s.toByteArray.size =
          s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx ++
          s.toByteArray.data.extract p2.offset.byteIdx s.toByteArray.size := by
        have := Array.extract_append_extract (as := s.toByteArray.data)
          (i := p1.offset.byteIdx) (j := p2.offset.byteIdx) (k := s.toByteArray.size)
        rw [Nat.min_eq_left (Nat.le_of_lt hLtOff), Nat.max_eq_right hP2Le] at this
        exact this.symm
      rw [hSplit, Array.map_append]
      congr 1
      apply Array.ext_getElem?
      intro j
      rw [Array.getElem?_map]
      by_cases hj : j < (s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx).size
      · rw [Array.getElem?_eq_getElem hj, Option.map_some]
        congr 1
        have hIdxLt : p1.offset.byteIdx + j < p2.offset.byteIdx := by
          simp [Array.size_extract] at hj; omega
        have hElem : (s.toByteArray.data.extract p1.offset.byteIdx p2.offset.byteIdx)[j]'hj =
            s.toByteArray[p1.offset.byteIdx + j]'(by omega) := by
          rw [Array.getElem_extract]; rfl
        rw [hElem]
        by_cases hDot : s.toByteArray[p1.offset.byteIdx + j]'(by omega) == 46
        · exfalso
          have hv := isValid_of_ascii s hAscii (idx := p1.offset.byteIdx + j) (by omega)
          let pos : s.toSlice.Pos := (String.Pos.mk ⟨p1.offset.byteIdx + j⟩ hv).toSlice
          have hGe : p1 ≤ pos := String.Slice.Pos.le_iff.mpr (by show p1.offset.byteIdx ≤ p1.offset.byteIdx + j; omega)
          have hLtP : pos < p2 := String.Slice.Pos.lt_iff.mpr (by show p1.offset.byteIdx + j < p2.offset.byteIdx; omega)
          refine hNo pos hGe hLtP ?_
          rw [String.Slice.Pattern.Model.ForwardSliceSearcher.matchesAt_iff_getElem hPatNE]
          refine ⟨by rw [hCopy, toSlice_copy, hDotSz]; show p1.offset.byteIdx + j + 1 ≤ s.toByteArray.size; omega,
            fun k hk => ?_⟩
          rw [toSlice_copy, hDotSz] at hk
          have hk0 : k = 0 := by omega
          subst hk0
          have h46 : s.toByteArray[p1.offset.byteIdx + j]'(by omega) = 46 := beq_iff_eq.mp hDot
          simp only [hCopy, toSlice_copy, Nat.add_zero]
          exact hDot0.trans h46.symm
        · simp [hDot]
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none]
  have h0 := hFold s.toSlice.startPos _ "" hValid
  have hStart : s.toSlice.startPos.offset.byteIdx = 0 := rfl
  have hEmpty : "".toByteArray.data = #[] := rfl
  have hFull : s.toByteArray.data.extract 0 s.toByteArray.size = s.toByteArray.data :=
    Array.extract_eq_self_of_le (Nat.le_refl _)
  rw [hStart, hEmpty, Array.empty_append, hFull] at h0
  convert h0 using 4
  funext x step
  cases step <;> rfl

private theorem replace_dot_eq (s t : String)
    (hAscii : s.toByteArray.data.toList.all (·.toNat < 128) = true)
    (hBytes : s.toByteArray.data.toList.map (fun b => if b == 46 then 95 else b) = t.toByteArray.data.toList) :
    s.replace "." "_" = t := by
  apply string_eq_of_data
  rw [replace_dot_bytes s (fun i hi => by
    have hMem : s.toByteArray.data[i]'hi ∈ s.toByteArray.data.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
    have h := List.all_eq_true.mp hAscii _ hMem
    exact of_decide_eq_true h)]
  exact Array.toList_inj.mp (by simpa [Array.toList_map] using hBytes)

open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name in
private theorem escapePart_of_toList (s : String)
    (h1 : 0 < s.utf8ByteSize)
    (h2 : Lean.isIdFirst (s.front?.getD 'A') = true)
    (h3 : (s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest = true) :
    Lean.Name.escapePart s false = some s := by
  have hall : (s.toRawSubstring.drop 1).all Lean.isIdRest = true := by
    rw [Substring.Raw.all, String.Slice.all_bool_eq]
    exact h3
  simp [Lean.Name.escapePart, Lean.Name.needsNoEscape, h1, h2, hall]

open private Lean.Name.needsNoEscape Lean.Name.toStringWithSep.maybeEscape
  from Init.Data.ToString.Name in
private theorem name_toString_2 (s1 s2 : String)
    (e1 : Lean.Name.escapePart s1 false = some s1)
    (e2 : Lean.Name.escapePart s2 false = some s2) :
    (Lean.Name.str (Lean.Name.str .anonymous s1) s2).toString = s1 ++ "." ++ s2 := by
  unfold Lean.Name.toString Lean.Name.toStringWithToken
  generalize (true && _ && _ && _) = esc
  cases esc <;> simp [Lean.Name.toStringWithSep, Lean.Name.toStringWithSep.maybeEscape, e1, e2]

private theorem numExtName_2 (s1 s2 : String)
    (e1 : Lean.Name.escapePart s1 false = some s1)
    (e2 : Lean.Name.escapePart s2 false = some s2)
    (hAscii : (s1 ++ "." ++ s2).toByteArray.data.toList.all (·.toNat < 128) = true)
    (hBytes : (s1 ++ "." ++ s2).toByteArray.data.toList.map (fun b => if b == 46 then 95 else b) =
      (s1 ++ "_" ++ s2).toByteArray.data.toList) :
    ResidentNumeric.externalName (Lean.Name.str (Lean.Name.str .anonymous s1) s2) =
      Name.mkSimple ("fir_ext_" ++ s1 ++ "_" ++ s2) := by
  unfold ResidentNumeric.externalName
  rw [name_toString_2 s1 s2 e1 e2, replace_dot_eq _ _ hAscii hBytes]
  simp [toString, String.append_assoc]

private theorem bigExtName_2 (s1 s2 : String)
    (e1 : Lean.Name.escapePart s1 false = some s1)
    (e2 : Lean.Name.escapePart s2 false = some s2)
    (hAscii : (s1 ++ "." ++ s2).toByteArray.data.toList.all (·.toNat < 128) = true)
    (hBytes : (s1 ++ "." ++ s2).toByteArray.data.toList.map (fun b => if b == 46 then 95 else b) =
      (s1 ++ "_" ++ s2).toByteArray.data.toList) :
    ResidentBigNumeric.externalName (Lean.Name.str (Lean.Name.str .anonymous s1) s2) =
      Name.mkSimple ("fir_big_ext_" ++ s1 ++ "_" ++ s2) := by
  unfold ResidentBigNumeric.externalName
  rw [name_toString_2 s1 s2 e1 e2, replace_dot_eq _ _ hAscii hBytes]
  simp [toString, String.append_assoc]

private theorem escapePart_Nat : Lean.Name.escapePart "Nat" false = some "Nat" :=
  escapePart_of_toList "Nat" (by decide) (by decide +kernel) (by decide +kernel)
private theorem escapePart_Int : Lean.Name.escapePart "Int" false = some "Int" :=
  escapePart_of_toList "Int" (by decide) (by decide +kernel) (by decide +kernel)

private theorem numExtNames_eq :
    ResidentNumeric.externalDeclarations.map ResidentNumeric.externalName = #[
      Name.mkSimple "fir_ext_Int_ofNat",
      Name.mkSimple "fir_ext_Int_decLt",
      Name.mkSimple "fir_ext_Int_natAbs",
      Name.mkSimple "fir_ext_Int_sub",
      Name.mkSimple "fir_ext_Nat_add",
      Name.mkSimple "fir_ext_Nat_decEq",
      Name.mkSimple "fir_ext_Nat_sub",
      Name.mkSimple "fir_ext_Int_add",
      Name.mkSimple "fir_ext_Nat_decLt",
      Name.mkSimple "fir_ext_Nat_decLe",
      Name.mkSimple "fir_ext_Int_negSucc",
      Name.mkSimple "fir_ext_Int_neg",
      Name.mkSimple "fir_ext_Int_decEq",
      Name.mkSimple "fir_ext_Int_decLe"] := by
  have h1 : ResidentNumeric.externalName `Int.ofNat = Name.mkSimple "fir_ext_Int_ofNat" :=
    numExtName_2 "Int" "ofNat" escapePart_Int (escapePart_of_toList "ofNat" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h2 : ResidentNumeric.externalName `Int.decLt = Name.mkSimple "fir_ext_Int_decLt" :=
    numExtName_2 "Int" "decLt" escapePart_Int (escapePart_of_toList "decLt" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h3 : ResidentNumeric.externalName `Int.natAbs = Name.mkSimple "fir_ext_Int_natAbs" :=
    numExtName_2 "Int" "natAbs" escapePart_Int (escapePart_of_toList "natAbs" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h4 : ResidentNumeric.externalName `Int.sub = Name.mkSimple "fir_ext_Int_sub" :=
    numExtName_2 "Int" "sub" escapePart_Int (escapePart_of_toList "sub" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h5 : ResidentNumeric.externalName `Nat.add = Name.mkSimple "fir_ext_Nat_add" :=
    numExtName_2 "Nat" "add" escapePart_Nat (escapePart_of_toList "add" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h6 : ResidentNumeric.externalName `Nat.decEq = Name.mkSimple "fir_ext_Nat_decEq" :=
    numExtName_2 "Nat" "decEq" escapePart_Nat (escapePart_of_toList "decEq" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h7 : ResidentNumeric.externalName `Nat.sub = Name.mkSimple "fir_ext_Nat_sub" :=
    numExtName_2 "Nat" "sub" escapePart_Nat (escapePart_of_toList "sub" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h8 : ResidentNumeric.externalName `Int.add = Name.mkSimple "fir_ext_Int_add" :=
    numExtName_2 "Int" "add" escapePart_Int (escapePart_of_toList "add" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h9 : ResidentNumeric.externalName `Nat.decLt = Name.mkSimple "fir_ext_Nat_decLt" :=
    numExtName_2 "Nat" "decLt" escapePart_Nat (escapePart_of_toList "decLt" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h10 : ResidentNumeric.externalName `Nat.decLe = Name.mkSimple "fir_ext_Nat_decLe" :=
    numExtName_2 "Nat" "decLe" escapePart_Nat (escapePart_of_toList "decLe" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h11 : ResidentNumeric.externalName `Int.negSucc = Name.mkSimple "fir_ext_Int_negSucc" :=
    numExtName_2 "Int" "negSucc" escapePart_Int (escapePart_of_toList "negSucc" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h12 : ResidentNumeric.externalName `Int.neg = Name.mkSimple "fir_ext_Int_neg" :=
    numExtName_2 "Int" "neg" escapePart_Int (escapePart_of_toList "neg" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h13 : ResidentNumeric.externalName `Int.decEq = Name.mkSimple "fir_ext_Int_decEq" :=
    numExtName_2 "Int" "decEq" escapePart_Int (escapePart_of_toList "decEq" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  have h14 : ResidentNumeric.externalName `Int.decLe = Name.mkSimple "fir_ext_Int_decLe" :=
    numExtName_2 "Int" "decLe" escapePart_Int (escapePart_of_toList "decLe" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)
  apply Array.toList_inj.mp
  simp only [ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
    ResidentNumeric.additionalExternalDeclarations, Array.toList_map, Array.toList_append,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

private theorem isHelper_literal (s : String)
    (hPref : "fir_".toList.isPrefixOf s.toList = true)
    (hNotNum : !((#[
      Name.mkSimple "fir_ext_Int_ofNat",
      Name.mkSimple "fir_ext_Int_decLt",
      Name.mkSimple "fir_ext_Int_natAbs",
      Name.mkSimple "fir_ext_Int_sub",
      Name.mkSimple "fir_ext_Nat_add",
      Name.mkSimple "fir_ext_Nat_decEq",
      Name.mkSimple "fir_ext_Nat_sub",
      Name.mkSimple "fir_ext_Int_add",
      Name.mkSimple "fir_ext_Nat_decLt",
      Name.mkSimple "fir_ext_Nat_decLe",
      Name.mkSimple "fir_ext_Int_negSucc",
      Name.mkSimple "fir_ext_Int_neg",
      Name.mkSimple "fir_ext_Int_decEq",
      Name.mkSimple "fir_ext_Int_decLe"]).contains (Name.mkSimple s)) = true) :
    isHelper (Name.mkSimple s) = true := by
  unfold isHelper
  rw [numExtNames_eq]
  exact Bool.and_eq_true _ _ |>.mpr ⟨hPref, hNotNum⟩

private theorem natArithExtName_mul :
    ResidentNatArithmetic.externalName `Nat.mul = Name.mkSimple "fir_ext_Nat_mul" :=
  numExtName_2 "Nat" "mul" escapePart_Nat
    (escapePart_of_toList "mul" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem natArithExtName_intMul :
    ResidentNatArithmetic.externalName `Int.mul = Name.mkSimple "fir_ext_Int_mul" :=
  numExtName_2 "Int" "mul" escapePart_Int
    (escapePart_of_toList "mul" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem bigExtName_intOfNat :
    ResidentBigNumeric.externalName `Int.ofNat = Name.mkSimple "fir_big_ext_Int_ofNat" :=
  bigExtName_2 "Int" "ofNat" escapePart_Int
    (escapePart_of_toList "ofNat" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem bigExtName_intNatAbs :
    ResidentBigNumeric.externalName `Int.natAbs = Name.mkSimple "fir_big_ext_Int_natAbs" :=
  bigExtName_2 "Int" "natAbs" escapePart_Int
    (escapePart_of_toList "natAbs" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem bigExtName_intNeg :
    ResidentBigNumeric.externalName `Int.neg = Name.mkSimple "fir_big_ext_Int_neg" :=
  bigExtName_2 "Int" "neg" escapePart_Int
    (escapePart_of_toList "neg" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem bigExtName_intNegSucc :
    ResidentBigNumeric.externalName `Int.negSucc = Name.mkSimple "fir_big_ext_Int_negSucc" :=
  bigExtName_2 "Int" "negSucc" escapePart_Int
    (escapePart_of_toList "negSucc" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem bigExtName_intAdd :
    ResidentBigNumeric.externalName `Int.add = Name.mkSimple "fir_big_ext_Int_add" :=
  bigExtName_2 "Int" "add" escapePart_Int
    (escapePart_of_toList "add" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem bigExtName_intSub :
    ResidentBigNumeric.externalName `Int.sub = Name.mkSimple "fir_big_ext_Int_sub" :=
  bigExtName_2 "Int" "sub" escapePart_Int
    (escapePart_of_toList "sub" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

private theorem bigExtName_natAdd :
    ResidentBigNumeric.externalName `Nat.add = Name.mkSimple "fir_big_ext_Nat_add" :=
  bigExtName_2 "Nat" "add" escapePart_Nat
    (escapePart_of_toList "add" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)

/-- The 5 `ResidentNumeric` internal helpers called by `ResidentBigNumeric` &
`ResidentNatArithmetic`. -/
def intArithNumericHelpers : List Fir.Wasm.Function := [
  ResidentNumeric.allocateOneLimbFunction,
  ResidentNumeric.makeNaturalFunction,
  ResidentNumeric.makeIntegerFunction,
  ResidentNumeric.naturalSumFunction,
  ResidentNumeric.integerSumFunction]

/-- The 31 `ResidentBigNumeric` helpers (24 internal + 7 external) covering
`Int.ofNat`, `Int.natAbs`, `Int.neg`, `Int.negSucc`, `Int.add`, `Int.sub`, and `Nat.add`. -/
def intArithBigHelpers : List Fir.Wasm.Function := [
  ResidentBigNumeric.validateCommonFunction,
  ResidentBigNumeric.validateNaturalFunction,
  ResidentBigNumeric.validateIntegerFunction,
  ResidentBigNumeric.naturalCountFunction,
  ResidentBigNumeric.naturalLowFunction,
  ResidentBigNumeric.naturalHighFunction,
  ResidentBigNumeric.integerCountFunction,
  ResidentBigNumeric.integerSignFunction,
  ResidentBigNumeric.integerLowFunction,
  ResidentBigNumeric.integerHighFunction,
  ResidentBigNumeric.magnitudeCountFunction,
  ResidentBigNumeric.magnitudeLowFunction,
  ResidentBigNumeric.magnitudeHighFunction,
  ResidentBigNumeric.allocateFunction,
  ResidentBigNumeric.compareAtFunction,
  ResidentBigNumeric.compareFunction,
  ResidentBigNumeric.copyFromFunction,
  ResidentBigNumeric.sumCarryFromFunction,
  ResidentBigNumeric.writeSumFromFunction,
  ResidentBigNumeric.differenceScanFromFunction,
  ResidentBigNumeric.writeDifferenceFromFunction,
  ResidentBigNumeric.differenceLowFunction,
  ResidentBigNumeric.differenceHighFunction,
  ResidentBigNumeric.integerCombineFunction,
  ResidentBigNumeric.intOfNatFunction,
  ResidentBigNumeric.intNatAbsFunction,
  ResidentBigNumeric.intNegFunction,
  ResidentBigNumeric.intNegSuccFunction,
  ResidentBigNumeric.intAddFunction,
  ResidentBigNumeric.intSubFunction,
  ResidentBigNumeric.natAddFunction]

/-- The 3 `ResidentNatArithmetic` helpers covering `Int.mul` (and its `Nat.mul` callees). -/
def intArithMulHelpers : List Fir.Wasm.Function := [
  ResidentNatArithmetic.mulGenericFunction,
  ResidentNatArithmetic.mulFunction,
  ResidentNatArithmetic.intMulFunction]

/-- All 39 resident helpers across `ResidentNumeric`, `ResidentBigNumeric`, and
`ResidentNatArithmetic` supporting all 7 `Int` arithmetic primitives. -/
def intArithAllHelpers : List Fir.Wasm.Function :=
  intArithNumericHelpers ++ intArithBigHelpers ++ intArithMulHelpers

private def allowedCalleeNames : List Name := [
  ResidentAllocator.allocateName,
  ResidentAllocator.oomTrapName,
  ResidentReferenceCount.incrementOnceName,
  ResidentRelease.decrementOnceName] ++
  intArithAllHelpers.map (·.name)

private theorem allowedCalleeNames_isHelper :
    ∀ n ∈ allowedCalleeNames, isHelper n = true := by
  intro n hn
  simp only [allowedCalleeNames, intArithAllHelpers, intArithNumericHelpers,
    intArithBigHelpers, intArithMulHelpers,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals
    first
    | (simp only [ResidentBigNumeric.intOfNatFunction, ResidentBigNumeric.intNatAbsFunction,
        ResidentBigNumeric.intNegFunction, ResidentBigNumeric.intNegSuccFunction,
        ResidentBigNumeric.intAddFunction, ResidentBigNumeric.intSubFunction,
        ResidentBigNumeric.natAddFunction, ResidentNatArithmetic.mulFunction,
        ResidentNatArithmetic.intMulFunction,
        bigExtName_intOfNat, bigExtName_intNatAbs, bigExtName_intNeg, bigExtName_intNegSucc,
        bigExtName_intAdd, bigExtName_intSub, bigExtName_natAdd,
        natArithExtName_mul, natArithExtName_intMul];
       exact isHelper_literal _ (by decide +kernel) (by decide +kernel))
    | exact isHelper_literal _ (by decide +kernel) (by decide +kernel)

theorem intArithAllHelpers_isHelper :
    ∀ f ∈ intArithAllHelpers, isHelper f.name = true := fun f hf =>
  allowedCalleeNames_isHelper f.name (by simp [allowedCalleeNames, List.mem_map_of_mem hf])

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
    cases i
    case call t =>
      cases t with
      | declaration n =>
        unfold CallsOne; simp only [callsWithinNames.callsWithinOne] at h
        exact List.mem_of_elem_eq_true h
      | runtime _ => simp [callsWithinNames.callsWithinOne] at h
    case block l b => unfold CallsOne; exact calls_of_callsWithinNames allowed b h
    case loop l b => unfold CallsOne; exact calls_of_callsWithinNames allowed b h
    case ifElse a b =>
      simp only [callsWithinNames.callsWithinOne, Bool.and_eq_true] at h
      unfold CallsOne
      exact ⟨calls_of_callsWithinNames allowed a h.1, calls_of_callsWithinNames allowed b h.2⟩
    all_goals (unfold CallsOne; trivial)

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
    cases i
    case globalGet => simp [isStillList.isStillOne] at h
    case globalSet => simp [isStillList.isStillOne] at h
    case block l b => intro ρ; rw [reglOne, still_of_isStillList b h]
    case loop l b => intro ρ; rw [reglOne, still_of_isStillList b h]
    case ifElse a b =>
      simp only [isStillList.isStillOne, Bool.and_eq_true] at h
      exact Still.ifElse (still_of_isStillList a h.1) (still_of_isStillList b h.2)
    all_goals (intro ρ; unfold reglOne; rfl)

theorem intArithAllHelpers_still :
    ∀ f ∈ intArithAllHelpers, Still f.body := by
  have hAll : intArithAllHelpers.all (fun f => isStillList f.body) = true := by decide +kernel
  intro f hf
  exact still_of_isStillList f.body (List.all_eq_true.mp hAll f hf)

theorem intArithAllHelpers_nonempty :
    ∀ f ∈ intArithAllHelpers, f.body ≠ [] := by
  have hAll : intArithAllHelpers.all (fun f => !f.body.isEmpty) = true := by decide +kernel
  intro f hf
  have h := List.all_eq_true.mp hAll f hf
  cases hb : f.body <;> simp [hb] at h ⊢

private theorem boundsFunctions_names :
    ResidentArray.boundsFunctions.toList.map (·.name) = [
      Name.mkSimple "fir_ext_Array_get!InternalBorrowed",
      Name.mkSimple "fir_ext_Array_get!Internal",
      Name.mkSimple "fir_ext_Array_set!",
      Name.mkSimple "fir_ext_Array_get!InternalBorrowed",
      Name.mkSimple "fir_ext_Array_get!Internal",
      Name.mkSimple "fir_ext_Array_set!"] := by
  have hArr : Name.escapePart "Array" = "Array" :=
    escapePart_of_toList "Array" (by decide) (by decide +kernel) (by decide +kernel)
  have h1 : ResidentArray.externalName `Array.get!InternalBorrowed =
      Name.mkSimple "fir_ext_Array_get!InternalBorrowed" :=
    numExtName_2 "Array" "get!InternalBorrowed" hArr
      (escapePart_of_toList "get!InternalBorrowed" (by decide) (by decide +kernel) (by decide +kernel))
      (by decide) (by decide)
  have h2 : ResidentArray.externalName `Array.get!Internal =
      Name.mkSimple "fir_ext_Array_get!Internal" :=
    numExtName_2 "Array" "get!Internal" hArr
      (escapePart_of_toList "get!Internal" (by decide) (by decide +kernel) (by decide +kernel))
      (by decide) (by decide)
  have h3 : ResidentArray.externalName `Array.set! =
      Name.mkSimple "fir_ext_Array_set!" :=
    numExtName_2 "Array" "set!" hArr
      (escapePart_of_toList "set!" (by decide) (by decide +kernel) (by decide +kernel))
      (by decide) (by decide)
  have hMap : ResidentArray.boundsFunctions.toList.map (·.name) = [
      ResidentArray.externalName `Array.get!InternalBorrowed,
      ResidentArray.externalName `Array.get!Internal,
      ResidentArray.externalName `Array.set!,
      ResidentArray.externalName `Array.get!InternalBorrowed,
      ResidentArray.externalName `Array.get!Internal,
      ResidentArray.externalName `Array.set!] := rfl
  rw [hMap, h1, h2, h3]

theorem intArithAllHelpers_free :
    ∀ f ∈ intArithAllHelpers, Free f.name := by
  intro f hf
  have hNameLit : ∀ (s : String),
      s ≠ "fir_heap_rewind" → s ≠ "fir_panic_report_append_bounds" →
      ([Name.mkSimple "fir_ext_Array_get!InternalBorrowed",
        Name.mkSimple "fir_ext_Array_get!Internal",
        Name.mkSimple "fir_ext_Array_set!"].all (· != Name.mkSimple s)) = true →
      Free (Name.mkSimple s) := by
    intro s h1 h2 h3
    refine ⟨fun h => h1 (by cases h; rfl), fun h => h2 (by cases h; rfl), fun g mg hEq => ?_⟩
    have hIn : g.name ∈ ResidentArray.boundsFunctions.toList.map (·.name) :=
      List.mem_map_of_mem (Array.mem_def.mp mg)
    rw [boundsFunctions_names, hEq] at hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
    rcases hIn with hEq' | hEq' | hEq' | hEq' | hEq' | hEq' <;>
      simp [hEq'] at h3
  simp only [intArithAllHelpers, intArithNumericHelpers, intArithBigHelpers, intArithMulHelpers,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals
    first
    | (simp only [ResidentBigNumeric.intOfNatFunction, ResidentBigNumeric.intNatAbsFunction,
        ResidentBigNumeric.intNegFunction, ResidentBigNumeric.intNegSuccFunction,
        ResidentBigNumeric.intAddFunction, ResidentBigNumeric.intSubFunction,
        ResidentBigNumeric.natAddFunction, ResidentNatArithmetic.mulFunction,
        ResidentNatArithmetic.intMulFunction,
        bigExtName_intOfNat, bigExtName_intNatAbs, bigExtName_intNeg, bigExtName_intNegSucc,
        bigExtName_intAdd, bigExtName_intSub, bigExtName_natAdd,
        natArithExtName_mul, natArithExtName_intMul];
       exact hNameLit _ (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | exact hNameLit _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem naturalLowFunction_name :
    ResidentBigNumeric.naturalLowFunction.name = ResidentBigNumeric.naturalLowName := rfl

private theorem naturalHighFunction_name :
    ResidentBigNumeric.naturalHighFunction.name = ResidentBigNumeric.naturalHighName := rfl

private theorem integerLowFunction_name :
    ResidentBigNumeric.integerLowFunction.name = ResidentBigNumeric.integerLowName := rfl

private theorem integerHighFunction_name :
    ResidentBigNumeric.integerHighFunction.name = ResidentBigNumeric.integerHighName := rfl

private theorem magnitudeLowFunction_name :
    ResidentBigNumeric.magnitudeLowFunction.name = ResidentBigNumeric.magnitudeLowName := rfl

private theorem magnitudeHighFunction_name :
    ResidentBigNumeric.magnitudeHighFunction.name = ResidentBigNumeric.magnitudeHighName := rfl

private theorem allowedCalleeNames_eq :
    allowedCalleeNames = [
      ResidentAllocator.allocateName,
      ResidentAllocator.oomTrapName,
      ResidentReferenceCount.incrementOnceName,
      ResidentRelease.decrementOnceName,
      ResidentNumeric.allocateOneLimbName,
      ResidentNumeric.makeNaturalName,
      ResidentNumeric.makeIntegerName,
      ResidentNumeric.naturalSumName,
      ResidentNumeric.integerSumName,
      ResidentBigNumeric.validateCommonName,
      ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.validateIntegerName,
      ResidentBigNumeric.naturalCountName,
      ResidentBigNumeric.naturalLowName,
      ResidentBigNumeric.naturalHighName,
      ResidentBigNumeric.integerCountName,
      ResidentBigNumeric.integerSignName,
      ResidentBigNumeric.integerLowName,
      ResidentBigNumeric.integerHighName,
      ResidentBigNumeric.magnitudeCountName,
      ResidentBigNumeric.magnitudeLowName,
      ResidentBigNumeric.magnitudeHighName,
      ResidentBigNumeric.allocateName,
      ResidentBigNumeric.compareAtName,
      ResidentBigNumeric.compareName,
      ResidentBigNumeric.copyFromName,
      ResidentBigNumeric.sumCarryFromName,
      ResidentBigNumeric.writeSumFromName,
      ResidentBigNumeric.differenceScanFromName,
      ResidentBigNumeric.writeDifferenceFromName,
      ResidentBigNumeric.differenceLowName,
      ResidentBigNumeric.differenceHighName,
      ResidentBigNumeric.integerCombineName,
      Name.mkSimple "fir_big_ext_Int_ofNat",
      Name.mkSimple "fir_big_ext_Int_natAbs",
      Name.mkSimple "fir_big_ext_Int_neg",
      Name.mkSimple "fir_big_ext_Int_negSucc",
      Name.mkSimple "fir_big_ext_Int_add",
      Name.mkSimple "fir_big_ext_Int_sub",
      Name.mkSimple "fir_big_ext_Nat_add",
      ResidentNatArithmetic.mulGenericName,
      Name.mkSimple "fir_ext_Nat_mul",
      Name.mkSimple "fir_ext_Int_mul"] := by
  simp only [allowedCalleeNames, intArithAllHelpers, intArithNumericHelpers,
    intArithBigHelpers, intArithMulHelpers,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    naturalLowFunction_name, naturalHighFunction_name,
    integerLowFunction_name, integerHighFunction_name,
    magnitudeLowFunction_name, magnitudeHighFunction_name,
    ResidentNumeric.allocateOneLimbFunction, ResidentNumeric.makeNaturalFunction,
    ResidentNumeric.makeIntegerFunction, ResidentNumeric.naturalSumFunction,
    ResidentNumeric.integerSumFunction,
    ResidentBigNumeric.validateCommonFunction, ResidentBigNumeric.validateNaturalFunction,
    ResidentBigNumeric.validateIntegerFunction, ResidentBigNumeric.naturalCountFunction,
    ResidentBigNumeric.integerCountFunction, ResidentBigNumeric.integerSignFunction,
    ResidentBigNumeric.magnitudeCountFunction,
    ResidentBigNumeric.allocateFunction,
    ResidentBigNumeric.compareAtFunction, ResidentBigNumeric.compareFunction,
    ResidentBigNumeric.copyFromFunction, ResidentBigNumeric.sumCarryFromFunction,
    ResidentBigNumeric.writeSumFromFunction, ResidentBigNumeric.differenceScanFromFunction,
    ResidentBigNumeric.writeDifferenceFromFunction, ResidentBigNumeric.differenceLowFunction,
    ResidentBigNumeric.differenceHighFunction, ResidentBigNumeric.integerCombineFunction,
    ResidentBigNumeric.intOfNatFunction, ResidentBigNumeric.intNatAbsFunction,
    ResidentBigNumeric.intNegFunction, ResidentBigNumeric.intNegSuccFunction,
    ResidentBigNumeric.intAddFunction, ResidentBigNumeric.intSubFunction,
    ResidentBigNumeric.natAddFunction,
    ResidentNatArithmetic.mulGenericFunction, ResidentNatArithmetic.mulFunction,
    ResidentNatArithmetic.intMulFunction,
    ResidentNatMultiplication.function,
    bigExtName_intOfNat, bigExtName_intNatAbs, bigExtName_intNeg, bigExtName_intNegSucc,
    bigExtName_intAdd, bigExtName_intSub, bigExtName_natAdd,
    natArithExtName_mul, natArithExtName_intMul]

theorem intArithAllHelpers_settled :
    ∀ f ∈ intArithAllHelpers, Settled f := by
  intro f hf
  refine ⟨(intArithAllHelpers_free f hf).1, ?_, ?_⟩
  · have hIn : Calls (fun n => n ∈ allowedCalleeNames) f.body := by
      rw [allowedCalleeNames_eq]
      apply calls_of_callsWithinNames
      simp only [intArithAllHelpers, intArithNumericHelpers, intArithBigHelpers, intArithMulHelpers,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      all_goals
        (simp only [ResidentBigNumeric.intNegSuccFunction, ResidentNatArithmetic.intMulFunction,
            bigExtName_intOfNat, bigExtName_intNatAbs, bigExtName_intNeg,
            natArithExtName_mul]
         decide +kernel)
    exact Calls.imp allowedCalleeNames_isHelper f.body hIn
  · simp only [intArithAllHelpers, intArithNumericHelpers, intArithBigHelpers, intArithMulHelpers,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    all_goals
      (try simp only [ResidentBigNumeric.intOfNatFunction, ResidentBigNumeric.intNatAbsFunction,
          ResidentBigNumeric.intNegFunction, ResidentBigNumeric.intNegSuccFunction,
          ResidentBigNumeric.intAddFunction, ResidentBigNumeric.intSubFunction,
          ResidentBigNumeric.natAddFunction, ResidentNatArithmetic.mulFunction,
          ResidentNatArithmetic.intMulFunction,
          bigExtName_intOfNat, bigExtName_intNatAbs, bigExtName_intNeg, bigExtName_intNegSucc,
          bigExtName_intAdd, bigExtName_intSub, bigExtName_natAdd,
          natArithExtName_mul, natArithExtName_intMul]
       decide +kernel)

private theorem has_stay_settled {a b : Array Fir.Wasm.Function} {fs : List Fir.Wasm.Function}
    (hHas : Has a fs) (hSet : ∀ f ∈ fs, Settled f) (hStay : Stay a b) :
    Has b fs := fun f hf => by
  obtain ⟨g, at_, same⟩ := hHas f hf
  obtain ⟨h, at_', same'⟩ := hStay g at_ (same.settled (hSet f hf))
  exact ⟨h, at_', same.trans same'⟩

theorem numericAvailable_has_helpers {m out : Fir.Wasm.Module}
    (ok : ResidentNumeric.internalizeAvailable m false = .ok out) :
    Has out.functions intArithNumericHelpers := by
  have hSub : ∀ f ∈ intArithNumericHelpers,
      f ∈ (ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions).toList := by
    intro f hf
    simp only [intArithNumericHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;>
      simp [ResidentNumeric.internalFunctions, ResidentNumeric.externalFunctions]
  have hApp : ∃ pre, out.functions =
      pre ++ ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions := by
    unfold ResidentNumeric.internalizeAvailable at ok
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at ok
    split at ok; swap; · cases ok
    split at ok; swap; · cases ok
    split at ok; · cases ok
    split at ok; · cases ok
    cases ok; exact ⟨_, rfl⟩
  obtain ⟨pre, hOut⟩ := hApp
  intro f hf
  refine ⟨f, ?_, Same.refl f⟩
  rw [hOut, Array.append_assoc]
  exact Array.mem_append_right _ (Array.mem_def.mpr (hSub f hf))

theorem bigNumeric_has_helpers {m out : Fir.Wasm.Module}
    (ok : ResidentBigNumeric.internalize m false = .ok out) :
    Has out.functions intArithBigHelpers := by
  have hSub : ∀ f ∈ intArithBigHelpers,
      f ∈ (ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions).toList := by
    intro f hf
    simp only [intArithBigHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.validationAndAccessFunctions,
        ResidentBigNumeric.limbFunctions, ResidentBigNumeric.externalFunctions]
  have hApp : ∃ pre, out.functions =
      pre ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions := by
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

private theorem prune_keeps_of_has {fs : List Fir.Wasm.Function}
    (hStill : ∀ f ∈ fs, Still f.body)
    {m out : Fir.Wasm.Module} {exports : Array Name}
    (hHas : Has m.functions fs)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok out) :
    Kept out.functions fs := by
  obtain ⟨live, names, at_, old, new, pruned⟩ := prune_shape ok
  generalize place names at_ old new _ = ρ at pruned
  intro f hf ⟨h, hThere, hName⟩
  obtain ⟨k, hIn, hSame⟩ := hHas f hf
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
  · rw [hSame.body, hStill f hf ρ]

private theorem applySteps_has_of_step {fs : List Fir.Wasm.Function}
    (hSet : ∀ f ∈ fs, Settled f) (target : ResidentLinker.Step)
    (hInst : ∀ m out, applyStep false target m = .ok out → Has out.functions fs) :
    ∀ (xs : List ResidentLinker.Step) (m out : Fir.Wasm.Module),
      target ∈ xs → applySteps false xs m = .ok out → Has out.functions fs
  | [], _, _, hMem, _ => by cases hMem
  | s :: xs, m, out, hMem, ok => by
    rw [applySteps] at ok
    obtain ⟨mid, hFirst, hRest⟩ := bind_ok ok
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact has_stay_settled (hInst m mid hFirst) hSet (FirTalos.Binary.HelperStays.steps xs mid out hRest)
    · exact applySteps_has_of_step hSet target hInst xs mid out hTail hRest

private theorem plan_has_of_step {fs : List Fir.Wasm.Function}
    (hSet : ∀ f ∈ fs, Settled f) (hHelper : ∀ f ∈ fs, isHelper f.name = true)
    (hNonEmpty : ∀ f ∈ fs, f.body ≠ []) (target : ResidentLinker.Step)
    (hInst : ∀ m out, applyStep false target m = .ok out → Has out.functions fs)
    {pending : Array ResidentLinker.Step} {m out : Fir.Wasm.Module}
    (hIn : target ∈ pending.toList) (ok : applyPersistentPlan pending m = .ok out) :
    Has out.functions fs := by
  rcases FirTalos.Linker.persistentPlan pending m out ok with ⟨hEmpty, rfl⟩ | ⟨p, plan, r⟩
  · cases pending with
    | mk l =>
      cases l with
      | nil => cases hIn
      | cons _ _ => simp [Array.isEmpty] at hEmpty
  · have hInP := applySteps_has_of_step hSet target hInst pending.toList
      (FirTalos.Linker.probeModule m) p hIn r.steps
    exact plan_new r hInP fun f hf => ⟨hNonEmpty f hf, hHelper f hf⟩

private theorem applyStepsPlanned_push_all (base : Nat) :
    ∀ (xs ys : List ResidentLinker.Step) (pending : Array ResidentLinker.Step) (m : Fir.Wasm.Module),
      (∀ s ∈ xs, isTailCallStep s = false ∧ requiresMaterializedBodies s = false) →
      applyStepsPlanned base (xs ++ ys) pending m =
        applyStepsPlanned base ys (pending ++ xs.toArray) m := by
  intro xs
  induction xs with
  | nil => intro ys pending m _; simp
  | cons s xs ih =>
    intro ys pending m hPlain
    have hs := hPlain s (List.mem_cons_self ..)
    rw [List.cons_append, applyStepsPlanned]
    simp only [hs.1, hs.2, Bool.false_eq_true, ↓reduceIte]
    rw [ih ys (pending.push s) m (fun t ht => hPlain t (List.mem_cons_of_mem _ ht))]
    congr 1; apply Array.toList_inj.mp; simp

/-- Every step in `closedApplicationFamilySteps` except `.directSelfTailCallsAvailable`
is plain (`isTailCallStep = false ∧ requiresMaterializedBodies = false`). -/
private def postCacheSteps : Array ResidentLinker.Step := #[
  .scalarBoxesAvailable,
  .numericAvailable,
  .bigNumeric,
  .natArithmeticAvailable,
  .fixedWidthAvailable,
  .floatAvailable,
  .arraysTrustedAvailable,
  .byteArraysTrustedAvailable,
  .natModAvailable,
  .natShiftAvailable,
  .platformAvailable,
  .usizeAvailable,
  .stringOperationsAvailable,
  .hashAvailable,
  .nameAvailable,
  .stringLiterals,
  .fallbacksAvailable]

private theorem closedApp_steps_split (src : Fir.Wasm.Module) (exps : Array Name) :
    ∃ pre : Array ResidentLinker.Step,
      (∀ s ∈ pre.toList, isTailCallStep s = false ∧ requiresMaterializedBodies s = false) ∧
      (ResidentLinker.closedApplicationAvailablePolicy src exps).steps.toList =
        pre.toList ++ [.cacheSets] ++ postCacheSteps.toList ++ [.directSelfTailCallsAvailable] := by
  let p : ResidentLinker.Step → Bool := fun step =>
    match step with
    | .getTag => src.runtimeOperations.contains .getTag
    | .isShared => src.runtimeOperations.contains .isShared
    | _ => true
  let pre := (#[ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable, .readProjections,
    .allocator, .closureProjections, .closureMatches, .constructors, .immediateNaturals,
    .partialApplications, .setters, .increments, .releases, .tagSetters]).filter p
  refine ⟨pre, ?_, ?_⟩
  · intro s hs
    have hMem := (Array.mem_filter.mp (Array.mem_toList_iff.mp hs)).1
    have hList : s ∈ [ResidentLinker.Step.getTag, .isShared, .getObjTagNatAvailable, .readProjections,
      .allocator, .closureProjections, .closureMatches, .constructors, .immediateNaturals,
      .partialApplications, .setters, .increments, .releases, .tagSetters] := by simpa using hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hList
    rcases hList with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl⟩
  · simp only [ResidentLinker.closedApplicationAvailablePolicy, ResidentLinker.availableCommonSteps,
      ResidentLinker.commonSteps, ResidentLinker.closedApplicationFamilySteps,
      postCacheSteps, pre, Array.toList_append, Array.toList_filter,
      List.filter_cons, List.filter_nil, p, ↓reduceIte,
      List.append_assoc, List.cons_append, List.nil_append]
    cases src.runtimeOperations.contains .getTag <;>
      cases src.runtimeOperations.contains .isShared <;> rfl

/-- Generic compiled-binary shipping theorem for any `Settled`/`Still`/`Free` helper list
installed by a step in `postCacheSteps` (batch 2 of `closedApplicationAvailablePolicy`). -/
private theorem compiled_ships_of_postCacheStep {fs : List Fir.Wasm.Function}
    (hSet : ∀ f ∈ fs, Settled f) (hStill : ∀ f ∈ fs, Still f.body)
    (hFree : ∀ f ∈ fs, Free f.name) (hHelper : ∀ f ∈ fs, isHelper f.name = true)
    (hNonEmpty : ∀ f ∈ fs, f.body ≠ [])
    (target : ResidentLinker.Step) (hInPost : target ∈ postCacheSteps.toList)
    (hInst : ∀ m out, applyStep false target m = .ok out → Has out.functions fs)
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions fs := by
  unfold Fir.Compiler.Contract.compileBinaryArtifact at ok
  obtain ⟨source, _, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨⟨linked, d⟩, hMade, ok⟩ := bind_ok ok
  have hMade' := FirTalos.Binary.CompiledAbi.mapError_ok hMade
  have hLinkedEq : art.linked = linked := by
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    repeat' first | split at ok | cases ok
    rfl
  rw [hLinkedEq]
  let pol := ResidentLinker.closedApplicationAvailablePolicy
    (BinaryNames.prepare source) (entries.map Fir.Wasm.Symbol.binaryName)
  obtain ⟨pre, hPrePlain, hPolSplit⟩ :=
    closedApp_steps_split (BinaryNames.prepare source) (entries.map Fir.Wasm.Symbol.binaryName)
  have hPostPlain : ∀ s ∈ postCacheSteps.toList,
      isTailCallStep s = false ∧ requiresMaterializedBodies s = false := by
    intro s hs
    simp only [postCacheSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold ResidentPanicReport.link at hMade'
  obtain ⟨⟨p, d'⟩, _, hMade'⟩ := bind_ok hMade'
  dsimp only at hMade'
  obtain ⟨l, hLinked, hMade'⟩ := bind_ok hMade'
  obtain ⟨r, hLast, hMade'⟩ := bind_ok hMade'
  cases hMade'
  have hLinked' : ResidentLinker.linkModule { pol with
      publicExports := pol.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert hLinked
    cases ResidentLinker.linkModule { pol with
      publicExports := pol.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  have hKeptL : Kept l.functions fs := by
    unfold ResidentLinker.linkModule at hLinked'
    have hOnce : pol.validateEachStep = false := rfl
    simp only [hOnce, Bool.false_eq_true, ↓reduceIte] at hLinked'
    obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
    split at hLinked'
    case h_2 => cases hLinked'
    have hPub : pol.publicExports.map (·.push ResidentPanicReport.resetName) =
        some ((entries.map Fir.Wasm.Symbol.binaryName ++ ResidentLinker.allocatorExports).push
          ResidentPanicReport.resetName) := rfl
    simp only [hPub] at hLinked'
    obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
    obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
    obtain ⟨s, _, hLinked'⟩ := bind_ok hLinked'
    split at hLinked'
    case h_2 => cases hLinked'
    obtain ⟨x, hSteps, hLinked'⟩ := bind_ok hLinked'
    obtain ⟨y, hPruned, hLinked'⟩ := bind_ok hLinked'
    obtain ⟨_, _, hLinked'⟩ := bind_ok hLinked'
    cases hLinked'
    -- Unroll `applyStepsPlanned` across batch 1, `.cacheSets`, batch 2 (`postCacheSteps`), and tail call
    change applyStepsPlanned s.functions.size pol.steps.toList #[] s = .ok x at hSteps
    rw [hPolSplit, List.append_assoc, List.append_assoc] at hSteps
    rw [applyStepsPlanned_push_all _ _ _ #[] s hPrePlain] at hSteps
    rw [List.cons_append, applyStepsPlanned] at hSteps
    simp only [isTailCallStep, requiresMaterializedBodies, Bool.false_eq_true, ↓reduceIte] at hSteps
    obtain ⟨a1, _, hSteps⟩ := bind_ok hSteps
    obtain ⟨a2, _, hSteps⟩ := bind_ok hSteps
    rw [List.nil_append] at hSteps
    rw [applyStepsPlanned_push_all _ _ _ #[] a2 hPostPlain] at hSteps
    simp only [Array.empty_append, Array.toArray_toList] at hSteps
    rw [applyStepsPlanned] at hSteps
    simp only [isTailCallStep, ↓reduceIte] at hSteps
    obtain ⟨a3, hBatch2, hSteps⟩ := bind_ok hSteps
    rw [applyStepsPlanned] at hSteps
    unfold applyPersistentPlan at hSteps
    simp only [Array.isEmpty_empty, ↓reduceIte, Pure.pure, Except.pure] at hSteps
    cases hSteps
    have hHasA3 := plan_has_of_step hSet hHelper hNonEmpty target hInst hInPost hBatch2
    have hHasX := has_stay_settled hHasA3 hSet (tails_stay s.functions.size a3)
    exact prune_keeps_of_has hStill hHasX (FirTalos.Binary.CompiledAbi.transform_ok hPruned)
  intro f hf ⟨h, hAt, hName⟩
  have hFreeF : Free f.name := hFree f hf
  have hThere : ∃ h ∈ l.functions, h.name = f.name := by
    obtain ⟨k, hMemK, hEq⟩ := reserveRange_names hLast hAt
    rcases installBounds_names hMemK with hBad | ⟨k', hMemK', hEq'⟩
    · exact absurd ((hName.symm.trans hEq.symm).trans hBad) hFreeF.2.1
    · exact ⟨k', hMemK', hEq'.trans (hEq.trans hName)⟩
  obtain ⟨k, hAtK, hSame⟩ := hKeptL f hf hThere
  have hNamed : Free k.name := hSame.name ▸ hFreeF
  exact ⟨k, reserveRange_keeps hLast (installBounds_keeps _ _ hAtK hNamed) hNamed.1, hSame⟩

/-- All 5 `ResidentNumeric` internal helpers (`allocateOneLimb`, `makeNatural`,
`makeInteger`, `naturalSum`, `integerSum`) ship unchanged in every compiled binary. -/
theorem compiled_intArithNumeric_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions intArithNumericHelpers := by
  have hSub : ∀ f ∈ intArithNumericHelpers, f ∈ intArithAllHelpers := fun f hf => by
    simp [intArithAllHelpers, hf]
  exact compiled_ships_of_postCacheStep
    (fun f hf => intArithAllHelpers_settled f (hSub f hf))
    (fun f hf => intArithAllHelpers_still f (hSub f hf))
    (fun f hf => intArithAllHelpers_free f (hSub f hf))
    (fun f hf => intArithAllHelpers_isHelper f (hSub f hf))
    (fun f hf => intArithAllHelpers_nonempty f (hSub f hf))
    .numericAvailable (by simp [postCacheSteps])
    (fun m out hS => numericAvailable_has_helpers (FirTalos.Binary.CompiledAbi.mapError_ok hS))
    ok

/-- All 31 `ResidentBigNumeric` helpers (`validate*`, accessors, `allocate`,
`compare*`, `copyFrom`, `sumCarryFrom`, `writeSumFrom`, `difference*`,
`integerCombine`, `intOfNat`, `intNatAbs`, `intNeg`, `intNegSucc`, `intAdd`,
`intSub`, `natAdd`) ship unchanged in every compiled binary. -/
theorem compiled_intArithBig_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions intArithBigHelpers := by
  have hSub : ∀ f ∈ intArithBigHelpers, f ∈ intArithAllHelpers := fun f hf => by
    simp [intArithAllHelpers, hf]
  exact compiled_ships_of_postCacheStep
    (fun f hf => intArithAllHelpers_settled f (hSub f hf))
    (fun f hf => intArithAllHelpers_still f (hSub f hf))
    (fun f hf => intArithAllHelpers_free f (hSub f hf))
    (fun f hf => intArithAllHelpers_isHelper f (hSub f hf))
    (fun f hf => intArithAllHelpers_nonempty f (hSub f hf))
    .bigNumeric (by simp [postCacheSteps])
    (fun m out hS => bigNumeric_has_helpers (FirTalos.Binary.CompiledAbi.mapError_ok hS))
    ok

/-- Combined shipping for all 36 core `ResidentNumeric` + `ResidentBigNumeric` helpers
supporting `Int.ofNat`, `Int.natAbs`, `Int.neg`, `Int.negSucc`, `Int.add`, `Int.sub`. -/
theorem compiled_intArithCore_ships
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : Fir.Compiler.Contract.BinaryArtifact}
    (ok : Fir.Compiler.Contract.compileBinaryArtifact program entries = .ok art) :
    Kept art.linked.functions (intArithNumericHelpers ++ intArithBigHelpers) := by
  intro f hf hThere
  rcases List.mem_append.mp hf with hNum | hBig
  · exact compiled_intArithNumeric_ships ok f hNum hThere
  · exact compiled_intArithBig_ships ok f hBig hThere

/-- `ResidentNatArithmetic.internalizeAvailable` installs all 3 `intArithMulHelpers`
verbatim whenever `Int.mul` is imported in `m`. -/
theorem natArithmetic_has_mulHelpers {m out : Fir.Wasm.Module}
    (hasIntMul : m.imports.any (·.declaration? == some `Int.mul) = true)
    (ok : ResidentNatArithmetic.internalizeAvailable m false = .ok out) :
    Has out.functions intArithMulHelpers := by
  let present := ResidentNatArithmetic.externalDeclarations.filter fun declaration =>
    m.imports.any (·.declaration? == some declaration)
  have hInPres : `Int.mul ∈ present := by
    refine Array.mem_filter.mpr ⟨?_, hasIntMul⟩
    simp [ResidentNatArithmetic.externalDeclarations]
  have hPresContains : present.contains `Int.mul = true := by
    simpa [Array.contains_iff_mem] using hInPres
  have hNotEmpty : present.isEmpty = false := by
    cases hE : present.isEmpty with
    | false => rfl
    | true =>
      have hSz : present.size = 0 := by simpa [Array.isEmpty] using hE
      obtain ⟨i, hi, _⟩ := Array.mem_iff_getElem.mp hInPres
      omega
  let selExt0 := ResidentNatArithmetic.externalFunctions.filter fun fn =>
    present.any fun decl => ResidentNatArithmetic.externalName decl == fn.name
  let needsMul := present.contains `Nat.pow || present.contains `Nat.shiftLeft ||
    present.contains `Int.mul
  let needsPow := present.contains `Nat.shiftLeft
  let selExt1 := if needsMul && !selExt0.any (·.name == ResidentNatArithmetic.mulFunction.name)
    then selExt0.push ResidentNatArithmetic.mulFunction else selExt0
  let selExt := if needsPow && !selExt1.any (·.name == ResidentNatArithmetic.powFunction.name)
    then selExt1.push ResidentNatArithmetic.powFunction else selExt1
  let selInt := ResidentNatArithmetic.internalFunctions.filter fun fn =>
    (fn.name == ResidentNatArithmetic.mulGenericName &&
      (present.contains `Nat.mul || present.contains `Nat.pow ||
        present.contains `Nat.shiftLeft || present.contains `Int.mul)) ||
    (fn.name == ResidentNatArithmetic.divGenericName && present.contains `Nat.div) ||
    (fn.name == ResidentNatArithmetic.modGenericName && present.contains `Nat.mod)
  have hApp : ∃ pre, out.functions = pre ++ selInt ++ selExt := by
    have hMatchOk : ∀ {e α β : Type} {x : Except e α} {k : α → Except e β} {y : β},
        (match x with | .error err => Except.error err | .ok a => k a) = .ok y →
        ∃ a, x = .ok a ∧ k a = .ok y := by
      intro e α β x k y h
      cases x with
      | error err => cases h
      | ok a => exact ⟨a, rfl, h⟩
    unfold ResidentNatArithmetic.internalizeAvailable at ok
    dsimp only at ok
    rw [ite_eq_right (by decide : false ≠ true)] at ok
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
    cases hMem : (m.memory == some ResidentRuntime.residentMemory)
    · rw [hMem, ite_eq_right (by decide : false ≠ true)] at ok; cases ok
    · rw [hMem, ite_eq_left rfl] at ok
      change (if present.isEmpty = true then _ else _) = _ at ok
      rw [hNotEmpty, ite_eq_right (by decide : false ≠ true)] at ok
      obtain ⟨_, _, ok⟩ := hMatchOk ok
      obtain ⟨_, _, ok⟩ := hMatchOk ok
      obtain ⟨_, _, ok⟩ := hMatchOk ok
      obtain ⟨callerRewritten, _, ok⟩ := hMatchOk ok
      cases ok
      exact ⟨_, rfl⟩
  obtain ⟨pre, hOut⟩ := hApp
  have hNeedsMul : needsMul = true := by
    show (present.contains `Nat.pow || present.contains `Nat.shiftLeft || present.contains `Int.mul) = true
    rw [hPresContains]; simp
  have hLift : ∀ f, f ∈ selExt1 → f ∈ selExt := fun f hf => by
    show f ∈ (if needsPow && !selExt1.any (·.name == ResidentNatArithmetic.powFunction.name)
      then selExt1.push ResidentNatArithmetic.powFunction else selExt1)
    split
    · exact Array.mem_push_of_mem _ hf
    · exact hf
  intro f hf
  simp only [intArithMulHelpers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · refine ⟨ResidentNatArithmetic.mulGenericFunction, ?_, Same.refl _⟩
    rw [hOut]
    apply Array.mem_append_left
    apply Array.mem_append_right
    refine Array.mem_filter.mpr ⟨by simp [ResidentNatArithmetic.internalFunctions], ?_⟩
    have hName : ResidentNatArithmetic.mulGenericFunction.name = ResidentNatArithmetic.mulGenericName := rfl
    rw [hName, beq_self_eq_true, hPresContains]; simp
  · refine ⟨ResidentNatArithmetic.mulFunction, ?_, Same.refl _⟩
    rw [hOut]
    apply Array.mem_append_right
    apply hLift
    show ResidentNatArithmetic.mulFunction ∈
      (if needsMul && !selExt0.any (·.name == ResidentNatArithmetic.mulFunction.name)
       then selExt0.push ResidentNatArithmetic.mulFunction else selExt0)
    rw [hNeedsMul, Bool.true_and]
    by_cases hAny : selExt0.any (·.name == ResidentNatArithmetic.mulFunction.name) = true
    · simp only [hAny, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨g, hGMem, hGName⟩ := Array.any_eq_true'.mp hAny
      have hInEF := (Array.mem_filter.mp hGMem).1
      have hEF : g ∈ ResidentNatArithmetic.externalFunctions.toList := Array.mem_toList_iff.mpr hInEF
      have hGN : g.name = ResidentNatArithmetic.mulFunction.name := beq_iff_eq.mp hGName
      have hNeMul : ∀ (s : String),
          ResidentNumeric.externalName (Name.mkStr2 "Nat" s) = Name.mkSimple ("fir_ext_Nat_" ++ s) →
          s ≠ "mul" →
          ResidentNatArithmetic.externalName (Name.mkStr2 "Nat" s) ≠ ResidentNatArithmetic.mulFunction.name := by
        intro s hEq hNe
        change ResidentNumeric.externalName (Name.mkStr2 "Nat" s) ≠ ResidentNatArithmetic.externalName `Nat.mul
        rw [hEq, natArithExtName_mul]
        intro hBad
        exact hNe (by
          have hStr : "fir_ext_Nat_" ++ s = "fir_ext_Nat_mul" := by
            injection hBad
          have hDrop : ("fir_ext_Nat_" ++ s).toList.drop 12 = "fir_ext_Nat_mul".toList.drop 12 :=
            congrArg (fun x => x.toList.drop 12) hStr
          have hList : s.toList = "mul".toList := by simpa using hDrop
          exact String.ext_iff.mpr hList)
      have hEqG : g = ResidentNatArithmetic.mulFunction := by
        simp only [ResidentNatArithmetic.externalFunctions, List.mem_cons,
          List.not_mem_nil, or_false] at hEF
        rcases hEF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hGN (hNeMul "pow" (numExtName_2 "Nat" "pow" escapePart_Nat
            (escapePart_of_toList "pow" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)) (by decide))
        · exact absurd hGN (hNeMul "land" (numExtName_2 "Nat" "land" escapePart_Nat
            (escapePart_of_toList "land" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)) (by decide))
        · exact absurd hGN (hNeMul "lor" (numExtName_2 "Nat" "lor" escapePart_Nat
            (escapePart_of_toList "lor" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)) (by decide))
        · exact absurd hGN (hNeMul "div" (numExtName_2 "Nat" "div" escapePart_Nat
            (escapePart_of_toList "div" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)) (by decide))
        · exact absurd hGN (hNeMul "mod" (numExtName_2 "Nat" "mod" escapePart_Nat
            (escapePart_of_toList "mod" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)) (by decide))
        · exact absurd hGN (hNeMul "shiftLeft" (numExtName_2 "Nat" "shiftLeft" escapePart_Nat
            (escapePart_of_toList "shiftLeft" (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide)) (by decide))
        · exact absurd hGN (by
            change ResidentNatArithmetic.externalName `Int.mul ≠ ResidentNatArithmetic.externalName `Nat.mul
            rw [natArithExtName_intMul, natArithExtName_mul]; decide)
      exact hEqG ▸ hGMem
    · have hFalse : selExt0.any (·.name == ResidentNatArithmetic.mulFunction.name) = false :=
        Bool.eq_false_iff.mpr hAny
      simp only [hFalse, Bool.not_false, ↓reduceIte]
      exact Array.mem_push_self
  · refine ⟨ResidentNatArithmetic.intMulFunction, ?_, Same.refl _⟩
    rw [hOut]
    apply Array.mem_append_right
    apply hLift
    have hIn0 : ResidentNatArithmetic.intMulFunction ∈ selExt0 := by
      refine Array.mem_filter.mpr ⟨by simp [ResidentNatArithmetic.externalFunctions], ?_⟩
      exact Array.any_eq_true'.mpr ⟨`Int.mul, hInPres, by simp [ResidentNatArithmetic.intMulFunction]⟩
    show ResidentNatArithmetic.intMulFunction ∈
      (if needsMul && !selExt0.any (·.name == ResidentNatArithmetic.mulFunction.name)
       then selExt0.push ResidentNatArithmetic.mulFunction else selExt0)
    split
    · exact Array.mem_push_of_mem _ hIn0
    · exact hIn0

end Shipping

/-! ## 3. Validation, Accessors, Comparison, Difference Parts, Small Constructors, & Allocator -/

section Execution

open private u32 valueParam leftParam rightParam flavorParam leftFlavorParam rightFlavorParam
  indexParam countLocal leftCountLocal rightCountLocal scaledLocal rawLocal savedScratchLocal
  objectResultLocal leftLowLocal leftHighLocal rightLowLocal rightHighLocal
  compareLocal leftSignLocal rightSignLocal compareAtLoop
  equalsConst trapWhenTrue trapUnlessTrue load32 requireHeapAddress scale8 limbAddress
  dynamicLimbLoad requireOrdinaryOrPersistent requireReservedZero loadTopLow loadTopHigh
  requireTopNonzero requireCanonicalIntegerOneLimb integerHeapValidation integerLimbFunction
  loadMagnitude retypeRawResult objectResultLocals
  invertParam resultParam countParam storeCountParam carryParam borrowParam lastParam
  lowLocal highLocal carryLocal carryExtraLocal borrowLocal borrowExtraLocal nextLastLocal
  resultCountLocal resultSignLocal minuendLocal subtrahendLocal
  copyFromLoop sumCarryFromLoop writeSumFromLoop differenceScanFromLoop writeDifferenceFromLoop
  dynamicLimbStore sumStep differenceStep arithmeticLocals differenceLocals
  loadCount loadFirstMagnitude allocateNatural allocateInteger allocateIntegerConst
  storeConstantLimbPart copyInto maxCounts callSumCarry writeSum callOneLimbNaturalSum
  callOneLimbIntegerSum callDifferencePart scanDifference writeDifference
  integerCombineLocals finishIntegerSum finishIntegerDifference finishIntegerOppositeSigns
  from Fir.Wasm.Emit.ResidentBigNumeric

open private equalsConstProgram loadHeaderProgram requireOrdinaryOrPersistentProgram
  from FirTalos.ConcreteResidentBigNumeric

private theorem ifTrue {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp [h]

private theorem ifFalse {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp [h]

theorem integerSign_lt_two (x : Int) : integerSign x < 2 := by
  cases x <;> simp [integerSign]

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

/-! ### 3b. Scratch retype (`wp_retypeRaw_append`), `differenceLow`/`differenceHigh`, `allocateOneLimb`, `makeNatural`, `makeInteger`, & `integerSum` -/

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

/-- Write a 10-word one-limb header + payload (`headerBytes + naturalLimbBytes = 40` bytes)
into `mem` at `addr`. -/
def writeOneLimbMem (mem : Wasm.Mem) (addr kind flags rc marker aux2 low high : UInt32) :
    Wasm.Mem :=
  let m0 := mem.write32 (addr + 0) kind
  let m1 := m0.write32 (addr + 4) flags
  let m2 := m1.write32 (addr + 8) rc
  let m3 := m2.write32 (addr + 12) 40
  let m4 := m3.write32 (addr + 16) marker
  let m5 := m4.write32 (addr + 20) 1
  let m6 := m5.write32 (addr + 24) aux2
  let m7 := m6.write32 (addr + 28) 0
  let m8 := m7.write32 (addr + 32) low
  m8.write32 (addr + 36) high

theorem writeOneLimbMem_pages (mem : Wasm.Mem) (addr kind flags rc marker aux2 low high : UInt32) :
    (writeOneLimbMem mem addr kind flags rc marker aux2 low high).pages = mem.pages := by
  simp [writeOneLimbMem, Wasm.Mem.write32]

theorem writeOneLimbMem_byte_outside (mem : Wasm.Mem)
    (addr kind flags rc marker aux2 low high : UInt32)
    (hNoWrap : addr.toNat + 40 < UInt32.size)
    {x : Nat} (hOut : x < addr.toNat ∨ addr.toNat + 40 ≤ x) :
    (writeOneLimbMem mem addr kind flags rc marker aux2 low high).bytes x = mem.bytes x := by
  have hStep : ∀ (m : Wasm.Mem) (k : UInt32) (v : UInt32), k.toNat ≤ 36 →
      (m.write32 (addr + k) v).bytes x = m.bytes x := by
    intro m k v hk
    apply FirTalos.Linking.mem_write32_byte_outside
    rw [UInt32.toNat_add]
    have : UInt32.size = 2 ^ 32 := rfl; omega
  dsimp only [writeOneLimbMem]
  rw [hStep _ 36 high (by decide), hStep _ 32 low (by decide), hStep _ 28 0 (by decide),
    hStep _ 24 aux2 (by decide), hStep _ 20 1 (by decide), hStep _ 16 marker (by decide),
    hStep _ 12 40 (by decide), hStep _ 8 rc (by decide), hStep _ 4 flags (by decide),
    hStep _ 0 kind (by decide)]

/-- Modular installation of `ResidentNumeric.makeNatural`, `makeInteger`, and `integerSum`
(requiring only `allocateOneLimbAt` for adaptation, sufficient for all 0-alloc paths). -/
structure SmallMakeInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) where
  allocOneLimbIdx : Nat
  allocOneLimbAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some allocOneLimbIdx

  makeNaturalIdx : Nat
  makeNaturalFn : Wasm.Function
  makeNaturalAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNaturalIdx
  makeNaturalAdapted : FirTalos.function sm ResidentNumeric.makeNaturalFunction = .ok makeNaturalFn
  makeNaturalNotImport : n.imports[makeNaturalIdx]? = none
  makeNaturalInstalled : n.funcs[makeNaturalIdx - n.imports.length]? = some makeNaturalFn

  makeIntegerIdx : Nat
  makeIntegerFn : Wasm.Function
  makeIntegerAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIntegerIdx
  makeIntegerAdapted : FirTalos.function sm ResidentNumeric.makeIntegerFunction = .ok makeIntegerFn
  makeIntegerNotImport : n.imports[makeIntegerIdx]? = none
  makeIntegerInstalled : n.funcs[makeIntegerIdx - n.imports.length]? = some makeIntegerFn

  integerSumIdx : Nat
  integerSumFn : Wasm.Function
  integerSumAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.integerSumName) = some integerSumIdx
  integerSumAdapted : FirTalos.function sm ResidentNumeric.integerSumFunction = .ok integerSumFn
  integerSumNotImport : n.imports[integerSumIdx]? = none
  integerSumInstalled : n.funcs[integerSumIdx - n.imports.length]? = some integerSumFn

/-- Installation of `ResidentNumeric.allocateOneLimbFunction` and its `ResidentAllocator.allocateName`
callee index. -/
structure AllocOneLimbInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) where
  allocIdx : Nat
  allocAt : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx

  allocOneLimbIdx : Nat
  allocOneLimbFn : Wasm.Function
  allocOneLimbAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some allocOneLimbIdx
  allocOneLimbAdapted : FirTalos.function sm ResidentNumeric.allocateOneLimbFunction = .ok allocOneLimbFn
  allocOneLimbNotImport : n.imports[allocOneLimbIdx]? = none
  allocOneLimbInstalled : n.funcs[allocOneLimbIdx - n.imports.length]? = some allocOneLimbFn

end Execution

section SmallNumeric

open private u32 kindParam flagsParam refCountParam markerParam aux2Param
  lowParam highParam signParam leftLowParam leftHighParam rightLowParam rightHighParam
  addressLocal lowLocal highLocal carryLocal equalsConst trapWhenTrue
  callAllocateOneLimb allocateIntegerObject sumLocals
  from Fir.Wasm.Emit.ResidentNumeric

private def allocateOneLimbProgram (allocIdx : Nat) : Wasm.Program := [
  .const 40, .call allocIdx, .localSet 7,
  .localGet 7, .localGet 0, .store32 0,
  .localGet 7, .localGet 1, .store32 4,
  .localGet 7, .localGet 2, .store32 8,
  .localGet 7, .const 40, .store32 12,
  .localGet 7, .localGet 3, .store32 16,
  .localGet 7, .const 1, .store32 20,
  .localGet 7, .localGet 4, .store32 24,
  .localGet 7, .const 0, .store32 28,
  .localGet 7, .localGet 5, .store32 32,
  .localGet 7, .localGet 6, .store32 36,
  .localGet 7, .ret]

private theorem instructions_allocateOneLimb {sm : Fir.Wasm.Module} {allocIdx : Nat}
    (hAlloc : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx) :
    FirTalos.instructions sm ResidentNumeric.allocateOneLimbFunction []
      ResidentNumeric.allocateOneLimbFunction.body = .ok (allocateOneLimbProgram allocIdx) := by
  have h0 : FirTalos.findFVar? [(kindParam, AbiKind.uint32), (flagsParam, AbiKind.uint32), (refCountParam, AbiKind.uint32), (markerParam, AbiKind.uint32), (aux2Param, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32), (addressLocal, AbiKind.uint32)] kindParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(kindParam, AbiKind.uint32), (flagsParam, AbiKind.uint32), (refCountParam, AbiKind.uint32), (markerParam, AbiKind.uint32), (aux2Param, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32), (addressLocal, AbiKind.uint32)] flagsParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(kindParam, AbiKind.uint32), (flagsParam, AbiKind.uint32), (refCountParam, AbiKind.uint32), (markerParam, AbiKind.uint32), (aux2Param, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32), (addressLocal, AbiKind.uint32)] refCountParam = some 2 := by decide
  have h3 : FirTalos.findFVar? [(kindParam, AbiKind.uint32), (flagsParam, AbiKind.uint32), (refCountParam, AbiKind.uint32), (markerParam, AbiKind.uint32), (aux2Param, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32), (addressLocal, AbiKind.uint32)] markerParam = some 3 := by decide
  have h4 : FirTalos.findFVar? [(kindParam, AbiKind.uint32), (flagsParam, AbiKind.uint32), (refCountParam, AbiKind.uint32), (markerParam, AbiKind.uint32), (aux2Param, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32), (addressLocal, AbiKind.uint32)] aux2Param = some 4 := by decide
  have h5 : FirTalos.findFVar? [(kindParam, AbiKind.uint32), (flagsParam, AbiKind.uint32), (refCountParam, AbiKind.uint32), (markerParam, AbiKind.uint32), (aux2Param, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32), (addressLocal, AbiKind.uint32)] lowParam = some 5 := by decide
  have h6 : FirTalos.findFVar? [(kindParam, AbiKind.uint32), (flagsParam, AbiKind.uint32), (refCountParam, AbiKind.uint32), (markerParam, AbiKind.uint32), (aux2Param, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32), (addressLocal, AbiKind.uint32)] highParam = some 6 := by decide
  have h7 : FirTalos.findFVar? [(kindParam, AbiKind.uint32), (flagsParam, AbiKind.uint32), (refCountParam, AbiKind.uint32), (markerParam, AbiKind.uint32), (aux2Param, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32), (addressLocal, AbiKind.uint32)] addressLocal = some 7 := by decide
  simp [ResidentNumeric.allocateOneLimbFunction, allocateOneLimbProgram,
    u32, FirTalos.instructions, FirTalos.instruction,
    h0, h1, h2, h3, h4, h5, h6, h7, hAlloc,
    Bind.bind, Except.bind, pure, Except.pure,
    headerBytes, naturalLimbBytes, headerKindOffset, headerFlagsOffset, headerRefCountOffset,
    headerAllocationBytesOffset, headerAux0Offset, headerAux1Offset, headerAux2Offset,
    headerAux3Offset]

/-- Exact execution of `ResidentNumeric.allocateOneLimbFunction` given any
`ResidentAllocator.allocateName` specification returning `addr` in `store1`. -/
theorem terminatesWith_allocateOneLimb_of_alloc
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (inst : AllocOneLimbInstalled sm n)
    {store store1 : Wasm.Store host}
    {kind flags rc marker aux2 low high addr : UInt32} {tail : List Value}
    (hAllocRun : TerminatesWith env n inst.allocIdx store [.i32 40]
      (fun st' vals => st' = store1 ∧ vals = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ store1.mem.pages * 65536) :
    TerminatesWith env n inst.allocOneLimbIdx store
      (.i32 high :: .i32 low :: .i32 aux2 :: .i32 marker ::
        .i32 rc :: .i32 flags :: .i32 kind :: tail)
      (fun final values =>
        final = { store1 with mem := writeOneLimbMem store1.mem addr kind flags rc marker aux2 low high } ∧
        values = .i32 addr :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature inst.allocOneLimbAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact inst.allocOneLimbAdapted
    (instructions_allocateOneLimb inst.allocAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at inst.allocOneLimbNotImport inst.allocOneLimbInstalled
  rw [hBody]
  have hP : inst.allocOneLimbFn.params.length = 7 := by rw [paramsEq]; rfl
  have hL : inst.allocOneLimbFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have hR : inst.allocOneLimbFn.results.length = 1 := by rw [resultsEq]; rfl
  have hIn : ∀ k : UInt32, k.toNat ≤ 36 →
      ¬(addr.toNat + k.toNat + 4 > store1.mem.pages * 65536) := fun k hk => by omega
  have hIn0 := hIn 0 (by decide); have hIn4 := hIn 4 (by decide); have hIn8 := hIn 8 (by decide)
  have hIn12 := hIn 12 (by decide); have hIn16 := hIn 16 (by decide); have hIn20 := hIn 20 (by decide)
  have hIn24 := hIn 24 (by decide); have hIn28 := hIn 28 (by decide); have hIn32 := hIn 32 (by decide)
  have hIn36 := hIn 36 (by decide)
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, allocateOneLimbProgram, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hAllocRun
  rintro _ _ ⟨rfl, rfl⟩
  let ps : List Value := [.i32 kind, .i32 flags, .i32 rc, .i32 marker, .i32 aux2, .i32 low, .i32 high]
  have hSet7 : ({ params := ps, locals := [.i32 0], values := [.i32 addr] } : Wasm.Locals).set?
      7 (.i32 addr) = some { params := ps, locals := [.i32 addr], values := [.i32 addr] } := rfl
  have g0 : ∀ vs, ({ params := ps, locals := [.i32 addr], values := vs } : Wasm.Locals).get 0 = some (.i32 kind) := fun _ => rfl
  have g1 : ∀ vs, ({ params := ps, locals := [.i32 addr], values := vs } : Wasm.Locals).get 1 = some (.i32 flags) := fun _ => rfl
  have g2 : ∀ vs, ({ params := ps, locals := [.i32 addr], values := vs } : Wasm.Locals).get 2 = some (.i32 rc) := fun _ => rfl
  have g3 : ∀ vs, ({ params := ps, locals := [.i32 addr], values := vs } : Wasm.Locals).get 3 = some (.i32 marker) := fun _ => rfl
  have g4 : ∀ vs, ({ params := ps, locals := [.i32 addr], values := vs } : Wasm.Locals).get 4 = some (.i32 aux2) := fun _ => rfl
  have g5 : ∀ vs, ({ params := ps, locals := [.i32 addr], values := vs } : Wasm.Locals).get 5 = some (.i32 low) := fun _ => rfl
  have g6 : ∀ vs, ({ params := ps, locals := [.i32 addr], values := vs } : Wasm.Locals).get 6 = some (.i32 high) := fun _ => rfl
  have g7 : ∀ vs, ({ params := ps, locals := [.i32 addr], values := vs } : Wasm.Locals).get 7 = some (.i32 addr) := fun _ => rfl
  have hPages : ∀ (m : Wasm.Mem) (a v : UInt32), (m.write32 a v).pages = m.pages := fun _ _ _ => rfl
  simp only [Wasm.wp_localSet_cons]
  rw [hSet7]
  simp only [Wasm.wp_localGet_cons, g7, g0, g1, g2, g3, g4, g5, g6, Wasm.wp_const_cons,
    Wasm.wp_store32_cons, hPages, hIn0, hIn4, hIn8, hIn12, hIn16, hIn20, hIn24, hIn28,
    hIn32, hIn36, ↓reduceIte, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hP, hR, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, writeOneLimbMem]
  exact ⟨trivial, rfl⟩

/-- OOM propagation through `ResidentNumeric.allocateOneLimbFunction`: if the underlying
allocator call traps with `trappedStore`, `allocateOneLimbFunction` traps with the exact same
`trappedStore`. -/
theorem allocateOneLimb_traps_of_alloc_trap
    {sm : Fir.Wasm.Module} {n : Wasm.Module}
    (inst : AllocOneLimbInstalled sm n)
    {store trapped : Wasm.Store Unit}
    {kind flags rc marker aux2 low high : UInt32} {msg : String}
    (hTrap : ∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n inst.allocIdx store [.i32 40] {} = .Trap trapped msg) :
    ∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n inst.allocOneLimbIdx store
        [.i32 high, .i32 low, .i32 aux2, .i32 marker, .i32 rc, .i32 flags, .i32 kind] {} =
        .Trap trapped msg := by
  obtain ⟨paramsEq, localsEq, _⟩ :=
    FirTalos.Correctness.function_preserves_signature inst.allocOneLimbAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact inst.allocOneLimbAdapted
    (instructions_allocateOneLimb inst.allocAt)
  have hP : inst.allocOneLimbFn.params.length = 7 := by rw [paramsEq]; rfl
  have hL : inst.allocOneLimbFn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; rfl
  have hWP : Wasm.wp n (allocateOneLimbProgram inst.allocIdx ++
      FirTalos.functionTerminal sm ResidentNumeric.allocateOneLimbFunction)
      (fun cont => cont = .Trap trapped msg) store
      (inst.allocOneLimbFn.toLocals
        ([.i32 high, .i32 low, .i32 aux2, .i32 marker, .i32 rc, .i32 flags, .i32 kind].take
          inst.allocOneLimbFn.numParams).reverse) {} := by
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, allocateOneLimbProgram, Wasm.wp_const_cons]
    exact FirTalos.Linking.wp_call_trap hTrap rfl
  unfold Wasm.wp at hWP
  obtain ⟨fuel, hFuel⟩ := hWP
  refine ⟨fuel + 1, fun more hMore => ?_⟩
  obtain ⟨m1, rfl⟩ : ∃ m1, more = m1 + 1 := ⟨more - 1, by omega⟩
  rw [Wasm.run]
  simp only [inst.allocOneLimbNotImport, inst.allocOneLimbInstalled, hBody]
  have hExec := hFuel (m1 + 1) (by omega)
  rw [hExec]

private def makeNaturalProgram (allocOneLimbIdx : Nat) : Wasm.Program := [
  .localGet 1, .const 0, .eq,
  .iff 0 0
    [.localGet 0, .const 2147483648, .ltU,
      .iff 0 0
        [.localGet 0, .localGet 0, .add, .const 1, .add, .ret]
        [.const ObjectKind.natural.code, .const liveFlag, .const 1,
          .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
          .call allocOneLimbIdx, .ret]]
    [.const ObjectKind.natural.code, .const liveFlag, .const 1,
      .const bigNaturalMarker, .const 0, .localGet 0, .localGet 1,
      .call allocOneLimbIdx, .ret]]

private theorem instructions_makeNatural {sm : Fir.Wasm.Module} {allocOneLimbIdx : Nat}
    (hAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some allocOneLimbIdx) :
    FirTalos.instructions sm ResidentNumeric.makeNaturalFunction []
      ResidentNumeric.makeNaturalFunction.body = .ok (makeNaturalProgram allocOneLimbIdx) := by
  have h0 : FirTalos.findFVar? [(lowParam, AbiKind.uint32), (highParam, AbiKind.uint32)] lowParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(lowParam, AbiKind.uint32), (highParam, AbiKind.uint32)] highParam = some 1 := by decide
  simp [ResidentNumeric.makeNaturalFunction, equalsConst,
    callAllocateOneLimb, makeNaturalProgram,
    FirTalos.instructions, FirTalos.instruction, h0, h1, hAt,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Immediate (0-allocation) execution of `ResidentNumeric.makeNaturalFunction` when
`high = 0` and `low < 2^31`. -/
theorem terminatesWith_makeNatural_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (mk : SmallMakeInstalled sm n) {store : Wasm.Store host}
    {low : UInt32} (hSmall : low.toNat < 2 ^ 31) {tail : List Value} :
    ∃ h : low.toNat ≤ Fir.LeanIR.Impure.maxTaggedPayload,
      TerminatesWith env n mk.makeNaturalIdx store (.i32 0 :: .i32 low :: tail)
        (fun final values => final = store ∧ values = .i32 (smallNatWord low.toNat h) :: tail) := by
  obtain ⟨hBnd, hWord⟩ := makeNatural_immediate_word hSmall
  refine ⟨hBnd, ?_⟩
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature mk.makeNaturalAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact mk.makeNaturalAdapted
    (instructions_makeNatural mk.allocOneLimbAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at mk.makeNaturalNotImport mk.makeNaturalInstalled
  rw [hBody]
  have hP : mk.makeNaturalFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : mk.makeNaturalFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : mk.makeNaturalFn.results.length = 1 := by rw [resultsEq]; rfl
  have hLt : low < (2147483648 : UInt32) := by
    rw [UInt32.lt_iff_toNat_lt]; change low.toNat < 2147483648; omega
  have g0 : ∀ vs, ({ params := [Value.i32 low, Value.i32 0], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 low) := fun _ => rfl
  have g1 : ∀ vs, ({ params := [Value.i32 low, Value.i32 0], locals := [], values := vs } : Wasm.Locals).get 1 = some (.i32 0) := fun _ => rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, makeNaturalProgram, Wasm.wp_localGet_cons, g1,
    Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
  apply Wasm.wp_iff_cons rfl
  rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_localGet_cons, g0, Wasm.wp_const_cons, Wasm.wp_ltU_cons, ifTrue hLt]
  apply Wasm.wp_iff_cons rfl
  rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_localGet_cons, g0, Wasm.wp_const_cons, Wasm.wp_add_cons,
    Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  exact ⟨trivial, by rw [UInt32.add_comm 1 (low + low), hWord]; rfl⟩

/-- One-limb heap allocating execution of `ResidentNumeric.makeNaturalFunction` when
`high ≠ 0 ∨ 2^31 ≤ low.toNat`. -/
theorem terminatesWith_makeNatural_alloc
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (mk : SmallMakeInstalled sm n) (al : AllocOneLimbInstalled sm n)
    {store store1 : Wasm.Store host} {low high addr : UInt32} {tail : List Value}
    (hBig : high ≠ 0 ∨ 2 ^ 31 ≤ low.toNat)
    (hAllocRun : TerminatesWith env n al.allocIdx store [.i32 40]
      (fun st' vals => st' = store1 ∧ vals = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ store1.mem.pages * 65536) :
    TerminatesWith env n mk.makeNaturalIdx store (.i32 high :: .i32 low :: tail)
      (fun final values =>
        final = { store1 with
          mem := writeOneLimbMem store1.mem addr ObjectKind.natural.code liveFlag 1 bigNaturalMarker 0 low high } ∧
        values = .i32 addr :: tail) := by
  have hIdxEq : mk.allocOneLimbIdx = al.allocOneLimbIdx :=
    Option.some.inj (mk.allocOneLimbAt.symm.trans al.allocOneLimbAt)
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature mk.makeNaturalAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact mk.makeNaturalAdapted
    (instructions_makeNatural mk.allocOneLimbAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at mk.makeNaturalNotImport mk.makeNaturalInstalled
  rw [hBody, hIdxEq]
  have hP : mk.makeNaturalFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : mk.makeNaturalFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : mk.makeNaturalFn.results.length = 1 := by rw [resultsEq]; rfl
  have hCallOne := terminatesWith_allocateOneLimb_of_alloc al hAllocRun hBounds
    (kind := ObjectKind.natural.code) (flags := liveFlag) (rc := 1) (marker := bigNaturalMarker)
    (aux2 := 0) (low := low) (high := high) (tail := [])
  have g0 : ∀ vs, ({ params := [Value.i32 low, Value.i32 high], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 low) := fun _ => rfl
  have g1 : ∀ vs, ({ params := [Value.i32 low, Value.i32 high], locals := [], values := vs } : Wasm.Locals).get 1 = some (.i32 high) := fun _ => rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, makeNaturalProgram, Wasm.wp_localGet_cons, g1,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hH : high = 0
  · subst hH
    have hGe : ¬ (low < (2147483648 : UInt32)) := by
      rcases hBig with hNe | hLo
      · exact absurd rfl hNe
      · rw [UInt32.lt_iff_toNat_lt]; change ¬ (low.toNat < 2147483648); omega
    simp only [↓reduceIte, ifTrue (by decide : (1 : UInt32) ≠ 0),
      Wasm.wp_localGet_cons, g0, Wasm.wp_const_cons, Wasm.wp_ltU_cons, ifFalse hGe]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, g0, g1]
    apply Wasm.wp_call_tw hCallOne
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  · simp only [ifFalse hH, ifFalse (by decide : ¬((0 : UInt32) ≠ 0)),
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, g0, g1]
    apply Wasm.wp_call_tw hCallOne
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

private def makeIntegerProgram (allocOneLimbIdx : Nat) : Wasm.Program := [
  .localGet 2, .const 0, .eq,
  .iff 0 0
    [.localGet 1, .const 1073741824, .localGet 0, .add, .ltU,
      .iff 0 0
        [.localGet 0,
          .iff 0 0
            [.const 1, .localGet 1, .sub, .localGet 1, .sub, .ret]
            [.localGet 1, .localGet 1, .add, .const 1, .add, .ret]]
        [.const ObjectKind.integer.code, .const liveFlag, .const 1,
          .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
          .call allocOneLimbIdx, .ret]]
    [.const ObjectKind.integer.code, .const liveFlag, .const 1,
      .const integerSignMagnitudeMarker, .localGet 0, .localGet 1, .localGet 2,
      .call allocOneLimbIdx, .ret]]

private theorem instructions_makeInteger {sm : Fir.Wasm.Module} {allocOneLimbIdx : Nat}
    (hAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.allocateOneLimbName) = some allocOneLimbIdx) :
    FirTalos.instructions sm ResidentNumeric.makeIntegerFunction []
      ResidentNumeric.makeIntegerFunction.body = .ok (makeIntegerProgram allocOneLimbIdx) := by
  have h0 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32)] signParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32)] lowParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (lowParam, AbiKind.uint32), (highParam, AbiKind.uint32)] highParam = some 2 := by decide
  simp [ResidentNumeric.makeIntegerFunction, equalsConst,
    allocateIntegerObject, makeIntegerProgram,
    FirTalos.instructions, FirTalos.instruction, h0, h1, h2, hAt,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Immediate (0-allocation) execution of `ResidentNumeric.makeIntegerFunction` when
`high = 0`, `sign ∈ {0, 1}`, and `low.toNat < 2^30 + sign.toNat`. -/
theorem terminatesWith_makeInteger_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (mk : SmallMakeInstalled sm n) {store : Wasm.Store host}
    {sign low : UInt32} (hSign : sign = 0 ∨ sign = 1)
    (hSmall : low.toNat < 2 ^ 30 + sign.toNat) {tail : List Value} :
    let val : Int := if sign = 0 then Int.ofNat low.toNat else -(Int.ofNat low.toNat)
    ∃ h : WordSize.bits32.isSmallInt val = true,
      TerminatesWith env n mk.makeIntegerIdx store (.i32 0 :: .i32 low :: .i32 sign :: tail)
        (fun final values => final = store ∧ values = .i32 (smallIntWord val h) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature mk.makeIntegerAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact mk.makeIntegerAdapted
    (instructions_makeInteger mk.allocOneLimbAt)
  have hP : mk.makeIntegerFn.params.length = 3 := by rw [paramsEq]; rfl
  have hL : mk.makeIntegerFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : mk.makeIntegerFn.results.length = 1 := by rw [resultsEq]; rfl
  rcases hSign with rfl | rfl
  · have hLowLt : low.toNat < 2 ^ 30 := by
      have h0 : (0 : UInt32).toNat = 0 := rfl; omega
    obtain ⟨hBnd, hWord⟩ := makeInteger_immediate_pos_word hLowLt
    refine ⟨hBnd, ?_⟩
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at mk.makeIntegerNotImport mk.makeIntegerInstalled
    rw [hBody]
    have hLt : low < (0 : UInt32) + (1073741824 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt]
      have hAdd : ((0 : UInt32) + 1073741824).toNat = 1073741824 := by decide
      rw [hAdd]; omega
    have g0 : ∀ vs, ({ params := [Value.i32 0, Value.i32 low, Value.i32 0], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 0) := fun _ => rfl
    have g1 : ∀ vs, ({ params := [Value.i32 0, Value.i32 low, Value.i32 0], locals := [], values := vs } : Wasm.Locals).get 1 = some (.i32 low) := fun _ => rfl
    have g2 : ∀ vs, ({ params := [Value.i32 0, Value.i32 low, Value.i32 0], locals := [], values := vs } : Wasm.Locals).get 2 = some (.i32 0) := fun _ => rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, makeIntegerProgram, Wasm.wp_localGet_cons, g2,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, g1, g0, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.wp_ltU_cons, ifTrue hLt]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, g0]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    simp only [Wasm.wp_localGet_cons, g1, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    exact ⟨trivial, by rw [UInt32.add_comm 1 (low + low), hWord]; rfl⟩
  · have hLowLe : low.toNat ≤ 2 ^ 30 := by
      have h1 : (1 : UInt32).toNat = 1 := rfl; omega
    obtain ⟨hBnd, hWord⟩ := makeInteger_immediate_neg_word hLowLe
    refine ⟨hBnd, ?_⟩
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at mk.makeIntegerNotImport mk.makeIntegerInstalled
    rw [hBody]
    have hLt : low < (1 : UInt32) + (1073741824 : UInt32) := by
      rw [UInt32.lt_iff_toNat_lt]
      have hAdd : ((1 : UInt32) + 1073741824).toNat = 1073741825 := by decide
      rw [hAdd]; omega
    have g0 : ∀ vs, ({ params := [Value.i32 1, Value.i32 low, Value.i32 0], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 1) := fun _ => rfl
    have g1 : ∀ vs, ({ params := [Value.i32 1, Value.i32 low, Value.i32 0], locals := [], values := vs } : Wasm.Locals).get 1 = some (.i32 low) := fun _ => rfl
    have g2 : ∀ vs, ({ params := [Value.i32 1, Value.i32 low, Value.i32 0], locals := [], values := vs } : Wasm.Locals).get 2 = some (.i32 0) := fun _ => rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, makeIntegerProgram, Wasm.wp_localGet_cons, g2,
      Wasm.wp_const_cons, Wasm.wp_eq_cons, ↓reduceIte]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, g1, g0, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.wp_ltU_cons, ifTrue hLt]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, g0]
    apply Wasm.wp_iff_cons rfl
    rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, g1, Wasm.wp_const_cons, Wasm.wp_sub_cons,
      Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR,
      List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, hWord]
    exact ⟨trivial, rfl⟩

/-- One-limb heap allocating execution of `ResidentNumeric.makeIntegerFunction` when
`sign ∈ {0, 1}` and `high ≠ 0 ∨ 2^30 + sign.toNat ≤ low.toNat`. -/
theorem terminatesWith_makeInteger_alloc
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (mk : SmallMakeInstalled sm n) (al : AllocOneLimbInstalled sm n)
    {store store1 : Wasm.Store host} {sign low high addr : UInt32} {tail : List Value}
    (hSign : sign = 0 ∨ sign = 1)
    (hBig : high ≠ 0 ∨ 2 ^ 30 + sign.toNat ≤ low.toNat)
    (hAllocRun : TerminatesWith env n al.allocIdx store [.i32 40]
      (fun st' vals => st' = store1 ∧ vals = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ store1.mem.pages * 65536) :
    TerminatesWith env n mk.makeIntegerIdx store (.i32 high :: .i32 low :: .i32 sign :: tail)
      (fun final values =>
        final = { store1 with
          mem := writeOneLimbMem store1.mem addr ObjectKind.integer.code liveFlag 1
            integerSignMagnitudeMarker sign low high } ∧
        values = .i32 addr :: tail) := by
  have hIdxEq : mk.allocOneLimbIdx = al.allocOneLimbIdx :=
    Option.some.inj (mk.allocOneLimbAt.symm.trans al.allocOneLimbAt)
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature mk.makeIntegerAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact mk.makeIntegerAdapted
    (instructions_makeInteger mk.allocOneLimbAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at mk.makeIntegerNotImport mk.makeIntegerInstalled
  rw [hBody, hIdxEq]
  have hP : mk.makeIntegerFn.params.length = 3 := by rw [paramsEq]; rfl
  have hL : mk.makeIntegerFn.locals.map Wasm.ValueType.zero = [] := by rw [localsEq]; rfl
  have hR : mk.makeIntegerFn.results.length = 1 := by rw [resultsEq]; rfl
  have hCallOne := terminatesWith_allocateOneLimb_of_alloc al hAllocRun hBounds
    (kind := ObjectKind.integer.code) (flags := liveFlag) (rc := 1)
    (marker := integerSignMagnitudeMarker) (aux2 := sign) (low := low) (high := high) (tail := [])
  have g0 : ∀ vs, ({ params := [Value.i32 sign, Value.i32 low, Value.i32 high], locals := [], values := vs } : Wasm.Locals).get 0 = some (.i32 sign) := fun _ => rfl
  have g1 : ∀ vs, ({ params := [Value.i32 sign, Value.i32 low, Value.i32 high], locals := [], values := vs } : Wasm.Locals).get 1 = some (.i32 low) := fun _ => rfl
  have g2 : ∀ vs, ({ params := [Value.i32 sign, Value.i32 low, Value.i32 high], locals := [], values := vs } : Wasm.Locals).get 2 = some (.i32 high) := fun _ => rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, makeIntegerProgram, Wasm.wp_localGet_cons, g2,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  by_cases hH : high = 0
  · subst hH
    have hGe : ¬ (low < sign + (1073741824 : UInt32)) := by
      rcases hBig with hNe | hLo
      · exact absurd rfl hNe
      · rw [UInt32.lt_iff_toNat_lt]
        rcases hSign with rfl | rfl
        · have : ((0 : UInt32) + 1073741824).toNat = 1073741824 := by decide
          have : (0 : UInt32).toNat = 0 := rfl; omega
        · have : ((1 : UInt32) + 1073741824).toNat = 1073741825 := by decide
          have : (1 : UInt32).toNat = 1 := rfl; omega
    simp only [↓reduceIte, ifTrue (by decide : (1 : UInt32) ≠ 0),
      Wasm.wp_localGet_cons, g1, g0, Wasm.wp_const_cons, Wasm.wp_add_cons,
      Wasm.wp_ltU_cons, ifFalse hGe]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, g0, g1, g2]
    apply Wasm.wp_call_tw hCallOne
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  · simp only [ifFalse hH, ifFalse (by decide : ¬((0 : UInt32) ≠ 0)),
      Wasm.wp_const_cons, Wasm.wp_localGet_cons, g0, g1, g2]
    apply Wasm.wp_call_tw hCallOne
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

private def integerSumProgram (makeIntegerIdx : Nat) : Wasm.Program := [
  .localGet 1, .localGet 3, .add, .localSet 5,
  .localGet 5, .localGet 1, .ltU, .localSet 7,
  .localGet 2, .localGet 4, .add, .localSet 6,
  .localGet 6, .localGet 2, .ltU, .iff 0 0 [.unreachable] [],
  .localGet 6, .localGet 7, .add, .localSet 6,
  .localGet 6, .localGet 7, .ltU, .iff 0 0 [.unreachable] [],
  .localGet 0, .localGet 5, .localGet 6, .call makeIntegerIdx, .ret]

private theorem instructions_integerSum {sm : Fir.Wasm.Module} {makeIntegerIdx : Nat}
    (hAt : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIntegerIdx) :
    FirTalos.instructions sm ResidentNumeric.integerSumFunction []
      ResidentNumeric.integerSumFunction.body = .ok (integerSumProgram makeIntegerIdx) := by
  have h0 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (leftLowParam, AbiKind.uint32), (leftHighParam, AbiKind.uint32), (rightLowParam, AbiKind.uint32), (rightHighParam, AbiKind.uint32), (lowLocal, AbiKind.uint32), (highLocal, AbiKind.uint32), (carryLocal, AbiKind.uint32)] signParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (leftLowParam, AbiKind.uint32), (leftHighParam, AbiKind.uint32), (rightLowParam, AbiKind.uint32), (rightHighParam, AbiKind.uint32), (lowLocal, AbiKind.uint32), (highLocal, AbiKind.uint32), (carryLocal, AbiKind.uint32)] leftLowParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (leftLowParam, AbiKind.uint32), (leftHighParam, AbiKind.uint32), (rightLowParam, AbiKind.uint32), (rightHighParam, AbiKind.uint32), (lowLocal, AbiKind.uint32), (highLocal, AbiKind.uint32), (carryLocal, AbiKind.uint32)] leftHighParam = some 2 := by decide
  have h3 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (leftLowParam, AbiKind.uint32), (leftHighParam, AbiKind.uint32), (rightLowParam, AbiKind.uint32), (rightHighParam, AbiKind.uint32), (lowLocal, AbiKind.uint32), (highLocal, AbiKind.uint32), (carryLocal, AbiKind.uint32)] rightLowParam = some 3 := by decide
  have h4 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (leftLowParam, AbiKind.uint32), (leftHighParam, AbiKind.uint32), (rightLowParam, AbiKind.uint32), (rightHighParam, AbiKind.uint32), (lowLocal, AbiKind.uint32), (highLocal, AbiKind.uint32), (carryLocal, AbiKind.uint32)] rightHighParam = some 4 := by decide
  have h5 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (leftLowParam, AbiKind.uint32), (leftHighParam, AbiKind.uint32), (rightLowParam, AbiKind.uint32), (rightHighParam, AbiKind.uint32), (lowLocal, AbiKind.uint32), (highLocal, AbiKind.uint32), (carryLocal, AbiKind.uint32)] lowLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (leftLowParam, AbiKind.uint32), (leftHighParam, AbiKind.uint32), (rightLowParam, AbiKind.uint32), (rightHighParam, AbiKind.uint32), (lowLocal, AbiKind.uint32), (highLocal, AbiKind.uint32), (carryLocal, AbiKind.uint32)] highLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? [(signParam, AbiKind.uint32), (leftLowParam, AbiKind.uint32), (leftHighParam, AbiKind.uint32), (rightLowParam, AbiKind.uint32), (rightHighParam, AbiKind.uint32), (lowLocal, AbiKind.uint32), (highLocal, AbiKind.uint32), (carryLocal, AbiKind.uint32)] carryLocal = some 7 := by decide
  simp [ResidentNumeric.integerSumFunction, sumLocals,
    trapWhenTrue, integerSumProgram,
    FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h4, h5, h6, h7, hAt,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Exact execution of `ResidentNumeric.integerSumFunction` whenever the 64-bit unsigned
sum `a + b < 2^64`, parameterized cleanly over the final `makeInteger` call. -/
theorem terminatesWith_integerSum_of_make
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (mk : SmallMakeInstalled sm n) {store resultStore : Wasm.Store host}
    {sign lLo lHi rLo rHi resWord : UInt32} {tail : List Value}
    (hNoOverflow : (lLo.toNat + lHi.toNat * 2 ^ 32) + (rLo.toNat + rHi.toNat * 2 ^ 32) < 2 ^ 64)
    (hMake :
      let sum64 := (lLo.toNat + lHi.toNat * 2 ^ 32) + (rLo.toNat + rHi.toNat * 2 ^ 32)
      TerminatesWith env n mk.makeIntegerIdx store
        [.i32 (UInt32.ofNat (sum64 / 2 ^ 32)), .i32 (UInt32.ofNat (sum64 % 2 ^ 32)), .i32 sign]
        (fun final values => final = resultStore ∧ values = [.i32 resWord])) :
    TerminatesWith env n mk.integerSumIdx store
      (.i32 rHi :: .i32 rLo :: .i32 lHi :: .i32 lLo :: .i32 sign :: tail)
      (fun final values => final = resultStore ∧ values = .i32 resWord :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature mk.integerSumAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact mk.integerSumAdapted
    (instructions_integerSum mk.makeIntegerAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at mk.integerSumNotImport mk.integerSumInstalled
  rw [hBody]
  have hP : mk.integerSumFn.params.length = 5 := by rw [paramsEq]; rfl
  have hL : mk.integerSumFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hR : mk.integerSumFn.results.length = 1 := by rw [resultsEq]; rfl
  set sum64 := (lLo.toNat + lHi.toNat * 2 ^ 32) + (rLo.toNat + rHi.toNat * 2 ^ 32)
  set lowW : UInt32 := lLo + rLo
  set carryW : UInt32 := if lowW < lLo then 1 else 0
  set hi1W : UInt32 := lHi + rHi
  set hi2W : UInt32 := hi1W + carryW
  have hLlo : lLo.toNat < 2 ^ 32 := lLo.toFin.isLt
  have hRlo : rLo.toNat < 2 ^ 32 := rLo.toFin.isLt
  have hLhi : lHi.toNat < 2 ^ 32 := lHi.toFin.isLt
  have hRhi : rHi.toNat < 2 ^ 32 := rHi.toFin.isLt
  have hLowNat : lowW.toNat = (lLo.toNat + rLo.toNat) % 2 ^ 32 := UInt32.toNat_add lLo rLo
  have hCarryNat : carryW.toNat = (lLo.toNat + rLo.toNat) / 2 ^ 32 := by
    show (if lowW < lLo then (1 : UInt32) else 0).toNat = _
    by_cases hC : lowW < lLo
    · have hLt : lowW.toNat < lLo.toNat := UInt32.lt_iff_toNat_lt.mp hC
      rw [ifTrue hC]; change 1 = _; omega
    · have hGe : lLo.toNat ≤ lowW.toNat := Nat.le_of_not_lt (fun h => hC (UInt32.lt_iff_toNat_lt.mpr h))
      rw [ifFalse hC]; change 0 = _; omega
  have hNoOv1 : ¬ (hi1W < lHi) := by
    rw [UInt32.lt_iff_toNat_lt]
    rw [show hi1W.toNat = (lHi.toNat + rHi.toNat) % 2 ^ 32 from UInt32.toNat_add lHi rHi]
    omega
  have hHi1Nat : hi1W.toNat = lHi.toNat + rHi.toNat := by
    rw [show hi1W.toNat = (lHi.toNat + rHi.toNat) % 2 ^ 32 from UInt32.toNat_add lHi rHi]; omega
  have hNoOv2 : ¬ (hi2W < carryW) := by
    rw [UInt32.lt_iff_toNat_lt]
    rw [show hi2W.toNat = (hi1W.toNat + carryW.toNat) % 2 ^ 32 from UInt32.toNat_add hi1W carryW]
    omega
  have hHi2Nat : hi2W.toNat = lHi.toNat + rHi.toNat + carryW.toNat := by
    rw [show hi2W.toNat = (hi1W.toNat + carryW.toNat) % 2 ^ 32 from UInt32.toNat_add hi1W carryW]
    omega
  have hLowEq : lowW = UInt32.ofNat (sum64 % 2 ^ 32) := by
    apply UInt32.toNat_inj.mp
    rw [hLowNat, UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
    omega
  have hHiEq : hi2W = UInt32.ofNat (sum64 / 2 ^ 32) := by
    apply UInt32.toNat_inj.mp
    rw [hHi2Nat, hCarryNat, UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
    omega
  let ps : List Value := [.i32 sign, .i32 lLo, .i32 lHi, .i32 rLo, .i32 rHi]
  have g0 : ∀ a b c vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).get 0 = some (.i32 sign) := fun _ _ _ _ => rfl
  have g1 : ∀ a b c vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).get 1 = some (.i32 lLo) := fun _ _ _ _ => rfl
  have g2 : ∀ a b c vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).get 2 = some (.i32 lHi) := fun _ _ _ _ => rfl
  have g3 : ∀ a b c vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).get 3 = some (.i32 rLo) := fun _ _ _ _ => rfl
  have g4 : ∀ a b c vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).get 4 = some (.i32 rHi) := fun _ _ _ _ => rfl
  have g5 : ∀ a b c vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).get 5 = some (.i32 a) := fun _ _ _ _ => rfl
  have g6 : ∀ a b c vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).get 6 = some (.i32 b) := fun _ _ _ _ => rfl
  have g7 : ∀ a b c vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).get 7 = some (.i32 c) := fun _ _ _ _ => rfl
  have s5 : ∀ a b c v vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).set? 5 (.i32 v) = some { params := ps, locals := [.i32 v, .i32 b, .i32 c], values := vs } := fun _ _ _ _ _ => rfl
  have s6 : ∀ a b c v vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).set? 6 (.i32 v) = some { params := ps, locals := [.i32 a, .i32 v, .i32 c], values := vs } := fun _ _ _ _ _ => rfl
  have s7 : ∀ a b c v vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c], values := vs } : Wasm.Locals).set? 7 (.i32 v) = some { params := ps, locals := [.i32 a, .i32 b, .i32 v], values := vs } := fun _ _ _ _ _ => rfl
  dsimp only [ps] at g0 g1 g2 g3 g4 g5 g6 g7 s5 s6 s7
  have hNoOv1' : ¬ (rHi + lHi < lHi) := by rwa [UInt32.add_comm]
  have hNoOv2' : ¬ (carryW + hi1W < carryW) := by rwa [UInt32.add_comm]
  have hCarryComm : (if rLo + lLo < lLo then (1 : UInt32) else 0) = carryW := by
    change (if rLo + lLo < lLo then (1 : UInt32) else 0) = if lLo + rLo < lLo then 1 else 0
    rw [UInt32.add_comm]
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, integerSumProgram]
  simp only [Wasm.wp_localGet_cons, g1, g3, g2, g4, Wasm.wp_add_cons,
    Wasm.wp_localSet_cons, s5, s6, s7, Wasm.wp_ltU_cons,
    show rLo + lLo = lowW from UInt32.add_comm rLo lLo]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse hNoOv1', ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, Wasm.wp_localGet_cons, g6, g7, Wasm.wp_add_cons, Wasm.wp_localSet_cons, s6,
    Wasm.wp_ltU_cons, show rHi + lHi = hi1W from UInt32.add_comm rHi lHi]
  apply Wasm.wp_iff_cons rfl
  rw [ifFalse hNoOv2', ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
  simp only [Wasm.wp_nil, Wasm.wp_localGet_cons, g0, g5, g6]
  rw [show (if lowW < lLo then (1 : UInt32) else 0) + hi1W = hi2W from UInt32.add_comm carryW hi1W,
    hLowEq, hHiEq]
  apply Wasm.wp_call_tw hMake
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

end SmallNumeric

section BigNumericArith

private abbrev retypeRawProgram := ResidentNat.retypeRawObjectResultProgram

private theorem smallIntWord_congr {a b : Int} (ha : WordSize.bits32.isSmallInt a = true)
    (hb : WordSize.bits32.isSmallInt b = true) (h : a = b) :
    smallIntWord a ha = smallIntWord b hb := by
  subst h; rfl

private theorem smallNatWord_congr {a b : Nat}
    (ha : a ≤ Fir.LeanIR.Impure.maxTaggedPayload) (hb : b ≤ Fir.LeanIR.Impure.maxTaggedPayload)
    (h : a = b) :
    smallNatWord a ha = smallNatWord b hb := by
  subst h; rfl

open private u32 valueParam leftParam rightParam flavorParam leftFlavorParam rightFlavorParam
  invertParam resultParam indexParam countParam storeCountParam carryParam borrowParam lastParam
  countLocal leftCountLocal rightCountLocal resultCountLocal
  leftLowLocal leftHighLocal rightLowLocal rightHighLocal lowLocal highLocal
  leftSignLocal rightSignLocal resultSignLocal
  carryLocal carryExtraLocal borrowLocal borrowExtraLocal nextLastLocal
  scaledLocal compareLocal rawLocal savedScratchLocal objectResultLocal
  minuendLocal subtrahendLocal
  copyFromLoop sumCarryFromLoop writeSumFromLoop differenceScanFromLoop writeDifferenceFromLoop
  equalsConst trapWhenTrue trapUnlessTrue dynamicLimbStore limbAddress scale8 loadMagnitude
  retypeRawResult retypeKnownObjectResult objectResultLocals arithmeticLocals differenceLocals
  sumStep differenceStep loadCount loadFirstMagnitude
  allocateIntegerConst storeConstantLimbPart copyInto
  maxCounts callSumCarry writeSum callOneLimbNaturalSum callOneLimbIntegerSum
  callDifferencePart scanDifference writeDifference
  integerCombineLocals finishIntegerSum finishIntegerDifference finishIntegerOppositeSigns
  from Fir.Wasm.Emit.ResidentBigNumeric

/-! ### `differenceLow` & `differenceHigh` (limb 0 of `|left| - |right|`) -/

private def differenceLowProgram (magLowIdx : Nat) : Wasm.Program := [
  .localGet 0, .localGet 1, .const 0, .call magLowIdx, .localSet 4,
  .localGet 2, .localGet 3, .const 0, .call magLowIdx, .localSet 5,
  .localGet 4, .localGet 5, .sub, .ret]

private theorem instructions_differenceLow {sm : Fir.Wasm.Module} {magLowIdx : Nat}
    (hAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx) :
    FirTalos.instructions sm ResidentBigNumeric.differenceLowFunction []
      ResidentBigNumeric.differenceLowFunction.body = .ok (differenceLowProgram magLowIdx) := by
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32)] leftFlavorParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32)] rightParam = some 2 := by decide
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32)] rightFlavorParam = some 3 := by decide
  have h4 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32)] leftLowLocal = some 4 := by decide
  have h5 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32)] rightLowLocal = some 5 := by decide
  simp [ResidentBigNumeric.differenceLowFunction, differenceLowProgram,
    FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h4, h5, hAt,
    Bind.bind, Except.bind, pure, Except.pure]

private def differenceHighProgram (magLowIdx magHighIdx : Nat) : Wasm.Program := [
  .localGet 0, .localGet 1, .const 0, .call magLowIdx, .localSet 4,
  .localGet 0, .localGet 1, .const 0, .call magHighIdx, .localSet 5,
  .localGet 2, .localGet 3, .const 0, .call magLowIdx, .localSet 6,
  .localGet 2, .localGet 3, .const 0, .call magHighIdx, .localSet 7,
  .localGet 4, .localGet 6, .ltU, .localSet 8,
  .localGet 5, .localGet 7, .sub, .localGet 8, .sub, .ret]

private theorem instructions_differenceHigh {sm : Fir.Wasm.Module} {magLowIdx magHighIdx : Nat}
    (hLo : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hHi : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx) :
    FirTalos.instructions sm ResidentBigNumeric.differenceHighFunction []
      ResidentBigNumeric.differenceHighFunction.body = .ok (differenceHighProgram magLowIdx magHighIdx) := by
  have h0 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] leftFlavorParam = some 1 := by decide
  have h2 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] rightParam = some 2 := by decide
  have h3 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] rightFlavorParam = some 3 := by decide
  have h4 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] leftLowLocal = some 4 := by decide
  have h5 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] leftHighLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] rightLowLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] rightHighLocal = some 7 := by decide
  have h8 : FirTalos.findFVar? [(leftParam, AbiKind.tobject), (leftFlavorParam, AbiKind.uint32), (rightParam, AbiKind.tobject), (rightFlavorParam, AbiKind.uint32), (leftLowLocal, AbiKind.uint32), (leftHighLocal, AbiKind.uint32), (rightLowLocal, AbiKind.uint32), (rightHighLocal, AbiKind.uint32), (borrowLocal, AbiKind.uint32)] borrowLocal = some 8 := by decide
  simp [ResidentBigNumeric.differenceHighFunction, differenceHighProgram,
    FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h4, h5, h6, h7, h8, hLo, hHi,
    Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_differenceLow
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {diffLowIdx : Nat} {diffLowFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentBigNumeric.differenceLowFunction = .ok diffLowFn)
    (hNotImport : n.imports[diffLowIdx]? = none)
    (hInstalled : n.funcs[diffLowIdx - n.imports.length]? = some diffLowFn)
    {s : MemoryState} {store : Wasm.Store host}
    {lw lf rw rf : UInt32} {lm rm : Nat} {l0 r0 : UInt64} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : MagWordRel s lf lw lm) (rRel : MagWordRel s rf rw rm)
    (hl0 : (naturalLimbs lm)[0]? = some l0) (hr0 : (naturalLimbs rm)[0]? = some r0) :
    TerminatesWith env n diffLowIdx store (.i32 rf :: .i32 rw :: .i32 lf :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 (limbLow l0 - limbLow r0) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
    (instructions_differenceLow core.magnitudeLowAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
  rw [hBody]
  have hP : diffLowFn.params.length = 4 := by rw [paramsEq]; rfl
  have hL : diffLowFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : diffLowFn.results.length = 1 := by rw [resultsEq]; rfl
  let ps : List Value := [.i32 lw, .i32 lf, .i32 rw, .i32 rf]
  have g0 : ∀ a b vs, ({ params := ps, locals := [.i32 a, .i32 b], values := vs } : Wasm.Locals).get 0 = some (.i32 lw) := fun _ _ _ => rfl
  have g1 : ∀ a b vs, ({ params := ps, locals := [.i32 a, .i32 b], values := vs } : Wasm.Locals).get 1 = some (.i32 lf) := fun _ _ _ => rfl
  have g2 : ∀ a b vs, ({ params := ps, locals := [.i32 a, .i32 b], values := vs } : Wasm.Locals).get 2 = some (.i32 rw) := fun _ _ _ => rfl
  have g3 : ∀ a b vs, ({ params := ps, locals := [.i32 a, .i32 b], values := vs } : Wasm.Locals).get 3 = some (.i32 rf) := fun _ _ _ => rfl
  have g4 : ∀ a b vs, ({ params := ps, locals := [.i32 a, .i32 b], values := vs } : Wasm.Locals).get 4 = some (.i32 a) := fun _ _ _ => rfl
  have g5 : ∀ a b vs, ({ params := ps, locals := [.i32 a, .i32 b], values := vs } : Wasm.Locals).get 5 = some (.i32 b) := fun _ _ _ => rfl
  have s4 : ∀ a b v vs, ({ params := ps, locals := [.i32 a, .i32 b], values := vs } : Wasm.Locals).set? 4 (.i32 v) = some { params := ps, locals := [.i32 v, .i32 b], values := vs } := fun _ _ _ _ => rfl
  have s5 : ∀ a b v vs, ({ params := ps, locals := [.i32 a, .i32 b], values := vs } : Wasm.Locals).set? 5 (.i32 v) = some { params := ps, locals := [.i32 a, .i32 v], values := vs } := fun _ _ _ _ => rfl
  have hL0 := terminatesWith_magnitudeLimb (env := env) core memRel lRel (idx := 0) (part := .low) (tail := []) hl0
  have hR0 := terminatesWith_magnitudeLimb (env := env) core memRel rRel (idx := 0) (part := .low) (tail := []) hr0
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, differenceLowProgram]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hL0
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hR0
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons,
    Wasm.wp_sub_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hP, hR, limbLow]

theorem terminatesWith_differenceHigh
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {diffHighIdx : Nat} {diffHighFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentBigNumeric.differenceHighFunction = .ok diffHighFn)
    (hNotImport : n.imports[diffHighIdx]? = none)
    (hInstalled : n.funcs[diffHighIdx - n.imports.length]? = some diffHighFn)
    {s : MemoryState} {store : Wasm.Store host}
    {lw lf rw rf : UInt32} {lm rm : Nat} {l0 r0 : UInt64} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : MagWordRel s lf lw lm) (rRel : MagWordRel s rf rw rm)
    (hl0 : (naturalLimbs lm)[0]? = some l0) (hr0 : (naturalLimbs rm)[0]? = some r0) :
    let borrow : UInt32 := if limbLow l0 < limbLow r0 then 1 else 0
    TerminatesWith env n diffHighIdx store (.i32 rf :: .i32 rw :: .i32 lf :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 (limbHigh l0 - limbHigh r0 - borrow) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
    (instructions_differenceHigh core.magnitudeLowAt core.magnitudeHighAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
  rw [hBody]
  have hP : diffHighFn.params.length = 4 := by rw [paramsEq]; rfl
  have hL : diffHighFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hR : diffHighFn.results.length = 1 := by rw [resultsEq]; rfl
  let ps : List Value := [.i32 lw, .i32 lf, .i32 rw, .i32 rf]
  have g0 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 0 = some (.i32 lw) := fun _ _ _ _ _ _ => rfl
  have g1 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 1 = some (.i32 lf) := fun _ _ _ _ _ _ => rfl
  have g2 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 2 = some (.i32 rw) := fun _ _ _ _ _ _ => rfl
  have g3 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 3 = some (.i32 rf) := fun _ _ _ _ _ _ => rfl
  have g4 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 4 = some (.i32 a) := fun _ _ _ _ _ _ => rfl
  have g5 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 5 = some (.i32 b) := fun _ _ _ _ _ _ => rfl
  have g6 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 6 = some (.i32 c) := fun _ _ _ _ _ _ => rfl
  have g7 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 7 = some (.i32 d) := fun _ _ _ _ _ _ => rfl
  have g8 : ∀ a b c d e vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).get 8 = some (.i32 e) := fun _ _ _ _ _ _ => rfl
  have s4 : ∀ a b c d e v vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).set? 4 (.i32 v) = some { params := ps, locals := [.i32 v, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } := fun _ _ _ _ _ _ _ => rfl
  have s5 : ∀ a b c d e v vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).set? 5 (.i32 v) = some { params := ps, locals := [.i32 a, .i32 v, .i32 c, .i32 d, .i32 e], values := vs } := fun _ _ _ _ _ _ _ => rfl
  have s6 : ∀ a b c d e v vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).set? 6 (.i32 v) = some { params := ps, locals := [.i32 a, .i32 b, .i32 v, .i32 d, .i32 e], values := vs } := fun _ _ _ _ _ _ _ => rfl
  have s7 : ∀ a b c d e v vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).set? 7 (.i32 v) = some { params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 v, .i32 e], values := vs } := fun _ _ _ _ _ _ _ => rfl
  have s8 : ∀ a b c d e v vs, ({ params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 e], values := vs } : Wasm.Locals).set? 8 (.i32 v) = some { params := ps, locals := [.i32 a, .i32 b, .i32 c, .i32 d, .i32 v], values := vs } := fun _ _ _ _ _ _ _ => rfl
  have hLL := terminatesWith_magnitudeLimb (env := env) core memRel lRel (idx := 0) (part := .low) (tail := []) hl0
  have hLH := terminatesWith_magnitudeLimb (env := env) core memRel lRel (idx := 0) (part := .high) (tail := []) hl0
  have hRL := terminatesWith_magnitudeLimb (env := env) core memRel rRel (idx := 0) (part := .low) (tail := []) hr0
  have hRH := terminatesWith_magnitudeLimb (env := env) core memRel rRel (idx := 0) (part := .high) (tail := []) hr0
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, differenceHighProgram]
  simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hLL
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hLH
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hRL
  rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hRH
  rintro _ _ ⟨rfl, rfl⟩
  simp [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons,
    Wasm.wp_ltU_cons, Wasm.wp_sub_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
    Wasm.Function.numParams, hP, hR, limbLow, limbHigh]

/-! ## 4. Multi-Limb Scan Loops (`sumCarryFrom`, `differenceScanFrom`) & `integerCombine` -/

/-- Out-of-range limb read (`(naturalLimbs mag).length ≤ idx.toNat`) of `magnitudeLow`/`magnitudeHigh`
returns `0` immediately without reading memory. -/
theorem terminatesWith_magnitudeLimb_out
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {flavor word idx : UInt32} {mag : Nat}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : MagWordRel s flavor word mag)
    (hOut : (naturalLimbs mag).length ≤ idx.toNat) :
    TerminatesWith env n
      (match part with | .low => core.magnitudeLowIdx | .high => core.magnitudeHighIdx) store
      (.i32 idx :: .i32 flavor :: .i32 word :: tail)
      (fun final values => final = store ∧ values = .i32 0 :: tail) := by
  have hLenLt : (naturalLimbs mag).length < UInt32.size := rel.limbs_length_lt_u32
  have hNotLt : ¬ idx < UInt32.ofNat (naturalLimbs mag).length := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' hLenLt]; omega
  have hCommon : ∀ (fnIdx : Nat) (fn : Wasm.Function) (intIdx natIdx : Nat)
      (adapted : FirTalos.function sm (ResidentBigNumeric.magnitudeLimbSourceFunction part) = .ok fn)
      (hIntAt : FirTalos.callIndex? sm (ResidentBigNumeric.integerLimbCallTarget part) = some intIdx)
      (hNatAt : FirTalos.callIndex? sm (ResidentBigNumeric.naturalLimbCallTarget part) = some natIdx)
      (notImp : n.imports[fnIdx]? = none)
      (found : n.funcs[fnIdx - n.imports.length]? = some fn),
      TerminatesWith env n fnIdx store (.i32 idx :: .i32 flavor :: .i32 word :: tail)
        (fun final values => final = store ∧ values = .i32 0 :: tail) := by
    intro fnIdx fn intIdx natIdx adapted hIntAt hNatAt notImp found
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature adapted
    have hBody := ResidentBigNumeric.adaptedMagnitudeLimbSourceFunction_body
      adapted core.magnitudeCountAt hIntAt hNatAt
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at notImp found
    rw [hBody]
    have hP : fn.params.length = 3 := by rw [paramsEq]; cases part <;> rfl
    have hL : fn.locals.map Wasm.ValueType.zero = [.i32 0] := by rw [localsEq]; cases part <;> rfl
    have hR : fn.results.length = 1 := by rw [resultsEq]; cases part <;> rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, ResidentBigNumeric.magnitudeLimbProgram,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_call_tw (terminatesWith_magnitudeCount core memRel rel)
    rintro _ _ ⟨rfl, rfl⟩
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons, List.length_nil,
      Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_ltU_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse hNotLt, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    simp [Wasm.wp_const_cons, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
      Wasm.Function.numParams, hP, hR]
  cases part with
  | low =>
    exact hCommon core.magnitudeLowIdx core.magnitudeLowFn core.integerLowIdx core.naturalLowIdx
      core.magnitudeLowAdapted core.integerLowAt core.naturalLowAt
      core.magnitudeLowNotImport core.magnitudeLowInstalled
  | high =>
    exact hCommon core.magnitudeHighIdx core.magnitudeHighFn core.integerHighIdx core.naturalHighIdx
      core.magnitudeHighAdapted core.integerHighAt core.naturalHighAt
      core.magnitudeHighNotImport core.magnitudeHighInstalled

/-- Unified limb accessor for ANY index `idx : UInt32` (in-range or zero-padded out-of-range). -/
theorem terminatesWith_magnitudeLimb_any
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {s : MemoryState} {store : Wasm.Store host}
    {flavor word idx : UInt32} {mag : Nat}
    {part : ResidentBigNumeric.NaturalLimbPart} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem) (rel : MagWordRel s flavor word mag) :
    let u := (naturalLimbs mag)[idx.toNat]?.getD 0
    TerminatesWith env n
      (match part with | .low => core.magnitudeLowIdx | .high => core.magnitudeHighIdx) store
      (.i32 idx :: .i32 flavor :: .i32 word :: tail)
      (fun final values =>
        final = store ∧
          values = .i32 (match part with | .low => limbLow u | .high => limbHigh u) :: tail) := by
  cases hAt : (naturalLimbs mag)[idx.toNat]? with
  | some limb =>
    simpa [hAt] using terminatesWith_magnitudeLimb core memRel rel hAt
  | none =>
    have hOut : (naturalLimbs mag).length ≤ idx.toNat := List.getElem?_eq_none_iff.mp hAt
    have hZero : (match part with | .low => limbLow 0 | .high => limbHigh 0) = 0 := by
      cases part <;> decide
    simpa [hAt, hZero] using terminatesWith_magnitudeLimb_out core memRel rel hOut

/-- Zero-padded `LimbWords` list of length `count` for a natural magnitude `mag`. -/
def magLimbWords (mag count : Nat) : List ResidentNat.LimbWords :=
  (List.range count).map fun k =>
    let u := (naturalLimbs mag)[k]?.getD 0
    (limbLow u, limbHigh u)

theorem magLimbWords_length (mag count : Nat) :
    (magLimbWords mag count).length = count := by
  simp [magLimbWords]

theorem magLimbWords_getElem (mag count k : Nat) (hk : k < count) :
    (magLimbWords mag count)[k]'(by rw [magLimbWords_length]; exact hk) =
      (limbLow ((naturalLimbs mag)[k]?.getD 0), limbHigh ((naturalLimbs mag)[k]?.getD 0)) := by
  simp [magLimbWords]

theorem limbWordsListValue_append (xs ys : List ResidentNat.LimbWords) :
    ResidentNat.limbWordsListValue (xs ++ ys) =
      ResidentNat.limbWordsListValue xs + 2 ^ (64 * xs.length) * ResidentNat.limbWordsListValue ys := by
  induction xs with
  | nil => simp [ResidentNat.limbWordsListValue]
  | cons x xs ih =>
    simp only [List.cons_append, ResidentNat.limbWordsListValue, List.length_cons, ih]
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
    have hExp : 64 + 64 * xs.length = 64 * (xs.length + 1) := by omega
    rw [hExp]; omega

theorem limbWordsListValue_magLimbWords (mag count : Nat)
    (hLen : (naturalLimbs mag).length ≤ count) :
    ResidentNat.limbWordsListValue (magLimbWords mag count) = mag := by
  have hStep : ∀ k, ResidentNat.limbWordsListValue (magLimbWords mag k) =
      prefixValue (naturalLimbs mag) k := by
    intro k
    induction k with
    | zero => simp [magLimbWords, ResidentNat.limbWordsListValue, prefixValue, naturalLimbsValue]
    | succ k ih =>
      unfold magLimbWords
      rw [List.range_succ, List.map_append, List.map_singleton, limbWordsListValue_append]
      have hLenK : ((List.range k).map fun j =>
          (limbLow ((naturalLimbs mag)[j]?.getD 0), limbHigh ((naturalLimbs mag)[j]?.getD 0))).length = k := by
        simp
      rw [hLenK, show ResidentNat.limbWordsListValue
          [(limbLow ((naturalLimbs mag)[k]?.getD 0), limbHigh ((naturalLimbs mag)[k]?.getD 0))] =
          ((naturalLimbs mag)[k]?.getD 0).toNat from by
        simp only [ResidentNat.limbWordsListValue, ResidentNat.limbWordsValue,
          ResidentNat.naturalWordsValue, Nat.mul_zero, Nat.add_zero]
        have hDec := limb_toNat_decomp ((naturalLimbs mag)[k]?.getD 0)
        omega]
      change ResidentNat.limbWordsListValue (magLimbWords mag k) + _ = _
      rw [ih]
      cases hAt : (naturalLimbs mag)[k]? with
      | some u =>
        rw [prefixValue_succ hAt]
        simp only [Option.getD_some, Nat.pow_mul]
      | none =>
        have hGe : (naturalLimbs mag).length ≤ k := List.getElem?_eq_none_iff.mp hAt
        rw [prefixValue_full hGe, prefixValue_full (by omega)]; simp
  rw [hStep count, prefixValue_full hLen, naturalLimbs_value]

/-- `ResidentBigNumeric.sumCarryFromFunction` on any two `MagWordRel` operands computes
the exact carry bit out of `count = max(leftCount, rightCount)` 64-bit limbs. -/
theorem terminatesWith_sumCarryFrom_mag
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {sumCarryIdx : Nat} {sumCarryFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentBigNumeric.sumCarryFromFunction = .ok sumCarryFn)
    (hNotImport : n.imports[sumCarryIdx]? = none)
    (hInstalled : n.funcs[sumCarryIdx - n.imports.length]? = some sumCarryFn)
    {s : MemoryState} {store : Wasm.Store host}
    {lw lf rw rf count : UInt32} {lm rm : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : MagWordRel s lf lw lm) (rRel : MagWordRel s rf rw rm) :
    let carry := (ResidentNat.addLimbWords (magLimbWords lm count.toNat) (magLimbWords rm count.toNat) 0).2
    TerminatesWith env n sumCarryIdx store
      (.i32 0 :: .i32 count :: .i32 0 :: .i32 rf :: .i32 rw :: .i32 lf :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 carry :: tail) := by
  have hRun := ResidentNat.terminatesWith_sumCarryFromFunction_of_limbWords
    (env := env) (module := n) (sourceModule := sm) (store := store)
    (left := lw) (leftFlavor := lf) (right := rw) (rightFlavor := rf)
    (count := count) (initialCarry := 0) (tail := tail)
    (leftWords := magLimbWords lm count.toNat) (rightWords := magLimbWords rm count.toNat)
    hAdapted core.magnitudeLowAt core.magnitudeHighAt hNotImport hInstalled
    (magLimbWords_length lm count.toNat) (magLimbWords_length rm count.toNat)
    (fun idx hLt => by
      have h := terminatesWith_magnitudeLimb_any (env := env) core memRel lRel (idx := idx) (part := .low) (tail := [])
      simpa [magLimbWords_getElem lm count.toNat idx.toNat hLt] using h)
    (fun idx hLt => by
      have h := terminatesWith_magnitudeLimb_any (env := env) core memRel lRel (idx := idx) (part := .high) (tail := [])
      simpa [magLimbWords_getElem lm count.toNat idx.toNat hLt] using h)
    (fun idx hLt => by
      have h := terminatesWith_magnitudeLimb_any (env := env) core memRel rRel (idx := idx) (part := .low) (tail := [])
      simpa [magLimbWords_getElem rm count.toNat idx.toNat hLt] using h)
    (fun idx hLt => by
      have h := terminatesWith_magnitudeLimb_any (env := env) core memRel rRel (idx := idx) (part := .high) (tail := [])
      simpa [magLimbWords_getElem rm count.toNat idx.toNat hLt] using h)
  simpa using hRun

/-- Pure single-limb borrow-propagating subtraction matching `ResidentBigNumeric.differenceStep`. -/
def limbSubLow (lLo rLo borrow : UInt32) : UInt32 := (lLo - rLo) - borrow

def limbSubLowBorrow (lLo rLo borrow : UInt32) : UInt32 :=
  (if lLo < rLo then 1 else 0) + (if (lLo - rLo) < borrow then 1 else 0)

def limbSubHigh (lLo lHi rLo rHi borrow : UInt32) : UInt32 :=
  (lHi - rHi) - limbSubLowBorrow lLo rLo borrow

def limbSubBorrowOut (lLo lHi rLo rHi borrow : UInt32) : UInt32 :=
  (if lHi < rHi then 1 else 0) + (if (lHi - rHi) < limbSubLowBorrow lLo rLo borrow then 1 else 0)

theorem limbSub_spec (lLo lHi rLo rHi borrow : UInt32) (hB : borrow = 0 ∨ borrow = 1) :
    let lo := limbSubLow lLo rLo borrow
    let hi := limbSubHigh lLo lHi rLo rHi borrow
    let bOut := limbSubBorrowOut lLo lHi rLo rHi borrow
    ResidentNat.naturalWordsValue lo hi + ResidentNat.naturalWordsValue rLo rHi + borrow.toNat =
      ResidentNat.naturalWordsValue lLo lHi + 2 ^ 64 * bOut.toNat ∧
    (bOut = 0 ∨ bOut = 1) := by
  have hSize : UInt32.size = 2 ^ 32 := rfl
  have h1 : ∀ (a b : UInt32), (a - b).toNat + b.toNat = a.toNat + 2 ^ 32 * (if a < b then 1 else 0) := by
    intro a b
    have ha : a.toNat < 2 ^ 32 := hSize ▸ a.toFin.isLt
    have hb : b.toNat < 2 ^ 32 := hSize ▸ b.toFin.isLt
    rw [UInt32.toNat_sub]
    by_cases hlt : a < b
    · have hlt' : a.toNat < b.toNat := UInt32.lt_iff_toNat_lt.mp hlt
      rw [ifTrue hlt]; omega
    · have hge : b.toNat ≤ a.toNat := Nat.le_of_not_lt (fun h => hlt (UInt32.lt_iff_toNat_lt.mpr h))
      rw [ifFalse hlt]; omega
  have hBorrowLe : borrow.toNat ≤ 1 := by rcases hB with rfl | rfl <;> decide
  have hMidBit : limbSubLowBorrow lLo rLo borrow = 0 ∨ limbSubLowBorrow lLo rLo borrow = 1 := by
    unfold limbSubLowBorrow
    by_cases h1lt : lLo < rLo
    · have h1lt' : lLo.toNat < rLo.toNat := UInt32.lt_iff_toNat_lt.mp h1lt
      have hSubPos : 0 < (lLo - rLo).toNat := by
        have ha : lLo.toNat < 2 ^ 32 := hSize ▸ lLo.toFin.isLt
        have hb : rLo.toNat < 2 ^ 32 := hSize ▸ rLo.toFin.isLt
        rw [UInt32.toNat_sub]; omega
      have hNot2 : ¬ (lLo - rLo < borrow) := by rw [UInt32.lt_iff_toNat_lt]; omega
      simp [h1lt, hNot2]
    · simp only [ifFalse h1lt, UInt32.zero_add]
      by_cases h2lt : lLo - rLo < borrow <;> simp [h2lt]
  have hMidNat : (limbSubLowBorrow lLo rLo borrow).toNat =
      (if lLo < rLo then 1 else 0) + (if lLo - rLo < borrow then 1 else 0) := by
    unfold limbSubLowBorrow
    by_cases h1lt : lLo < rLo
    · have h1lt' : lLo.toNat < rLo.toNat := UInt32.lt_iff_toNat_lt.mp h1lt
      have hSubPos : 0 < (lLo - rLo).toNat := by
        have ha : lLo.toNat < 2 ^ 32 := hSize ▸ lLo.toFin.isLt
        have hb : rLo.toNat < 2 ^ 32 := hSize ▸ rLo.toFin.isLt
        rw [UInt32.toNat_sub]; omega
      have hNot2 : ¬ (lLo - rLo < borrow) := by rw [UInt32.lt_iff_toNat_lt]; omega
      simp [h1lt, hNot2]
    · by_cases h2lt : lLo - rLo < borrow <;> simp [h1lt, h2lt]
  have hMidLe : (limbSubLowBorrow lLo rLo borrow).toNat ≤ 1 := by
    rcases hMidBit with h | h <;> rw [h] <;> decide
  have hOutBit : limbSubBorrowOut lLo lHi rLo rHi borrow = 0 ∨ limbSubBorrowOut lLo lHi rLo rHi borrow = 1 := by
    unfold limbSubBorrowOut
    by_cases h1lt : lHi < rHi
    · have h1lt' : lHi.toNat < rHi.toNat := UInt32.lt_iff_toNat_lt.mp h1lt
      have hSubPos : 0 < (lHi - rHi).toNat := by
        have ha : lHi.toNat < 2 ^ 32 := hSize ▸ lHi.toFin.isLt
        have hb : rHi.toNat < 2 ^ 32 := hSize ▸ rHi.toFin.isLt
        rw [UInt32.toNat_sub]; omega
      have hNot2 : ¬ (lHi - rHi < limbSubLowBorrow lLo rLo borrow) := by
        rw [UInt32.lt_iff_toNat_lt]; omega
      simp [h1lt, hNot2]
    · simp only [ifFalse h1lt, UInt32.zero_add]
      by_cases h2lt : lHi - rHi < limbSubLowBorrow lLo rLo borrow <;> simp [h2lt]
  have hOutNat : (limbSubBorrowOut lLo lHi rLo rHi borrow).toNat =
      (if lHi < rHi then 1 else 0) + (if lHi - rHi < limbSubLowBorrow lLo rLo borrow then 1 else 0) := by
    unfold limbSubBorrowOut
    by_cases h1lt : lHi < rHi
    · have h1lt' : lHi.toNat < rHi.toNat := UInt32.lt_iff_toNat_lt.mp h1lt
      have hSubPos : 0 < (lHi - rHi).toNat := by
        have ha : lHi.toNat < 2 ^ 32 := hSize ▸ lHi.toFin.isLt
        have hb : rHi.toNat < 2 ^ 32 := hSize ▸ rHi.toFin.isLt
        rw [UInt32.toNat_sub]; omega
      have hNot2 : ¬ (lHi - rHi < limbSubLowBorrow lLo rLo borrow) := by
        rw [UInt32.lt_iff_toNat_lt]; omega
      simp [h1lt, hNot2]
    · by_cases h2lt : lHi - rHi < limbSubLowBorrow lLo rLo borrow <;> simp [h1lt, h2lt]
  refine ⟨?_, hOutBit⟩
  dsimp only [ResidentNat.naturalWordsValue, limbSubLow, limbSubHigh]
  have e1 := h1 lLo rLo
  have e2 := h1 (lLo - rLo) borrow
  have e3 := h1 lHi rHi
  have e4 := h1 (lHi - rHi) (limbSubLowBorrow lLo rLo borrow)
  omega

/-- Pure limb-by-limb subtraction matching `differenceScanFrom`/`writeDifferenceFrom`. -/
def subLimbWords : List ResidentNat.LimbWords → List ResidentNat.LimbWords → UInt32 →
    List ResidentNat.LimbWords × UInt32
  | [], [], borrow => ([], borrow)
  | l :: ls, r :: rs, borrow =>
      let lo := limbSubLow l.1 r.1 borrow
      let hi := limbSubHigh l.1 l.2 r.1 r.2 borrow
      let nextB := limbSubBorrowOut l.1 l.2 r.1 r.2 borrow
      let rest := subLimbWords ls rs nextB
      ((lo, hi) :: rest.1, rest.2)
  | _, _, borrow => ([], borrow)

theorem subLimbWords_length (left right : List ResidentNat.LimbWords) (borrow : UInt32)
    (hSame : left.length = right.length) :
    (subLimbWords left right borrow).1.length = left.length := by
  induction left generalizing right borrow with
  | nil => cases right <;> simp_all [subLimbWords]
  | cons l ls ih =>
    cases right with
    | nil => simp at hSame
    | cons r rs => simp [subLimbWords, ih rs _ (by simpa using hSame)]

theorem subLimbWords_spec (left right : List ResidentNat.LimbWords) (borrow : UInt32)
    (hSame : left.length = right.length) (hB : borrow = 0 ∨ borrow = 1) :
    ResidentNat.limbWordsListValue (subLimbWords left right borrow).1 +
      ResidentNat.limbWordsListValue right + borrow.toNat =
      ResidentNat.limbWordsListValue left +
        2 ^ (64 * left.length) * (subLimbWords left right borrow).2.toNat ∧
    ((subLimbWords left right borrow).2 = 0 ∨ (subLimbWords left right borrow).2 = 1) := by
  induction left generalizing right borrow with
  | nil =>
    cases right with
    | nil => simp [subLimbWords, ResidentNat.limbWordsListValue, hB]
    | cons _ _ => simp at hSame
  | cons l ls ih =>
    cases right with
    | nil => simp at hSame
    | cons r rs =>
      obtain ⟨hStep, hNextB⟩ := limbSub_spec l.1 l.2 r.1 r.2 borrow hB
      obtain ⟨hRest, hFinalB⟩ := ih rs _ (by simpa using hSame) hNextB
      refine ⟨?_, hFinalB⟩
      simp only [subLimbWords, ResidentNat.limbWordsListValue, ResidentNat.limbWordsValue, List.length_cons]
      have hPow : 2 ^ (64 * (ls.length + 1)) = 2 ^ 64 * 2 ^ (64 * ls.length) := by
        rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
      rw [hPow, Nat.mul_assoc]
      have hM : 2 ^ 64 * (ResidentNat.limbWordsListValue (subLimbWords ls rs (limbSubBorrowOut l.1 l.2 r.1 r.2 borrow)).1 +
          ResidentNat.limbWordsListValue rs + (limbSubBorrowOut l.1 l.2 r.1 r.2 borrow).toNat) =
        2 ^ 64 * (ResidentNat.limbWordsListValue ls +
          2 ^ (64 * ls.length) * (subLimbWords ls rs (limbSubBorrowOut l.1 l.2 r.1 r.2 borrow)).2.toNat) :=
        congrArg (2 ^ 64 * ·) hRest
      simp only [Nat.mul_add] at hM
      omega

/-- 1-indexed highest non-zero limb position computed by `differenceScanFrom`,
tracking the running `last` accumulator from index `idx`. -/
def scanLastNonzero (idx last : Nat) : List ResidentNat.LimbWords → Nat
  | [] => last
  | w :: ws =>
      let nextLast := if w.1 = 0 ∧ w.2 = 0 then last else idx + 1
      scanLastNonzero (idx + 1) nextLast ws

theorem scanLastNonzero_le (idx last : Nat) (ws : List ResidentNat.LimbWords) :
    scanLastNonzero idx last ws ≤ max last (idx + ws.length) := by
  induction ws generalizing idx last with
  | nil => simp [scanLastNonzero]
  | cons w ws ih =>
    simp only [scanLastNonzero, List.length_cons]
    have h := ih (idx + 1) (if w.1 = 0 ∧ w.2 = 0 then last else idx + 1)
    by_cases hw : w.1 = 0 ∧ w.2 = 0
    · simp only [hw, and_self, ↓reduceIte, Nat.max_def] at h ⊢; split at h <;> split <;> omega
    · simp only [hw, ↓reduceIte, Nat.max_def] at h ⊢; split at h <;> split <;> omega

theorem scanLastNonzero_eq_one_of_lt_pow64 {ws : List ResidentNat.LimbWords}
    (hPos : 0 < ResidentNat.limbWordsListValue ws)
    (hLt : ResidentNat.limbWordsListValue ws < 2 ^ 64) :
    scanLastNonzero 0 0 ws = 1 := by
  have h0 : (0 : UInt32).toNat = 0 := rfl
  have hAllZero : ∀ (k last : Nat) (xs : List ResidentNat.LimbWords),
      ResidentNat.limbWordsListValue xs = 0 → scanLastNonzero k last xs = last := by
    intro k last xs hz
    induction xs generalizing k last with
    | nil => rfl
    | cons x xs ih =>
      simp only [ResidentNat.limbWordsListValue, ResidentNat.limbWordsValue,
        ResidentNat.naturalWordsValue] at hz
      have h1 : x.1 = 0 := UInt32.toNat_inj.mp (by rw [h0]; omega)
      have h2 : x.2 = 0 := UInt32.toNat_inj.mp (by rw [h0]; omega)
      have hxs : ResidentNat.limbWordsListValue xs = 0 := by omega
      simp only [scanLastNonzero, h1, h2, and_self, ↓reduceIte]
      exact ih (k + 1) last hxs
  cases ws with
  | nil => simp [ResidentNat.limbWordsListValue] at hPos
  | cons w ws =>
    simp only [ResidentNat.limbWordsListValue, ResidentNat.limbWordsValue,
      ResidentNat.naturalWordsValue] at hPos hLt
    have hTailZero : ResidentNat.limbWordsListValue ws = 0 := by
      by_contra hNe
      have hGe : 1 ≤ ResidentNat.limbWordsListValue ws := Nat.pos_of_ne_zero hNe
      have : 2 ^ 64 ≤ 2 ^ 64 * ResidentNat.limbWordsListValue ws := Nat.le_mul_of_pos_right _ hGe
      omega
    have hWNe : ¬ (w.1 = 0 ∧ w.2 = 0) := by
      rintro ⟨h1, h2⟩; rw [h1, h2, hTailZero] at hPos; simp at hPos
    simp only [scanLastNonzero, ifFalse hWNe]
    exact hAllZero 1 1 ws hTailZero

theorem limbWordsListValue_lt_pow64_len (ws : List ResidentNat.LimbWords) :
    ResidentNat.limbWordsListValue ws < 2 ^ (64 * ws.length) := by
  induction ws with
  | nil => simp [ResidentNat.limbWordsListValue]
  | cons w ws ih =>
    simp only [ResidentNat.limbWordsListValue, ResidentNat.limbWordsValue,
      ResidentNat.naturalWordsValue, List.length_cons]
    have hSize : UInt32.size = 2 ^ 32 := rfl
    have h1 : w.1.toNat < 2 ^ 32 := hSize ▸ w.1.toFin.isLt
    have h2 : w.2.toNat < 2 ^ 32 := hSize ▸ w.2.toFin.isLt
    have hPow : 2 ^ (64 * (ws.length + 1)) = 2 ^ 64 * 2 ^ (64 * ws.length) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    rw [hPow]
    have : w.1.toNat + 2 ^ 32 * w.2.toNat < 2 ^ 64 := by omega
    have : 2 ^ 64 * ResidentNat.limbWordsListValue ws + 2 ^ 64 ≤ 2 ^ 64 * 2 ^ (64 * ws.length) := by
      have hS : ResidentNat.limbWordsListValue ws + 1 ≤ 2 ^ (64 * ws.length) := ih
      calc 2 ^ 64 * ResidentNat.limbWordsListValue ws + 2 ^ 64
          = 2 ^ 64 * (ResidentNat.limbWordsListValue ws + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ 64 * 2 ^ (64 * ws.length) := Nat.mul_le_mul_left _ hS
    omega

theorem subLimbWords_borrow_zero_of_ge {left right : List ResidentNat.LimbWords}
    (hSame : left.length = right.length)
    (hGe : ResidentNat.limbWordsListValue right ≤ ResidentNat.limbWordsListValue left) :
    (subLimbWords left right 0).2 = 0 ∧
    ResidentNat.limbWordsListValue (subLimbWords left right 0).1 =
      ResidentNat.limbWordsListValue left - ResidentNat.limbWordsListValue right := by
  obtain ⟨hVal, hBit⟩ := subLimbWords_spec left right 0 hSame (.inl rfl)
  have h0 : (0 : UInt32).toNat = 0 := rfl
  rw [h0, Nat.add_zero] at hVal
  have hLt := limbWordsListValue_lt_pow64_len left
  rcases hBit with hZ | hOne
  · rw [hZ] at hVal ⊢; simp at hVal; exact ⟨rfl, by omega⟩
  · rw [hOne] at hVal
    have h1 : (1 : UInt32).toNat = 1 := rfl
    rw [h1, Nat.mul_one] at hVal
    have hDiffLt := limbWordsListValue_lt_pow64_len (subLimbWords left right 0).1
    rw [subLimbWords_length left right 0 hSame] at hDiffLt
    omega

/-! ### `differenceScanFrom` execution (`terminatesWith_differenceScanFrom_of_limbWords`) -/

private def differenceStepProgram (magLowIdx magHighIdx : Nat) : Wasm.Program := [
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
  .localGet 18, .localGet 15, .add, .localSet 17]

private def differenceScanFromProgram (magLowIdx magHighIdx : Nat) : Wasm.Program := [
  .loop 0 0 <|
    [.localGet 4, .localGet 5, .eq,
      .iff 0 0
        [.localGet 6, .iff 0 0 [.unreachable] [], .localGet 7, .ret]
        []] ++
    differenceStepProgram magLowIdx magHighIdx ++ [
      .localGet 12, .const 0, .eq,
      .localGet 13, .const 0, .eq,
      .and,
      .iff 0 0
        [.localGet 7, .localSet 19]
        [.localGet 4, .const 1, .add, .localSet 19],
      .localGet 19, .localSet 7,
      .localGet 17, .localSet 6,
      .localGet 4, .const 1, .add, .localSet 4,
      .br 0]]

private theorem instructions_differenceScanFrom {sm : Fir.Wasm.Module}
    {magLowIdx magHighIdx : Nat}
    (hLo : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hHi : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx) :
    FirTalos.instructions sm ResidentBigNumeric.differenceScanFromFunction []
      ResidentBigNumeric.differenceScanFromFunction.body =
      .ok (differenceScanFromProgram magLowIdx magHighIdx) := by
  let fn := ResidentBigNumeric.differenceScanFromFunction
  let labs : FirTalos.LabelContext := [some differenceScanFromLoop]
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftFlavorParam = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightParam = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightFlavorParam = some 3 := by decide
  have h4 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) indexParam = some 4 := by decide
  have h5 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) countParam = some 5 := by decide
  have h6 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) borrowParam = some 6 := by decide
  have h7 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) lastParam = some 7 := by decide
  have h8 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftLowLocal = some 8 := by decide
  have h9 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftHighLocal = some 9 := by decide
  have h10 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightLowLocal = some 10 := by decide
  have h11 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightHighLocal = some 11 := by decide
  have h12 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) lowLocal = some 12 := by decide
  have h13 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) highLocal = some 13 := by decide
  have h15 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) carryExtraLocal = some 15 := by decide
  have h17 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) borrowLocal = some 17 := by decide
  have h18 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) borrowExtraLocal = some 18 := by decide
  have h19 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) nextLastLocal = some 19 := by decide
  have hLab : FirTalos.findLabel? labs differenceScanFromLoop = some 0 := by decide
  have hPart1 : FirTalos.instructions sm fn labs
      [.localGet indexParam, .localGet countParam, .i32Eq,
        .ifElse (trapWhenTrue [.localGet borrowParam] ++ [.localGet lastParam, .ret]) []] =
      .ok [.localGet 4, .localGet 5, .eq,
        .iff 0 0 [.localGet 6, .iff 0 0 [.unreachable] [], .localGet 7, .ret] []] := by
    simp only [trapWhenTrue, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h4, h5, h6, h7,
      Bind.bind, Except.bind, pure, Except.pure]
  have hStepA : FirTalos.instructions sm fn labs
      (loadMagnitude leftParam leftFlavorParam indexParam leftLowLocal leftHighLocal ++
       loadMagnitude rightParam rightFlavorParam indexParam rightLowLocal rightHighLocal) =
      .ok [.localGet 0, .localGet 1, .localGet 4, .call magLowIdx, .localSet 8,
        .localGet 0, .localGet 1, .localGet 4, .call magHighIdx, .localSet 9,
        .localGet 2, .localGet 3, .localGet 4, .call magLowIdx, .localSet 10,
        .localGet 2, .localGet 3, .localGet 4, .call magHighIdx, .localSet 11] := by
    simp only [loadMagnitude, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h2, h3, h4, h8, h9, h10, h11,
      hLo, hHi, Bind.bind, Except.bind, pure, Except.pure]
  have hStepB : FirTalos.instructions sm fn labs [
      .localGet leftLowLocal, .localGet rightLowLocal, .i32Sub, .localSet lowLocal,
      .localGet leftLowLocal, .localGet rightLowLocal, .i32LtU, .localSet borrowLocal,
      .localGet lowLocal, .localGet borrowParam, .i32LtU, .localSet borrowExtraLocal,
      .localGet lowLocal, .localGet borrowParam, .i32Sub, .localSet lowLocal,
      .localGet borrowLocal, .localGet borrowExtraLocal, .i32Add, .localSet borrowLocal] =
      .ok [.localGet 8, .localGet 10, .sub, .localSet 12,
        .localGet 8, .localGet 10, .ltU, .localSet 17,
        .localGet 12, .localGet 6, .ltU, .localSet 18,
        .localGet 12, .localGet 6, .sub, .localSet 12,
        .localGet 17, .localGet 18, .add, .localSet 17] := by
    simp only [FirTalos.instructions, FirTalos.instruction, h6, h8, h10, h12, h17, h18,
      Bind.bind, Except.bind, pure, Except.pure]
  have hStepC : FirTalos.instructions sm fn labs [
      .localGet leftHighLocal, .localGet rightHighLocal, .i32Sub, .localSet highLocal,
      .localGet leftHighLocal, .localGet rightHighLocal, .i32LtU, .localSet borrowExtraLocal,
      .localGet highLocal, .localGet borrowLocal, .i32LtU, .localSet carryExtraLocal,
      .localGet highLocal, .localGet borrowLocal, .i32Sub, .localSet highLocal,
      .localGet borrowExtraLocal, .localGet carryExtraLocal, .i32Add, .localSet borrowLocal] =
      .ok [.localGet 9, .localGet 11, .sub, .localSet 13,
        .localGet 9, .localGet 11, .ltU, .localSet 18,
        .localGet 13, .localGet 17, .ltU, .localSet 15,
        .localGet 13, .localGet 17, .sub, .localSet 13,
        .localGet 18, .localGet 15, .add, .localSet 17] := by
    simp only [FirTalos.instructions, FirTalos.instruction, h9, h11, h13, h15, h17, h18,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPart2 : FirTalos.instructions sm fn labs differenceStep =
      .ok (differenceStepProgram magLowIdx magHighIdx) := by
    have hJoin := FirTalos.Linking.instructions_append_ok
      (FirTalos.Linking.instructions_append_ok hStepA hStepB) hStepC
    simpa [differenceStep, differenceStepProgram, List.append_assoc] using hJoin
  have hPart3 : FirTalos.instructions sm fn labs
      [.localGet lowLocal, .i32Const .uint32 0, .i32Eq,
        .localGet highLocal, .i32Const .uint32 0, .i32Eq, .i32And,
        .ifElse [.localGet lastParam, .localSet nextLastLocal]
          [.localGet indexParam, .i32Const .uint32 1, .i32Add, .localSet nextLastLocal],
        .localGet nextLastLocal, .localSet lastParam,
        .localGet borrowLocal, .localSet borrowParam,
        .localGet indexParam, .i32Const .uint32 1, .i32Add, .localSet indexParam,
        .br differenceScanFromLoop] =
      .ok [.localGet 12, .const 0, .eq, .localGet 13, .const 0, .eq, .and,
        .iff 0 0 [.localGet 7, .localSet 19] [.localGet 4, .const 1, .add, .localSet 19],
        .localGet 19, .localSet 7, .localGet 17, .localSet 6,
        .localGet 4, .const 1, .add, .localSet 4, .br 0] := by
    simp only [FirTalos.instructions, FirTalos.instruction, h4, h6, h7, h12, h13, h17, h19, hLab,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBodyLoop := FirTalos.Linking.instructions_append_ok
    (FirTalos.Linking.instructions_append_ok hPart1 hPart2) hPart3
  have hBodyEq : fn.body = [.loop differenceScanFromLoop (
      [.localGet indexParam, .localGet countParam, .i32Eq,
        .ifElse (trapWhenTrue [.localGet borrowParam] ++ [.localGet lastParam, .ret]) []] ++
      differenceStep ++
      [.localGet lowLocal, .i32Const .uint32 0, .i32Eq,
        .localGet highLocal, .i32Const .uint32 0, .i32Eq, .i32And,
        .ifElse [.localGet lastParam, .localSet nextLastLocal]
          [.localGet indexParam, .i32Const .uint32 1, .i32Add, .localSet nextLastLocal],
        .localGet nextLastLocal, .localSet lastParam,
        .localGet borrowLocal, .localSet borrowParam,
        .localGet indexParam, .i32Const .uint32 1, .i32Add, .localSet indexParam,
        .br differenceScanFromLoop])] := rfl
  show FirTalos.instructions sm fn [] fn.body = .ok (differenceScanFromProgram magLowIdx magHighIdx)
  rw [hBodyEq]
  simp only [labs] at hBodyLoop
  simp only [differenceScanFromProgram, FirTalos.instructions, FirTalos.instruction,
    hBodyLoop, Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_differenceScanFrom_mag
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : CompareCoreInstalled sm n) {diffScanIdx : Nat} {diffScanFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentBigNumeric.differenceScanFromFunction = .ok diffScanFn)
    (hNotImport : n.imports[diffScanIdx]? = none)
    (hInstalled : n.funcs[diffScanIdx - n.imports.length]? = some diffScanFn)
    {s : MemoryState} {store : Wasm.Store host}
    {lw lf rw rf count : UInt32} {lm rm : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : MagWordRel s lf lw lm) (rRel : MagWordRel s rf rw rm)
    (hCountLeft : (naturalLimbs lm).length ≤ count.toNat)
    (hCountRight : (naturalLimbs rm).length ≤ count.toNat)
    (hGe : rm ≤ lm) :
    let resLast := scanLastNonzero 0 0
      (subLimbWords (magLimbWords lm count.toNat) (magLimbWords rm count.toNat) 0).1
    TerminatesWith env n diffScanIdx store
      (.i32 0 :: .i32 0 :: .i32 count :: .i32 0 :: .i32 rf :: .i32 rw :: .i32 lf :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 (UInt32.ofNat resLast) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
    (instructions_differenceScanFrom core.magnitudeLowAt core.magnitudeHighAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
  rw [hBody]
  have hP : diffScanFn.params.length = 8 := by rw [paramsEq]; rfl
  have hL : diffScanFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hR : diffScanFn.results.length = 1 := by rw [resultsEq]; rfl
  set lws := magLimbWords lm count.toNat
  set rws := magLimbWords rm count.toNat
  have hLVal : ResidentNat.limbWordsListValue lws = lm := limbWordsListValue_magLimbWords lm count.toNat hCountLeft
  have hRVal : ResidentNat.limbWordsListValue rws = rm := limbWordsListValue_magLimbWords rm count.toNat hCountRight
  have hFinalZero := (subLimbWords_borrow_zero_of_ge
    ((magLimbWords_length lm count.toNat).trans (magLimbWords_length rm count.toNat).symm)
    (by rw [hLVal, hRVal]; exact hGe)).1
  set expected := scanLastNonzero 0 0 (subLimbWords lws rws 0).1
  let Inv : Wasm.AssertionF host := fun st loc =>
    st = store ∧ ∃ (idx borrow last : UInt32) (a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 : UInt32),
      loc = { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 idx, .i32 count, .i32 borrow, .i32 last],
              locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13,
                .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19],
              values := [] } ∧
      idx.toNat ≤ count.toNat ∧
      (borrow = 0 ∨ borrow = 1) ∧
      (subLimbWords (lws.drop idx.toNat) (rws.drop idx.toNat) borrow).2 = 0 ∧
      scanLastNonzero idx.toNat last.toNat
        (subLimbWords (lws.drop idx.toNat) (rws.drop idx.toNat) borrow).1 = expected
  let μ : Wasm.Store host → Wasm.Locals → Nat := fun _ loc =>
    match loc.params[4]? with
    | some (Value.i32 idx) => count.toNat - idx.toNat
    | _ => 0
  have g0 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 0 = some (.i32 lw) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g1 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 1 = some (.i32 lf) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g2 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 2 = some (.i32 rw) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g3 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 3 = some (.i32 rf) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g4 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 4 = some (.i32 p4) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g5 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 5 = some (.i32 count) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g6 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 6 = some (.i32 p6) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g7 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 7 = some (.i32 p7) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g8 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 8 = some (.i32 a8) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g9 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 9 = some (.i32 a9) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g10 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 10 = some (.i32 a10) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g11 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 11 = some (.i32 a11) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g12 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 12 = some (.i32 a12) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g13 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 13 = some (.i32 a13) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g15 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 15 = some (.i32 a15) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g17 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 17 = some (.i32 a17) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g18 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 18 = some (.i32 a18) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g19 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).get 19 = some (.i32 a19) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s4 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 4 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 v, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s6 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 6 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 v, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s7 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 7 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 v], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s8 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 8 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 v, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s9 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 9 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 v, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s10 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 10 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 v, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s11 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 11 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 v, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s12 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 12 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 v, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s13 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 13 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 v, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s15 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 15 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 v, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s17 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 17 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 v, .i32 a18, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s18 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 18 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 v, .i32 a19], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s19 : ∀ p4 p6 p7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 v vs, ({ params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19], values := vs } : Wasm.Locals).set? 19 (.i32 v) = some { params := [.i32 lw, .i32 lf, .i32 rw, .i32 rf, .i32 p4, .i32 count, .i32 p6, .i32 p7], locals := [.i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 v], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, differenceScanFromProgram]
  apply Wasm.wp_loop_cons (Inv := Inv) (μ := μ)
  · exact ⟨rfl, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, rfl, Nat.zero_le _, .inl rfl,
      by simpa using hFinalZero, by simp [expected]⟩
  · rintro _ _ ⟨rfl, idx, borrow, last, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      rfl, hLe, hB, hBZ, hExp⟩
    simp only [List.cons_append, differenceStepProgram, Wasm.wp_localGet_cons, g4, g5,
      Wasm.wp_eq_cons]
    by_cases hEq : idx = count
    · subst hEq
      have hDropL : lws.drop idx.toNat = [] := List.drop_eq_nil_of_le (by rw [magLimbWords_length])
      have hDropR : rws.drop idx.toNat = [] := List.drop_eq_nil_of_le (by rw [magLimbWords_length])
      simp only [hDropL, hDropR, subLimbWords] at hBZ hExp
      subst hBZ
      simp only [scanLastNonzero] at hExp
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [Wasm.wp_localGet_cons, g6]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
      simp [Wasm.wp_nil, Wasm.wp_localGet_cons, Wasm.wp_ret_cons,
        FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR,
        ← hExp, UInt32.ofNat_toNat]
    · have hIdxLt : idx.toNat < count.toNat := Nat.lt_of_le_of_ne hLe (fun h => hEq (UInt32.toNat_inj.mp h))
      have hDropL : lws.drop idx.toNat =
          (lws[idx.toNat]'(by rw [magLimbWords_length]; omega)) :: lws.drop (idx.toNat + 1) :=
        List.drop_eq_getElem_cons (by rw [magLimbWords_length]; omega)
      have hDropR : rws.drop idx.toNat =
          (rws[idx.toNat]'(by rw [magLimbWords_length]; omega)) :: rws.drop (idx.toNat + 1) :=
        List.drop_eq_getElem_cons (by rw [magLimbWords_length]; omega)
      set lu := (naturalLimbs lm)[idx.toNat]?.getD 0
      set ru := (naturalLimbs rm)[idx.toNat]?.getD 0
      have hLGet : lws[idx.toNat]'(by rw [magLimbWords_length]; omega) = (limbLow lu, limbHigh lu) :=
        magLimbWords_getElem lm count.toNat idx.toNat hIdxLt
      have hRGet : rws[idx.toNat]'(by rw [magLimbWords_length]; omega) = (limbLow ru, limbHigh ru) :=
        magLimbWords_getElem rm count.toNat idx.toNat hIdxLt
      set lo := limbSubLow (limbLow lu) (limbLow ru) borrow
      set hi := limbSubHigh (limbLow lu) (limbHigh lu) (limbLow ru) (limbHigh ru) borrow
      set nextB := limbSubBorrowOut (limbLow lu) (limbHigh lu) (limbLow ru) (limbHigh ru) borrow
      have hNextBBit : nextB = 0 ∨ nextB = 1 := (limbSub_spec _ _ _ _ borrow hB).2
      have hBZ' : (subLimbWords (lws.drop (idx.toNat + 1)) (rws.drop (idx.toNat + 1)) nextB).2 = 0 := by
        rw [hDropL, hDropR, hLGet, hRGet] at hBZ
        simpa [subLimbWords, lo, hi, nextB] using hBZ
      have hSize : UInt32.size = 2 ^ 32 := rfl
      have hNextIdxNat : (1 + idx).toNat = idx.toNat + 1 := by
        have hc : count.toNat < 2 ^ 32 := hSize ▸ count.toFin.isLt
        rw [UInt32.toNat_add]; have h1 : (1 : UInt32).toNat = 1 := rfl; omega
      set nextLast : UInt32 := if lo = 0 ∧ hi = 0 then last else 1 + idx
      have hNextLastEq : nextLast.toNat = if lo = 0 ∧ hi = 0 then last.toNat else idx.toNat + 1 := by
        by_cases hz : lo = 0 ∧ hi = 0 <;> simp [nextLast, hz, hNextIdxNat]
      have hExp' : scanLastNonzero (1 + idx).toNat nextLast.toNat
          (subLimbWords (lws.drop (1 + idx).toNat) (rws.drop (1 + idx).toNat) nextB).1 = expected := by
        rw [hDropL, hDropR, hLGet, hRGet] at hExp
        rw [hNextIdxNat, hNextLastEq]
        simpa [subLimbWords, scanLastNonzero, lo, hi, nextB] using hExp
      have hLL := terminatesWith_magnitudeLimb_any (env := env) core memRel lRel (idx := idx) (part := .low) (tail := [])
      have hLH := terminatesWith_magnitudeLimb_any (env := env) core memRel lRel (idx := idx) (part := .high) (tail := [])
      have hRL := terminatesWith_magnitudeLimb_any (env := env) core memRel rRel (idx := idx) (part := .low) (tail := [])
      have hRH := terminatesWith_magnitudeLimb_any (env := env) core memRel rRel (idx := idx) (part := .high) (tail := [])
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse hEq, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_nil, Wasm.wp_localGet_cons, g0, g1, g4]
      apply Wasm.wp_call_tw hLL; rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, s8, Wasm.wp_localGet_cons, g0, g1, g4]
      apply Wasm.wp_call_tw hLH; rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, s9, Wasm.wp_localGet_cons, g2, g3, g4]
      apply Wasm.wp_call_tw hRL; rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, s10, Wasm.wp_localGet_cons, g2, g3, g4]
      apply Wasm.wp_call_tw hRH; rintro _ _ ⟨rfl, rfl⟩
      have hMidComm : (if limbLow lu - limbLow ru < borrow then (1 : UInt32) else 0) +
          (if limbLow lu < limbLow ru then 1 else 0) =
          limbSubLowBorrow (limbLow lu) (limbLow ru) borrow := by
        unfold limbSubLowBorrow; exact UInt32.add_comm _ _
      have hOutComm : (if limbHigh lu - limbHigh ru < limbSubLowBorrow (limbLow lu) (limbLow ru) borrow then (1 : UInt32) else 0) +
          (if limbHigh lu < limbHigh ru then 1 else 0) = nextB := by
        unfold nextB limbSubBorrowOut; exact UInt32.add_comm _ _
      have hLoFold : limbLow lu - limbLow ru - borrow = lo := rfl
      have hHiFold : limbHigh lu - limbHigh ru - limbSubLowBorrow (limbLow lu) (limbLow ru) borrow = hi := rfl
      dsimp only [lu, ru] at hMidComm hOutComm hLoFold hHiFold
      simp only [List.nil_append, Wasm.wp_localSet_cons, s11, s12, s13, s15, s17, s18,
        Wasm.wp_localGet_cons, g6, g8, g9, g10, g11, g12, g13, g15, g17, g18,
        Wasm.wp_sub_cons, Wasm.wp_ltU_cons, Wasm.wp_add_cons, hMidComm, hOutComm,
        hLoFold, hHiFold, Wasm.wp_const_cons, Wasm.wp_eq_cons, Wasm.wp_and_cons]
      have hCond : ((if hi = 0 then (1 : UInt32) else 0) &&& (if lo = 0 then 1 else 0)) ≠ 0 ↔
          lo = 0 ∧ hi = 0 := by
        by_cases h1 : hi = 0 <;> by_cases h2 : lo = 0 <;> simp [h1, h2]
      apply Wasm.wp_iff_cons rfl
      by_cases hz : lo = 0 ∧ hi = 0
      · rw [ifTrue (hCond.mpr hz)]
        simp only [Wasm.wp_localGet_cons, g4, g7, g17, g19, Wasm.wp_localSet_cons, s4, s6, s7, s19,
          Wasm.wp_nil, Wasm.wp_const_cons, Wasm.wp_add_cons, Wasm.wp_br_cons]
        have hNL : nextLast = last := by simp [nextLast, hz]
        refine ⟨⟨rfl, 1 + idx, nextB, nextLast, _, _, _, _, _, _, _, _, _, _, _, _,
          by rw [hNL]; rfl, by omega, hNextBBit, by rwa [hNextIdxNat], hExp'⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero]; omega
      · rw [ifFalse (mt hCond.mp hz)]
        simp only [Wasm.wp_localGet_cons, g4, g17, g19, Wasm.wp_const_cons, Wasm.wp_add_cons,
          Wasm.wp_localSet_cons, s4, s6, s7, s19, Wasm.wp_nil, Wasm.wp_br_cons]
        have hNL : nextLast = 1 + idx := by simp [nextLast, hz]
        refine ⟨⟨rfl, 1 + idx, nextB, nextLast, _, _, _, _, _, _, _, _, _, _, _, _,
          by rw [hNL]; rfl, by omega, hNextBBit, by rwa [hNextIdxNat], hExp'⟩, ?_⟩
        simp only [μ, List.getElem?_cons_succ, List.getElem?_cons_zero]; omega

private theorem naturalLimbs_eq_singleton_of_lt_pow64 {v : Nat} (hLt : v < 2 ^ 64) :
    naturalLimbs v = [UInt64.ofNat v] := by
  rw [naturalLimbs]
  exact dite_eq_left (by simpa [UInt64.size] using hLt)

private theorem naturalLimbs_length_pos (v : Nat) : 0 < (naturalLimbs v).length := by
  rw [naturalLimbs]; split <;> simp

private theorem naturalLimbs_length_mono {a b : Nat} (h : a ≤ b) :
    (naturalLimbs a).length ≤ (naturalLimbs b).length := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : a < UInt64.size
    · rw [naturalLimbs_eq_singleton_of_lt_pow64 (by simpa [UInt64.size] using ha)]
      exact naturalLimbs_length_pos b
    · have hb : ¬ b < UInt64.size := by omega
      have hA : naturalLimbs a = UInt64.ofNat (a % UInt64.size) :: naturalLimbs (a / UInt64.size) := by
        rw [naturalLimbs]; exact dite_eq_right ha
      have hB : naturalLimbs b = UInt64.ofNat (b % UInt64.size) :: naturalLimbs (b / UInt64.size) := by
        rw [naturalLimbs]; exact dite_eq_right hb
      rw [hA, hB, List.length_cons, List.length_cons]
      have hDivLt : a / UInt64.size < a := Nat.div_lt_self (by unfold UInt64.size at ha; omega) (by decide)
      have hDivLe : a / UInt64.size ≤ b / UInt64.size := Nat.div_le_div_right h
      exact Nat.succ_le_succ (ih (a / UInt64.size) hDivLt hDivLe)

private theorem naturalLimbs_length_one_of_lt_pow64 {v : Nat} (hLt : v < 2 ^ 64) :
    (naturalLimbs v).length = 1 := by
  rw [naturalLimbs_eq_singleton_of_lt_pow64 hLt]; rfl

private theorem naturalLimbs_get0_of_lt_pow64 {v : Nat} (hLt : v < 2 ^ 64) :
    (naturalLimbs v)[0]? = some (UInt64.ofNat v) := by
  rw [naturalLimbs_eq_singleton_of_lt_pow64 hLt]; rfl

/-! ### `IntCombineCoreInstalled` & `integerCombine` (all `|res| < 2^64` cases, immediate & 1-limb) -/

/-- Installed non-allocating + small-make helpers required by `integerCombine`,
`Int.add`, `Int.sub`, `Int.neg`, `Int.ofNat`, `Int.natAbs`, and `Int.negSucc`. -/
structure IntCombineCoreInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) where
  decCore : IntDecisionCoreInstalled sm n
  smallMake : SmallMakeInstalled sm n
  diffLowIdx : Nat
  diffLowFn : Wasm.Function
  diffLowAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceLowName) = some diffLowIdx
  diffLowAdapted : FirTalos.function sm ResidentBigNumeric.differenceLowFunction = .ok diffLowFn
  diffLowNotImport : n.imports[diffLowIdx]? = none
  diffLowFound : n.funcs[diffLowIdx - n.imports.length]? = some diffLowFn
  diffHighIdx : Nat
  diffHighFn : Wasm.Function
  diffHighAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceHighName) = some diffHighIdx
  diffHighAdapted : FirTalos.function sm ResidentBigNumeric.differenceHighFunction = .ok diffHighFn
  diffHighNotImport : n.imports[diffHighIdx]? = none
  diffHighFound : n.funcs[diffHighIdx - n.imports.length]? = some diffHighFn
  sumCarryIdx : Nat
  sumCarryFn : Wasm.Function
  sumCarryAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.sumCarryFromName) = some sumCarryIdx
  sumCarryAdapted : FirTalos.function sm ResidentBigNumeric.sumCarryFromFunction = .ok sumCarryFn
  sumCarryNotImport : n.imports[sumCarryIdx]? = none
  sumCarryFound : n.funcs[sumCarryIdx - n.imports.length]? = some sumCarryFn
  diffScanIdx : Nat
  diffScanFn : Wasm.Function
  diffScanAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.differenceScanFromName) = some diffScanIdx
  diffScanAdapted : FirTalos.function sm ResidentBigNumeric.differenceScanFromFunction = .ok diffScanFn
  diffScanNotImport : n.imports[diffScanIdx]? = none
  diffScanFound : n.funcs[diffScanIdx - n.imports.length]? = some diffScanFn
  allocateIdx : Nat
  allocateAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocateIdx
  writeSumFromIdx : Nat
  writeSumFromAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeSumFromName) = some writeSumFromIdx
  writeDiffFromIdx : Nat
  writeDiffFromAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeDifferenceFromName) = some writeDiffFromIdx

/-- Exact mathematical value of `differenceLow`/`differenceHigh` on any two magnitudes
whose difference satisfies `0 < lm - rm < 2 ^ 64` (even when `lm` and `rm` themselves
are arbitrary multi-limb numbers!). -/
theorem difference_limb0_exact {lm rm : Nat} {l0 r0 : UInt64}
    (hl0 : (naturalLimbs lm)[0]? = some l0) (hr0 : (naturalLimbs rm)[0]? = some r0)
    (hGe : rm ≤ lm) (hLt : lm - rm < 2 ^ 64) :
    let lo := limbLow l0 - limbLow r0
    let hi := limbHigh l0 - limbHigh r0 - (if limbLow l0 < limbLow r0 then 1 else 0)
    lo = limbLow (UInt64.ofNat (lm - rm)) ∧
    hi = limbHigh (UInt64.ofNat (lm - rm)) := by
  have hMod : ∀ (m : Nat) (u : UInt64), (naturalLimbs m)[0]? = some u →
      u.toNat = m % 2 ^ 64 := by
    intro m u hu
    have hVal := naturalLimbs_value m
    cases hL : naturalLimbs m with
    | nil => simp [hL] at hu
    | cons w ws =>
      rw [hL] at hu hVal
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      simp only [naturalLimbsValue] at hVal
      have hWlt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
      have hMul : UInt64.size = 2 ^ 64 := rfl
      rw [hMul] at hVal
      omega
  have hlMod := hMod lm l0 hl0
  have hrMod := hMod rm r0 hr0
  obtain ⟨hSpec, hBit⟩ := limbSub_spec (limbLow l0) (limbHigh l0) (limbLow r0) (limbHigh r0) 0 (.inl rfl)
  have hLoEq : limbSubLow (limbLow l0) (limbLow r0) 0 = limbLow l0 - limbLow r0 := by
    simp [limbSubLow]
  have hBorrowEq : limbSubLowBorrow (limbLow l0) (limbLow r0) 0 =
      if limbLow l0 < limbLow r0 then 1 else 0 := by
    unfold limbSubLowBorrow
    have hNotLt : ¬ (limbLow l0 - limbLow r0 < 0) := by
      rw [UInt32.lt_iff_toNat_lt]; simp
    simp [hNotLt]
  have hHiEq : limbSubHigh (limbLow l0) (limbHigh l0) (limbLow r0) (limbHigh r0) 0 =
      limbHigh l0 - limbHigh r0 - (if limbLow l0 < limbLow r0 then 1 else 0) := by
    simp [limbSubHigh, hBorrowEq]
  rw [hLoEq, hHiEq] at hSpec
  have h0 : (0 : UInt32).toNat = 0 := rfl
  rw [h0, Nat.add_zero] at hSpec
  have hLDec := limb_toNat_decomp l0
  have hRDec := limb_toNat_decomp r0
  dsimp only [ResidentNat.naturalWordsValue] at hSpec
  set lo := limbLow l0 - limbLow r0
  set hi := limbHigh l0 - limbHigh r0 - (if limbLow l0 < limbLow r0 then 1 else 0)
  have hSize : UInt32.size = 2 ^ 32 := rfl
  have hLoLt : lo.toNat < 2 ^ 32 := hSize ▸ lo.toFin.isLt
  have hHiLt : hi.toNat < 2 ^ 32 := hSize ▸ hi.toFin.isLt
  have hEqVal : lo.toNat + 2 ^ 32 * hi.toNat = lm - rm := by
    rcases hBit with hb | hb <;> rw [hb] at hSpec
    · have : (0 : UInt32).toNat = 0 := rfl; rw [this] at hSpec; omega
    · have : (1 : UInt32).toNat = 1 := rfl; rw [this] at hSpec; omega
  have hU64 : (UInt64.ofNat (lm - rm)).toNat = lm - rm :=
    UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hLt)
  have hResDec := limb_toNat_decomp (UInt64.ofNat (lm - rm))
  rw [hU64] at hResDec
  have hResLoLt : (limbLow (UInt64.ofNat (lm - rm))).toNat < 2 ^ 32 :=
    hSize ▸ (limbLow (UInt64.ofNat (lm - rm))).toFin.isLt
  have hResHiLt : (limbHigh (UInt64.ofNat (lm - rm))).toNat < 2 ^ 32 :=
    hSize ▸ (limbHigh (UInt64.ofNat (lm - rm))).toFin.isLt
  exact ⟨UInt32.toNat_inj.mp (by omega), UInt32.toNat_inj.mp (by omega)⟩

/-- Pure sign/magnitude decomposition of `x + y` (for `invert = 0`) and `x - y` (for `invert = 1`)
matching `ResidentBigNumeric.integerCombineFunction`. -/
theorem integerCombine_sign_cases (x y : Int) (invert : UInt32) (hInv : invert = 0 ∨ invert = 1) :
    let res : Int := if invert = 0 then x + y else x - y
    let ls := integerSign x
    let rs0 := integerSign y
    let rs := if invert = 0 then rs0 else 1 - rs0
    (ls = rs →
      integerMagnitude res = integerMagnitude x + integerMagnitude y ∧
      integerSign res = (if integerMagnitude res = 0 then 0 else ls)) ∧
    (ls ≠ rs →
      (integerMagnitude x = integerMagnitude y → res = 0) ∧
      (integerMagnitude x < integerMagnitude y →
        integerMagnitude res = integerMagnitude y - integerMagnitude x ∧
        integerSign res = rs) ∧
      (integerMagnitude y < integerMagnitude x →
        integerMagnitude res = integerMagnitude x - integerMagnitude y ∧
        integerSign res = ls)) := by
  dsimp only
  have hMagEq : ∀ z : Int, integerMagnitude z = z.natAbs := fun z => by
    cases z <;> rfl
  have hSgnCases : ∀ z : Int, (z < 0 ∧ integerSign z = 1 ∧ z = -(z.natAbs : Int)) ∨
      (0 ≤ z ∧ integerSign z = 0 ∧ z = (z.natAbs : Int)) := by
    intro z
    cases z with
    | ofNat n =>
      right; refine ⟨by rw [Int.ofNat_eq_natCast]; omega, rfl, by simp [Int.ofNat_eq_natCast]⟩
    | negSucc n =>
      left
      have hAbs : (Int.negSucc n).natAbs = n + 1 := rfl
      refine ⟨by omega, rfl, ?_⟩
      rw [hAbs, Int.negSucc_eq]; omega
  have hSgnOfNeg : ∀ z : Int, z < 0 → integerSign z = 1 := by
    intro z hz; cases z with | ofNat n => rw [Int.ofNat_eq_natCast] at hz; omega | negSucc _ => rfl
  have hSgnOfNonneg : ∀ z : Int, 0 ≤ z → integerSign z = 0 := by
    intro z hz; cases z with | ofNat _ => rfl | negSucc _ => omega
  have hAbsOfNeg : ∀ z : Int, z < 0 → (z.natAbs : Int) = -z := by
    intro z hz; omega
  have hAbsOfNonneg : ∀ z : Int, 0 ≤ z → (z.natAbs : Int) = z := by
    intro z hz; omega
  simp only [hMagEq]
  rcases hSgnCases x with ⟨hxNeg, hls, hxEq⟩ | ⟨hxNonneg, hls, hxEq⟩ <;>
  rcases hSgnCases y with ⟨hyNeg, hrs0, hyEq⟩ | ⟨hyNonneg, hrs0, hyEq⟩ <;>
  rcases hInv with rfl | rfl <;>
  simp only [hls, hrs0, ↓reduceIte, show (1 : UInt32) ≠ 0 by decide,
    show (1 : UInt32) - 0 = 1 by decide, show (1 : UInt32) - 1 = 0 by decide,
    show (0 : UInt32) ≠ 1 by decide]
  · -- x < 0, y < 0, invert = 0 (x + y): ls = 1, rs = 1
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hNeg : x + y < 0 := by omega
    have hA := hAbsOfNeg (x + y) hNeg
    refine ⟨by omega, ?_⟩
    rw [hSgnOfNeg (x + y) hNeg, ifFalse (by omega)]
  · -- x < 0, y < 0, invert = 1 (x - y): ls = 1, rs = 0
    refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun hM => by omega, fun hLt => ?_, fun hGt => ?_⟩⟩
    · have hNN : 0 ≤ x - y := by omega
      exact ⟨by have := hAbsOfNonneg (x - y) hNN; omega, hSgnOfNonneg (x - y) hNN⟩
    · have hNeg : x - y < 0 := by omega
      exact ⟨by have := hAbsOfNeg (x - y) hNeg; omega, hSgnOfNeg (x - y) hNeg⟩
  · -- x < 0, y ≥ 0, invert = 0 (x + y): ls = 1, rs = 0
    refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun hM => by omega, fun hLt => ?_, fun hGt => ?_⟩⟩
    · have hNN : 0 ≤ x + y := by omega
      exact ⟨by have := hAbsOfNonneg (x + y) hNN; omega, hSgnOfNonneg (x + y) hNN⟩
    · have hNeg : x + y < 0 := by omega
      exact ⟨by have := hAbsOfNeg (x + y) hNeg; omega, hSgnOfNeg (x + y) hNeg⟩
  · -- x < 0, y ≥ 0, invert = 1 (x - y): ls = 1, rs = 1
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hNeg : x - y < 0 := by omega
    have hA := hAbsOfNeg (x - y) hNeg
    refine ⟨by omega, ?_⟩
    rw [hSgnOfNeg (x - y) hNeg, ifFalse (by omega)]
  · -- x ≥ 0, y < 0, invert = 0 (x + y): ls = 0, rs = 1
    refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun hM => by omega, fun hLt => ?_, fun hGt => ?_⟩⟩
    · have hNeg : x + y < 0 := by omega
      exact ⟨by have := hAbsOfNeg (x + y) hNeg; omega, hSgnOfNeg (x + y) hNeg⟩
    · have hNN : 0 ≤ x + y := by omega
      exact ⟨by have := hAbsOfNonneg (x + y) hNN; omega, hSgnOfNonneg (x + y) hNN⟩
  · -- x ≥ 0, y < 0, invert = 1 (x - y): ls = 0, rs = 0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hNN : 0 ≤ x - y := by omega
    have hA := hAbsOfNonneg (x - y) hNN
    refine ⟨by omega, ?_⟩
    rw [hSgnOfNonneg (x - y) hNN]; split <;> rfl
  · -- x ≥ 0, y ≥ 0, invert = 0 (x + y): ls = 0, rs = 0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hNN : 0 ≤ x + y := by omega
    have hA := hAbsOfNonneg (x + y) hNN
    refine ⟨by omega, ?_⟩
    rw [hSgnOfNonneg (x + y) hNN]; split <;> rfl
  · -- x ≥ 0, y ≥ 0, invert = 1 (x - y): ls = 0, rs = 1
    refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun hM => by omega, fun hLt => ?_, fun hGt => ?_⟩⟩
    · have hNeg : x - y < 0 := by omega
      exact ⟨by have := hAbsOfNeg (x - y) hNeg; omega, hSgnOfNeg (x - y) hNeg⟩
    · have hNN : 0 ≤ x - y := by omega
      exact ⟨by have := hAbsOfNonneg (x - y) hNN; omega, hSgnOfNonneg (x - y) hNN⟩

private def integerCombineFinishSumProg (magLowIdx magHighIdx sumCarryIdx intSumIdx allocIdx writeSumIdx : Nat) :
    Wasm.Program := [
  .localGet 5, .localGet 6, .ltU,
  .iff 0 0 [.localGet 6, .localSet 7] [.localGet 5, .localSet 7],
  .localGet 0, .localGet 3, .localGet 1, .localGet 4, .const 0, .localGet 7, .const 0,
  .call sumCarryIdx, .localSet 16,
  .localGet 7, .localGet 16, .add, .localSet 8,
  .localGet 8, .const 1, .eq,
  .iff 0 0
    [.localGet 0, .localGet 3, .const 0, .call magLowIdx, .localSet 9,
     .localGet 0, .localGet 3, .const 0, .call magHighIdx, .localSet 10,
     .localGet 1, .localGet 4, .const 0, .call magLowIdx, .localSet 11,
     .localGet 1, .localGet 4, .const 0, .call magHighIdx, .localSet 12,
     .localGet 15, .localGet 9, .localGet 10, .localGet 11, .localGet 12,
     .call intSumIdx, .ret]
    [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .localGet 15, .localGet 8,
     .call allocIdx, .localSet 20,
     .localGet 0, .localGet 3, .localGet 1, .localGet 4, .localGet 20, .const 0, .localGet 7, .const 0,
     .call writeSumIdx, .localSet 17,
     .localGet 17, .localGet 16, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet 16, .iff 0 0
       [.localGet 7, .localGet 7, .add, .localSet 18,
        .localGet 18, .localGet 18, .add, .localSet 18,
        .localGet 18, .localGet 18, .add, .localSet 18,
        .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 1, .store32 0,
        .localGet 7, .localGet 7, .add, .localSet 18,
        .localGet 18, .localGet 18, .add, .localSet 18,
        .localGet 18, .localGet 18, .add, .localSet 18,
        .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 0, .store32 4] [],
     .localGet 20, .ret]]

private def integerCombineFinishDiffProg (diffScanIdx diffLowIdx diffHighIdx makeIntIdx allocIdx writeDiffIdx : Nat) :
    Wasm.Program := [
  .localGet 21, .localGet 3, .localGet 22, .localGet 4, .const 0, .localGet 7, .const 0, .const 0,
  .call diffScanIdx, .localSet 8,
  .localGet 8, .const 1, .eq,
  .iff 0 0
    [.localGet 15,
     .localGet 21, .localGet 3, .localGet 22, .localGet 4, .call diffLowIdx,
     .localGet 21, .localGet 3, .localGet 22, .localGet 4, .call diffHighIdx,
     .call makeIntIdx, .ret]
    [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .localGet 15, .localGet 8,
     .call allocIdx, .localSet 20,
     .localGet 21, .localGet 3, .localGet 22, .localGet 4, .localGet 20, .const 0, .localGet 7, .localGet 8, .const 0,
     .call writeDiffIdx,
     .localGet 20, .ret]]

private def integerCombineProgram (valIntIdx intCountIdx intSignIdx cmpIdx
    magLowIdx magHighIdx sumCarryIdx intSumIdx diffScanIdx diffLowIdx diffHighIdx makeIntIdx
    allocIdx writeSumIdx writeDiffIdx : Nat) : Wasm.Program := [
  .const 1, .localSet 3,
  .const 1, .localSet 4,
  .localGet 0, .call valIntIdx,
  .localGet 1, .call valIntIdx,
  .localGet 0, .call intCountIdx, .localSet 5,
  .localGet 1, .call intCountIdx, .localSet 6,
  .localGet 0, .call intSignIdx, .localSet 13,
  .localGet 1, .call intSignIdx, .localSet 14,
  .localGet 2, .iff 0 0 [.const 1, .localGet 14, .sub, .localSet 14] [],
  .localGet 13, .localGet 14, .eq,
  .iff 0 0
    ([.localGet 13, .localSet 15] ++
      integerCombineFinishSumProg magLowIdx magHighIdx sumCarryIdx intSumIdx allocIdx writeSumIdx)
    ([.localGet 0, .const 1, .localGet 1, .const 1, .call cmpIdx, .localSet 19,
      .localGet 19, .const 0, .eq,
      .iff 0 0
        [.const 0, .const 0, .const 0, .call makeIntIdx, .ret]
        ([.localGet 19, .const 1, .eq,
          .iff 0 0
            [.localGet 1, .localSet 21, .localGet 0, .localSet 22, .localGet 14, .localSet 15, .localGet 6, .localSet 7]
            [.localGet 0, .localSet 21, .localGet 1, .localSet 22, .localGet 13, .localSet 15, .localGet 5, .localSet 7]] ++
          integerCombineFinishDiffProg diffScanIdx diffLowIdx diffHighIdx makeIntIdx allocIdx writeDiffIdx)])]

private theorem instructions_integerCombine {sm : Fir.Wasm.Module} {n : Wasm.Module}
    (core : IntCombineCoreInstalled sm n) :
    FirTalos.instructions sm ResidentBigNumeric.integerCombineFunction []
      ResidentBigNumeric.integerCombineFunction.body =
      .ok (integerCombineProgram
        core.decCore.validateIntegerIdx core.decCore.integerCountIdx core.decCore.integerSignIdx
        core.decCore.compareIdx core.decCore.magnitudeLowIdx core.decCore.magnitudeHighIdx
        core.sumCarryIdx core.smallMake.integerSumIdx core.diffScanIdx core.diffLowIdx core.diffHighIdx
        core.smallMake.makeIntegerIdx core.allocateIdx core.writeSumFromIdx core.writeDiffFromIdx) := by
  let fn := ResidentBigNumeric.integerCombineFunction
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) invertParam = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftFlavorParam = some 3 := by decide
  have h4 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightFlavorParam = some 4 := by decide
  have h5 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftCountLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightCountLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) countLocal = some 7 := by decide
  have h8 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) resultCountLocal = some 8 := by decide
  have h9 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftLowLocal = some 9 := by decide
  have h10 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftHighLocal = some 10 := by decide
  have h11 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightLowLocal = some 11 := by decide
  have h12 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightHighLocal = some 12 := by decide
  have h13 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftSignLocal = some 13 := by decide
  have h14 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightSignLocal = some 14 := by decide
  have h15 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) resultSignLocal = some 15 := by decide
  have h16 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) carryLocal = some 16 := by decide
  have h17 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) carryExtraLocal = some 17 := by decide
  have h18 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) scaledLocal = some 18 := by decide
  have h19 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) compareLocal = some 19 := by decide
  have h20 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rawLocal = some 20 := by decide
  have h21 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) minuendLocal = some 21 := by decide
  have h22 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) subtrahendLocal = some 22 := by decide
  have hStore0 : FirTalos.instructions sm fn [none, none, none]
      (storeConstantLimbPart rawLocal countLocal scaledLocal 1 0) =
      .ok [.localGet 7, .localGet 7, .add, .localSet 18,
           .localGet 18, .localGet 18, .add, .localSet 18,
           .localGet 18, .localGet 18, .add, .localSet 18,
           .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 1, .store32 0] := by
    simp only [storeConstantLimbPart, limbAddress, scale8, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h7, h18, h20,
      show u32 0 = 0 from rfl, Bind.bind, Except.bind, pure, Except.pure]
  have hStore4 : FirTalos.instructions sm fn [none, none, none]
      (storeConstantLimbPart rawLocal countLocal scaledLocal 0 4) =
      .ok [.localGet 7, .localGet 7, .add, .localSet 18,
           .localGet 18, .localGet 18, .add, .localSet 18,
           .localGet 18, .localGet 18, .add, .localSet 18,
           .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 0, .store32 4] := by
    simp only [storeConstantLimbPart, limbAddress, scale8, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h7, h18, h20,
      show u32 4 = 4 from rfl, Bind.bind, Except.bind, pure, Except.pure]
  have hStoreBoth := FirTalos.Linking.instructions_append_ok hStore0 hStore4
  have hWriteSum : FirTalos.instructions sm fn [none, none]
      ([.i32Const .uint32 ObjectKind.integer.code,
        .i32Const .uint32 integerSignMagnitudeMarker,
        .localGet resultSignLocal,
        .localGet resultCountLocal,
        .call (.declaration ResidentBigNumeric.allocateName)] ++ [.localSet rawLocal] ++
        writeSum rawLocal ++ [.localGet rawLocal, .ret]) =
      .ok [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .localGet 15, .localGet 8,
           .call core.allocateIdx, .localSet 20,
           .localGet 0, .localGet 3, .localGet 1, .localGet 4, .localGet 20, .const 0, .localGet 7, .const 0,
           .call core.writeSumFromIdx, .localSet 17,
           .localGet 17, .localGet 16, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
           .localGet 16, .iff 0 0
             [.localGet 7, .localGet 7, .add, .localSet 18,
              .localGet 18, .localGet 18, .add, .localSet 18,
              .localGet 18, .localGet 18, .add, .localSet 18,
              .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 1, .store32 0,
              .localGet 7, .localGet 7, .add, .localSet 18,
              .localGet 18, .localGet 18, .add, .localSet 18,
              .localGet 18, .localGet 18, .add, .localSet 18,
              .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 0, .store32 4] [],
           .localGet 20, .ret] := by
    have hPre : FirTalos.instructions sm fn [none, none]
        [.i32Const .uint32 ObjectKind.integer.code,
         .i32Const .uint32 integerSignMagnitudeMarker,
         .localGet resultSignLocal, .localGet resultCountLocal,
         .call (.declaration ResidentBigNumeric.allocateName), .localSet rawLocal] =
        .ok [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .localGet 15, .localGet 8,
             .call core.allocateIdx, .localSet 20] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h8, h15, h20, core.allocateAt,
        Bind.bind, Except.bind, pure, Except.pure]
    have hMid : FirTalos.instructions sm fn [none, none] (writeSum rawLocal) =
        .ok [.localGet 0, .localGet 3, .localGet 1, .localGet 4, .localGet 20, .const 0, .localGet 7, .const 0,
             .call core.writeSumFromIdx, .localSet 17,
             .localGet 17, .localGet 16, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
             .localGet 16, .iff 0 0
               [.localGet 7, .localGet 7, .add, .localSet 18,
                .localGet 18, .localGet 18, .add, .localSet 18,
                .localGet 18, .localGet 18, .add, .localSet 18,
                .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 1, .store32 0,
                .localGet 7, .localGet 7, .add, .localSet 18,
                .localGet 18, .localGet 18, .add, .localSet 18,
                .localGet 18, .localGet 18, .add, .localSet 18,
                .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 0, .store32 4] []] := by
      have hMidA : FirTalos.instructions sm fn [none, none]
          [.localGet leftParam, .localGet leftFlavorParam, .localGet rightParam, .localGet rightFlavorParam,
           .localGet rawLocal, .i32Const .uint32 0, .localGet countLocal, .i32Const .uint32 0,
           .call (.declaration ResidentBigNumeric.writeSumFromName), .localSet carryExtraLocal] =
          .ok [.localGet 0, .localGet 3, .localGet 1, .localGet 4, .localGet 20, .const 0, .localGet 7, .const 0,
               .call core.writeSumFromIdx, .localSet 17] := by
        simp only [FirTalos.instructions, FirTalos.instruction, h0, h1, h3, h4, h7, h17, h20,
          core.writeSumFromAt, Bind.bind, Except.bind, pure, Except.pure]
      have hMidB : FirTalos.instructions sm fn [none, none]
          (trapUnlessTrue [.localGet carryExtraLocal, .localGet carryLocal, .i32Eq]) =
          .ok [.localGet 17, .localGet 16, .eq, .const 0, .eq, .iff 0 0 [.unreachable] []] := by
        simp only [trapUnlessTrue, trapWhenTrue, equalsConst, List.cons_append, List.nil_append,
          FirTalos.instructions, FirTalos.instruction, h16, h17,
          Bind.bind, Except.bind, pure, Except.pure]
      have hMidC : FirTalos.instructions sm fn [none, none]
          [.localGet carryLocal,
           .ifElse (storeConstantLimbPart rawLocal countLocal scaledLocal 1 0 ++
             storeConstantLimbPart rawLocal countLocal scaledLocal 0 4) []] =
          .ok [.localGet 16, .iff 0 0
                [.localGet 7, .localGet 7, .add, .localSet 18,
                 .localGet 18, .localGet 18, .add, .localSet 18,
                 .localGet 18, .localGet 18, .add, .localSet 18,
                 .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 1, .store32 0,
                 .localGet 7, .localGet 7, .add, .localSet 18,
                 .localGet 18, .localGet 18, .add, .localSet 18,
                 .localGet 18, .localGet 18, .add, .localSet 18,
                 .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 0, .store32 4] []] := by
        have hEmpty : FirTalos.instructions sm fn [none, none, none] [] = .ok [] := by
          simp [FirTalos.instructions, pure, Except.pure]
        simp only [FirTalos.instructions, FirTalos.instruction, h16, hStoreBoth, hEmpty,
          List.cons_append, List.nil_append, Bind.bind, Except.bind, pure, Except.pure]
      have hM := FirTalos.Linking.instructions_append_ok
        (FirTalos.Linking.instructions_append_ok hMidA hMidB) hMidC
      simpa [writeSum, List.append_assoc] using hM
    have hEnd : FirTalos.instructions sm fn [none, none] [.localGet rawLocal, .ret] =
        .ok [.localGet 20, .ret] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h20, Bind.bind, Except.bind, pure, Except.pure]
    have hJoin := FirTalos.Linking.instructions_append_ok
      (FirTalos.Linking.instructions_append_ok hPre hMid) hEnd
    simpa [List.append_assoc] using hJoin
  have hOneSum : FirTalos.instructions sm fn [none, none]
      (callOneLimbIntegerSum resultSignLocal ++ [.ret]) =
      .ok [.localGet 0, .localGet 3, .const 0, .call core.decCore.magnitudeLowIdx, .localSet 9,
           .localGet 0, .localGet 3, .const 0, .call core.decCore.magnitudeHighIdx, .localSet 10,
           .localGet 1, .localGet 4, .const 0, .call core.decCore.magnitudeLowIdx, .localSet 11,
           .localGet 1, .localGet 4, .const 0, .call core.decCore.magnitudeHighIdx, .localSet 12,
           .localGet 15, .localGet 9, .localGet 10, .localGet 11, .localGet 12,
           .call core.smallMake.integerSumIdx, .ret] := by
    simp only [callOneLimbIntegerSum, loadFirstMagnitude, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h3, h4, h9, h10, h11, h12, h15,
      core.decCore.magnitudeLowAt, core.decCore.magnitudeHighAt, core.smallMake.integerSumAt,
      Bind.bind, Except.bind, pure, Except.pure]
  have hFinishSum : FirTalos.instructions sm fn [none] finishIntegerSum =
      .ok (integerCombineFinishSumProg core.decCore.magnitudeLowIdx core.decCore.magnitudeHighIdx
        core.sumCarryIdx core.smallMake.integerSumIdx core.allocateIdx core.writeSumFromIdx) := by
    have hPre : FirTalos.instructions sm fn [none] (maxCounts ++ callSumCarry) =
        .ok [.localGet 5, .localGet 6, .ltU,
             .iff 0 0 [.localGet 6, .localSet 7] [.localGet 5, .localSet 7],
             .localGet 0, .localGet 3, .localGet 1, .localGet 4, .const 0, .localGet 7, .const 0,
             .call core.sumCarryIdx, .localSet 16,
             .localGet 7, .localGet 16, .add, .localSet 8] := by
      simp only [maxCounts, callSumCarry, List.cons_append, List.nil_append,
        FirTalos.instructions, FirTalos.instruction, h0, h1, h3, h4, h5, h6, h7, h8, h16,
        core.sumCarryAt, Bind.bind, Except.bind, pure, Except.pure]
    have hPost : FirTalos.instructions sm fn [none] [
        .localGet resultCountLocal, .i32Const .uint32 1, .i32Eq,
        .ifElse (callOneLimbIntegerSum resultSignLocal ++ [.ret])
          ([.i32Const .uint32 ObjectKind.integer.code,
            .i32Const .uint32 integerSignMagnitudeMarker,
            .localGet resultSignLocal,
            .localGet resultCountLocal,
            .call (.declaration ResidentBigNumeric.allocateName)] ++ [.localSet rawLocal] ++
            writeSum rawLocal ++ [.localGet rawLocal, .ret])] =
        .ok [.localGet 8, .const 1, .eq,
             .iff 0 0
               [.localGet 0, .localGet 3, .const 0, .call core.decCore.magnitudeLowIdx, .localSet 9,
                .localGet 0, .localGet 3, .const 0, .call core.decCore.magnitudeHighIdx, .localSet 10,
                .localGet 1, .localGet 4, .const 0, .call core.decCore.magnitudeLowIdx, .localSet 11,
                .localGet 1, .localGet 4, .const 0, .call core.decCore.magnitudeHighIdx, .localSet 12,
                .localGet 15, .localGet 9, .localGet 10, .localGet 11, .localGet 12,
                .call core.smallMake.integerSumIdx, .ret]
               [.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .localGet 15, .localGet 8,
                .call core.allocateIdx, .localSet 20,
                .localGet 0, .localGet 3, .localGet 1, .localGet 4, .localGet 20, .const 0, .localGet 7, .const 0,
                .call core.writeSumFromIdx, .localSet 17,
                .localGet 17, .localGet 16, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
                .localGet 16, .iff 0 0
                  [.localGet 7, .localGet 7, .add, .localSet 18,
                   .localGet 18, .localGet 18, .add, .localSet 18,
                   .localGet 18, .localGet 18, .add, .localSet 18,
                   .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 1, .store32 0,
                   .localGet 7, .localGet 7, .add, .localSet 18,
                   .localGet 18, .localGet 18, .add, .localSet 18,
                   .localGet 18, .localGet 18, .add, .localSet 18,
                   .localGet 20, .const (u32 headerBytes), .add, .localGet 18, .add, .const 0, .store32 4] [],
                .localGet 20, .ret]] := by
      simp only [FirTalos.instructions, FirTalos.instruction, h8, hOneSum, hWriteSum,
        Bind.bind, Except.bind, pure, Except.pure]
    have hJoin := FirTalos.Linking.instructions_append_ok hPre hPost
    have hDef : finishIntegerSum = (maxCounts ++ callSumCarry) ++ [
        .localGet resultCountLocal, .i32Const .uint32 1, .i32Eq,
        .ifElse (callOneLimbIntegerSum resultSignLocal ++ [.ret])
          ([.i32Const .uint32 ObjectKind.integer.code,
            .i32Const .uint32 integerSignMagnitudeMarker,
            .localGet resultSignLocal,
            .localGet resultCountLocal,
            .call (.declaration ResidentBigNumeric.allocateName)] ++ [.localSet rawLocal] ++
            writeSum rawLocal ++ [.localGet rawLocal, .ret])] := rfl
    rw [hDef]
    simpa [integerCombineFinishSumProg, List.append_assoc] using hJoin
  have hFinishDiff : FirTalos.instructions sm fn [none, none] finishIntegerDifference =
      .ok (integerCombineFinishDiffProg core.diffScanIdx core.diffLowIdx core.diffHighIdx
        core.smallMake.makeIntegerIdx core.allocateIdx core.writeDiffFromIdx) := by
    have hDef : finishIntegerDifference =
        scanDifference minuendLocal leftFlavorParam subtrahendLocal rightFlavorParam countLocal ++ [
          .localGet resultCountLocal, .i32Const .uint32 1, .i32Eq,
          .ifElse
            ([.localGet resultSignLocal] ++
              callDifferencePart ResidentBigNumeric.differenceLowName minuendLocal leftFlavorParam subtrahendLocal rightFlavorParam ++
              callDifferencePart ResidentBigNumeric.differenceHighName minuendLocal leftFlavorParam subtrahendLocal rightFlavorParam ++
              [.call (.declaration ResidentNumeric.makeIntegerName), .ret])
            ([.i32Const .uint32 ObjectKind.integer.code,
              .i32Const .uint32 integerSignMagnitudeMarker,
              .localGet resultSignLocal,
              .localGet resultCountLocal,
              .call (.declaration ResidentBigNumeric.allocateName)] ++ [.localSet rawLocal] ++
              writeDifference minuendLocal leftFlavorParam subtrahendLocal rightFlavorParam rawLocal countLocal resultCountLocal ++
              [.localGet rawLocal, .ret])] := rfl
    rw [hDef]
    simp only [scanDifference, callDifferencePart, writeDifference, integerCombineFinishDiffProg,
      List.cons_append, List.nil_append, FirTalos.instructions, FirTalos.instruction,
      h3, h4, h7, h8, h15, h20, h21, h22,
      core.diffScanAt, core.diffLowAt, core.diffHighAt, core.smallMake.makeIntegerAt,
      core.allocateAt, core.writeDiffFromAt, Bind.bind, Except.bind, pure, Except.pure]
  have hOppElse : FirTalos.instructions sm fn [none, none]
      ([.localGet compareLocal, .i32Const .uint32 1, .i32Eq,
        .ifElse
          [.localGet rightParam, .localSet minuendLocal, .localGet leftParam, .localSet subtrahendLocal,
           .localGet rightSignLocal, .localSet resultSignLocal, .localGet rightCountLocal, .localSet countLocal]
          [.localGet leftParam, .localSet minuendLocal, .localGet rightParam, .localSet subtrahendLocal,
           .localGet leftSignLocal, .localSet resultSignLocal, .localGet leftCountLocal, .localSet countLocal]] ++
        finishIntegerDifference) =
      .ok ([.localGet 19, .const 1, .eq,
        .iff 0 0
          [.localGet 1, .localSet 21, .localGet 0, .localSet 22, .localGet 14, .localSet 15, .localGet 6, .localSet 7]
          [.localGet 0, .localSet 21, .localGet 1, .localSet 22, .localGet 13, .localSet 15, .localGet 5, .localSet 7]] ++
        integerCombineFinishDiffProg core.diffScanIdx core.diffLowIdx core.diffHighIdx
          core.smallMake.makeIntegerIdx core.allocateIdx core.writeDiffFromIdx) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hFinishDiff
    simp only [FirTalos.instructions, FirTalos.instruction,
      h0, h1, h5, h6, h7, h13, h14, h15, h19, h21, h22,
      Bind.bind, Except.bind, pure, Except.pure]
  have hOpp : FirTalos.instructions sm fn [none] finishIntegerOppositeSigns =
      .ok [.localGet 0, .const 1, .localGet 1, .const 1, .call core.decCore.compareIdx, .localSet 19,
           .localGet 19, .const 0, .eq,
           .iff 0 0 [.const 0, .const 0, .const 0, .call core.smallMake.makeIntegerIdx, .ret]
             ([.localGet 19, .const 1, .eq,
               .iff 0 0
                 [.localGet 1, .localSet 21, .localGet 0, .localSet 22, .localGet 14, .localSet 15, .localGet 6, .localSet 7]
                 [.localGet 0, .localSet 21, .localGet 1, .localSet 22, .localGet 13, .localSet 15, .localGet 5, .localSet 7]] ++
               integerCombineFinishDiffProg core.diffScanIdx core.diffLowIdx core.diffHighIdx
                 core.smallMake.makeIntegerIdx core.allocateIdx core.writeDiffFromIdx)] := by
    simp only [finishIntegerOppositeSigns, FirTalos.instructions, FirTalos.instruction,
      h0, h1, h19, core.decCore.compareAt, core.smallMake.makeIntegerAt, hOppElse,
      Bind.bind, Except.bind, pure, Except.pure]
  have hThen : FirTalos.instructions sm fn [none]
      ([.localGet leftSignLocal, .localSet resultSignLocal] ++ finishIntegerSum) =
      .ok ([.localGet 13, .localSet 15] ++
        integerCombineFinishSumProg core.decCore.magnitudeLowIdx core.decCore.magnitudeHighIdx
          core.sumCarryIdx core.smallMake.integerSumIdx core.allocateIdx core.writeSumFromIdx) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hFinishSum
    simp only [FirTalos.instructions, FirTalos.instruction, h13, h15,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBodyEq : fn.body = [
      .i32Const .uint32 1, .localSet leftFlavorParam,
      .i32Const .uint32 1, .localSet rightFlavorParam,
      .localGet leftParam, .call (.declaration ResidentBigNumeric.validateIntegerName),
      .localGet rightParam, .call (.declaration ResidentBigNumeric.validateIntegerName),
      .localGet leftParam, .call (.declaration ResidentBigNumeric.integerCountName), .localSet leftCountLocal,
      .localGet rightParam, .call (.declaration ResidentBigNumeric.integerCountName), .localSet rightCountLocal,
      .localGet leftParam, .call (.declaration ResidentBigNumeric.integerSignName), .localSet leftSignLocal,
      .localGet rightParam, .call (.declaration ResidentBigNumeric.integerSignName), .localSet rightSignLocal,
      .localGet invertParam,
      .ifElse [.i32Const .uint32 1, .localGet rightSignLocal, .i32Sub, .localSet rightSignLocal] [],
      .localGet leftSignLocal, .localGet rightSignLocal, .i32Eq,
      .ifElse ([.localGet leftSignLocal, .localSet resultSignLocal] ++ finishIntegerSum)
        finishIntegerOppositeSigns] := rfl
  show FirTalos.instructions sm fn [] fn.body = _
  rw [hBodyEq]
  simp only [integerCombineProgram, FirTalos.instructions, FirTalos.instruction,
    h0, h1, h2, h3, h4, h5, h6, h13, h14,
    core.decCore.validateIntegerAt, core.decCore.integerCountAt, core.decCore.integerSignAt,
    hThen, hOpp, Bind.bind, Except.bind, pure, Except.pure]

/-- Unified single-limb execution theorem for `ResidentBigNumeric.integerCombineFunction`:
for ANY canonical `Int` operands `(x, y)` (immediate OR arbitrary multi-limb heap!) and
`invert ∈ {0, 1}`, whenever `integerMagnitude res < 2 ^ 64` (covering ALL small immediate
results AND ALL 1-limb heap results, including arbitrary multi-limb cancellation!),
`integerCombine` reduces directly to a single `makeInteger` call on `(integerSign res, lo, hi)`. -/
theorem terminatesWith_integerCombine_oneLimb
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n) {combIdx : Nat} {combFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hNotImport : n.imports[combIdx]? = none)
    (hInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    {s : MemoryState} {store resultStore : Wasm.Store host}
    {lw rw invert resWord : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hInv : invert = 0 ∨ invert = 1)
    (hResLt : integerMagnitude (if invert = 0 then x + y else x - y) < 2 ^ 64)
    (hMake :
      let res := if invert = 0 then x + y else x - y
      let mag64 := UInt64.ofNat (integerMagnitude res)
      TerminatesWith env n core.smallMake.makeIntegerIdx store
        [.i32 (limbHigh mag64), .i32 (limbLow mag64), .i32 (integerSign res)]
        (fun final values => final = resultStore ∧ values = [.i32 resWord])) :
    TerminatesWith env n combIdx store (.i32 invert :: .i32 rw :: .i32 lw :: tail)
      (fun final values => final = resultStore ∧ values = .i32 resWord :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
    (instructions_integerCombine core)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
  rw [hBody]
  have hP : combFn.params.length = 3 := by rw [paramsEq]; rfl
  have hL : combFn.locals.map Wasm.ValueType.zero = List.replicate 20 (.i32 0) := by
    rw [localsEq]; rfl
  have hR : combFn.results.length = 1 := by rw [resultsEq]; rfl
  set res : Int := if invert = 0 then x + y else x - y
  set ls := integerSign x
  set rs0 := integerSign y
  set rs := if invert = 0 then rs0 else 1 - rs0
  have hValL := terminatesWith_validateInteger (env := env) core.decCore memRel lRel (tail := [])
  have hValR := terminatesWith_validateInteger (env := env) core.decCore memRel rRel (tail := [])
  have hCntL := terminatesWith_integerCount (env := env) core.decCore.toCompareCoreInstalled memRel lRel (tail := [])
  have hCntR := terminatesWith_integerCount (env := env) core.decCore.toCompareCoreInstalled memRel rRel (tail := [])
  have hSgnL := terminatesWith_integerSign (env := env) core.decCore memRel lRel (tail := [])
  have hSgnR := terminatesWith_integerSign (env := env) core.decCore memRel rRel (tail := [])
  set lc : UInt32 := UInt32.ofNat (naturalLimbs (integerMagnitude x)).length
  set rc : UInt32 := UInt32.ofNat (naturalLimbs (integerMagnitude y)).length
  have hSignCases := integerCombine_sign_cases x y invert hInv
  have hMagL : MagWordRel s 1 lw (integerMagnitude x) := MagWordRel.ofInt lRel
  have hMagR : MagWordRel s 1 rw (integerMagnitude y) := MagWordRel.ofInt rRel
  have g0 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 0 = some (.i32 lw) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g1 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 1 = some (.i32 rw) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g2 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 2 = some (.i32 invert) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g3 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 3 = some (.i32 a3) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g4 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 4 = some (.i32 a4) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g5 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 5 = some (.i32 a5) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g6 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 6 = some (.i32 a6) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g7 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 7 = some (.i32 a7) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g8 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 8 = some (.i32 a8) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g9 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 9 = some (.i32 a9) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g10 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 10 = some (.i32 a10) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g11 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 11 = some (.i32 a11) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g12 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 12 = some (.i32 a12) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g13 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 13 = some (.i32 a13) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g14 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 14 = some (.i32 a14) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g15 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 15 = some (.i32 a15) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g19 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 19 = some (.i32 a19) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g20 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 20 = some (.i32 a20) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g21 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 21 = some (.i32 a21) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have g22 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).get 22 = some (.i32 a22) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s3 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 3 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 v, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s4 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 4 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 v, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s5 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 5 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 v, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s6 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 6 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 v, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s7 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 7 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 v, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s8 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 8 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 v, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s9 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 9 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 v, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s10 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 10 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 v, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s11 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 11 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 v, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s12 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 12 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 v, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s13 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 13 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 v, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s14 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 14 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 v, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s15 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 15 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 v, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s19 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 19 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 v, .i32 a20, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s20 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 20 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 v, .i32 a21, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s21 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 21 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 v, .i32 a22], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have s22 : ∀ a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 v vs, ({ params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 a22], values := vs } : Wasm.Locals).set? 22 (.i32 v) = some { params := [.i32 lw, .i32 rw, .i32 invert], locals := [.i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9, .i32 a10, .i32 a11, .i32 a12, .i32 a13, .i32 a14, .i32 a15, .i32 a16, .i32 a17, .i32 a18, .i32 a19, .i32 a20, .i32 a21, .i32 v], values := vs } := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL, List.replicate,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, integerCombineProgram]
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, s3, s4, Wasm.wp_localGet_cons, g0]
  apply Wasm.wp_call_tw hValL; rintro st1 _ ⟨hSt1, rfl⟩; rw [hSt1]
  simp only [Wasm.wp_localGet_cons, g1]
  apply Wasm.wp_call_tw hValR; rintro st2 _ ⟨hSt2, rfl⟩; rw [hSt2]
  simp only [Wasm.wp_localGet_cons, g0]
  apply Wasm.wp_call_tw hCntL; rintro st3 _ ⟨hSt3, rfl⟩; rw [hSt3]
  simp only [Wasm.wp_localSet_cons, s5, Wasm.wp_localGet_cons, g1]
  apply Wasm.wp_call_tw hCntR; rintro st4 _ ⟨hSt4, rfl⟩; rw [hSt4]
  simp only [Wasm.wp_localSet_cons, s6, Wasm.wp_localGet_cons, g0]
  apply Wasm.wp_call_tw hSgnL; rintro st5 _ ⟨hSt5, rfl⟩; rw [hSt5]
  simp only [Wasm.wp_localSet_cons, s13, Wasm.wp_localGet_cons, g1]
  apply Wasm.wp_call_tw hSgnR; rintro st6 _ ⟨hSt6, rfl⟩; rw [hSt6]
  simp only [Wasm.wp_localSet_cons, s14, Wasm.wp_localGet_cons, g2]
  have hAfterInvert :
      Wasm.wp n (.localGet 13 :: .localGet 14 :: .eq ::
        .iff 0 0
          ([.localGet 13, .localSet 15] ++
            integerCombineFinishSumProg core.decCore.magnitudeLowIdx core.decCore.magnitudeHighIdx
              core.sumCarryIdx core.smallMake.integerSumIdx core.allocateIdx core.writeSumFromIdx)
          ([.localGet 0, .const 1, .localGet 1, .const 1, .call core.decCore.compareIdx, .localSet 19,
            .localGet 19, .const 0, .eq,
            .iff 0 0 [.const 0, .const 0, .const 0, .call core.smallMake.makeIntegerIdx, .ret]
              ([.localGet 19, .const 1, .eq,
                .iff 0 0
                  [.localGet 1, .localSet 21, .localGet 0, .localSet 22, .localGet 14, .localSet 15, .localGet 6, .localSet 7]
                  [.localGet 0, .localSet 21, .localGet 1, .localSet 22, .localGet 13, .localSet 15, .localGet 5, .localSet 7]] ++
                integerCombineFinishDiffProg core.diffScanIdx core.diffLowIdx core.diffHighIdx
                  core.smallMake.makeIntegerIdx core.allocateIdx core.writeDiffFromIdx)]) ::
        FirTalos.functionTerminal sm ResidentBigNumeric.integerCombineFunction)
        (FirTalos.Correctness.FunctionBodyPost combFn (.i32 invert :: .i32 rw :: .i32 lw :: tail)
          (fun final values => final = resultStore ∧ values = .i32 resWord :: tail))
        store ({ params := [.i32 lw, .i32 rw, .i32 invert],
                 locals := [.i32 1, .i32 1, .i32 lc, .i32 rc, .i32 0, .i32 0, .i32 0, .i32 0,
                   .i32 0, .i32 0, .i32 ls, .i32 rs, .i32 0, .i32 0, .i32 0, .i32 0,
                   .i32 0, .i32 0, .i32 0, .i32 0],
                 values := [] } : Wasm.Locals) env := by
    simp only [Wasm.wp_localGet_cons, g13, g14, Wasm.wp_eq_cons]
    by_cases hSame : ls = rs
    · obtain ⟨hMagSum, hSgnSum⟩ := hSignCases.1 hSame
      change integerMagnitude res = integerMagnitude x + integerMagnitude y at hMagSum
      change integerSign res = (if integerMagnitude res = 0 then 0 else ls) at hSgnSum
      have hXlt : integerMagnitude x < 2 ^ 64 := by omega
      have hYlt : integerMagnitude y < 2 ^ 64 := by omega
      have hL1 : (naturalLimbs (integerMagnitude x)).length = 1 :=
        naturalLimbs_length_one_of_lt_pow64 hXlt
      have hR1 : (naturalLimbs (integerMagnitude y)).length = 1 :=
        naturalLimbs_length_one_of_lt_pow64 hYlt
      have hLc1 : lc = 1 := by simp [lc, hL1]
      have hRc1 : rc = 1 := by simp [rc, hR1]
      have hResSgnEq : integerSign res = ls := by
        rw [hSgnSum]
        by_cases hZ : integerMagnitude res = 0
        · rw [ifTrue hZ]
          have hXZ : integerMagnitude x = 0 := by omega
          have hX0 : x = 0 := by
            cases x with | ofNat n => simp [integerMagnitude] at hXZ; subst hXZ; rfl | negSucc n => simp [integerMagnitude] at hXZ
          simp [ls, hX0, integerSign]
        · rw [ifFalse hZ]
      apply Wasm.wp_iff_cons rfl
      rw [ifTrue hSame, ifTrue (by decide : (1 : UInt32) ≠ 0)]
      simp only [List.cons_append, List.nil_append, integerCombineFinishSumProg, hLc1, hRc1,
        Wasm.wp_localGet_cons, g13, g5, g6, Wasm.wp_localSet_cons, s15, Wasm.wp_ltU_cons]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse (by decide : ¬((1 : UInt32) < 1)), ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, g5, g0, g3, g1, g4, g7, Wasm.wp_localSet_cons, s7,
        Wasm.wp_nil, Wasm.wp_const_cons]
      have hSumCarry := terminatesWith_sumCarryFrom_mag (env := env) core.decCore.toCompareCoreInstalled
        core.sumCarryAdapted core.sumCarryNotImport core.sumCarryFound
        memRel hMagL hMagR (count := 1) (tail := [])
      have hCarryZero : (ResidentNat.addLimbWords (magLimbWords (integerMagnitude x) 1)
          (magLimbWords (integerMagnitude y) 1) 0).2 = 0 := by
        have hSpec := ResidentNat.addLimbWords_spec
          (magLimbWords (integerMagnitude x) 1) (magLimbWords (integerMagnitude y) 1) 0
          (by simp [magLimbWords_length]) (.inl rfl)
        have hLV := limbWordsListValue_magLimbWords (integerMagnitude x) 1 (by rw [hL1])
        have hRV := limbWordsListValue_magLimbWords (integerMagnitude y) 1 (by rw [hR1])
        rw [hLV, hRV, magLimbWords_length] at hSpec
        have h0 : (0 : UInt32).toNat = 0 := rfl
        rw [h0, Nat.add_zero] at hSpec
        rcases hSpec.2 with hZ | hOne
        · exact hZ
        · rw [hOne] at hSpec; have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1] at hSpec; omega
      rw [show (1 : UInt32).toNat = 1 from rfl] at hSumCarry
      rw [hCarryZero] at hSumCarry
      apply Wasm.wp_call_tw hSumCarry; rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons,
        Wasm.wp_add_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      apply Wasm.wp_iff_cons rfl
      rw [show (0 : UInt32) + 1 = 1 by decide, ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
      have hl0 : (naturalLimbs (integerMagnitude x))[0]? = some (UInt64.ofNat (integerMagnitude x)) :=
        naturalLimbs_get0_of_lt_pow64 hXlt
      have hr0 : (naturalLimbs (integerMagnitude y))[0]? = some (UInt64.ofNat (integerMagnitude y)) :=
        naturalLimbs_get0_of_lt_pow64 hYlt
      have hLL := terminatesWith_magnitudeLimb (env := env) core.decCore.toCompareCoreInstalled memRel hMagL (idx := 0) (part := .low) (tail := []) hl0
      have hLH := terminatesWith_magnitudeLimb (env := env) core.decCore.toCompareCoreInstalled memRel hMagL (idx := 0) (part := .high) (tail := []) hl0
      have hRL := terminatesWith_magnitudeLimb (env := env) core.decCore.toCompareCoreInstalled memRel hMagR (idx := 0) (part := .low) (tail := []) hr0
      have hRH := terminatesWith_magnitudeLimb (env := env) core.decCore.toCompareCoreInstalled memRel hMagR (idx := 0) (part := .high) (tail := []) hr0
      simp only [Wasm.wp_localGet_cons, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw hLL; rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw hLH; rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw hRL; rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons]
      apply Wasm.wp_call_tw hRH; rintro _ _ ⟨rfl, rfl⟩
      simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons]
      have hLDecomp : (limbLow (UInt64.ofNat (integerMagnitude x))).toNat +
          (limbHigh (UInt64.ofNat (integerMagnitude x))).toNat * 2 ^ 32 = integerMagnitude x := by
        rw [Nat.add_comm, ← limb_toNat_decomp, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hXlt)]
      have hRDecomp : (limbLow (UInt64.ofNat (integerMagnitude y))).toNat +
          (limbHigh (UInt64.ofNat (integerMagnitude y))).toNat * 2 ^ 32 = integerMagnitude y := by
        rw [Nat.add_comm, ← limb_toNat_decomp, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hYlt)]
      have hSumFit :
          (limbLow (UInt64.ofNat (integerMagnitude x))).toNat +
            (limbHigh (UInt64.ofNat (integerMagnitude x))).toNat * 2 ^ 32 +
          ((limbLow (UInt64.ofNat (integerMagnitude y))).toNat +
            (limbHigh (UInt64.ofNat (integerMagnitude y))).toNat * 2 ^ 32) < 2 ^ 64 := by
        rw [hLDecomp, hRDecomp]; omega
      have hSumEq :
          (limbLow (UInt64.ofNat (integerMagnitude x))).toNat +
            (limbHigh (UInt64.ofNat (integerMagnitude x))).toNat * 2 ^ 32 +
          ((limbLow (UInt64.ofNat (integerMagnitude y))).toNat +
            (limbHigh (UInt64.ofNat (integerMagnitude y))).toNat * 2 ^ 32) = integerMagnitude res := by
        rw [hLDecomp, hRDecomp, hMagSum]
      have hLoRes : UInt32.ofNat (integerMagnitude res % 2 ^ 32) =
          limbLow (UInt64.ofNat (integerMagnitude res)) := by
        apply UInt32.toNat_inj.mp
        unfold limbLow
        rw [UInt64.toNat_toUInt32,
          UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hResLt),
          UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
      have hHiRes : UInt32.ofNat (integerMagnitude res / 2 ^ 32) =
          limbHigh (UInt64.ofNat (integerMagnitude res)) := by
        apply UInt32.toNat_inj.mp
        unfold limbHigh
        have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
        rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
          UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hResLt),
          h32, Nat.shiftRight_eq_div_pow,
          UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      have hIntSum := terminatesWith_integerSum_of_make (env := env) core.smallMake
        (sign := ls)
        (lLo := limbLow (UInt64.ofNat (integerMagnitude x)))
        (lHi := limbHigh (UInt64.ofNat (integerMagnitude x)))
        (rLo := limbLow (UInt64.ofNat (integerMagnitude y)))
        (rHi := limbHigh (UInt64.ofNat (integerMagnitude y)))
        (tail := []) hSumFit
        (by
          dsimp only
          rw [hSumEq, hLoRes, hHiRes, ← hResSgnEq]
          exact hMake)
      apply Wasm.wp_call_tw hIntSum; rintro _ _ ⟨rfl, rfl⟩
      simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
    · obtain ⟨hEqMag, hLtMag, hGtMag⟩ := hSignCases.2 hSame
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse hSame, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_localGet_cons, g0, g1, Wasm.wp_const_cons]
      have hCmp := terminatesWith_compare (env := env) core.decCore.toCompareCoreInstalled
        memRel hMagL hMagR (tail := [])
      apply Wasm.wp_call_tw hCmp; rintro stC _ ⟨hStC, rfl⟩; rw [hStC]
      simp only [Wasm.wp_localSet_cons, s19, Wasm.wp_localGet_cons, g19, Wasm.wp_const_cons, Wasm.wp_eq_cons]
      by_cases hEq : integerMagnitude x = integerMagnitude y
      · have hCode0 : cmpCode (integerMagnitude x) (integerMagnitude y) = 0 := by
          unfold cmpCode; rw [ifTrue hEq]
        have hRes0 : res = 0 := hEqMag hEq
        apply Wasm.wp_iff_cons rfl
        rw [hCode0, ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
        simp only [Wasm.wp_const_cons]
        have hMake0 : TerminatesWith env n core.smallMake.makeIntegerIdx store
            [.i32 0, .i32 0, .i32 0] (fun final values => final = resultStore ∧ values = [.i32 resWord]) := by
          simpa [res, hRes0, integerMagnitude, integerSign, limbLow, limbHigh] using hMake
        apply Wasm.wp_call_tw hMake0; rintro _ _ ⟨rfl, rfl⟩
        simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
      · have hCodeNe0 : cmpCode (integerMagnitude x) (integerMagnitude y) ≠ 0 := by
          unfold cmpCode; rw [ifFalse hEq]
          by_cases hlt : integerMagnitude x < integerMagnitude y <;> simp [hlt]
        apply Wasm.wp_iff_cons rfl
        rw [ifFalse hCodeNe0, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
        simp only [List.cons_append, List.nil_append, integerCombineFinishDiffProg,
          Wasm.wp_localGet_cons, g19, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        by_cases hLt : integerMagnitude x < integerMagnitude y
        · obtain ⟨hMagDiff, hSgnDiff⟩ := hLtMag hLt
          have hCode1 : cmpCode (integerMagnitude x) (integerMagnitude y) = 1 := by
            unfold cmpCode; rw [ifFalse hEq, ifTrue hLt]
          apply Wasm.wp_iff_cons rfl
          rw [hCode1, ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
          simp only [Wasm.wp_localGet_cons, g1, g0, g14, g6, g21, g22, g7,
            Wasm.wp_localSet_cons, s21, s22, s15, s7, Wasm.wp_nil, Wasm.wp_const_cons]
          have hRcVal : rc.toNat = (naturalLimbs (integerMagnitude y)).length :=
            UInt32.toNat_ofNat_of_lt' hMagR.limbs_length_lt_u32
          have hCntX : (naturalLimbs (integerMagnitude x)).length ≤ rc.toNat := by
            rw [hRcVal]; exact naturalLimbs_length_mono (Nat.le_of_lt hLt)
          have hScan := terminatesWith_differenceScanFrom_mag (env := env) core.decCore.toCompareCoreInstalled
            core.diffScanAdapted core.diffScanNotImport core.diffScanFound
            memRel hMagR hMagL (count := rc) (by rw [hRcVal]) hCntX (Nat.le_of_lt hLt) (tail := [])
          have hScanOne : scanLastNonzero 0 0
              (subLimbWords (magLimbWords (integerMagnitude y) rc.toNat)
                (magLimbWords (integerMagnitude x) rc.toNat) 0).1 = 1 := by
            have hValY := limbWordsListValue_magLimbWords (integerMagnitude y) rc.toNat (by rw [hRcVal])
            have hValX := limbWordsListValue_magLimbWords (integerMagnitude x) rc.toNat hCntX
            have hSubVal := (subLimbWords_borrow_zero_of_ge
              ((magLimbWords_length (integerMagnitude y) rc.toNat).trans
                (magLimbWords_length (integerMagnitude x) rc.toNat).symm)
              (by rw [hValY, hValX]; exact Nat.le_of_lt hLt)).2
            rw [hValY, hValX] at hSubVal
            exact scanLastNonzero_eq_one_of_lt_pow64 (by rw [hSubVal]; omega) (by rw [hSubVal, ← hMagDiff]; exact hResLt)
          rw [hScanOne] at hScan
          apply Wasm.wp_call_tw hScan; rintro stS _ ⟨hStS, rfl⟩; rw [hStS]
          simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [show UInt32.ofNat 1 = 1 from rfl, ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
          set y0 := (naturalLimbs (integerMagnitude y))[0]'(naturalLimbs_length_pos _)
          set x0 := (naturalLimbs (integerMagnitude x))[0]'(naturalLimbs_length_pos _)
          have hy0 : (naturalLimbs (integerMagnitude y))[0]? = some y0 :=
            List.getElem?_eq_getElem (naturalLimbs_length_pos _)
          have hx0 : (naturalLimbs (integerMagnitude x))[0]? = some x0 :=
            List.getElem?_eq_getElem (naturalLimbs_length_pos _)
          have hDiffLo := terminatesWith_differenceLow (env := env) core.decCore.toCompareCoreInstalled
            core.diffLowAdapted core.diffLowNotImport core.diffLowFound
            memRel hMagR hMagL hy0 hx0 (tail := [.i32 rs])
          have hDiffHi := terminatesWith_differenceHigh (env := env) core.decCore.toCompareCoreInstalled
            core.diffHighAdapted core.diffHighNotImport core.diffHighFound
            memRel hMagR hMagL hy0 hx0 (tail := [.i32 (limbLow y0 - limbLow x0), .i32 rs])
          simp only [Wasm.wp_localGet_cons]
          apply Wasm.wp_call_tw hDiffLo; rintro stDL _ ⟨hStDL, rfl⟩; rw [hStDL]
          simp only [Wasm.wp_localGet_cons]
          apply Wasm.wp_call_tw hDiffHi; rintro stDH _ ⟨hStDH, rfl⟩; rw [hStDH]
          obtain ⟨hLoExact, hHiExact⟩ := difference_limb0_exact hy0 hx0 (Nat.le_of_lt hLt) (by rw [← hMagDiff]; exact hResLt)
          rw [hLoExact, hHiExact, ← hMagDiff, show rs = integerSign res from hSgnDiff.symm]
          apply Wasm.wp_call_tw hMake; rintro _ _ ⟨rfl, rfl⟩
          simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
        · have hGt : integerMagnitude y < integerMagnitude x := by omega
          obtain ⟨hMagDiff, hSgnDiff⟩ := hGtMag hGt
          have hCode2 : cmpCode (integerMagnitude x) (integerMagnitude y) = 2 := by
            unfold cmpCode; rw [ifFalse hEq, ifFalse hLt]
          apply Wasm.wp_iff_cons rfl
          rw [hCode2, ifFalse (by decide : (2 : UInt32) ≠ 1), ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
          simp only [Wasm.wp_localGet_cons, g0, g1, g13, g5, g21, g22, g7,
            Wasm.wp_localSet_cons, s21, s22, s15, s7, Wasm.wp_nil, Wasm.wp_const_cons]
          have hLcVal : lc.toNat = (naturalLimbs (integerMagnitude x)).length :=
            UInt32.toNat_ofNat_of_lt' hMagL.limbs_length_lt_u32
          have hCntY : (naturalLimbs (integerMagnitude y)).length ≤ lc.toNat := by
            rw [hLcVal]; exact naturalLimbs_length_mono (Nat.le_of_lt hGt)
          have hScan := terminatesWith_differenceScanFrom_mag (env := env) core.decCore.toCompareCoreInstalled
            core.diffScanAdapted core.diffScanNotImport core.diffScanFound
            memRel hMagL hMagR (count := lc) (by rw [hLcVal]) hCntY (Nat.le_of_lt hGt) (tail := [])
          have hScanOne : scanLastNonzero 0 0
              (subLimbWords (magLimbWords (integerMagnitude x) lc.toNat)
                (magLimbWords (integerMagnitude y) lc.toNat) 0).1 = 1 := by
            have hValX := limbWordsListValue_magLimbWords (integerMagnitude x) lc.toNat (by rw [hLcVal])
            have hValY := limbWordsListValue_magLimbWords (integerMagnitude y) lc.toNat hCntY
            have hSubVal := (subLimbWords_borrow_zero_of_ge
              ((magLimbWords_length (integerMagnitude x) lc.toNat).trans
                (magLimbWords_length (integerMagnitude y) lc.toNat).symm)
              (by rw [hValX, hValY]; exact Nat.le_of_lt hGt)).2
            rw [hValX, hValY] at hSubVal
            exact scanLastNonzero_eq_one_of_lt_pow64 (by rw [hSubVal]; omega) (by rw [hSubVal, ← hMagDiff]; exact hResLt)
          rw [hScanOne] at hScan
          apply Wasm.wp_call_tw hScan; rintro stS _ ⟨hStS, rfl⟩; rw [hStS]
          simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons]
          apply Wasm.wp_iff_cons rfl
          rw [show UInt32.ofNat 1 = 1 from rfl, ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
          set x0 := (naturalLimbs (integerMagnitude x))[0]'(naturalLimbs_length_pos _)
          set y0 := (naturalLimbs (integerMagnitude y))[0]'(naturalLimbs_length_pos _)
          have hx0 : (naturalLimbs (integerMagnitude x))[0]? = some x0 :=
            List.getElem?_eq_getElem (naturalLimbs_length_pos _)
          have hy0 : (naturalLimbs (integerMagnitude y))[0]? = some y0 :=
            List.getElem?_eq_getElem (naturalLimbs_length_pos _)
          have hDiffLo := terminatesWith_differenceLow (env := env) core.decCore.toCompareCoreInstalled
            core.diffLowAdapted core.diffLowNotImport core.diffLowFound
            memRel hMagL hMagR hx0 hy0 (tail := [.i32 ls])
          have hDiffHi := terminatesWith_differenceHigh (env := env) core.decCore.toCompareCoreInstalled
            core.diffHighAdapted core.diffHighNotImport core.diffHighFound
            memRel hMagL hMagR hx0 hy0 (tail := [.i32 (limbLow x0 - limbLow y0), .i32 ls])
          simp only [Wasm.wp_localGet_cons]
          apply Wasm.wp_call_tw hDiffLo; rintro stDL _ ⟨hStDL, rfl⟩; rw [hStDL]
          simp only [Wasm.wp_localGet_cons]
          apply Wasm.wp_call_tw hDiffHi; rintro stDH _ ⟨hStDH, rfl⟩; rw [hStDH]
          obtain ⟨hLoExact, hHiExact⟩ := difference_limb0_exact hx0 hy0 (Nat.le_of_lt hGt) (by rw [← hMagDiff]; exact hResLt)
          rw [hLoExact, hHiExact, ← hMagDiff, show ls = integerSign res from hSgnDiff.symm]
          apply Wasm.wp_call_tw hMake; rintro _ _ ⟨rfl, rfl⟩
          simp [Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  rcases hInv with rfl | rfl
  · apply Wasm.wp_iff_cons rfl
    rw [ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    rw [Wasm.wp_nil]
    dsimp only [rs] at hAfterInvert
    exact hAfterInvert
  · apply Wasm.wp_iff_cons rfl
    rw [ifTrue (by decide : (1 : UInt32) ≠ 0)]
    rw [Wasm.wp_const_cons, Wasm.wp_localGet_cons, g14]
    dsimp only
    simp only [Wasm.wp_sub_cons, Wasm.wp_localSet_cons, s14]
    rw [Wasm.wp_nil]
    have hRs1 : rs = 1 - rs0 := by simp [rs]
    rw [hRs1] at hAfterInvert
    exact hAfterInvert

/-- Non-allocating `integerCombine`: for ANY canonical `Int`s `(x, y)` (immediate OR
arbitrary multi-limb heap!), whenever `res` fits in a small tagged `Int`, `integerCombine`
returns `smallIntWord res hSmall` with **0 allocations and unchanged store**. -/
theorem terminatesWith_integerCombine_immediate
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n) {combIdx : Nat} {combFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hNotImport : n.imports[combIdx]? = none)
    (hInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    {s : MemoryState} {store : Wasm.Store host}
    {lw rw invert : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hInv : invert = 0 ∨ invert = 1)
    (hSmall : WordSize.bits32.isSmallInt (if invert = 0 then x + y else x - y) = true) :
    TerminatesWith env n combIdx store (.i32 invert :: .i32 rw :: .i32 lw :: tail)
      (fun final values => final = store ∧
        values = .i32 (smallIntWord (if invert = 0 then x + y else x - y) hSmall) :: tail) := by
  set res : Int := if invert = 0 then x + y else x - y
  have hBnd := smallInt_bounds hSmall
  have hMagAbs : integerMagnitude res = res.natAbs := by cases res <;> rfl
  have hResLt : integerMagnitude res < 2 ^ 64 := by rw [hMagAbs]; omega
  have hMagLt32 : integerMagnitude res < 2 ^ 32 := by rw [hMagAbs]; omega
  have hLow : (limbLow (UInt64.ofNat (integerMagnitude res))).toNat = integerMagnitude res := by
    unfold limbLow
    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hResLt)]
    exact Nat.mod_eq_of_lt hMagLt32
  have hHigh : limbHigh (UInt64.ofNat (integerMagnitude res)) = 0 := by
    unfold limbHigh
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hResLt)]
    have hDiv : integerMagnitude res >>> 32 = 0 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hMagLt32
    simp [hDiv]
  have hSignBit : integerSign res = 0 ∨ integerSign res = 1 := by
    cases res with | ofNat _ => exact .inl rfl | negSucc _ => exact .inr rfl
  have hSmallLow : (limbLow (UInt64.ofNat (integerMagnitude res))).toNat < 2 ^ 30 + (integerSign res).toNat := by
    rw [hLow, hMagAbs]
    cases hResCase : res with
    | ofNat n =>
      have h0 : (0 : UInt32).toNat = 0 := rfl
      have hAbsN : (Int.ofNat n).natAbs = n := rfl
      rw [hResCase, Int.ofNat_eq_natCast] at hBnd
      simp only [integerSign, h0, hAbsN]; omega
    | negSucc n =>
      have h1 : (1 : UInt32).toNat = 1 := rfl
      rw [hResCase] at hBnd
      simp only [integerSign, h1, Int.natAbs_negSucc]; omega
  have hValEq : (if integerSign res = 0 then
        Int.ofNat (limbLow (UInt64.ofNat (integerMagnitude res))).toNat
      else -(Int.ofNat (limbLow (UInt64.ofNat (integerMagnitude res))).toNat)) = res := by
    rw [hLow]
    cases res with
    | ofNat n => rfl
    | negSucc n => simp [integerSign, integerMagnitude, Int.ofNat_eq_natCast]; omega
  obtain ⟨hSmall', hRun⟩ := terminatesWith_makeInteger_immediate (env := env) core.smallMake
    (store := store) (sign := integerSign res) (low := limbLow (UInt64.ofNat (integerMagnitude res)))
    hSignBit hSmallLow (tail := [])
  have hMake : TerminatesWith env n core.smallMake.makeIntegerIdx store
      [.i32 (limbHigh (UInt64.ofNat (integerMagnitude res))),
       .i32 (limbLow (UInt64.ofNat (integerMagnitude res))),
       .i32 (integerSign res)]
      (fun final values => final = store ∧ values = [.i32 (smallIntWord res hSmall)]) := by
    rw [hHigh]
    have hWordEq := smallIntWord_congr hSmall' hSmall hValEq
    rw [hWordEq] at hRun
    exact hRun
  exact terminatesWith_integerCombine_oneLimb core hAdapted hNotImport hInstalled
    memRel lRel rRel hInv hResLt hMake

/-- 1-limb allocating `integerCombine`: for ANY canonical `Int`s `(x, y)` (immediate OR
arbitrary multi-limb heap!), whenever `res` is non-small and fits in 1 limb
(`integerMagnitude res < 2 ^ 64`), `integerCombine` allocates exactly 40 bytes via
`makeInteger → allocateOneLimb` and writes the canonical 1-limb `Integer` header + payload. -/
theorem terminatesWith_integerCombine_oneLimb_alloc
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n) (alloc : AllocOneLimbInstalled sm n)
    {combIdx : Nat} {combFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hNotImport : n.imports[combIdx]? = none)
    (hInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    {s : MemoryState} {store allocStore : Wasm.Store host}
    {lw rw invert addr : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hInv : invert = 0 ∨ invert = 1)
    (hBig : WordSize.bits32.isSmallInt (if invert = 0 then x + y else x - y) = false)
    (hResLt : integerMagnitude (if invert = 0 then x + y else x - y) < 2 ^ 64)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    let res := if invert = 0 then x + y else x - y
    let mag64 := UInt64.ofNat (integerMagnitude res)
    TerminatesWith env n combIdx store (.i32 invert :: .i32 rw :: .i32 lw :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker (integerSign res)
          (limbLow mag64) (limbHigh mag64)) } ∧
        values = .i32 addr :: tail) := by
  set res : Int := if invert = 0 then x + y else x - y
  set mag64 := UInt64.ofNat (integerMagnitude res)
  have hSignBit : integerSign res = 0 ∨ integerSign res = 1 := by
    cases res with | ofNat _ => exact .inl rfl | negSucc _ => exact .inr rfl
  have hNonImm : limbHigh mag64 ≠ 0 ∨ 2 ^ 30 + (integerSign res).toNat ≤ (limbLow mag64).toNat := by
    have hDec := limb_toNat_decomp mag64
    have hMagEq : mag64.toNat = integerMagnitude res :=
      UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hResLt)
    rw [hMagEq] at hDec
    by_cases hHi0 : limbHigh mag64 = 0
    · right
      rw [hHi0] at hDec
      have h0 : (0 : UInt32).toNat = 0 := rfl
      have hLowEq : (limbLow mag64).toNat = integerMagnitude res := by rw [h0] at hDec; omega
      rw [hLowEq]
      have hNotSmall : ¬ (-1073741824 ≤ res ∧ res < 1073741824) := by
        intro hIn
        have hT := (isSmallInt_iff res).mpr (by omega)
        rw [hT] at hBig; cases hBig
      cases hResCase : res with
      | ofNat n =>
        rw [hResCase, Int.ofNat_eq_natCast] at hNotSmall
        simp only [integerSign, integerMagnitude, h0]; omega
      | negSucc n =>
        have h1 : (1 : UInt32).toNat = 1 := rfl
        rw [hResCase] at hNotSmall
        simp only [integerSign, integerMagnitude, h1] at *; omega
    · exact .inl hHi0
  have hMake := terminatesWith_makeInteger_alloc (env := env) core.smallMake alloc
    (store := store) (store1 := allocStore) (sign := integerSign res)
    (low := limbLow mag64) (high := limbHigh mag64) (addr := addr) (tail := [])
    hSignBit hNonImm hAllocRun hBounds
  exact terminatesWith_integerCombine_oneLimb core hAdapted hNotImport hInstalled
    memRel lRel rRel hInv hResLt hMake

/-! ## 5. Top-Level Execution Semantics for ALL 7 Remaining `intTable` Primitives -/

/-! ### 5.1 `Int.ofNat` (`ResidentBigNumeric.intOfNatFunction`) -/

private def intOfNatProgram (valNatIdx magCntIdx magLowIdx magHighIdx makeIntIdx allocIdx copyFromIdx : Nat) :
    Wasm.Program := [
  .const 0, .localSet 4,
  .localGet 0, .call valNatIdx,
  .localGet 0, .localGet 4, .call magCntIdx, .localSet 5,
  .localGet 5, .const 1, .eq,
  .iff 0 0
    ([.localGet 0, .localGet 4, .const 0, .call magLowIdx, .localSet 6,
      .localGet 0, .localGet 4, .const 0, .call magHighIdx, .localSet 7,
      .const 0, .localGet 6, .localGet 7, .call makeIntIdx] ++
      retypeRawProgram 1 2 3)
    ([.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 0, .localGet 5,
      .call allocIdx, .localSet 1,
      .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call copyFromIdx,
      .localGet 1] ++
      retypeRawProgram 1 2 3)]

private theorem instructions_intOfNat {sm : Fir.Wasm.Module}
    {valNatIdx magCntIdx magLowIdx magHighIdx makeIntIdx allocIdx copyFromIdx : Nat}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valNatIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magCntIdx)
    (hLo : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hHi : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hMk : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIntIdx)
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx) :
    FirTalos.instructions sm ResidentBigNumeric.intOfNatFunction []
      ResidentBigNumeric.intOfNatFunction.body =
      .ok (intOfNatProgram valNatIdx magCntIdx magLowIdx magHighIdx makeIntIdx allocIdx copyFromIdx) := by
  let fn := ResidentBigNumeric.intOfNatFunction
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) valueParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rawLocal = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) objectResultLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) flavorParam = some 4 := by decide
  have h5 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) countLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) lowLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) highLocal = some 7 := by decide
  have hRetype : FirTalos.instructions sm fn [none] (retypeRawResult .tobject objectResultLocal) =
      .ok (retypeRawProgram 1 2 3) := by
    simp only [retypeRawResult, retypeRawProgram, ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction,
      h1, h2, h3, Bind.bind, Except.bind, pure, Except.pure]
  have hThen : FirTalos.instructions sm fn [none]
      (loadFirstMagnitude valueParam flavorParam lowLocal highLocal ++
        [.i32Const .uint32 0, .localGet lowLocal, .localGet highLocal,
         .call (.declaration ResidentNumeric.makeIntegerName)] ++
        retypeRawResult .tobject objectResultLocal) =
      .ok ([.localGet 0, .localGet 4, .const 0, .call magLowIdx, .localSet 6,
            .localGet 0, .localGet 4, .const 0, .call magHighIdx, .localSet 7,
            .const 0, .localGet 6, .localGet 7, .call makeIntIdx] ++ retypeRawProgram 1 2 3) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hRetype
    simp only [loadFirstMagnitude, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h4, h6, h7, hLo, hHi, hMk,
      Bind.bind, Except.bind, pure, Except.pure]
  have hElse : FirTalos.instructions sm fn [none]
      (allocateIntegerConst 0 countLocal ++ [.localSet rawLocal] ++
        copyInto valueParam flavorParam rawLocal countLocal ++ [.localGet rawLocal] ++
        retypeRawResult .tobject objectResultLocal) =
      .ok ([.const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 0, .localGet 5,
            .call allocIdx, .localSet 1,
            .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call copyFromIdx,
            .localGet 1] ++ retypeRawProgram 1 2 3) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hRetype
    simp only [allocateIntegerConst, copyInto, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h4, h5, hAl, hCp,
      Bind.bind, Except.bind, pure, Except.pure]
  have hBodyEq : fn.body = [
      .i32Const .uint32 0, .localSet flavorParam,
      .localGet valueParam, .call (.declaration ResidentBigNumeric.validateNaturalName)] ++
      loadCount valueParam flavorParam countLocal ++ [
      .localGet countLocal, .i32Const .uint32 1, .i32Eq,
      .ifElse
        (loadFirstMagnitude valueParam flavorParam lowLocal highLocal ++
          [.i32Const .uint32 0, .localGet lowLocal, .localGet highLocal,
           .call (.declaration ResidentNumeric.makeIntegerName)] ++
          retypeRawResult .tobject objectResultLocal)
        (allocateIntegerConst 0 countLocal ++ [.localSet rawLocal] ++
          copyInto valueParam flavorParam rawLocal countLocal ++ [.localGet rawLocal] ++
          retypeRawResult .tobject objectResultLocal)] := rfl
  show FirTalos.instructions sm fn [] fn.body = _
  rw [hBodyEq]
  simp only [loadCount, intOfNatProgram, List.cons_append, List.nil_append,
    FirTalos.instructions, FirTalos.instruction, h0, h4, h5, hVal, hCnt, hThen, hElse,
    Bind.bind, Except.bind, pure, Except.pure]

theorem terminatesWith_intOfNat_oneLimb
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (natCore : NatDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    {ofNatIdx allocIdx copyFromIdx : Nat} {ofNatFn : Wasm.Function}
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intOfNatFunction = .ok ofNatFn)
    (hNotImport : n.imports[ofNatIdx]? = none)
    (hInstalled : n.funcs[ofNatIdx - n.imports.length]? = some ofNatFn)
    {s : MemoryState} {store resultStore : Wasm.Store host}
    {w resWord : UInt32} {v : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (vRel : NatWordRel s w v)
    (hLt : v < 2 ^ 64)
    (hResPagesPos : 0 < resultStore.mem.pages)
    (hMake :
      TerminatesWith env n smallMake.makeIntegerIdx store
        [.i32 (limbHigh (UInt64.ofNat v)), .i32 (limbLow (UInt64.ofNat v)), .i32 0]
        (fun final values => final = resultStore ∧ values = [.i32 resWord])) :
    TerminatesWith env n ofNatIdx store (.i32 w :: tail)
      (fun final values => final = resultStore ∧ values = .i32 resWord :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
    (instructions_intOfNat natCore.validateNaturalAt natCore.magnitudeCountAt
      natCore.magnitudeLowAt natCore.magnitudeHighAt smallMake.makeIntegerAt hAl hCp)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
  rw [hBody]
  have hP : ofNatFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : ofNatFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : ofNatFn.results.length = 1 := by rw [resultsEq]; rfl
  have hMag : MagWordRel s 0 w v := MagWordRel.ofNat vRel
  have hVal := terminatesWith_validateNatural (env := env) natCore memRel vRel (tail := [])
  have hCnt := terminatesWith_magnitudeCount (env := env) natCore.toCompareCoreInstalled memRel hMag (tail := [])
  have hLen1 : (naturalLimbs v).length = 1 := naturalLimbs_length_one_of_lt_pow64 hLt
  have hv0 : (naturalLimbs v)[0]? = some (UInt64.ofNat v) := naturalLimbs_get0_of_lt_pow64 hLt
  have hLo := terminatesWith_magnitudeLimb (env := env) natCore.toCompareCoreInstalled memRel hMag (idx := 0) (part := .low) (tail := []) hv0
  have hHi := terminatesWith_magnitudeLimb (env := env) natCore.toCompareCoreInstalled memRel hMag (idx := 0) (part := .high) (tail := []) hv0
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intOfNatProgram]
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
    List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_call_tw hVal; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw hCnt; rintro _ _ ⟨rfl, rfl⟩
  simp only [hLen1, show UInt32.ofNat 1 = 1 from rfl, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
    List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hLo; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
    List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hHi; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
    List.set_cons_succ, Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_call_tw hMake; rintro _ _ ⟨rfl, rfl⟩
  refine wp_retypeRaw_append hResPagesPos (by decide) (by decide) rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- Non-allocating `Int.ofNat`: for `v < 2 ^ 30`, returns `smallIntWord (Int.ofNat v)` with
0 allocations and unchanged store. -/
theorem intOfNat_immediate_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (natCore : NatDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    {ofNatIdx allocIdx copyFromIdx : Nat} {ofNatFn : Wasm.Function}
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intOfNatFunction = .ok ofNatFn)
    (hNotImport : n.imports[ofNatIdx]? = none)
    (hInstalled : n.funcs[ofNatIdx - n.imports.length]? = some ofNatFn)
    {s : MemoryState} {store : Wasm.Store host}
    {w : UInt32} {v : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (vRel : NatWordRel s w v)
    (hSmall : WordSize.bits32.isSmallInt (Int.ofNat v) = true) :
    TerminatesWith env n ofNatIdx store (.i32 w :: tail)
      (fun final values => final = store ∧ values = .i32 (smallIntWord (Int.ofNat v) hSmall) :: tail) := by
  have hBnd := smallInt_bounds hSmall
  rw [Int.ofNat_eq_natCast] at hBnd
  have hVLt30 : v < 2 ^ 30 := by omega
  have hVLt64 : v < 2 ^ 64 := by omega
  have hLow : (limbLow (UInt64.ofNat v)).toNat = v := by
    unfold limbLow
    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hVLt64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hHigh : limbHigh (UInt64.ofNat v) = 0 := by
    unfold limbHigh; apply UInt32.toNat_inj.mp
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hVLt64),
      h32, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
    rfl
  obtain ⟨hSmall', hMk⟩ := terminatesWith_makeInteger_immediate (env := env) smallMake
    (store := store) (sign := 0) (low := limbLow (UInt64.ofNat v)) (.inl rfl)
    (by rw [hLow]; have h0 : (0 : UInt32).toNat = 0 := rfl; rw [h0]; omega) (tail := [])
  refine terminatesWith_intOfNat_oneLimb natCore smallMake hAl hCp hAdapted hNotImport hInstalled
    memRel vRel hVLt64 hPagesPos ?_
  rw [hHigh]
  have hEq := smallIntWord_congr hSmall' hSmall (by simp [hLow])
  rw [hEq] at hMk
  exact hMk

/-- 1-limb allocating `Int.ofNat`: for `2 ^ 30 ≤ v < 2 ^ 64` (covers both immediate
`[2^30, 2^31)` and 1-limb heap `[2^31, 2^64)` `Nat` inputs!), allocates 40 bytes and writes
the canonical 1-limb `Integer`. -/
theorem intOfNat_oneLimb_alloc_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (natCore : NatDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    (alloc : AllocOneLimbInstalled sm n)
    {ofNatIdx allocIdx copyFromIdx : Nat} {ofNatFn : Wasm.Function}
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intOfNatFunction = .ok ofNatFn)
    (hNotImport : n.imports[ofNatIdx]? = none)
    (hInstalled : n.funcs[ofNatIdx - n.imports.length]? = some ofNatFn)
    {s : MemoryState} {store allocStore : Wasm.Store host}
    {w addr : UInt32} {v : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (vRel : NatWordRel s w v)
    (hBig : 2 ^ 30 ≤ v) (hLt : v < 2 ^ 64)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    TerminatesWith env n ofNatIdx store (.i32 w :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker 0
          (limbLow (UInt64.ofNat v)) (limbHigh (UInt64.ofNat v))) } ∧
        values = .i32 addr :: tail) := by
  have hNonImm : limbHigh (UInt64.ofNat v) ≠ 0 ∨ 2 ^ 30 + (0 : UInt32).toNat ≤ (limbLow (UInt64.ofNat v)).toNat := by
    by_cases hHi0 : limbHigh (UInt64.ofNat v) = 0
    · right
      have hDec := limb_toNat_decomp (UInt64.ofNat v)
      rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hLt), hHi0] at hDec
      have h0 : (0 : UInt32).toNat = 0 := rfl
      rw [h0] at hDec ⊢; omega
    · exact .inl hHi0
  have hMk := terminatesWith_makeInteger_alloc (env := env) smallMake alloc
    (store := store) (store1 := allocStore) (sign := 0)
    (low := limbLow (UInt64.ofNat v)) (high := limbHigh (UInt64.ofNat v)) (addr := addr)
    (tail := []) (.inl rfl) hNonImm hAllocRun hBounds
  have hPagesPos : 0 < (writeOneLimbMem allocStore.mem addr ObjectKind.integer.code liveFlag 1
      integerSignMagnitudeMarker 0 (limbLow (UInt64.ofNat v)) (limbHigh (UInt64.ofNat v))).pages := by
    rw [writeOneLimbMem_pages]; omega
  exact terminatesWith_intOfNat_oneLimb natCore smallMake hAl hCp hAdapted hNotImport hInstalled
    memRel vRel hLt hPagesPos hMk

/-! ### 5.2 `Int.natAbs` (`ResidentBigNumeric.intNatAbsFunction`) -/

private def intNatAbsProgram (valIntIdx magCntIdx magLowIdx magHighIdx makeNatIdx allocIdx copyFromIdx : Nat) :
    Wasm.Program := [
  .const 1, .localSet 4,
  .localGet 0, .call valIntIdx,
  .localGet 0, .localGet 4, .call magCntIdx, .localSet 5,
  .localGet 5, .const 1, .eq,
  .iff 0 0
    ([.localGet 0, .localGet 4, .const 0, .call magLowIdx, .localSet 6,
      .localGet 0, .localGet 4, .const 0, .call magHighIdx, .localSet 7,
      .localGet 6, .localGet 7, .call makeNatIdx] ++
      retypeRawProgram 1 2 3)
    ([.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 5,
      .call allocIdx, .localSet 1,
      .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call copyFromIdx,
      .localGet 1] ++
      retypeRawProgram 1 2 3)]

private theorem instructions_intNatAbs {sm : Fir.Wasm.Module}
    {valIntIdx magCntIdx magLowIdx magHighIdx makeNatIdx allocIdx copyFromIdx : Nat}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateIntegerName) = some valIntIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeCountName) = some magCntIdx)
    (hLo : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeLowName) = some magLowIdx)
    (hHi : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.magnitudeHighName) = some magHighIdx)
    (hMk : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeNaturalName) = some makeNatIdx)
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx) :
    FirTalos.instructions sm ResidentBigNumeric.intNatAbsFunction []
      ResidentBigNumeric.intNatAbsFunction.body =
      .ok (intNatAbsProgram valIntIdx magCntIdx magLowIdx magHighIdx makeNatIdx allocIdx copyFromIdx) := by
  let fn := ResidentBigNumeric.intNatAbsFunction
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) valueParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rawLocal = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) objectResultLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) flavorParam = some 4 := by decide
  have h5 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) countLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) lowLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) highLocal = some 7 := by decide
  have hRetype : FirTalos.instructions sm fn [none] (retypeRawResult .tobject objectResultLocal) =
      .ok (retypeRawProgram 1 2 3) := by
    simp only [retypeRawResult, retypeRawProgram, ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction,
      h1, h2, h3, Bind.bind, Except.bind, pure, Except.pure]
  have hThen : FirTalos.instructions sm fn [none]
      (loadFirstMagnitude valueParam flavorParam lowLocal highLocal ++
        [.localGet lowLocal, .localGet highLocal,
         .call (.declaration ResidentNumeric.makeNaturalName)] ++
        retypeRawResult .tobject objectResultLocal) =
      .ok ([.localGet 0, .localGet 4, .const 0, .call magLowIdx, .localSet 6,
            .localGet 0, .localGet 4, .const 0, .call magHighIdx, .localSet 7,
            .localGet 6, .localGet 7, .call makeNatIdx] ++ retypeRawProgram 1 2 3) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hRetype
    simp only [loadFirstMagnitude, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h4, h6, h7, hLo, hHi, hMk,
      Bind.bind, Except.bind, pure, Except.pure]
  have hElsePre : FirTalos.instructions sm fn [none]
      ([.i32Const .uint32 ObjectKind.natural.code, .i32Const .uint32 bigNaturalMarker,
        .i32Const .uint32 0, .localGet countLocal,
        .call (.declaration ResidentBigNumeric.allocateName)] ++ [.localSet rawLocal] ++
        copyInto valueParam flavorParam rawLocal countLocal ++ [.localGet rawLocal]) =
      .ok [.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 5,
           .call allocIdx, .localSet 1,
           .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call copyFromIdx,
           .localGet 1] := by
    simp only [copyInto, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h1, h4, h5, hAl, hCp,
      Bind.bind, Except.bind, pure, Except.pure]
  have hElse := FirTalos.Linking.instructions_append_ok hElsePre hRetype
  have hBodyEq : fn.body = [
      .i32Const .uint32 1, .localSet flavorParam,
      .localGet valueParam, .call (.declaration ResidentBigNumeric.validateIntegerName)] ++
      loadCount valueParam flavorParam countLocal ++ [
      .localGet countLocal, .i32Const .uint32 1, .i32Eq,
      .ifElse
        (loadFirstMagnitude valueParam flavorParam lowLocal highLocal ++
          [.localGet lowLocal, .localGet highLocal,
           .call (.declaration ResidentNumeric.makeNaturalName)] ++
          retypeRawResult .tobject objectResultLocal)
        (([.i32Const .uint32 ObjectKind.natural.code, .i32Const .uint32 bigNaturalMarker,
           .i32Const .uint32 0, .localGet countLocal,
           .call (.declaration ResidentBigNumeric.allocateName)] ++ [.localSet rawLocal] ++
           copyInto valueParam flavorParam rawLocal countLocal ++ [.localGet rawLocal]) ++
          retypeRawResult .tobject objectResultLocal)] := rfl
  show FirTalos.instructions sm fn [] fn.body = _
  rw [hBodyEq]
  have hHead : FirTalos.instructions sm fn []
      ([.i32Const .uint32 1, .localSet flavorParam,
        .localGet valueParam, .call (.declaration ResidentBigNumeric.validateIntegerName)] ++
        loadCount valueParam flavorParam countLocal) =
      .ok [.const 1, .localSet 4, .localGet 0, .call valIntIdx,
           .localGet 0, .localGet 4, .call magCntIdx, .localSet 5] := by
    simp only [loadCount, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h0, h4, h5, hVal, hCnt,
      Bind.bind, Except.bind, pure, Except.pure]
  have hTail : FirTalos.instructions sm fn [] [
      .localGet countLocal, .i32Const .uint32 1, .i32Eq,
      .ifElse
        (loadFirstMagnitude valueParam flavorParam lowLocal highLocal ++
          [.localGet lowLocal, .localGet highLocal,
           .call (.declaration ResidentNumeric.makeNaturalName)] ++
          retypeRawResult .tobject objectResultLocal)
        (([.i32Const .uint32 ObjectKind.natural.code, .i32Const .uint32 bigNaturalMarker,
           .i32Const .uint32 0, .localGet countLocal,
           .call (.declaration ResidentBigNumeric.allocateName)] ++ [.localSet rawLocal] ++
           copyInto valueParam flavorParam rawLocal countLocal ++ [.localGet rawLocal]) ++
          retypeRawResult .tobject objectResultLocal)] =
      .ok [.localGet 5, .const 1, .eq,
           .iff 0 0
             ([.localGet 0, .localGet 4, .const 0, .call magLowIdx, .localSet 6,
               .localGet 0, .localGet 4, .const 0, .call magHighIdx, .localSet 7,
               .localGet 6, .localGet 7, .call makeNatIdx] ++ retypeRawProgram 1 2 3)
             ([.const ObjectKind.natural.code, .const bigNaturalMarker, .const 0, .localGet 5,
               .call allocIdx, .localSet 1,
               .localGet 0, .localGet 4, .localGet 1, .const 0, .localGet 5, .call copyFromIdx,
               .localGet 1] ++ retypeRawProgram 1 2 3)] := by
    simp only [FirTalos.instructions, FirTalos.instruction, h5, hThen, hElse,
      Bind.bind, Except.bind, pure, Except.pure]
  exact FirTalos.Linking.instructions_append_ok hHead hTail

theorem terminatesWith_intNatAbs_oneLimb
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (intCore : IntDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    {natAbsIdx allocIdx copyFromIdx : Nat} {natAbsFn : Wasm.Function}
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intNatAbsFunction = .ok natAbsFn)
    (hNotImport : n.imports[natAbsIdx]? = none)
    (hInstalled : n.funcs[natAbsIdx - n.imports.length]? = some natAbsFn)
    {s : MemoryState} {store resultStore : Wasm.Store host}
    {w resWord : UInt32} {i : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (iRel : IntWordRel s w i)
    (hLt : i.natAbs < 2 ^ 64)
    (hResPagesPos : 0 < resultStore.mem.pages)
    (hMake :
      TerminatesWith env n smallMake.makeNaturalIdx store
        [.i32 (limbHigh (UInt64.ofNat i.natAbs)), .i32 (limbLow (UInt64.ofNat i.natAbs))]
        (fun final values => final = resultStore ∧ values = [.i32 resWord])) :
    TerminatesWith env n natAbsIdx store (.i32 w :: tail)
      (fun final values => final = resultStore ∧ values = .i32 resWord :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
    (instructions_intNatAbs intCore.validateIntegerAt intCore.magnitudeCountAt
      intCore.magnitudeLowAt intCore.magnitudeHighAt smallMake.makeNaturalAt hAl hCp)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
  rw [hBody]
  have hP : natAbsFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : natAbsFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : natAbsFn.results.length = 1 := by rw [resultsEq]; rfl
  have hMagEq : integerMagnitude i = i.natAbs := by
    cases i with | ofNat _ => rfl | negSucc _ => rfl
  have hMag : MagWordRel s 1 w i.natAbs := hMagEq ▸ MagWordRel.ofInt iRel
  have hVal := terminatesWith_validateInteger (env := env) intCore memRel iRel (tail := [])
  have hCnt := terminatesWith_magnitudeCount (env := env) intCore.toCompareCoreInstalled memRel hMag (tail := [])
  have hLen1 : (naturalLimbs i.natAbs).length = 1 := naturalLimbs_length_one_of_lt_pow64 hLt
  have hi0 : (naturalLimbs i.natAbs)[0]? = some (UInt64.ofNat i.natAbs) := naturalLimbs_get0_of_lt_pow64 hLt
  have hLo := terminatesWith_magnitudeLimb (env := env) intCore.toCompareCoreInstalled memRel hMag (idx := 0) (part := .low) (tail := []) hi0
  have hHi := terminatesWith_magnitudeLimb (env := env) intCore.toCompareCoreInstalled memRel hMag (idx := 0) (part := .high) (tail := []) hi0
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intNatAbsProgram]
  simp only [Wasm.wp_const_cons, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
    List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_call_tw hVal; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  apply Wasm.wp_call_tw hCnt; rintro _ _ ⟨rfl, rfl⟩
  simp only [hLen1, show UInt32.ofNat 1 = 1 from rfl, Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
    List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get,
    Wasm.wp_const_cons, Wasm.wp_eq_cons]
  apply Wasm.wp_iff_cons rfl
  rw [ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hLo; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
    List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hHi; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, List.length_cons,
    List.set_cons_succ, Wasm.wp_localGet_cons, Wasm.Locals.get]
  apply Wasm.wp_call_tw hMake; rintro _ _ ⟨rfl, rfl⟩
  refine wp_retypeRaw_append hResPagesPos (by decide) (by decide) rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- Non-allocating `Int.natAbs`: for ANY canonical `Int` with `i.natAbs ≤ maxTaggedPayload`
(covering ALL immediate `Int`s AND 1-limb heap `Int`s in `±[2^30, 2^31)`!), returns
`smallNatWord i.natAbs` with 0 allocations and unchanged store. -/
theorem intNatAbs_immediate_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (intCore : IntDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    {natAbsIdx allocIdx copyFromIdx : Nat} {natAbsFn : Wasm.Function}
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intNatAbsFunction = .ok natAbsFn)
    (hNotImport : n.imports[natAbsIdx]? = none)
    (hInstalled : n.funcs[natAbsIdx - n.imports.length]? = some natAbsFn)
    {s : MemoryState} {store : Wasm.Store host}
    {w : UInt32} {i : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (iRel : IntWordRel s w i)
    (hSmall : i.natAbs ≤ Fir.LeanIR.Impure.maxTaggedPayload) :
    TerminatesWith env n natAbsIdx store (.i32 w :: tail)
      (fun final values => final = store ∧ values = .i32 (smallNatWord i.natAbs hSmall) :: tail) := by
  have hLt31 : i.natAbs < 2 ^ 31 := by
    have : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := by decide
    omega
  have hLt64 : i.natAbs < 2 ^ 64 := by omega
  have hLow : (limbLow (UInt64.ofNat i.natAbs)).toNat = i.natAbs := by
    unfold limbLow
    rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hLt64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hHigh : limbHigh (UInt64.ofNat i.natAbs) = 0 := by
    unfold limbHigh; apply UInt32.toNat_inj.mp
    have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hLt64),
      h32, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
    rfl
  obtain ⟨hSmall', hMk⟩ := terminatesWith_makeNatural_immediate (env := env) smallMake
    (store := store) (low := limbLow (UInt64.ofNat i.natAbs)) (by rw [hLow]; exact hLt31) (tail := [])
  refine terminatesWith_intNatAbs_oneLimb intCore smallMake hAl hCp hAdapted hNotImport hInstalled
    memRel iRel hLt64 hPagesPos ?_
  rw [hHigh]
  have hEq := smallNatWord_congr hSmall' hSmall hLow
  simpa [hEq] using hMk

/-- 1-limb allocating `Int.natAbs`: for `2 ^ 31 ≤ i.natAbs < 2 ^ 64`, allocates 40 bytes and
writes the canonical 1-limb `Natural`. -/
theorem intNatAbs_oneLimb_alloc_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (intCore : IntDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    (alloc : AllocOneLimbInstalled sm n)
    {natAbsIdx allocIdx copyFromIdx : Nat} {natAbsFn : Wasm.Function}
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCp : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intNatAbsFunction = .ok natAbsFn)
    (hNotImport : n.imports[natAbsIdx]? = none)
    (hInstalled : n.funcs[natAbsIdx - n.imports.length]? = some natAbsFn)
    {s : MemoryState} {store allocStore : Wasm.Store host}
    {w addr : UInt32} {i : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (iRel : IntWordRel s w i)
    (hBig : 2 ^ 31 ≤ i.natAbs) (hLt : i.natAbs < 2 ^ 64)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    TerminatesWith env n natAbsIdx store (.i32 w :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.natural.code liveFlag 1 bigNaturalMarker 0
          (limbLow (UInt64.ofNat i.natAbs)) (limbHigh (UInt64.ofNat i.natAbs))) } ∧
        values = .i32 addr :: tail) := by
  have hNonImm : limbHigh (UInt64.ofNat i.natAbs) ≠ 0 ∨ 2 ^ 31 ≤ (limbLow (UInt64.ofNat i.natAbs)).toNat := by
    by_cases hHi0 : limbHigh (UInt64.ofNat i.natAbs) = 0
    · right
      have hDec := limb_toNat_decomp (UInt64.ofNat i.natAbs)
      rw [UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hLt), hHi0] at hDec
      have h0 : (0 : UInt32).toNat = 0 := rfl
      rw [h0] at hDec; omega
    · exact .inl hHi0
  have hMk := terminatesWith_makeNatural_alloc (env := env) smallMake alloc
    (store := store) (store1 := allocStore)
    (low := limbLow (UInt64.ofNat i.natAbs)) (high := limbHigh (UInt64.ofNat i.natAbs)) (addr := addr)
    (tail := []) hNonImm hAllocRun hBounds
  have hPagesPos : 0 < (writeOneLimbMem allocStore.mem addr ObjectKind.natural.code liveFlag 1
      bigNaturalMarker 0 (limbLow (UInt64.ofNat i.natAbs)) (limbHigh (UInt64.ofNat i.natAbs))).pages := by
    rw [writeOneLimbMem_pages]; omega
  exact terminatesWith_intNatAbs_oneLimb intCore smallMake hAl hCp hAdapted hNotImport hInstalled
    memRel iRel hLt hPagesPos hMk

/-! ### 5.3 `Int.neg` (`ResidentBigNumeric.intNegFunction`) -/

private def intNegProgram (makeIntIdx combIdx : Nat) : Wasm.Program := [
  .localGet 0, .const 1, .and,
  .iff 0 0
    [.localGet 0, .const 2147483649, .eq,
     .iff 0 0
       ([.const 0, .const 1073741824, .const 0, .call makeIntIdx] ++ retypeRawProgram 1 2 3)
       ([.const 2, .localGet 0, .sub] ++ retypeRawProgram 1 2 3)]
    ([.const 1, .localGet 0, .const 1, .call combIdx] ++ retypeRawProgram 1 2 3)]

private theorem instructions_intNeg {sm : Fir.Wasm.Module} {makeIntIdx combIdx : Nat}
    (hMk : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIntIdx)
    (hComb : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx) :
    FirTalos.instructions sm ResidentBigNumeric.intNegFunction []
      ResidentBigNumeric.intNegFunction.body = .ok (intNegProgram makeIntIdx combIdx) := by
  let fn := ResidentBigNumeric.intNegFunction
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) valueParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rawLocal = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) objectResultLocal = some 3 := by decide
  have hRet1 : FirTalos.instructions sm fn [none] (retypeRawResult .tobject objectResultLocal) =
      .ok (retypeRawProgram 1 2 3) := by
    simp only [retypeRawResult, retypeRawProgram, ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction,
      h1, h2, h3, Bind.bind, Except.bind, pure, Except.pure]
  have hRet2 : FirTalos.instructions sm fn [none, none] (retypeRawResult .tobject objectResultLocal) =
      .ok (retypeRawProgram 1 2 3) := by
    simp only [retypeRawResult, retypeRawProgram, ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction,
      h1, h2, h3, Bind.bind, Except.bind, pure, Except.pure]
  have hMin : FirTalos.instructions sm fn [none, none]
      ([.i32Const .uint32 0, .i32Const .uint32 1073741824, .i32Const .uint32 0,
        .call (.declaration ResidentNumeric.makeIntegerName)] ++
       retypeRawResult .tobject objectResultLocal) =
      .ok ([.const 0, .const 1073741824, .const 0, .call makeIntIdx] ++ retypeRawProgram 1 2 3) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hRet2
    simp only [FirTalos.instructions, FirTalos.instruction, hMk, Bind.bind, Except.bind, pure, Except.pure]
  have hFast : FirTalos.instructions sm fn [none, none]
      ([.i32Const .uint32 2, .localGet valueParam, .i32Sub] ++
       retypeRawResult .tobject objectResultLocal) =
      .ok ([.const 2, .localGet 0, .sub] ++ retypeRawProgram 1 2 3) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hRet2
    simp only [FirTalos.instructions, FirTalos.instruction, h0, Bind.bind, Except.bind, pure, Except.pure]
  have hElse : FirTalos.instructions sm fn [none]
      ([.i32Const .tobject 1, .localGet valueParam, .i32Const .uint32 1,
        .call (.declaration ResidentBigNumeric.integerCombineName)] ++
       retypeRawResult .tobject objectResultLocal) =
      .ok ([.const 1, .localGet 0, .const 1, .call combIdx] ++ retypeRawProgram 1 2 3) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hRet1
    simp only [FirTalos.instructions, FirTalos.instruction, h0, hComb, Bind.bind, Except.bind, pure, Except.pure]
  have hBodyEq : fn.body = [
      .localGet valueParam, .i32Const .uint32 1, .i32And,
      .ifElse
        [.localGet valueParam, .i32Const .tobject 2147483649, .i32Eq,
         .ifElse
           ([.i32Const .uint32 0, .i32Const .uint32 1073741824, .i32Const .uint32 0,
             .call (.declaration ResidentNumeric.makeIntegerName)] ++
            retypeRawResult .tobject objectResultLocal)
           ([.i32Const .uint32 2, .localGet valueParam, .i32Sub] ++
            retypeRawResult .tobject objectResultLocal)]
        ([.i32Const .tobject 1, .localGet valueParam, .i32Const .uint32 1,
          .call (.declaration ResidentBigNumeric.integerCombineName)] ++
         retypeRawResult .tobject objectResultLocal)] := rfl
  show FirTalos.instructions sm fn [] fn.body = _
  rw [hBodyEq]
  simp only [intNegProgram, FirTalos.instructions, FirTalos.instruction, h0, hMin, hFast, hElse,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Non-allocating `Int.neg`: for ANY canonical `Int` `i` whose negation `-i` fits in a small
tagged `Int` (BOTH immediate `i ∈ (-2^30, 2^30)` AND heap `i = +2^30` → `-2^30`!), returns
`smallIntWord (-i)` with 0 allocations and unchanged store. -/
theorem intNeg_immediate_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n)
    {combIdx negIdx : Nat} {combFn negFn : Wasm.Function}
    (hCombAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombNotImport : n.imports[combIdx]? = none)
    (hCombInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    (hNegAdapted : FirTalos.function sm ResidentBigNumeric.intNegFunction = .ok negFn)
    (hNegNotImport : n.imports[negIdx]? = none)
    (hNegInstalled : n.funcs[negIdx - n.imports.length]? = some negFn)
    {s : MemoryState} {store : Wasm.Store host}
    {w : UInt32} {i : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (iRel : IntWordRel s w i)
    (hSmall : WordSize.bits32.isSmallInt (-i) = true) :
    TerminatesWith env n negIdx store (.i32 w :: tail)
      (fun final values => final = store ∧ values = .i32 (smallIntWord (-i) hSmall) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hNegAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hNegAdapted
    (instructions_intNeg core.smallMake.makeIntegerAt hCombAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNegNotImport hNegInstalled
  rw [hBody]
  have hP : negFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : negFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : negFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intNegProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases iRel with
  | immediate _ hI =>
    have hOdd : (1 : UInt32) &&& smallIntWord i hI = 1 := by
      rw [UInt32.and_comm]; exact smallIntWord_and_one i hI
    have hNeMin : i ≠ -(2 ^ 30 : Int) := by
      have hB := smallInt_bounds hSmall; omega
    have hWordNe : smallIntWord i hI ≠ 2147483649 :=
      mt (smallIntWord_eq_minInt_iff hI).mp hNeMin
    have hFold : UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload i)
        (smallInt_bound i)).value = smallIntWord i hI := rfl
    apply Wasm.wp_iff_cons rfl
    rw [hFold, hOdd, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    rw [ifFalse hWordNe, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    have hg0 : ({ params := [.i32 (smallIntWord i hI)], locals := [.i32 0, .i32 0, .i32 0], values := [.i32 2] } : Wasm.Locals).get 0 = some (.i32 (smallIntWord i hI)) := rfl
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, hg0, Wasm.wp_sub_cons]
    obtain ⟨hSmall', hNegW⟩ := immediate_intNeg_word hI hNeMin
    have hW : (2 : UInt32) - smallIntWord i hI = smallIntWord (-i) hSmall := by
      simpa [smallIntWord_congr hSmall' hSmall rfl] using hNegW
    rw [hW, ← List.append_nil (retypeRawProgram 1 2 3)]
    refine wp_retypeRaw_append
      (initial := { params := [.i32 (smallIntWord i hI)], locals := [.i32 0, .i32 0, .i32 0], values := [] })
      (rawIndex := 1) (savedIndex := 2) (resultIndex := 3) (rest := [])
      hPagesPos (by decide) (by decide) rfl rfl rfl ?_
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]
  | heap addr _ hdr adm =>
    have hEven : (1 : UInt32) &&& UInt32.ofNat addr.value = 0 := by
      have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addr hdr adm.headerRead).1
      exact ResidentBigNumeric.heapWord_selected addr hHeap
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, List.getElem?_cons_zero]
    have hZeroSmall : WordSize.bits32.isSmallInt 0 = true := by decide
    have hZeroRel : IntWordRel s 1 0 := by
      rw [← smallIntWord_zero]; exact .immediate 0 hZeroSmall
    have hSubSmall : WordSize.bits32.isSmallInt (if (1 : UInt32) = 0 then 0 + i else 0 - i) = true := by
      simpa using hSmall
    have hComb := terminatesWith_integerCombine_immediate (env := env) core
      hCombAdapted hCombNotImport hCombInstalled memRel hZeroRel (.heap addr i hdr adm) (.inr rfl)
      hSubSmall (tail := [])
    apply Wasm.wp_call_tw hComb; rintro _ _ ⟨rfl, rfl⟩
    have hResEq := smallIntWord_congr hSubSmall hSmall (by simp)
    rw [hResEq]
    refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- 1-limb allocating `Int.neg`: covers BOTH immediate `-2 ^ 30` → 1-limb `+2 ^ 30` AND
1-limb heap `i` with `2 ^ 30 < |i| < 2 ^ 64` → 1-limb `-i`, allocating 40 bytes. -/
theorem intNeg_oneLimb_alloc_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n) (alloc : AllocOneLimbInstalled sm n)
    {combIdx negIdx : Nat} {combFn negFn : Wasm.Function}
    (hCombAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombNotImport : n.imports[combIdx]? = none)
    (hCombInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    (hNegAdapted : FirTalos.function sm ResidentBigNumeric.intNegFunction = .ok negFn)
    (hNegNotImport : n.imports[negIdx]? = none)
    (hNegInstalled : n.funcs[negIdx - n.imports.length]? = some negFn)
    {s : MemoryState} {store allocStore : Wasm.Store host}
    {w addr : UInt32} {i : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (iRel : IntWordRel s w i)
    (hBig : WordSize.bits32.isSmallInt (-i) = false)
    (hLt : integerMagnitude (-i) < 2 ^ 64)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    let mag64 := UInt64.ofNat (integerMagnitude (-i))
    TerminatesWith env n negIdx store (.i32 w :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker (integerSign (-i))
          (limbLow mag64) (limbHigh mag64)) } ∧
        values = .i32 addr :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hNegAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hNegAdapted
    (instructions_intNeg core.smallMake.makeIntegerAt hCombAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNegNotImport hNegInstalled
  rw [hBody]
  have hP : negFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : negFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : negFn.results.length = 1 := by rw [resultsEq]; rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intNegProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  cases iRel with
  | immediate _ hI =>
    have hOdd : (1 : UInt32) &&& smallIntWord i hI = 1 := by
      rw [UInt32.and_comm]; exact smallIntWord_and_one i hI
    have hIsMin : i = -(2 ^ 30 : Int) := by
      have hB := smallInt_bounds hI
      by_contra hNe
      have hSm : WordSize.bits32.isSmallInt (-i) = true := (isSmallInt_iff (-i)).mpr (by omega)
      rw [hSm] at hBig; cases hBig
    have hWordMin : smallIntWord i hI = 2147483649 :=
      (smallIntWord_eq_minInt_iff hI).mpr hIsMin
    have hFold : UInt32.ofNat (Word32.encodeImmediate (WordSize.bits32.encodeSmallIntPayload i)
        (smallInt_bound i)).value = smallIntWord i hI := rfl
    apply Wasm.wp_iff_cons rfl
    rw [hFold, hOdd, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, Wasm.wp_const_cons, Wasm.wp_eq_cons]
    apply Wasm.wp_iff_cons rfl
    rw [hWordMin, ifTrue rfl, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons]
    have hMk := terminatesWith_makeInteger_alloc (env := env) core.smallMake alloc
      (store := store) (store1 := allocStore) (sign := 0) (low := 1073741824) (high := 0)
      (addr := addr) (tail := []) (.inl rfl) (.inr (by decide)) hAllocRun hBounds
    apply Wasm.wp_call_tw hMk; rintro _ _ ⟨rfl, rfl⟩
    have hPagesPos : 0 < (writeOneLimbMem allocStore.mem addr ObjectKind.integer.code liveFlag 1
        integerSignMagnitudeMarker 0 1073741824 0).pages := by
      rw [writeOneLimbMem_pages]; omega
    refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
    have hSgn0 : integerSign (-i) = 0 := by subst hIsMin; decide
    have hLoMin : limbLow (UInt64.ofNat (integerMagnitude (-i))) = 1073741824 := by subst hIsMin; decide
    have hHiMin : limbHigh (UInt64.ofNat (integerMagnitude (-i))) = 0 := by subst hIsMin; decide
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR, hSgn0, hLoMin, hHiMin]
  | heap addrI _ hdr adm =>
    have hEven : (1 : UInt32) &&& UInt32.ofNat addrI.value = 0 := by
      have hHeap := (MemoryState.PrefixExtension.readLiveHeader_facts _ addrI hdr adm.headerRead).1
      exact ResidentBigNumeric.heapWord_selected addrI hHeap
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, List.getElem?_cons_zero]
    have hZeroSmall : WordSize.bits32.isSmallInt 0 = true := by decide
    have hZeroRel : IntWordRel s 1 0 := by
      rw [← smallIntWord_zero]; exact .immediate 0 hZeroSmall
    have hSubBig : WordSize.bits32.isSmallInt (if (1 : UInt32) = 0 then 0 + i else 0 - i) = false := by
      simpa using hBig
    have hSubLt : integerMagnitude (if (1 : UInt32) = 0 then 0 + i else 0 - i) < 2 ^ 64 := by
      simpa using hLt
    have hComb := terminatesWith_integerCombine_oneLimb_alloc (env := env) core alloc
      hCombAdapted hCombNotImport hCombInstalled memRel hZeroRel (.heap addrI i hdr adm) (.inr rfl)
      hSubBig hSubLt hAllocRun hBounds (tail := [])
    apply Wasm.wp_call_tw hComb; rintro _ _ ⟨rfl, rfl⟩
    have hPagesPos : 0 < (writeOneLimbMem allocStore.mem addr ObjectKind.integer.code liveFlag 1
        integerSignMagnitudeMarker (integerSign (if (1 : UInt32) = 0 then 0 + i else 0 - i))
        (limbLow (UInt64.ofNat (integerMagnitude (if (1 : UInt32) = 0 then 0 + i else 0 - i))))
        (limbHigh (UInt64.ofNat (integerMagnitude (if (1 : UInt32) = 0 then 0 + i else 0 - i))))).pages := by
      rw [writeOneLimbMem_pages]; omega
    refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-! ### 5.4 `Int.negSucc` (`ResidentBigNumeric.intNegSuccFunction`): Single-Block Refinement -/

/-- Positive structural guarantee (`FIR-BUG-wasm-none-int-negsucc-heap-leak` fixed):
`ResidentBigNumeric.intNegSuccFunction` allocates a single negative `Integer` directly
and makes ZERO calls to `Nat.add`, `Int.ofNat`, or `integerCombine`. -/
theorem intNegSucc_single_block_no_intermediate_calls :
    FirTalos.Binary.HelperStays.Calls
      (fun name =>
        name ≠ ResidentBigNumeric.externalName `Nat.add ∧
        name ≠ ResidentBigNumeric.externalName `Int.ofNat ∧
        name ≠ ResidentBigNumeric.integerCombineName)
      ResidentBigNumeric.intNegSuccFunction.body := by
  have hCheck :
      callsWithinNames
        [ResidentNumeric.makeIntegerName, ResidentBigNumeric.validateNaturalName,
         ResidentBigNumeric.naturalCountName, ResidentBigNumeric.sumCarryFromName,
         ResidentBigNumeric.allocateName, ResidentBigNumeric.writeSumFromName]
        ResidentBigNumeric.intNegSuccFunction.body = true := by
    decide +kernel
  refine FirTalos.Binary.HelperStays.Calls.imp ?_ _ (calls_of_callsWithinNames _ _ hCheck)
  intro n hn
  rw [bigExtName_natAdd, bigExtName_intOfNat]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def intNegSuccProgram
    (makeIntIdx valNatIdx natCntIdx sumCarryIdx allocObjIdx writeSumIdx : Nat) : Wasm.Program := [
  .localGet 0, .const 1, .and,
  .iff 0 0
    ([.const 1, .localGet 0, .const 1, .shrU, .const 1, .add, .const 0, .call makeIntIdx] ++
      retypeRawProgram 1 2 3)
    [.localGet 0, .call valNatIdx,
     .localGet 0, .call natCntIdx, .localSet 4,
     .localGet 0, .const 0, .const 3, .const 0, .const 0, .localGet 4, .const 0,
     .call sumCarryIdx, .localSet 5,
     .localGet 4, .localGet 5, .add, .localSet 6,
     .const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 1,
     .localGet 6, .call allocObjIdx, .localSet 1,
     .localGet 0, .const 0, .const 3, .const 0, .localGet 1, .const 0, .localGet 4, .const 0,
     .call writeSumIdx, .localSet 7,
     .localGet 7, .localGet 5, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
     .localGet 5,
     .iff 0 0
       [.localGet 4, .localGet 4, .add, .localSet 8,
        .localGet 8, .localGet 8, .add, .localSet 8,
        .localGet 8, .localGet 8, .add, .localSet 8,
        .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 1, .store32 0,
        .localGet 4, .localGet 4, .add, .localSet 8,
        .localGet 8, .localGet 8, .add, .localSet 8,
        .localGet 8, .localGet 8, .add, .localSet 8,
        .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 0, .store32 4]
       [],
     .localGet 1, .extendUI32, .wrapI64, .ret]]

private theorem instructions_intNegSucc {sm : Fir.Wasm.Module}
    {makeIntIdx valNatIdx natCntIdx sumCarryIdx allocObjIdx writeSumIdx : Nat}
    (hMk : FirTalos.callIndex? sm (.declaration ResidentNumeric.makeIntegerName) = some makeIntIdx)
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valNatIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some natCntIdx)
    (hSC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.sumCarryFromName) = some sumCarryIdx)
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocObjIdx)
    (hWS : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeSumFromName) = some writeSumIdx) :
    FirTalos.instructions sm ResidentBigNumeric.intNegSuccFunction []
      ResidentBigNumeric.intNegSuccFunction.body =
      .ok (intNegSuccProgram makeIntIdx valNatIdx natCntIdx sumCarryIdx allocObjIdx writeSumIdx) := by
  let fn := ResidentBigNumeric.intNegSuccFunction
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) valueParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rawLocal = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) objectResultLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) countLocal = some 4 := by decide
  have h5 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) carryLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) resultCountLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) carryExtraLocal = some 7 := by decide
  have h8 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) scaledLocal = some 8 := by decide
  have hRetype : FirTalos.instructions sm fn [none] (retypeRawResult .tobject objectResultLocal) =
      .ok (retypeRawProgram 1 2 3) := by
    simp only [retypeRawResult, retypeRawProgram, ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction,
      h1, h2, h3, Bind.bind, Except.bind, pure, Except.pure]
  have hThen : FirTalos.instructions sm fn [none]
      ([.i32Const .uint32 1, .localGet valueParam, .i32Const .uint32 1, .i32ShrU,
        .i32Const .uint32 1, .i32Add, .i32Const .uint32 0,
        .call (.declaration ResidentNumeric.makeIntegerName)] ++
       retypeRawResult .tobject objectResultLocal) =
      .ok ([.const 1, .localGet 0, .const 1, .shrU, .const 1, .add, .const 0, .call makeIntIdx] ++
        retypeRawProgram 1 2 3) := by
    refine FirTalos.Linking.instructions_append_ok ?_ hRetype
    simp only [FirTalos.instructions, FirTalos.instruction, h0, hMk, Bind.bind, Except.bind, pure, Except.pure]
  have hStore1 : storeConstantLimbPart rawLocal countLocal scaledLocal 1 0 =
      [.localGet countLocal, .localGet countLocal, .i32Add, .localSet scaledLocal,
       .localGet scaledLocal, .localGet scaledLocal, .i32Add, .localSet scaledLocal,
       .localGet scaledLocal, .localGet scaledLocal, .i32Add, .localSet scaledLocal,
       .localGet rawLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet scaledLocal, .i32Add, .i32Const .uint32 1, .i32Store .uint32 (u32 0)] := rfl
  have hStore2 : storeConstantLimbPart rawLocal countLocal scaledLocal 0 4 =
      [.localGet countLocal, .localGet countLocal, .i32Add, .localSet scaledLocal,
       .localGet scaledLocal, .localGet scaledLocal, .i32Add, .localSet scaledLocal,
       .localGet scaledLocal, .localGet scaledLocal, .i32Add, .localSet scaledLocal,
       .localGet rawLocal, .i32Const .uint32 (u32 headerBytes), .i32Add,
       .localGet scaledLocal, .i32Add, .i32Const .uint32 0, .i32Store .uint32 (u32 4)] := rfl
  have hElse1 : FirTalos.instructions sm fn [none]
      ([.localGet valueParam,
        .call (.declaration ResidentBigNumeric.validateNaturalName),
        .localGet valueParam,
        .call (.declaration ResidentBigNumeric.naturalCountName),
        .localSet countLocal,
        .localGet valueParam,
        .i32Const .uint32 0,
        .i32Const .tobject 3,
        .i32Const .uint32 0,
        .i32Const .uint32 0,
        .localGet countLocal,
        .i32Const .uint32 0,
        .call (.declaration ResidentBigNumeric.sumCarryFromName),
        .localSet carryLocal,
        .localGet countLocal,
        .localGet carryLocal,
        .i32Add,
        .localSet resultCountLocal] ++
        allocateIntegerConst 1 resultCountLocal) =
      .ok [.localGet 0, .call valNatIdx,
           .localGet 0, .call natCntIdx, .localSet 4,
           .localGet 0, .const 0, .const 3, .const 0, .const 0, .localGet 4, .const 0,
           .call sumCarryIdx, .localSet 5,
           .localGet 4, .localGet 5, .add, .localSet 6,
           .const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 1,
           .localGet 6, .call allocObjIdx] := by
    simp only [allocateIntegerConst, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction,
      h0, h4, h5, h6, hVal, hCnt, hSC, hAl,
      Bind.bind, Except.bind, pure, Except.pure]
  have hElse2 : FirTalos.instructions sm fn [none]
      ([.localSet rawLocal,
        .localGet valueParam,
        .i32Const .uint32 0,
        .i32Const .tobject 3,
        .i32Const .uint32 0,
        .localGet rawLocal,
        .i32Const .uint32 0,
        .localGet countLocal,
        .i32Const .uint32 0,
        .call (.declaration ResidentBigNumeric.writeSumFromName),
        .localSet carryExtraLocal] ++
        trapUnlessTrue [
          .localGet carryExtraLocal,
          .localGet carryLocal,
          .i32Eq]) =
      .ok [.localSet 1,
           .localGet 0, .const 0, .const 3, .const 0, .localGet 1, .const 0, .localGet 4, .const 0,
           .call writeSumIdx, .localSet 7,
           .localGet 7, .localGet 5, .eq, .const 0, .eq, .iff 0 0 [.unreachable] []] := by
    simp only [trapUnlessTrue, trapWhenTrue, equalsConst, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction,
      h0, h1, h4, h5, h7, hWS,
      Bind.bind, Except.bind, pure, Except.pure]
  have hStore1Ok : FirTalos.instructions sm fn [none, none]
      (storeConstantLimbPart rawLocal countLocal scaledLocal 1 0) =
      .ok [.localGet 4, .localGet 4, .add, .localSet 8,
           .localGet 8, .localGet 8, .add, .localSet 8,
           .localGet 8, .localGet 8, .add, .localSet 8,
           .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 1, .store32 0] := by
    rw [hStore1]
    simp only [u32, show UInt32.ofNat 0 = 0 from rfl, FirTalos.instructions, FirTalos.instruction,
      h1, h4, h8, Bind.bind, Except.bind, pure, Except.pure]
  have hStore2Ok : FirTalos.instructions sm fn [none, none]
      (storeConstantLimbPart rawLocal countLocal scaledLocal 0 4) =
      .ok [.localGet 4, .localGet 4, .add, .localSet 8,
           .localGet 8, .localGet 8, .add, .localSet 8,
           .localGet 8, .localGet 8, .add, .localSet 8,
           .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 0, .store32 4] := by
    rw [hStore2]
    simp only [u32, show UInt32.ofNat 4 = 4 from rfl, FirTalos.instructions, FirTalos.instruction,
      h1, h4, h8, Bind.bind, Except.bind, pure, Except.pure]
  have hStoreBoth : FirTalos.instructions sm fn [none, none]
      (storeConstantLimbPart rawLocal countLocal scaledLocal 1 0 ++
        storeConstantLimbPart rawLocal countLocal scaledLocal 0 4) =
      .ok [.localGet 4, .localGet 4, .add, .localSet 8,
           .localGet 8, .localGet 8, .add, .localSet 8,
           .localGet 8, .localGet 8, .add, .localSet 8,
           .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 1, .store32 0,
           .localGet 4, .localGet 4, .add, .localSet 8,
           .localGet 8, .localGet 8, .add, .localSet 8,
           .localGet 8, .localGet 8, .add, .localSet 8,
           .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 0, .store32 4] :=
    FirTalos.Linking.instructions_append_ok hStore1Ok hStore2Ok
  have hElse3 : FirTalos.instructions sm fn [none]
      ([.localGet carryLocal,
        .ifElse
          (storeConstantLimbPart rawLocal countLocal scaledLocal 1 0 ++
            storeConstantLimbPart rawLocal countLocal scaledLocal 0 4)
          [],
        .localGet rawLocal] ++
        retypeKnownObjectResult) =
      .ok [.localGet 5,
           .iff 0 0
             [.localGet 4, .localGet 4, .add, .localSet 8,
              .localGet 8, .localGet 8, .add, .localSet 8,
              .localGet 8, .localGet 8, .add, .localSet 8,
              .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 1, .store32 0,
              .localGet 4, .localGet 4, .add, .localSet 8,
              .localGet 8, .localGet 8, .add, .localSet 8,
              .localGet 8, .localGet 8, .add, .localSet 8,
              .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 0, .store32 4]
             [],
           .localGet 1, .extendUI32, .wrapI64, .ret] := by
    simp only [retypeKnownObjectResult, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, h1, h5, hStoreBoth,
      Bind.bind, Except.bind, pure, Except.pure]
  have hElse : FirTalos.instructions sm fn [none]
      ([.localGet valueParam,
        .call (.declaration ResidentBigNumeric.validateNaturalName),
        .localGet valueParam,
        .call (.declaration ResidentBigNumeric.naturalCountName),
        .localSet countLocal,
        .localGet valueParam,
        .i32Const .uint32 0,
        .i32Const .tobject 3,
        .i32Const .uint32 0,
        .i32Const .uint32 0,
        .localGet countLocal,
        .i32Const .uint32 0,
        .call (.declaration ResidentBigNumeric.sumCarryFromName),
        .localSet carryLocal,
        .localGet countLocal,
        .localGet carryLocal,
        .i32Add,
        .localSet resultCountLocal] ++
        allocateIntegerConst 1 resultCountLocal ++ [
        .localSet rawLocal,
        .localGet valueParam,
        .i32Const .uint32 0,
        .i32Const .tobject 3,
        .i32Const .uint32 0,
        .localGet rawLocal,
        .i32Const .uint32 0,
        .localGet countLocal,
        .i32Const .uint32 0,
        .call (.declaration ResidentBigNumeric.writeSumFromName),
        .localSet carryExtraLocal] ++
        trapUnlessTrue [
          .localGet carryExtraLocal,
          .localGet carryLocal,
          .i32Eq] ++ [
        .localGet carryLocal,
        .ifElse
          (storeConstantLimbPart rawLocal countLocal scaledLocal 1 0 ++
            storeConstantLimbPart rawLocal countLocal scaledLocal 0 4)
          [],
        .localGet rawLocal] ++
        retypeKnownObjectResult) =
      .ok [.localGet 0, .call valNatIdx,
           .localGet 0, .call natCntIdx, .localSet 4,
           .localGet 0, .const 0, .const 3, .const 0, .const 0, .localGet 4, .const 0,
           .call sumCarryIdx, .localSet 5,
           .localGet 4, .localGet 5, .add, .localSet 6,
           .const ObjectKind.integer.code, .const integerSignMagnitudeMarker, .const 1,
           .localGet 6, .call allocObjIdx, .localSet 1,
           .localGet 0, .const 0, .const 3, .const 0, .localGet 1, .const 0, .localGet 4, .const 0,
           .call writeSumIdx, .localSet 7,
           .localGet 7, .localGet 5, .eq, .const 0, .eq, .iff 0 0 [.unreachable] [],
           .localGet 5,
           .iff 0 0
             [.localGet 4, .localGet 4, .add, .localSet 8,
              .localGet 8, .localGet 8, .add, .localSet 8,
              .localGet 8, .localGet 8, .add, .localSet 8,
              .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 1, .store32 0,
              .localGet 4, .localGet 4, .add, .localSet 8,
              .localGet 8, .localGet 8, .add, .localSet 8,
              .localGet 8, .localGet 8, .add, .localSet 8,
              .localGet 1, .const (UInt32.ofNat headerBytes), .add, .localGet 8, .add, .const 0, .store32 4]
             [],
           .localGet 1, .extendUI32, .wrapI64, .ret] := by
    have hJoin := FirTalos.Linking.instructions_append_ok
      (FirTalos.Linking.instructions_append_ok hElse1 hElse2) hElse3
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hJoin
  have hBodyEq : fn.body = [
      .localGet valueParam, .i32Const .uint32 1, .i32And,
      .ifElse
        ([.i32Const .uint32 1, .localGet valueParam, .i32Const .uint32 1, .i32ShrU,
          .i32Const .uint32 1, .i32Add, .i32Const .uint32 0,
          .call (.declaration ResidentNumeric.makeIntegerName)] ++
         retypeRawResult .tobject objectResultLocal)
        ([.localGet valueParam,
          .call (.declaration ResidentBigNumeric.validateNaturalName),
          .localGet valueParam,
          .call (.declaration ResidentBigNumeric.naturalCountName),
          .localSet countLocal,
          .localGet valueParam,
          .i32Const .uint32 0,
          .i32Const .tobject 3,
          .i32Const .uint32 0,
          .i32Const .uint32 0,
          .localGet countLocal,
          .i32Const .uint32 0,
          .call (.declaration ResidentBigNumeric.sumCarryFromName),
          .localSet carryLocal,
          .localGet countLocal,
          .localGet carryLocal,
          .i32Add,
          .localSet resultCountLocal] ++
          allocateIntegerConst 1 resultCountLocal ++ [
          .localSet rawLocal,
          .localGet valueParam,
          .i32Const .uint32 0,
          .i32Const .tobject 3,
          .i32Const .uint32 0,
          .localGet rawLocal,
          .i32Const .uint32 0,
          .localGet countLocal,
          .i32Const .uint32 0,
          .call (.declaration ResidentBigNumeric.writeSumFromName),
          .localSet carryExtraLocal] ++
          trapUnlessTrue [
            .localGet carryExtraLocal,
            .localGet carryLocal,
            .i32Eq] ++ [
          .localGet carryLocal,
          .ifElse
            (storeConstantLimbPart rawLocal countLocal scaledLocal 1 0 ++
              storeConstantLimbPart rawLocal countLocal scaledLocal 0 4)
            [],
          .localGet rawLocal] ++
          retypeKnownObjectResult)] := rfl
  show FirTalos.instructions sm fn [] fn.body = _
  rw [hBodyEq]
  simp only [intNegSuccProgram, FirTalos.instructions, FirTalos.instruction, h0, hThen, hElse,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Non-allocating `Int.negSucc`: for `v < 2 ^ 30`, returns `smallIntWord (Int.negSucc v)`
with 0 allocations and unchanged store. -/
theorem intNegSucc_immediate_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (smallMake : SmallMakeInstalled sm n)
    {negSuccIdx valNatIdx natCntIdx sumCarryIdx allocObjIdx writeSumIdx : Nat}
    {negSuccFn : Wasm.Function}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valNatIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some natCntIdx)
    (hSC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.sumCarryFromName) = some sumCarryIdx)
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocObjIdx)
    (hWS : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeSumFromName) = some writeSumIdx)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intNegSuccFunction = .ok negSuccFn)
    (hNotImport : n.imports[negSuccIdx]? = none)
    (hInstalled : n.funcs[negSuccIdx - n.imports.length]? = some negSuccFn)
    {s : MemoryState} {store : Wasm.Store host}
    {w : UInt32} {v : Nat} {tail : List Value}
    (hPagesPos : 0 < store.mem.pages)
    (vRel : NatWordRel s w v)
    (hSmall : WordSize.bits32.isSmallInt (Int.negSucc v) = true) :
    TerminatesWith env n negSuccIdx store (.i32 w :: tail)
      (fun final values => final = store ∧ values = .i32 (smallIntWord (Int.negSucc v) hSmall) :: tail) := by
  have hBnd := smallInt_bounds hSmall
  have hVLt30 : v < 2 ^ 30 := by omega
  cases vRel with
  | heap addr _ hdr adm =>
    have hGe : 2 ^ 31 ≤ v := by
      have := adm.heapBacked
      have : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := by decide
      omega
    omega
  | immediate _ hImm =>
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature hAdapted
    have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
      (instructions_intNegSucc smallMake.makeIntegerAt hVal hCnt hSC hAl hWS)
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
    rw [hBody]
    have hP : negSuccFn.params.length = 1 := by rw [paramsEq]; rfl
    have hL : negSuccFn.locals.map Wasm.ValueType.zero =
        [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
      rw [localsEq]; rfl
    have hR : negSuccFn.results.length = 1 := by rw [resultsEq]; rfl
    have hOdd : (1 : UInt32) &&& smallNatWord v hImm = 1 := by
      rw [UInt32.and_comm]; exact smallNatWord_and_one v hImm
    have hSucc : (1 : UInt32) + (smallNatWord v hImm >>> 1) = UInt32.ofNat (v + 1) := by
      rw [smallNatWord_shr_one v hImm]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),
          UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
      have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1]; omega
    have hLowToNat : (UInt32.ofNat (v + 1)).toNat = v + 1 :=
      UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
    have hFold : UInt32.ofNat (Word32.encodeImmediate v hImm).value = smallNatWord v hImm := rfl
    obtain ⟨hSmall', hMk⟩ := terminatesWith_makeInteger_immediate (env := env) smallMake
      (store := store) (sign := 1) (low := UInt32.ofNat (v + 1)) (.inr rfl)
      (by rw [hLowToNat]; have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1]; omega) (tail := [])
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, intNegSuccProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rw [hFold, hOdd, ifTrue (by decide : (1 : UInt32) ≠ 0)]
    simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero,
      Wasm.wp_shrU_cons, Wasm.wp_add_cons]
    rw [show (1 % 32 : UInt32) = 1 from rfl, hSucc]
    apply Wasm.wp_call_tw hMk; rintro _ _ ⟨rfl, rfl⟩
    have hEq := smallIntWord_congr hSmall' hSmall (by
      rw [ifFalse (by decide : (1 : UInt32) ≠ 0), hLowToNat, intNegSucc_eq_neg_succ])
    rw [hEq]
    refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
    simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- 1-limb allocating `Int.negSucc` on immediate `Nat` in `[2^30, 2^31)`: allocates 40 bytes
with zero leaks and writes the canonical 1-limb `Integer` for `-(v + 1)`. -/
theorem intNegSucc_immediate_alloc_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (smallMake : SmallMakeInstalled sm n) (alloc : AllocOneLimbInstalled sm n)
    {negSuccIdx valNatIdx natCntIdx sumCarryIdx allocObjIdx writeSumIdx : Nat}
    {negSuccFn : Wasm.Function}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valNatIdx)
    (hCnt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some natCntIdx)
    (hSC : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.sumCarryFromName) = some sumCarryIdx)
    (hAl : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocObjIdx)
    (hWS : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.writeSumFromName) = some writeSumIdx)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intNegSuccFunction = .ok negSuccFn)
    (hNotImport : n.imports[negSuccIdx]? = none)
    (hInstalled : n.funcs[negSuccIdx - n.imports.length]? = some negSuccFn)
    {store allocStore : Wasm.Store host}
    {addr : UInt32} {v : Nat} {tail : List Value}
    (hImm : v ≤ Fir.LeanIR.Impure.maxTaggedPayload) (hGe : 2 ^ 30 ≤ v)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    TerminatesWith env n negSuccIdx store (.i32 (smallNatWord v hImm) :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker 1
          (UInt32.ofNat (v + 1)) 0) } ∧
        values = .i32 addr :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
    (instructions_intNegSucc smallMake.makeIntegerAt hVal hCnt hSC hAl hWS)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
  rw [hBody]
  have hP : negSuccFn.params.length = 1 := by rw [paramsEq]; rfl
  have hL : negSuccFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
    rw [localsEq]; rfl
  have hR : negSuccFn.results.length = 1 := by rw [resultsEq]; rfl
  have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := by decide
  have hOdd : (1 : UInt32) &&& smallNatWord v hImm = 1 := by
    rw [UInt32.and_comm]; exact smallNatWord_and_one v hImm
  have hSucc : (1 : UInt32) + (smallNatWord v hImm >>> 1) = UInt32.ofNat (v + 1) := by
    rw [smallNatWord_shr_one v hImm]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),
        UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
    have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1]; omega
  have hLowToNat : (UInt32.ofNat (v + 1)).toNat = v + 1 :=
    UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)
  have hMk := terminatesWith_makeInteger_alloc (env := env) smallMake alloc
    (store := store) (store1 := allocStore) (sign := 1) (low := UInt32.ofNat (v + 1)) (high := 0)
    (addr := addr) (tail := []) (.inr rfl)
    (.inr (by rw [hLowToNat]; have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1]; omega))
    hAllocRun hBounds
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intNegSuccProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero,
    Wasm.wp_const_cons, Wasm.wp_and_cons]
  apply Wasm.wp_iff_cons rfl
  rw [hOdd, ifTrue (by decide : (1 : UInt32) ≠ 0)]
  simp only [Wasm.wp_const_cons, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero,
    Wasm.wp_shrU_cons, Wasm.wp_add_cons]
  rw [show (1 % 32 : UInt32) = 1 from rfl, hSucc]
  apply Wasm.wp_call_tw hMk; rintro _ _ ⟨rfl, rfl⟩
  have hPagesPos : 0 < (writeOneLimbMem allocStore.mem addr ObjectKind.integer.code liveFlag 1
      integerSignMagnitudeMarker 1 (UInt32.ofNat (v + 1)) 0).pages := by
    rw [writeOneLimbMem_pages]; omega
  refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

private theorem terminatesWith_allocateObject_oneLimb
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    {allocFnIdx rawAllocIdx : Nat} {allocObjFn : Wasm.Function}
    {store allocStore : Wasm.Store host}
    {kind marker sign addr : UInt32} {tail : List Value}
    (hRawAt : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some rawAllocIdx)
    (hObjAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok allocObjFn)
    (hObjNotImport : n.imports[allocFnIdx]? = none)
    (hObjFound : n.funcs[allocFnIdx - n.imports.length]? = some allocObjFn)
    (hAllocRun : TerminatesWith env n rawAllocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hBounds : addr.toNat + headerBytes ≤ allocStore.mem.pages * wasmPageBytes) :
    TerminatesWith env n allocFnIdx store
      ([.i32 1, .i32 sign, .i32 marker, .i32 kind] ++ tail)
      (fun final values =>
        final = ResidentBigNumericAllocator.writeHeaderStore allocStore addr kind marker sign 1 ∧
        values = .i32 addr :: tail) := by
  obtain ⟨oomIdx, _, hShape⟩ :=
    ResidentBigNumericAllocator.adaptedAllocateObjectFunction_eq hRawAt hObjAdapted
  rw [hShape] at hObjFound
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hObjNotImport hObjFound
  have hReq : UInt32.ofNat headerBytes + ResidentBigNumericAllocator.scale8Word 1 = 40 := by
    decide
  have hEntry :
      (ResidentBigNumericAllocator.allocateObjectTargetFunction rawAllocIdx oomIdx
        (FirTalos.functionTerminal sm ResidentBigNumeric.allocateFunction)).toLocals
        ((([Value.i32 1, Value.i32 sign, Value.i32 marker, Value.i32 kind] ++ tail).take
          (ResidentBigNumericAllocator.allocateObjectTargetFunction rawAllocIdx oomIdx
            (FirTalos.functionTerminal sm ResidentBigNumeric.allocateFunction)).numParams).reverse) =
        ResidentBigNumericAllocator.allocateObjectEntry kind marker sign 1 := by
    simp [ResidentBigNumericAllocator.allocateObjectTargetFunction,
      ResidentBigNumericAllocator.allocateObjectEntry, Wasm.Function.toLocals,
      Wasm.Function.numParams, Wasm.ValueType.zero]
  rw [hEntry]
  let targetFn := ResidentBigNumericAllocator.allocateObjectTargetFunction rawAllocIdx oomIdx
    (FirTalos.functionTerminal sm ResidentBigNumeric.allocateFunction)
  have hCore := ResidentBigNumericAllocator.wp_allocateObjectProgram (env := env)
    (module := n) (allocatorIndex := rawAllocIdx) (oomIndex := oomIdx)
    (kind := kind) (marker := marker) (sign := sign) (count := 1) (address := addr)
    (store := store) (allocatedStore := allocStore)
    (Q := fun c => c = .Return
      (ResidentBigNumericAllocator.writeHeaderStore allocStore addr kind marker sign 1)
      [.i32 addr])
    (by decide) (by rwa [hReq]) hBounds rfl
  have hFull : Wasm.wp n targetFn.body
      (fun c => c = .Return
        (ResidentBigNumericAllocator.writeHeaderStore allocStore addr kind marker sign 1)
        [.i32 addr])
      store (ResidentBigNumericAllocator.allocateObjectEntry kind marker sign 1) env := by
    change Wasm.wp n (ResidentBigNumericAllocator.allocateObjectProgram rawAllocIdx oomIdx ++
      FirTalos.functionTerminal sm ResidentBigNumeric.allocateFunction) _ _ _ _
    exact FirTalos.Correctness.Wasm.wp_append_of_no_fallthrough (by intros; simp) hCore
  apply Wasm.wp.conseq _ hFull
  intro c hc; subst hc
  simp [FirTalos.Correctness.FunctionBodyPost,
    ResidentBigNumericAllocator.allocateObjectTargetFunction, Wasm.Function.numParams]

private theorem writeSumFinalStore_writeHeaderStore_eq_writeOneLimbMem
    {host : Type} (allocStore : Wasm.Store host) (addr kind marker sign lo hi : UInt32) :
    ResidentNat.writeSumFinalStore
      (ResidentBigNumericAllocator.writeHeaderStore allocStore addr kind marker sign 1)
      addr 0 lo hi =
    { allocStore with mem := writeOneLimbMem allocStore.mem addr kind liveFlag 1 marker sign lo hi } := by
  have hScale0 : ResidentPrimitives.scale8Word 0 = 0 := by decide
  have hBase0 : ResidentNat.checkedLimbBase addr 0 = addr + 32 := by
    simp only [ResidentNat.checkedLimbBase, ResidentNat.checkedScale8Word, hScale0,
      show UInt32.ofNat headerBytes = 32 from rfl, UInt32.zero_add, UInt32.add_comm]
  have hAdd36 : addr + 32 + UInt32.ofNat 4 = addr + 36 := by
    rw [UInt32.add_assoc]; rfl
  have hScale : ResidentBigNumericAllocator.scale8Word 1 + UInt32.ofNat headerBytes = 40 := by
    decide
  have h0 : UInt32.ofNat headerKindOffset = 0 := rfl
  have h4 : UInt32.ofNat headerFlagsOffset = 4 := rfl
  have h8 : UInt32.ofNat headerRefCountOffset = 8 := rfl
  have h12 : UInt32.ofNat headerAllocationBytesOffset = 12 := rfl
  have h16 : UInt32.ofNat headerAux0Offset = 16 := rfl
  have h20 : UInt32.ofNat headerAux1Offset = 20 := rfl
  have h24 : UInt32.ofNat headerAux2Offset = 24 := rfl
  have h28 : UInt32.ofNat headerAux3Offset = 28 := rfl
  have hZ : UInt32.ofNat 0 = 0 := rfl
  simp only [ResidentNat.writeSumFinalStore, ResidentNat.writeSumLowStore,
    ResidentBigNumericAllocator.writeHeaderStore, ResidentMemoryRel.write32Store,
    writeOneLimbMem, hBase0, hAdd36, hScale, h0, h4, h8, h12, h16, h20, h24, h28, hZ,
    UInt32.add_zero]

private theorem memStateOf_memRel_prefix
    {host : Type} {s : MemoryState} {store : Wasm.Store host} {mem' : Wasm.Mem}
    (memRel : ResidentMemoryRel s store.mem)
    (hPagesLe : store.mem.pages ≤ mem'.pages)
    (hPagesCap : mem'.pages * wasmPageBytes ≤ UInt32.size)
    (hBelow : ∀ x, x < s.heapCursor → mem'.bytes x = store.mem.bytes x)
    (hCurLe : s.heapCursor ≤ s.memory.size) :
    ∃ s' : MemoryState, ResidentMemoryRel s' mem' ∧ s.PrefixExtension s' := by
  let bytes' : LinearMemory := Array.ofFn (fun i : Fin (mem'.pages * wasmPageBytes) => mem'.bytes i.1)
  let s' : MemoryState := { s with memory := bytes' }
  have hSz' : s'.memory.size = mem'.pages * wasmPageBytes := Array.size_ofFn
  have hMemRel' : ResidentMemoryRel s' mem' := {
    size_eq := hSz'
    size_le := by rw [hSz']; exact hPagesCap
    byte_eq := fun x hx => by
      have hx' : x < mem'.pages * wasmPageBytes := by rw [hSz'] at hx; exact hx
      change mem'.bytes x = bytes'[x]'(by simp [bytes', hx'])
      simp [bytes']
  }
  have hExt : s.PrefixExtension s' := {
    cursor := Nat.le_refl _
    memorySize := by
      rw [memRel.size_eq, hSz']
      exact Nat.mul_le_mul_right wasmPageBytes hPagesLe
    readByte := fun x hx => by
      have hxS : x < s.memory.size := Nat.lt_of_lt_of_le hx hCurLe
      have hxS' : x < s'.memory.size := by
        rw [hSz']; rw [memRel.size_eq] at hxS
        exact Nat.lt_of_lt_of_le hxS (Nat.mul_le_mul_right wasmPageBytes hPagesLe)
      simp only [LinearMemory.readByte, Array.getElem?_eq_getElem hxS, Array.getElem?_eq_getElem hxS',
        Except.ok.injEq]
      have hb1 := memRel.byte_eq x hxS
      have hb2 := hMemRel'.byte_eq x hxS'
      rw [← hb2, ← hb1, hBelow x hx]
  }
  exact ⟨s', hMemRel', hExt⟩

private theorem addLimbWords_one_succ {v : Nat} (hLt : v + 1 < 2 ^ 64) :
    ResidentNat.addLimbWords (magLimbWords v 1) (magLimbWords 1 1) 0 =
      ([(limbLow (UInt64.ofNat (v + 1)), limbHigh (UInt64.ofNat (v + 1)))], 0) := by
  have hVLt : v < 2 ^ 64 := by omega
  have h1Lt : (1 : Nat) < 2 ^ 64 := by decide
  have hLV : (naturalLimbs v).length = 1 := naturalLimbs_length_one_of_lt_pow64 hVLt
  have hL1 : (naturalLimbs 1).length = 1 := naturalLimbs_length_one_of_lt_pow64 h1Lt
  have hSpec := ResidentNat.addLimbWords_spec (magLimbWords v 1) (magLimbWords 1 1) 0
    (by simp [magLimbWords_length]) (.inl rfl)
  have hValV := limbWordsListValue_magLimbWords v 1 (by rw [hLV])
  have hVal1 := limbWordsListValue_magLimbWords 1 1 (by rw [hL1])
  rw [hValV, hVal1, magLimbWords_length] at hSpec
  have h0 : (0 : UInt32).toNat = 0 := rfl
  rw [h0, Nat.add_zero] at hSpec
  have hC0 : (ResidentNat.addLimbWords (magLimbWords v 1) (magLimbWords 1 1) 0).2 = 0 := by
    rcases hSpec.2 with hZ | hOne
    · exact hZ
    · rw [hOne] at hSpec; have h1 : (1 : UInt32).toNat = 1 := rfl; rw [h1] at hSpec; omega
  have hLen : (ResidentNat.addLimbWords (magLimbWords v 1) (magLimbWords 1 1) 0).1.length = 1 := by
    rw [ResidentNat.addLimbWords_length (magLimbWords v 1) (magLimbWords 1 1) 0
      (by simp [magLimbWords_length]), magLimbWords_length]
  cases hRes : ResidentNat.addLimbWords (magLimbWords v 1) (magLimbWords 1 1) 0 with
  | mk ws carry =>
    rw [hRes] at hC0 hLen hSpec
    dsimp only at hC0 hLen hSpec
    subst hC0
    cases ws with
    | nil => simp at hLen
    | cons p ps =>
      cases ps with
      | cons _ _ => simp at hLen
      | nil =>
        rcases p with ⟨lo, hi⟩
        simp only [ResidentNat.limbWordsListValue, ResidentNat.limbWordsValue,
          ResidentNat.naturalWordsValue, h0, Nat.add_zero, Nat.mul_zero] at hSpec
        have hEqNat : lo.toNat + 2 ^ 32 * hi.toNat = v + 1 := by omega
        have hLoLt : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
        have hHiLt : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
        have hLoEq : lo = limbLow (UInt64.ofNat (v + 1)) := by
          apply UInt32.toNat_inj.mp
          unfold limbLow
          rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hLt)]
          omega
        have hHiEq : hi = limbHigh (UInt64.ofNat (v + 1)) := by
          apply UInt32.toNat_inj.mp
          unfold limbHigh
          have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
          rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
            UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using hLt),
            h32, Nat.shiftRight_eq_div_pow]
          have hDiv : (v + 1) / 2 ^ 32 = hi.toNat := by omega
          rw [hDiv, Nat.mod_eq_of_lt hHiLt]
        rw [hLoEq, hHiEq]

/-- **Single-Block Heap `Int.negSucc` Refinement (`FIR-BUG-wasm-none-int-negsucc-heap-leak` fixed):**
On any canonical 1-limb heap `BigNat` (`2^31 ≤ v`, `v + 1 < 2^64`),
`ResidentBigNumeric.intNegSuccFunction` allocates a **single** 40-byte negative `Integer`
directly via `allocateFunction` + `writeSumFromFunction` (ZERO intermediate `Nat.add` /
`Int.ofNat` / `integerCombine` allocations!), writing `-(v + 1)` with exact 1-limb layout. -/
theorem intNegSucc_heap_oneLimb_alloc_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (natCore : NatDecisionCoreInstalled sm n) (combCore : IntCombineCoreInstalled sm n)
    (alloc : AllocOneLimbInstalled sm n)
    {negSuccIdx : Nat} {negSuccFn allocObjFn writeSumFn : Wasm.Function}
    (hObjAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok allocObjFn)
    (hObjNotImport : n.imports[combCore.allocateIdx]? = none)
    (hObjFound : n.funcs[combCore.allocateIdx - n.imports.length]? = some allocObjFn)
    (hWSAdapted : FirTalos.function sm ResidentBigNumeric.writeSumFromFunction = .ok writeSumFn)
    (hWSNotImport : n.imports[combCore.writeSumFromIdx]? = none)
    (hWSFound : n.funcs[combCore.writeSumFromIdx - n.imports.length]? = some writeSumFn)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intNegSuccFunction = .ok negSuccFn)
    (hNotImport : n.imports[negSuccIdx]? = none)
    (hInstalled : n.funcs[negSuccIdx - n.imports.length]? = some negSuccFn)
    {s : MemoryState} {store allocStore : Wasm.Store host}
    {w addr : UInt32} {v : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hCurLe : s.heapCursor ≤ s.memory.size)
    (vRel : NatWordRel s w v)
    (hHeap : Fir.LeanIR.Impure.maxTaggedPayload < v) (hLt : v + 1 < 2 ^ 64)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hPagesLe : store.mem.pages ≤ allocStore.mem.pages)
    (hPagesCap : allocStore.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hAddrGe : s.heapCursor ≤ addr.toNat)
    (hBelowAlloc : ∀ x, x < s.heapCursor → allocStore.mem.bytes x = store.mem.bytes x)
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    TerminatesWith env n negSuccIdx store (.i32 w :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker 1
          (limbLow (UInt64.ofNat (v + 1))) (limbHigh (UInt64.ofNat (v + 1)))) } ∧
        values = .i32 addr :: tail) := by
  cases vRel with
  | immediate _ hImm => omega
  | heap addrW _ hdrW admW =>
    have hWRel : NatWordRel s (UInt32.ofNat addrW.value) v := .heap addrW v hdrW admW
    have hMagV : MagWordRel s 0 (UInt32.ofNat addrW.value) v := .inl ⟨rfl, hWRel⟩
    have hImm1 : (1 : Nat) ≤ Fir.LeanIR.Impure.maxTaggedPayload := by decide
    have hW1 : smallNatWord 1 hImm1 = 3 := rfl
    have hMag1 : MagWordRel s 0 3 1 := .inl ⟨rfl, hW1 ▸ .immediate 1 hImm1⟩
    have hEven : (1 : UInt32) &&& UInt32.ofNat addrW.value = 0 := by
      have hCls := (MemoryState.PrefixExtension.readLiveHeader_facts s addrW hdrW admW.headerRead).1
      have hMod2 : addrW.value % 2 = 0 := by
        unfold Word32.classify at hCls
        split at hCls
        · cases hCls
        · split at hCls
          · cases hCls
          · omega
      have hLt32 : addrW.value < UInt32.size := addrW.isLt
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_and, UInt32.toNat_ofNat_of_lt' hLt32]
      have h1 : (1 : UInt32).toNat = 1 := rfl
      have h0 : (0 : UInt32).toNat = 0 := rfl
      rw [h1, h0, Nat.and_comm, Nat.and_one_is_mod]
      exact hMod2
    have hVLt : v < 2 ^ 64 := by omega
    have hLen1 : (naturalLimbs v).length = 1 := naturalLimbs_length_one_of_lt_pow64 hVLt
    have hAdd1 := addLimbWords_one_succ hLt
    have hCarry0 : (ResidentNat.addLimbWords (magLimbWords v 1) (magLimbWords 1 1) 0).2 = 0 := by
      rw [hAdd1]
    obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
      FirTalos.Correctness.function_preserves_signature hAdapted
    have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
      (instructions_intNegSucc combCore.smallMake.makeIntegerAt
        natCore.validateNaturalAt natCore.naturalCountAt
        combCore.sumCarryAt combCore.allocateAt combCore.writeSumFromAt)
    apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
    rw [hBody]
    have hP : negSuccFn.params.length = 1 := by rw [paramsEq]; rfl
    have hL : negSuccFn.locals.map Wasm.ValueType.zero =
        [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by
      rw [localsEq]; rfl
    have hR : negSuccFn.results.length = 1 := by rw [resultsEq]; rfl
    simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
      List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, intNegSuccProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
      List.length_cons, List.length_nil, List.getElem?_cons_zero,
      Wasm.wp_const_cons, Wasm.wp_and_cons]
    apply Wasm.wp_iff_cons rfl
    rw [hEven, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero]
    have hValRun := terminatesWith_validateNatural (env := env) natCore memRel hWRel (tail := [])
    apply Wasm.wp_call_tw hValRun; rintro _ _ ⟨hEq1, rfl⟩; rw [hEq1]
    simp only [Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons, List.length_nil,
      Nat.zero_lt_succ, ite_true, List.getElem?_cons_zero]
    have hCntRun := terminatesWith_naturalCount (env := env)
      natCore.toCompareCoreInstalled memRel hWRel (tail := [])
    rw [hLen1, show UInt32.ofNat 1 = 1 from rfl] at hCntRun
    apply Wasm.wp_call_tw hCntRun; rintro _ _ ⟨hEq2, rfl⟩; rw [hEq2]
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, List.length_cons, List.length_nil,
      show ¬ (4 < 1) by decide, show 4 < 1 + 8 by decide, show 4 - 1 = 3 by decide,
      Nat.zero_lt_succ, ↓reduceIte,
      List.set_cons_succ, List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    have hSCRun := terminatesWith_sumCarryFrom_mag (env := env)
      combCore.decCore.toCompareCoreInstalled
      combCore.sumCarryAdapted combCore.sumCarryNotImport combCore.sumCarryFound
      memRel hMagV hMag1 (count := 1) (tail := [])
    rw [show (1 : UInt32).toNat = 1 from rfl, hCarry0] at hSCRun
    apply Wasm.wp_call_tw hSCRun; rintro _ _ ⟨hEq3, rfl⟩; rw [hEq3]
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_add_cons, Wasm.wp_const_cons, List.length_cons, List.length_nil,
      show ¬ (4 < 1) by decide, show 4 < 1 + 8 by decide, show 4 - 1 = 3 by decide,
      show ¬ (5 < 1) by decide, show 5 < 1 + 8 by decide, show 5 - 1 = 4 by decide,
      show ¬ (6 < 1) by decide, show 6 < 1 + 8 by decide, show 6 - 1 = 5 by decide,
      ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [show (0 : UInt32) + 1 = 1 by decide]
    have hAllocObj := terminatesWith_allocateObject_oneLimb (env := env)
      (kind := ObjectKind.integer.code) (marker := integerSignMagnitudeMarker) (sign := 1)
      alloc.allocAt hObjAdapted hObjNotImport hObjFound hAllocRun
      (by unfold headerBytes wasmPageBytes; omega) (tail := [])
    apply Wasm.wp_call_tw hAllocObj; rintro _ _ ⟨rfl, rfl⟩
    let hdrStore := ResidentBigNumericAllocator.writeHeaderStore allocStore addr
      ObjectKind.integer.code integerSignMagnitudeMarker 1 1
    have hHdrPages : hdrStore.mem.pages = allocStore.mem.pages := by
      simp [hdrStore, ResidentBigNumericAllocator.writeHeaderStore, ResidentMemoryRel.write32Store]
    have hHdrBelow : ∀ x, x < s.heapCursor → hdrStore.mem.bytes x = store.mem.bytes x := by
      intro x hx
      have hFit : addr.toNat + 32 ≤ UInt32.size := by
        have := hPagesCap; unfold wasmPageBytes at this; omega
      have hAdd : ∀ (d : UInt32) (k : Nat), d.toNat = k → k ≤ 28 → (addr + d).toNat = addr.toNat + k :=
        fun d k hk hle => by rw [UInt32.toNat_add, hk, Nat.mod_eq_of_lt (by unfold UInt32.size at hFit; omega)]
      have hOut : hdrStore.mem.bytes x = allocStore.mem.bytes x := by
        unfold hdrStore ResidentBigNumericAllocator.writeHeaderStore ResidentMemoryRel.write32Store
        rw [mem_write32_byte_outside (by rw [hAdd (UInt32.ofNat headerAux3Offset) 28 rfl (by omega)]; omega),
            mem_write32_byte_outside (by rw [hAdd (UInt32.ofNat headerAux2Offset) 24 rfl (by omega)]; omega),
            mem_write32_byte_outside (by rw [hAdd (UInt32.ofNat headerAux1Offset) 20 rfl (by omega)]; omega),
            mem_write32_byte_outside (by rw [hAdd (UInt32.ofNat headerAux0Offset) 16 rfl (by omega)]; omega),
            mem_write32_byte_outside (by rw [hAdd (UInt32.ofNat headerAllocationBytesOffset) 12 rfl (by omega)]; omega),
            mem_write32_byte_outside (by rw [hAdd (UInt32.ofNat headerRefCountOffset) 8 rfl (by omega)]; omega),
            mem_write32_byte_outside (by rw [hAdd (UInt32.ofNat headerFlagsOffset) 4 rfl (by omega)]; omega),
            mem_write32_byte_outside (by rw [show UInt32.ofNat headerKindOffset = 0 from rfl, UInt32.add_zero]; omega)]
      rw [hOut, hBelowAlloc x hx]
    obtain ⟨sHdr, hMemRelHdr, hExtHdr⟩ := memStateOf_memRel_prefix memRel
      (by rw [hHdrPages]; exact hPagesLe) (by rw [hHdrPages]; exact hPagesCap) hHdrBelow hCurLe
    have hMagVHdr : MagWordRel sHdr 0 (UInt32.ofNat addrW.value) v :=
      .inl ⟨rfl, .heap addrW v hdrW (admW.prefixExtension hExtHdr)⟩
    have hMag1Hdr : MagWordRel sHdr 0 3 1 := .inl ⟨rfl, hW1 ▸ .immediate 1 hImm1⟩
    have hScale0 : ResidentPrimitives.scale8Word 0 = 0 := by decide
    have hBase0 : ResidentNat.checkedLimbBase addr 0 = addr + 32 := by
      simp only [ResidentNat.checkedLimbBase, ResidentNat.checkedScale8Word, hScale0,
        show UInt32.ofNat headerBytes = 32 from rfl, UInt32.zero_add, UInt32.add_comm]
    have hBase0Nat : (ResidentNat.checkedLimbBase addr 0).toNat = addr.toNat + 32 := by
      rw [hBase0, UInt32.toNat_add, show (32 : UInt32).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by have := hPagesCap; unfold wasmPageBytes UInt32.size at this; omega)]
    have hIdxZero : ∀ idx : UInt32, idx.toNat < (1 : UInt32).toNat → idx = 0 := fun idx h =>
      UInt32.toNat_inj.mp (by have h0 : (0 : UInt32).toNat = 0 := rfl; have h1 : (1 : UInt32).toNat = 1 := rfl; omega)
    have hWSRun := ResidentNat.terminatesWith_writeSumFromFunction_of_exactPrefix
      (env := env) (module := n) (sourceModule := sm) (initialStore := hdrStore)
      (left := UInt32.ofNat addrW.value) (leftFlavor := 0)
      (right := 3) (rightFlavor := 0) (result := addr) (count := 1) (initialCarry := 0)
      (tail := []) (leftWords := magLimbWords v 1) (rightWords := magLimbWords 1 1)
      hWSAdapted combCore.decCore.magnitudeLowAt combCore.decCore.magnitudeHighAt
      hWSNotImport hWSFound
      (magLimbWords_length v 1) (magLimbWords_length 1 1)
      (fun idx cur hIdxLt hPref => by
        have hIdx0 := hIdxZero idx hIdxLt
        subst hIdx0; cases hPref
        have h := terminatesWith_magnitudeLimb_any (env := env)
          combCore.decCore.toCompareCoreInstalled hMemRelHdr hMagVHdr (idx := 0) (part := .low) (tail := [])
        simpa [magLimbWords_getElem v 1 0 (by decide)] using h)
      (fun idx cur hIdxLt hPref => by
        have hIdx0 := hIdxZero idx hIdxLt
        subst hIdx0; cases hPref
        have h := terminatesWith_magnitudeLimb_any (env := env)
          combCore.decCore.toCompareCoreInstalled hMemRelHdr hMagVHdr (idx := 0) (part := .high) (tail := [])
        simpa [magLimbWords_getElem v 1 0 (by decide)] using h)
      (fun idx cur hIdxLt hPref => by
        have hIdx0 := hIdxZero idx hIdxLt
        subst hIdx0; cases hPref
        have h := terminatesWith_magnitudeLimb_any (env := env)
          combCore.decCore.toCompareCoreInstalled hMemRelHdr hMag1Hdr (idx := 0) (part := .low) (tail := [])
        simpa [magLimbWords_getElem 1 1 0 (by decide)] using h)
      (fun idx cur hIdxLt hPref => by
        have hIdx0 := hIdxZero idx hIdxLt
        subst hIdx0; cases hPref
        have h := terminatesWith_magnitudeLimb_any (env := env)
          combCore.decCore.toCompareCoreInstalled hMemRelHdr hMag1Hdr (idx := 0) (part := .high) (tail := [])
        simpa [magLimbWords_getElem 1 1 0 (by decide)] using h)
      (fun idx cur hIdxLt hPref => by
        have hIdx0 := hIdxZero idx hIdxLt
        subst hIdx0; cases hPref
        rw [hBase0Nat, hHdrPages]; omega)
    simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
      Wasm.wp_const_cons, List.length_cons, List.length_nil,
      show ¬ (1 < 1) by decide, show 1 < 1 + 8 by decide, show 1 - 1 = 0 by decide,
      show ¬ (4 < 1) by decide, show 4 < 1 + 8 by decide, show 4 - 1 = 3 by decide,
      Nat.zero_lt_succ, ↓reduceIte,
      List.set_cons_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
    apply Wasm.wp_call_tw hWSRun
    rintro finalStore _ ⟨hWritten, rfl⟩
    rw [hAdd1] at hWritten
    cases hWritten with
    | step hW0 hAt0 =>
      cases hW0
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hAt0
      rcases hAt0 with ⟨rfl, rfl⟩
      rw [hCarry0]
      simp only [Wasm.wp_localSet_cons, Wasm.Locals.set?, Wasm.wp_localGet_cons, Wasm.Locals.get,
        Wasm.wp_eq_cons, Wasm.wp_const_cons, List.length_cons, List.length_nil,
        show ¬ (5 < 1) by decide, show 5 < 1 + 8 by decide, show 5 - 1 = 4 by decide,
        show ¬ (7 < 1) by decide, show 7 < 1 + 8 by decide, show 7 - 1 = 6 by decide,
        show (if (1 : UInt32) = 0 then (1 : UInt32) else 0) = 0 by decide,
        ↓reduceIte, List.set_cons_succ, List.set_cons_zero,
        List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_nil, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
        List.length_nil, show ¬ (5 < 1) by decide, show 5 < 1 + 8 by decide, show 5 - 1 = 4 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      apply Wasm.wp_iff_cons rfl
      rw [ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
      simp only [Wasm.wp_nil, Wasm.wp_localGet_cons, Wasm.Locals.get, List.length_cons,
        List.length_nil, show ¬ (1 < 1) by decide, show 1 < 1 + 8 by decide, show 1 - 1 = 0 by decide,
        ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Wasm.wp_extendUI32_cons, Wasm.wp_wrapI64_cons, Wasm.wp_ret_cons]
      have hWrap : UInt32.ofNat ((UInt64.ofNat addr.toNat).toNat % 2 ^ 32) = addr := by
        apply UInt32.toNat_inj.mp
        have hLt32 : addr.toNat < 2 ^ 32 := addr.toBitVec.isLt
        rw [UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
          Nat.mod_eq_of_lt hLt32, UInt32.toNat_ofNat_of_lt' hLt32]
      rw [hWrap, show UInt32.ofNat 0 = 0 from rfl,
        writeSumFinalStore_writeHeaderStore_eq_writeOneLimbMem]
      simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- **Unified 1-Limb Allocating `Int.negSucc` Refinement** (covering BOTH immediate
`[2^30, 2^31)` AND 1-limb heap `[2^31, 2^64 - 1)` `Nat` inputs — matching
`intOfNat_oneLimb_alloc_runs` and `intNeg_oneLimb_alloc_runs`!): allocates a single
40-byte negative `Integer` with zero leaks. -/
theorem intNegSucc_oneLimb_alloc_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (natCore : NatDecisionCoreInstalled sm n) (combCore : IntCombineCoreInstalled sm n)
    (alloc : AllocOneLimbInstalled sm n)
    {negSuccIdx : Nat} {negSuccFn allocObjFn writeSumFn : Wasm.Function}
    (hObjAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok allocObjFn)
    (hObjNotImport : n.imports[combCore.allocateIdx]? = none)
    (hObjFound : n.funcs[combCore.allocateIdx - n.imports.length]? = some allocObjFn)
    (hWSAdapted : FirTalos.function sm ResidentBigNumeric.writeSumFromFunction = .ok writeSumFn)
    (hWSNotImport : n.imports[combCore.writeSumFromIdx]? = none)
    (hWSFound : n.funcs[combCore.writeSumFromIdx - n.imports.length]? = some writeSumFn)
    (hAdapted : FirTalos.function sm ResidentBigNumeric.intNegSuccFunction = .ok negSuccFn)
    (hNotImport : n.imports[negSuccIdx]? = none)
    (hInstalled : n.funcs[negSuccIdx - n.imports.length]? = some negSuccFn)
    {s : MemoryState} {store allocStore : Wasm.Store host}
    {w addr : UInt32} {v : Nat} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hCurLe : s.heapCursor ≤ s.memory.size)
    (vRel : NatWordRel s w v)
    (hGe30 : 2 ^ 30 ≤ v) (hLt : v + 1 < 2 ^ 64)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hPagesLe : store.mem.pages ≤ allocStore.mem.pages)
    (hPagesCap : allocStore.mem.pages * wasmPageBytes ≤ UInt32.size)
    (hAddrGe : s.heapCursor ≤ addr.toNat)
    (hBelowAlloc : ∀ x, x < s.heapCursor → allocStore.mem.bytes x = store.mem.bytes x)
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    TerminatesWith env n negSuccIdx store (.i32 w :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker 1
          (limbLow (UInt64.ofNat (v + 1))) (limbHigh (UInt64.ofNat (v + 1)))) } ∧
        values = .i32 addr :: tail) := by
  cases vRel with
  | immediate _ hImm =>
    have hMax : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := by decide
    have hLo : limbLow (UInt64.ofNat (v + 1)) = UInt32.ofNat (v + 1) := by
      apply UInt32.toNat_inj.mp
      unfold limbLow
      rw [UInt64.toNat_toUInt32, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
        UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega),
        Nat.mod_eq_of_lt (by omega)]
    have hHi : limbHigh (UInt64.ofNat (v + 1)) = 0 := by
      apply UInt32.toNat_inj.mp
      unfold limbHigh
      have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
      rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
        UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
        h32, Nat.shiftRight_eq_div_pow]
      have hDiv : (v + 1) / 2 ^ 32 = 0 := by omega
      rw [hDiv]; rfl
    rw [hLo, hHi]
    exact intNegSucc_immediate_alloc_runs combCore.smallMake alloc
      natCore.validateNaturalAt natCore.naturalCountAt
      combCore.sumCarryAt combCore.allocateAt combCore.writeSumFromAt
      hAdapted hNotImport hInstalled hImm hGe30 hAllocRun hBounds
  | heap addrW _ hdrW admW =>
    exact intNegSucc_heap_oneLimb_alloc_runs natCore combCore alloc
      hObjAdapted hObjNotImport hObjFound hWSAdapted hWSNotImport hWSFound
      hAdapted hNotImport hInstalled memRel hCurLe (.heap addrW v hdrW admW)
      admW.heapBacked hLt hAllocRun hPagesLe hPagesCap hAddrGe hBelowAlloc hBounds

/-! ### 5.5 `Int.add` & `Int.sub` (`ResidentBigNumeric.intAddFunction`, `intSubFunction`) -/

private def intAddSubProgram (combIdx : Nat) (invert : UInt32) : Wasm.Program :=
  [.localGet 0, .localGet 1, .const invert, .call combIdx] ++ retypeRawProgram 2 3 4

private theorem instructions_intAdd {sm : Fir.Wasm.Module} {combIdx : Nat}
    (hComb : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx) :
    FirTalos.instructions sm ResidentBigNumeric.intAddFunction []
      ResidentBigNumeric.intAddFunction.body = .ok (intAddSubProgram combIdx 0) := by
  let fn := ResidentBigNumeric.intAddFunction
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rawLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) objectResultLocal = some 4 := by decide
  have hRet : FirTalos.instructions sm fn [] (retypeRawResult .tobject objectResultLocal) =
      .ok (retypeRawProgram 2 3 4) := by
    simp only [retypeRawResult, retypeRawProgram, ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction,
      h2, h3, h4, Bind.bind, Except.bind, pure, Except.pure]
  have hPre : FirTalos.instructions sm fn []
      [.localGet leftParam, .localGet rightParam, .i32Const .uint32 0,
       .call (.declaration ResidentBigNumeric.integerCombineName)] =
      .ok [.localGet 0, .localGet 1, .const 0, .call combIdx] := by
    simp only [FirTalos.instructions, FirTalos.instruction, h0, h1, hComb,
      Bind.bind, Except.bind, pure, Except.pure]
  exact FirTalos.Linking.instructions_append_ok hPre hRet

private theorem instructions_intSub {sm : Fir.Wasm.Module} {combIdx : Nat}
    (hComb : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx) :
    FirTalos.instructions sm ResidentBigNumeric.intSubFunction []
      ResidentBigNumeric.intSubFunction.body = .ok (intAddSubProgram combIdx 1) := by
  let fn := ResidentBigNumeric.intSubFunction
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rawLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) savedScratchLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) objectResultLocal = some 4 := by decide
  have hRet : FirTalos.instructions sm fn [] (retypeRawResult .tobject objectResultLocal) =
      .ok (retypeRawProgram 2 3 4) := by
    simp only [retypeRawResult, retypeRawProgram, ResidentNat.retypeRawObjectResultProgram,
      FirTalos.instructions, FirTalos.instruction,
      h2, h3, h4, Bind.bind, Except.bind, pure, Except.pure]
  have hPre : FirTalos.instructions sm fn []
      [.localGet leftParam, .localGet rightParam, .i32Const .uint32 1,
       .call (.declaration ResidentBigNumeric.integerCombineName)] =
      .ok [.localGet 0, .localGet 1, .const 1, .call combIdx] := by
    simp only [FirTalos.instructions, FirTalos.instruction, h0, h1, hComb,
      Bind.bind, Except.bind, pure, Except.pure]
  exact FirTalos.Linking.instructions_append_ok hPre hRet

/-- Non-allocating `Int.add`: for ANY canonical `Int` operands `(x, y)` (immediate OR
arbitrary multi-limb heap!), whenever `x + y` fits in a small tagged `Int`, returns
`smallIntWord (x + y)` with 0 allocations and unchanged store. -/
theorem intAdd_immediate_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n)
    {combIdx addIdx : Nat} {combFn addFn : Wasm.Function}
    (hCombAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombNotImport : n.imports[combIdx]? = none)
    (hCombInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    (hAddAdapted : FirTalos.function sm ResidentBigNumeric.intAddFunction = .ok addFn)
    (hAddNotImport : n.imports[addIdx]? = none)
    (hAddInstalled : n.funcs[addIdx - n.imports.length]? = some addFn)
    {s : MemoryState} {store : Wasm.Store host}
    {lw rw : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hSmall : WordSize.bits32.isSmallInt (x + y) = true) :
    TerminatesWith env n addIdx store (.i32 rw :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 (smallIntWord (x + y) hSmall) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAddAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAddAdapted (instructions_intAdd hCombAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hAddNotImport hAddInstalled
  rw [hBody]
  have hP : addFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : addFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : addFn.results.length = 1 := by rw [resultsEq]; rfl
  have hComb := terminatesWith_integerCombine_immediate (env := env) core
    hCombAdapted hCombNotImport hCombInstalled memRel lRel rRel (.inl rfl)
    (by simpa using hSmall) (tail := [])
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intAddSubProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hComb; rintro _ _ ⟨rfl, rfl⟩
  refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- 1-limb allocating `Int.add`: for ANY canonical `Int` operands `(x, y)` with non-small
`x + y` and `integerMagnitude (x + y) < 2 ^ 64`, allocates 40 bytes and writes the canonical
1-limb `Integer`. -/
theorem intAdd_oneLimb_alloc_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n) (alloc : AllocOneLimbInstalled sm n)
    {combIdx addIdx : Nat} {combFn addFn : Wasm.Function}
    (hCombAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombNotImport : n.imports[combIdx]? = none)
    (hCombInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    (hAddAdapted : FirTalos.function sm ResidentBigNumeric.intAddFunction = .ok addFn)
    (hAddNotImport : n.imports[addIdx]? = none)
    (hAddInstalled : n.funcs[addIdx - n.imports.length]? = some addFn)
    {s : MemoryState} {store allocStore : Wasm.Store host}
    {lw rw addr : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hBig : WordSize.bits32.isSmallInt (x + y) = false)
    (hLt : integerMagnitude (x + y) < 2 ^ 64)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    let mag64 := UInt64.ofNat (integerMagnitude (x + y))
    TerminatesWith env n addIdx store (.i32 rw :: .i32 lw :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker (integerSign (x + y))
          (limbLow mag64) (limbHigh mag64)) } ∧
        values = .i32 addr :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAddAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAddAdapted (instructions_intAdd hCombAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hAddNotImport hAddInstalled
  rw [hBody]
  have hP : addFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : addFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : addFn.results.length = 1 := by rw [resultsEq]; rfl
  have hComb := terminatesWith_integerCombine_oneLimb_alloc (env := env) core alloc
    hCombAdapted hCombNotImport hCombInstalled memRel lRel rRel (.inl rfl)
    (by simpa using hBig) (by simpa using hLt) hAllocRun hBounds (tail := [])
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intAddSubProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hComb; rintro _ _ ⟨rfl, rfl⟩
  have hPagesPos : 0 < (writeOneLimbMem allocStore.mem addr ObjectKind.integer.code liveFlag 1
      integerSignMagnitudeMarker (integerSign (x + y))
      (limbLow (UInt64.ofNat (integerMagnitude (x + y))))
      (limbHigh (UInt64.ofNat (integerMagnitude (x + y))))).pages := by
    rw [writeOneLimbMem_pages]; omega
  refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- Non-allocating `Int.sub`: for ANY canonical `Int` operands `(x, y)` (immediate OR
arbitrary multi-limb heap!), whenever `x - y` fits in a small tagged `Int`, returns
`smallIntWord (x - y)` with 0 allocations and unchanged store. -/
theorem intSub_immediate_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n)
    {combIdx subIdx : Nat} {combFn subFn : Wasm.Function}
    (hCombAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombNotImport : n.imports[combIdx]? = none)
    (hCombInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    (hSubAdapted : FirTalos.function sm ResidentBigNumeric.intSubFunction = .ok subFn)
    (hSubNotImport : n.imports[subIdx]? = none)
    (hSubInstalled : n.funcs[subIdx - n.imports.length]? = some subFn)
    {s : MemoryState} {store : Wasm.Store host}
    {lw rw : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hSmall : WordSize.bits32.isSmallInt (x - y) = true) :
    TerminatesWith env n subIdx store (.i32 rw :: .i32 lw :: tail)
      (fun final values => final = store ∧ values = .i32 (smallIntWord (x - y) hSmall) :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hSubAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hSubAdapted (instructions_intSub hCombAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hSubNotImport hSubInstalled
  rw [hBody]
  have hP : subFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : subFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : subFn.results.length = 1 := by rw [resultsEq]; rfl
  have hComb := terminatesWith_integerCombine_immediate (env := env) core
    hCombAdapted hCombNotImport hCombInstalled memRel lRel rRel (.inr rfl)
    (by simpa using hSmall) (tail := [])
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intAddSubProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hComb; rintro _ _ ⟨rfl, rfl⟩
  have hEq := smallIntWord_congr (by simpa using hSmall) hSmall (by simp)
  rw [hEq]
  refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- 1-limb allocating `Int.sub`: for ANY canonical `Int` operands `(x, y)` with non-small
`x - y` and `integerMagnitude (x - y) < 2 ^ 64`, allocates 40 bytes and writes the canonical
1-limb `Integer`. -/
theorem intSub_oneLimb_alloc_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntCombineCoreInstalled sm n) (alloc : AllocOneLimbInstalled sm n)
    {combIdx subIdx : Nat} {combFn subFn : Wasm.Function}
    (hCombAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombNotImport : n.imports[combIdx]? = none)
    (hCombInstalled : n.funcs[combIdx - n.imports.length]? = some combFn)
    (hSubAdapted : FirTalos.function sm ResidentBigNumeric.intSubFunction = .ok subFn)
    (hSubNotImport : n.imports[subIdx]? = none)
    (hSubInstalled : n.funcs[subIdx - n.imports.length]? = some subFn)
    {s : MemoryState} {store allocStore : Wasm.Store host}
    {lw rw addr : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hBig : WordSize.bits32.isSmallInt (x - y) = false)
    (hLt : integerMagnitude (x - y) < 2 ^ 64)
    (hAllocRun : TerminatesWith env n alloc.allocIdx store [.i32 40]
      (fun final values => final = allocStore ∧ values = [.i32 addr]))
    (hBounds : addr.toNat + 40 ≤ allocStore.mem.pages * 65536) :
    let mag64 := UInt64.ofNat (integerMagnitude (x - y))
    TerminatesWith env n subIdx store (.i32 rw :: .i32 lw :: tail)
      (fun final values =>
        final = { allocStore with mem := (writeOneLimbMem allocStore.mem addr
          ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker (integerSign (x - y))
          (limbLow mag64) (limbHigh mag64)) } ∧
        values = .i32 addr :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hSubAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hSubAdapted (instructions_intSub hCombAt)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hSubNotImport hSubInstalled
  rw [hBody]
  have hP : subFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : subFn.locals.map Wasm.ValueType.zero = [.i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : subFn.results.length = 1 := by rw [resultsEq]; rfl
  have hComb := terminatesWith_integerCombine_oneLimb_alloc (env := env) core alloc
    hCombAdapted hCombNotImport hCombInstalled memRel lRel rRel (.inr rfl)
    (by simpa using hBig) (by simpa using hLt) hAllocRun hBounds (tail := [])
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intAddSubProgram, Wasm.wp_localGet_cons, Wasm.Locals.get,
    List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Wasm.wp_const_cons]
  apply Wasm.wp_call_tw hComb; rintro _ _ ⟨rfl, rfl⟩
  have hPagesPos : 0 < (writeOneLimbMem allocStore.mem addr ObjectKind.integer.code liveFlag 1
      integerSignMagnitudeMarker (integerSign (if (1 : UInt32) = 0 then x + y else x - y))
      (limbLow (UInt64.ofNat (integerMagnitude (if (1 : UInt32) = 0 then x + y else x - y))))
      (limbHigh (UInt64.ofNat (integerMagnitude (if (1 : UInt32) = 0 then x + y else x - y))))).pages := by
    rw [writeOneLimbMem_pages]; omega
  refine wp_retypeRaw_append hPagesPos (by decide) (by decide) rfl rfl rfl ?_
  simp [FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

end BigNumericArith

/-! ### 5.6 `Int.mul` (`ResidentNatArithmetic.intMulFunction`) -/

section IntMul

open private leftParam rightParam leftSignLocal rightSignLocal resultSignLocal
  leftNaturalLocal rightNaturalLocal productLocal integerLocal resultLocal releaseLocal
  from Fir.Wasm.Emit.ResidentNatArithmetic

private def checkedDecProgram (slot decIdx : Nat) : Wasm.Program := [
  .localGet slot, .const 1, .and,
  .iff 0 0 [] [.localGet slot, .const 0, .eq, .iff 0 0 [] [.localGet slot, .const 1, .call decIdx]]]

private def intMulProgram (valIntIdx intSignIdx natAbsIdx natMulIdx ofNatIdx intNegIdx decIdx : Nat) :
    Wasm.Program :=
  [.localGet 0, .call valIntIdx,
   .localGet 1, .call valIntIdx,
   .localGet 0, .call intSignIdx, .localSet 2,
   .localGet 1, .call intSignIdx, .localSet 3,
   .localGet 2, .localGet 3, .xor, .localSet 4,
   .localGet 0, .call natAbsIdx, .localSet 5,
   .localGet 1, .call natAbsIdx, .localSet 6,
   .localGet 5, .localGet 6, .call natMulIdx, .localSet 7] ++
  checkedDecProgram 5 decIdx ++
  checkedDecProgram 6 decIdx ++
  [.localGet 7, .call ofNatIdx, .localSet 8] ++
  checkedDecProgram 7 decIdx ++
  [.localGet 4,
   .iff 0 0
     ([.localGet 8, .call intNegIdx, .localSet 9] ++ checkedDecProgram 8 decIdx)
     [.localGet 8, .localSet 9],
   .localGet 9, .ret]

private theorem instructions_intMul {sm : Fir.Wasm.Module}
    {valIntIdx intSignIdx natAbsIdx natMulIdx ofNatIdx intNegIdx decIdx : Nat}
    (hVal : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.validateIntegerName) = some valIntIdx)
    (hSgn : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerSignName) = some intSignIdx)
    (hAbs : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.natAbs)) = some natAbsIdx)
    (hMul : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) = some natMulIdx)
    (hOf : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.ofNat)) = some ofNatIdx)
    (hNeg : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.neg)) = some intNegIdx)
    (hDec : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx) :
    FirTalos.instructions sm ResidentNatArithmetic.intMulFunction []
      ResidentNatArithmetic.intMulFunction.body =
      .ok (intMulProgram valIntIdx intSignIdx natAbsIdx natMulIdx ofNatIdx intNegIdx decIdx) := by
  let fn := ResidentNatArithmetic.intMulFunction
  have h0 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftParam = some 0 := by decide
  have h1 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightParam = some 1 := by decide
  have h2 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftSignLocal = some 2 := by decide
  have h3 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightSignLocal = some 3 := by decide
  have h4 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) resultSignLocal = some 4 := by decide
  have h5 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) leftNaturalLocal = some 5 := by decide
  have h6 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) rightNaturalLocal = some 6 := by decide
  have h7 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) productLocal = some 7 := by decide
  have h8 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) integerLocal = some 8 := by decide
  have h9 : FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) resultLocal = some 9 := by decide
  have hDecOf : ∀ (v : Lean.FVarId) (slot : Nat) (labs : FirTalos.LabelContext),
      FirTalos.findFVar? (fn.params.toList ++ fn.locals.toList) v = some slot →
      FirTalos.instructions sm fn labs (releaseLocal v) = .ok (checkedDecProgram slot decIdx) := by
    intro v slot labs hv
    have hDef : releaseLocal v = [
        .localGet v, .i32Const .uint32 1, .i32And,
        .ifElse [] [.localGet v, .i32Const .tobject 0, .i32Eq,
          .ifElse [] [.localGet v, .i32Const .uint32 1,
            .call (.declaration ResidentRelease.decrementOnceName)]]] := rfl
    rw [hDef]
    simp only [checkedDecProgram, FirTalos.instructions, FirTalos.instruction, hv, hDec,
      Bind.bind, Except.bind, pure, Except.pure]
  have hPre : FirTalos.instructions sm fn [] [
      .localGet leftParam, .call (.declaration ResidentBigNumeric.validateIntegerName),
      .localGet rightParam, .call (.declaration ResidentBigNumeric.validateIntegerName),
      .localGet leftParam, .call (.declaration ResidentBigNumeric.integerSignName), .localSet leftSignLocal,
      .localGet rightParam, .call (.declaration ResidentBigNumeric.integerSignName), .localSet rightSignLocal,
      .localGet leftSignLocal, .localGet rightSignLocal, .i32Xor, .localSet resultSignLocal,
      .localGet leftParam, .call (.declaration (ResidentBigNumeric.externalName `Int.natAbs)), .localSet leftNaturalLocal,
      .localGet rightParam, .call (.declaration (ResidentBigNumeric.externalName `Int.natAbs)), .localSet rightNaturalLocal,
      .localGet leftNaturalLocal, .localGet rightNaturalLocal,
      .call (.declaration (ResidentNatArithmetic.externalName `Nat.mul)), .localSet productLocal] =
      .ok [.localGet 0, .call valIntIdx, .localGet 1, .call valIntIdx,
           .localGet 0, .call intSignIdx, .localSet 2,
           .localGet 1, .call intSignIdx, .localSet 3,
           .localGet 2, .localGet 3, .xor, .localSet 4,
           .localGet 0, .call natAbsIdx, .localSet 5,
           .localGet 1, .call natAbsIdx, .localSet 6,
           .localGet 5, .localGet 6, .call natMulIdx, .localSet 7] := by
    simp only [FirTalos.instructions, FirTalos.instruction,
      h0, h1, h2, h3, h4, h5, h6, h7, hVal, hSgn, hAbs, hMul,
      Bind.bind, Except.bind, pure, Except.pure]
  have hOfStep : FirTalos.instructions sm fn []
      [.localGet productLocal, .call (.declaration (ResidentBigNumeric.externalName `Int.ofNat)),
       .localSet integerLocal] =
      .ok [.localGet 7, .call ofNatIdx, .localSet 8] := by
    simp only [FirTalos.instructions, FirTalos.instruction, h7, h8, hOf,
      Bind.bind, Except.bind, pure, Except.pure]
  have hNegBranch : FirTalos.instructions sm fn [none]
      ([.localGet integerLocal, .call (.declaration (ResidentBigNumeric.externalName `Int.neg)),
        .localSet resultLocal] ++ releaseLocal integerLocal) =
      .ok ([.localGet 8, .call intNegIdx, .localSet 9] ++ checkedDecProgram 8 decIdx) := by
    refine FirTalos.Linking.instructions_append_ok ?_ (hDecOf integerLocal 8 [none] h8)
    simp only [FirTalos.instructions, FirTalos.instruction, h8, h9, hNeg,
      Bind.bind, Except.bind, pure, Except.pure]
  have hTail : FirTalos.instructions sm fn [] [
      .localGet resultSignLocal,
      .ifElse
        ([.localGet integerLocal, .call (.declaration (ResidentBigNumeric.externalName `Int.neg)),
          .localSet resultLocal] ++ releaseLocal integerLocal)
        [.localGet integerLocal, .localSet resultLocal],
      .localGet resultLocal, .ret] =
      .ok [.localGet 4,
           .iff 0 0 ([.localGet 8, .call intNegIdx, .localSet 9] ++ checkedDecProgram 8 decIdx)
             [.localGet 8, .localSet 9],
           .localGet 9, .ret] := by
    simp only [FirTalos.instructions, FirTalos.instruction, h4, h8, h9, hNegBranch,
      Bind.bind, Except.bind, pure, Except.pure]
  have hAll := FirTalos.Linking.instructions_append_ok
    (FirTalos.Linking.instructions_append_ok
      (FirTalos.Linking.instructions_append_ok
        (FirTalos.Linking.instructions_append_ok
          (FirTalos.Linking.instructions_append_ok hPre (hDecOf leftNaturalLocal 5 [] h5))
          (hDecOf rightNaturalLocal 6 [] h6))
        hOfStep)
      (hDecOf productLocal 7 [] h7))
    hTail
  simpa [fn, ResidentNatArithmetic.intMulFunction, intMulProgram, List.append_assoc] using hAll

/-- General compositional execution theorem for `ResidentNatArithmetic.intMulFunction`:
holds for ANY canonical `Int` operands `(x, y)` given the subcall runs of `Int.natAbs`,
`Nat.mul`, `Int.ofNat`, `Int.neg`, and the checked decrements on the 4 intermediate words. -/
theorem terminatesWith_intMul_of_subcalls
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (intCore : IntDecisionCoreInstalled sm n)
    {natAbsIdx natMulIdx ofNatIdx intNegIdx decIdx intMulIdx : Nat} {intMulFn : Wasm.Function}
    (hAbs : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.natAbs)) = some natAbsIdx)
    (hMul : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) = some natMulIdx)
    (hOf : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.ofNat)) = some ofNatIdx)
    (hNeg : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.neg)) = some intNegIdx)
    (hDec : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decIdx)
    (hAdapted : FirTalos.function sm ResidentNatArithmetic.intMulFunction = .ok intMulFn)
    (hNotImport : n.imports[intMulIdx]? = none)
    (hInstalled : n.funcs[intMulIdx - n.imports.length]? = some intMulFn)
    {s : MemoryState} {st0 st1 st2 st3 st4 st5 st6 st7 st8 st9 : Wasm.Store host}
    {lw rw lNat rNat prodWord intWord resWord : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s st0.mem)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hAbsL : TerminatesWith env n natAbsIdx st0 [.i32 lw] (fun st vs => st = st1 ∧ vs = [.i32 lNat]))
    (hAbsR : TerminatesWith env n natAbsIdx st1 [.i32 rw] (fun st vs => st = st2 ∧ vs = [.i32 rNat]))
    (hMulRun : TerminatesWith env n natMulIdx st2 [.i32 rNat, .i32 lNat] (fun st vs => st = st3 ∧ vs = [.i32 prodWord]))
    (hDecL : (lNat &&& 1 = 1 ∧ st4 = st3) ∨
      (lNat &&& 1 = 0 ∧ lNat ≠ 0 ∧ TerminatesWith env n decIdx st3 [.i32 1, .i32 lNat] (fun st vs => st = st4 ∧ vs = [])))
    (hDecR : (rNat &&& 1 = 1 ∧ st5 = st4) ∨
      (rNat &&& 1 = 0 ∧ rNat ≠ 0 ∧ TerminatesWith env n decIdx st4 [.i32 1, .i32 rNat] (fun st vs => st = st5 ∧ vs = [])))
    (hOfRun : TerminatesWith env n ofNatIdx st5 [.i32 prodWord] (fun st vs => st = st6 ∧ vs = [.i32 intWord]))
    (hDecP : (prodWord &&& 1 = 1 ∧ st7 = st6) ∨
      (prodWord &&& 1 = 0 ∧ prodWord ≠ 0 ∧ TerminatesWith env n decIdx st6 [.i32 1, .i32 prodWord] (fun st vs => st = st7 ∧ vs = [])))
    (hSignOut :
      ((integerSign x ^^^ integerSign y) = 0 ∧ st9 = st7 ∧ resWord = intWord) ∨
      ((integerSign x ^^^ integerSign y) ≠ 0 ∧
        TerminatesWith env n intNegIdx st7 [.i32 intWord] (fun st vs => st = st8 ∧ vs = [.i32 resWord]) ∧
        ((intWord &&& 1 = 1 ∧ st9 = st8) ∨
          (intWord &&& 1 = 0 ∧ intWord ≠ 0 ∧ TerminatesWith env n decIdx st8 [.i32 1, .i32 intWord] (fun st vs => st = st9 ∧ vs = []))))) :
    TerminatesWith env n intMulIdx st0 (.i32 rw :: .i32 lw :: tail)
      (fun final values => final = st9 ∧ values = .i32 resWord :: tail) := by
  obtain ⟨paramsEq, localsEq, resultsEq⟩ :=
    FirTalos.Correctness.function_preserves_signature hAdapted
  have hBody := ResidentPrimitives.adaptedFunction_body_of_exact hAdapted
    (instructions_intMul intCore.validateIntegerAt intCore.integerSignAt hAbs hMul hOf hNeg hDec)
  apply FirTalos.Correctness.terminatesWith_of_wp_body_at hNotImport hInstalled
  rw [hBody]
  have hP : intMulFn.params.length = 2 := by rw [paramsEq]; rfl
  have hL : intMulFn.locals.map Wasm.ValueType.zero =
      [.i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0, .i32 0] := by rw [localsEq]; rfl
  have hR : intMulFn.results.length = 1 := by rw [resultsEq]; rfl
  have hValL := terminatesWith_validateInteger (env := env) intCore memRel lRel (tail := [])
  have hValR := terminatesWith_validateInteger (env := env) intCore memRel rRel (tail := [])
  have hSgnL := terminatesWith_integerSign (env := env) intCore memRel lRel (tail := [])
  have hSgnR := terminatesWith_integerSign (env := env) intCore memRel rRel (tail := [])
  have hCheckedDec : ∀ {slot : Nat} {val : UInt32} {stA stB : Wasm.Store host}
      {loc : Wasm.Locals} {rest : Wasm.Program} {Q : Wasm.Assertion host},
      loc.get slot = some (.i32 val) → loc.values = [] →
      ((val &&& 1 = 1 ∧ stB = stA) ∨
        (val &&& 1 = 0 ∧ val ≠ 0 ∧
          TerminatesWith env n decIdx stA [.i32 1, .i32 val] (fun st vs => st = stB ∧ vs = []))) →
      Wasm.wp n rest Q stB loc env →
      Wasm.wp n (checkedDecProgram slot decIdx ++ rest) Q stA loc env := by
    intro slot val stA stB loc rest Q hGet hVs hDecStep hCont
    cases loc with
    | mk ps ls vs =>
      cases hVs
      simp only [checkedDecProgram, List.cons_append, List.nil_append,
        Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons, Wasm.wp_and_cons]
      apply Wasm.wp_iff_cons rfl
      rcases hDecStep with ⟨hOdd, rfl⟩ | ⟨hEven, hNe0, hCall⟩
      · have hOdd' : (1 : UInt32) &&& val = 1 := by rw [UInt32.and_comm]; exact hOdd
        rw [hOdd', ifTrue (by decide : (1 : UInt32) ≠ 0)]
        simpa [Wasm.wp_nil] using hCont
      · have hEven' : (1 : UInt32) &&& val = 0 := by rw [UInt32.and_comm]; exact hEven
        rw [hEven', ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons, Wasm.wp_eq_cons]
        apply Wasm.wp_iff_cons rfl
        rw [ifFalse hNe0, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
        simp only [Wasm.wp_localGet_cons, hGet, Wasm.wp_const_cons]
        apply Wasm.wp_call_tw hCall; rintro _ _ ⟨rfl, rfl⟩
        simpa [Wasm.wp_nil] using hCont
  have g0 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 0 = some (.i32 lw) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g1 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 1 = some (.i32 rw) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g2 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 2 = some (.i32 a2) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g3 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 3 = some (.i32 a3) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g4 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 4 = some (.i32 a4) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g5 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 5 = some (.i32 a5) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g6 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 6 = some (.i32 a6) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g7 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 7 = some (.i32 a7) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g8 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 8 = some (.i32 a8) := fun _ _ _ _ _ _ _ _ _ => rfl
  have g9 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).get 9 = some (.i32 a9) := fun _ _ _ _ _ _ _ _ _ => rfl
  have s2 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 v vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).set? 2 (.i32 v) = some { params := [.i32 lw, .i32 rw], locals := [.i32 v, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have s3 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 v vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).set? 3 (.i32 v) = some { params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 v, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have s4 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 v vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).set? 4 (.i32 v) = some { params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 v, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have s5 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 v vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).set? 5 (.i32 v) = some { params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 v, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have s6 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 v vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).set? 6 (.i32 v) = some { params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 v, .i32 a7, .i32 a8, .i32 a9], values := vs } := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have s7 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 v vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).set? 7 (.i32 v) = some { params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 v, .i32 a8, .i32 a9], values := vs } := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have s8 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 v vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).set? 8 (.i32 v) = some { params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 v, .i32 a9], values := vs } := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have s9 : ∀ a2 a3 a4 a5 a6 a7 a8 a9 v vs, ({ params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 a9], values := vs } : Wasm.Locals).set? 9 (.i32 v) = some { params := [.i32 lw, .i32 rw], locals := [.i32 a2, .i32 a3, .i32 a4, .i32 a5, .i32 a6, .i32 a7, .i32 a8, .i32 v], values := vs } := fun _ _ _ _ _ _ _ _ _ _ => rfl
  simp only [Wasm.Function.numParams, hP, Wasm.Function.toLocals, hL,
    List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, intMulProgram, List.append_assoc]
  simp only [Wasm.wp_localGet_cons, g0]
  apply Wasm.wp_call_tw hValL; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, g1]
  apply Wasm.wp_call_tw hValR; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localGet_cons, g0]
  apply Wasm.wp_call_tw hSgnL; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, s2, Wasm.wp_localGet_cons, g1]
  apply Wasm.wp_call_tw hSgnR; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, s3, Wasm.wp_localGet_cons, g2, g3, Wasm.wp_xor_cons, s4, g0]
  apply Wasm.wp_call_tw hAbsL; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, s5, Wasm.wp_localGet_cons, g1]
  apply Wasm.wp_call_tw hAbsR; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, s6, Wasm.wp_localGet_cons, g5, g6]
  apply Wasm.wp_call_tw hMulRun; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, s7]
  refine hCheckedDec (slot := 5) rfl rfl hDecL ?_
  refine hCheckedDec (slot := 6) rfl rfl hDecR ?_
  simp only [Wasm.wp_localGet_cons, g7]
  apply Wasm.wp_call_tw hOfRun; rintro _ _ ⟨rfl, rfl⟩
  simp only [Wasm.wp_localSet_cons, s8]
  refine hCheckedDec (slot := 7) rfl rfl hDecP ?_
  simp only [Wasm.wp_localGet_cons, g4]
  apply Wasm.wp_iff_cons rfl
  rcases hSignOut with ⟨hZero, rfl, rfl⟩ | ⟨hNe0, hNegRun, hDecInt⟩
  · rw [hZero, ifFalse (by decide : ¬((0 : UInt32) ≠ 0))]
    simp [Wasm.wp_localGet_cons, Wasm.wp_localSet_cons,
      Wasm.wp_nil, Wasm.wp_ret_cons, FirTalos.Correctness.FunctionBodyPost,
      Wasm.Function.numParams, hP, hR]
  · rw [ifTrue hNe0]
    simp only [Wasm.wp_localGet_cons, g8]
    apply Wasm.wp_call_tw hNegRun; rintro st8' _ ⟨hSt8, rfl⟩; rw [hSt8]
    simp only [Wasm.wp_localSet_cons, s9]
    rw [← List.append_nil (checkedDecProgram 8 decIdx)]
    refine hCheckedDec (slot := 8) rfl rfl hDecInt ?_
    simp [Wasm.wp_ret_cons,
      FirTalos.Correctness.FunctionBodyPost, Wasm.Function.numParams, hP, hR]

/-- Extract the adapted checked fallback from any `FirTalos.function sm ResidentNatArithmetic.mulFunction = .ok mulFn`. -/
private theorem natMul_fallback_adapted {sm : Fir.Wasm.Module} {mulFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentNatArithmetic.mulFunction = .ok mulFn) :
    ∃ (sourceFallback : List Fir.Wasm.Instruction) (targetFallback : Wasm.Program),
      ResidentNatArithmetic.mulFunction.body =
        ResidentBigNumeric.withImmediateNaturalPair
          ResidentNatArithmetic.mulFunction.params[0]!.1
          ResidentNatArithmetic.mulFunction.params[1]!.1
          (ResidentNatMul.immediateMulSource
            ResidentNatArithmetic.mulFunction.params[0]!.1
            ResidentNatArithmetic.mulFunction.params[1]!.1
            ResidentNatArithmetic.mulFunction.locals[18]!.1
            ResidentNatArithmetic.mulFunction.locals[10]!.1
            ResidentNatArithmetic.mulFunction.locals[11]!.1
            ResidentNatArithmetic.mulFunction.locals[17]!.1
            ResidentNatArithmetic.mulFunction.locals[19]!.1
            ResidentNatArithmetic.mulFunction.locals[20]!.1)
          sourceFallback ∧
      FirTalos.instructions sm ResidentNatArithmetic.mulFunction [none] sourceFallback =
        .ok targetFallback := by
  obtain ⟨sourceFallback, hShape⟩ := ResidentNatMul.mulFunction_immediate_shape
  refine ⟨sourceFallback, ?_⟩
  unfold FirTalos.function at hAdapted
  cases hIns : FirTalos.instructions sm ResidentNatArithmetic.mulFunction []
      ResidentNatArithmetic.mulFunction.body with
  | error e => rw [hIns] at hAdapted; cases hAdapted
  | ok bodyProg =>
    rw [hShape] at hIns
    simp only [ResidentBigNumeric.withImmediateNaturalPair,
      ResidentBigNumeric.bothImmediateNaturals, List.cons_append, List.nil_append,
      FirTalos.instructions, FirTalos.instruction, Bind.bind, Except.bind, Pure.pure, Except.pure] at hIns
    have h0 : FirTalos.findFVar?
        (ResidentNatArithmetic.mulFunction.params.toList ++ ResidentNatArithmetic.mulFunction.locals.toList)
        ResidentNatArithmetic.mulFunction.params[0]!.1 = some 0 := by decide
    have h1 : FirTalos.findFVar?
        (ResidentNatArithmetic.mulFunction.params.toList ++ ResidentNatArithmetic.mulFunction.locals.toList)
        ResidentNatArithmetic.mulFunction.params[1]!.1 = some 1 := by decide
    simp only [h0, h1] at hIns
    cases hImm : FirTalos.instructions sm ResidentNatArithmetic.mulFunction [none]
        (ResidentNatMul.immediateMulSource
          ResidentNatArithmetic.mulFunction.params[0]!.1
          ResidentNatArithmetic.mulFunction.params[1]!.1
          ResidentNatArithmetic.mulFunction.locals[18]!.1
          ResidentNatArithmetic.mulFunction.locals[10]!.1
          ResidentNatArithmetic.mulFunction.locals[11]!.1
          ResidentNatArithmetic.mulFunction.locals[17]!.1
          ResidentNatArithmetic.mulFunction.locals[19]!.1
          ResidentNatArithmetic.mulFunction.locals[20]!.1) with
    | error e => rw [hImm] at hIns; cases hIns
    | ok immProg =>
      rw [hImm] at hIns
      cases hFb : FirTalos.instructions sm ResidentNatArithmetic.mulFunction [none] sourceFallback with
      | error e => rw [hFb] at hIns; cases hIns
      | ok fbProg => exact ⟨fbProg, hShape, rfl⟩

/-- Bundled installation of the helpers needed by `Int.mul` (`ResidentNatArithmetic.intMulFunction`). -/
structure IntMulCoreInstalled (sm : Fir.Wasm.Module) (n : Wasm.Module) where
  decCore : DecisionCoreInstalled sm n
  smallMake : SmallMakeInstalled sm n
  combCore : IntCombineCoreInstalled sm n
  combIdx : Nat
  combFn : Wasm.Function
  combAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx
  combAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn
  combNotImport : n.imports[combIdx]? = none
  combInstalled : n.funcs[combIdx - n.imports.length]? = some combFn
  copyFromIdx : Nat
  copyFromAt : FirTalos.callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyFromIdx
  natAbsIdx : Nat
  natAbsFn : Wasm.Function
  natAbsAt : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.natAbs)) = some natAbsIdx
  natAbsAdapted : FirTalos.function sm ResidentBigNumeric.intNatAbsFunction = .ok natAbsFn
  natAbsNotImport : n.imports[natAbsIdx]? = none
  natAbsInstalled : n.funcs[natAbsIdx - n.imports.length]? = some natAbsFn
  ofNatIdx : Nat
  ofNatFn : Wasm.Function
  ofNatAt : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.ofNat)) = some ofNatIdx
  ofNatAdapted : FirTalos.function sm ResidentBigNumeric.intOfNatFunction = .ok ofNatFn
  ofNatNotImport : n.imports[ofNatIdx]? = none
  ofNatInstalled : n.funcs[ofNatIdx - n.imports.length]? = some ofNatFn
  intNegIdx : Nat
  intNegFn : Wasm.Function
  intNegAt : FirTalos.callIndex? sm (.declaration (ResidentBigNumeric.externalName `Int.neg)) = some intNegIdx
  intNegAdapted : FirTalos.function sm ResidentBigNumeric.intNegFunction = .ok intNegFn
  intNegNotImport : n.imports[intNegIdx]? = none
  intNegInstalled : n.funcs[intNegIdx - n.imports.length]? = some intNegFn
  natMulIdx : Nat
  natMulFn : Wasm.Function
  natMulAt : FirTalos.callIndex? sm (.declaration (ResidentNatArithmetic.externalName `Nat.mul)) = some natMulIdx
  natMulAdapted : FirTalos.function sm ResidentNatArithmetic.mulFunction = .ok natMulFn
  natMulNotImport : n.imports[natMulIdx]? = none
  natMulInstalled : n.funcs[natMulIdx - n.imports.length]? = some natMulFn
  decOnceIdx : Nat
  decOnceAt : FirTalos.callIndex? sm (.declaration ResidentRelease.decrementOnceName) = some decOnceIdx

/-- Non-allocating `Int.mul`: for ANY canonical `Int` operands `(x, y)` with
`x.natAbs ≤ maxTaggedPayload`, `y.natAbs ≤ maxTaggedPayload`, and `x.natAbs * y.natAbs < 2 ^ 30`
(covering ALL immediate `Int`s AND 1-limb heap `Int`s in `±[2^30, 2^31)` whose product has
magnitude `< 2 ^ 30`), `ResidentNatArithmetic.intMulFunction` returns `smallIntWord (x * y)`
with **0 allocations, 0 `decrementOnce` calls, and unchanged store**. -/
theorem intMul_immediate_runs
    {host : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module} {env : Wasm.HostEnv host}
    (core : IntMulCoreInstalled sm n) {intMulIdx : Nat} {intMulFn : Wasm.Function}
    (hAdapted : FirTalos.function sm ResidentNatArithmetic.intMulFunction = .ok intMulFn)
    (hNotImport : n.imports[intMulIdx]? = none)
    (hInstalled : n.funcs[intMulIdx - n.imports.length]? = some intMulFn)
    {s : MemoryState} {store : Wasm.Store host}
    {lw rw : UInt32} {x y : Int} {tail : List Value}
    (memRel : ResidentMemoryRel s store.mem)
    (hPagesPos : 0 < store.mem.pages)
    (lRel : IntWordRel s lw x) (rRel : IntWordRel s rw y)
    (hXImm : x.natAbs ≤ Fir.LeanIR.Impure.maxTaggedPayload)
    (hYImm : y.natAbs ≤ Fir.LeanIR.Impure.maxTaggedPayload)
    (hProdLt : x.natAbs * y.natAbs < 2 ^ 30) :
    ∃ hSmall : WordSize.bits32.isSmallInt (x * y) = true,
      TerminatesWith env n intMulIdx store (.i32 rw :: .i32 lw :: tail)
        (fun final values => final = store ∧ values = .i32 (smallIntWord (x * y) hSmall) :: tail) := by
  have hProdSmall : WordSize.bits32.isSmallInt (Int.ofNat (x.natAbs * y.natAbs)) = true :=
    (isSmallInt_iff _).mpr (by rw [Int.ofNat_eq_natCast]; omega)
  have hResSmall : WordSize.bits32.isSmallInt (x * y) = true := by
    refine (isSmallInt_iff (x * y)).mpr ?_
    have hAbs : (x * y).natAbs = x.natAbs * y.natAbs := Int.natAbs_mul x y
    omega
  refine ⟨hResSmall, ?_⟩
  have hAbsL := intNatAbs_immediate_runs (env := env) core.decCore.toIntDecisionCoreInstalled
    core.smallMake core.combCore.allocateAt core.copyFromAt core.natAbsAdapted
    core.natAbsNotImport core.natAbsInstalled memRel hPagesPos lRel hXImm (tail := [])
  have hAbsR := intNatAbs_immediate_runs (env := env) core.decCore.toIntDecisionCoreInstalled
    core.smallMake core.combCore.allocateAt core.copyFromAt core.natAbsAdapted
    core.natAbsNotImport core.natAbsInstalled memRel hPagesPos rRel hYImm (tail := [])
  obtain ⟨sourceFb, targetFb, hShape, hFbAd⟩ := natMul_fallback_adapted core.natMulAdapted
  have hMaxEq : Fir.LeanIR.Impure.maxTaggedPayload = maxImmediatePayload := by decide
  have hMax31 : maxImmediatePayload = 2 ^ 31 - 1 := by decide
  have hXMax : x.natAbs ≤ maxImmediatePayload := hMaxEq ▸ hXImm
  have hYMax : y.natAbs ≤ maxImmediatePayload := hMaxEq ▸ hYImm
  have hProdMax : x.natAbs * y.natAbs ≤ maxImmediatePayload := by omega
  have hX64 : (UInt64.ofNat x.natAbs).toNat = x.natAbs :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hY64 : (UInt64.ofNat y.natAbs).toNat = y.natAbs :=
    UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hPair : ImmediateNaturalPairRel
      (Word32.encodeImmediate x.natAbs hXMax) (Word32.encodeImmediate y.natAbs hYMax)
      (.tagged (UInt64.ofNat x.natAbs)) (.tagged (UInt64.ofNat y.natAbs))
      (UInt64.ofNat x.natAbs) (UInt64.ofNat y.natAbs) := {
    leftReferenceEq := rfl
    rightReferenceEq := rfl
    leftFits := by rw [hX64]; exact hXMax
    rightFits := by rw [hY64]; exact hYMax
    leftWordEq := by simp [Word32.encodeImmediate, hX64]
    rightWordEq := by simp [Word32.encodeImmediate, hY64] }
  have hProdFits : (UInt64.ofNat x.natAbs).toNat * (UInt64.ofNat y.natAbs).toNat ≤ maxImmediatePayload := by
    rw [hX64, hY64]; exact hProdMax
  have hMulRaw := ResidentNatMul.terminatesWith_mulFunctionImmediate_tagged_of_adapted
    (env := env) (store := store) (tail := [])
    core.natMulAdapted core.natMulNotImport core.natMulInstalled hShape
    core.smallMake.makeNaturalAt hFbAd core.smallMake.makeNaturalAdapted
    core.smallMake.makeNaturalNotImport core.smallMake.makeNaturalInstalled
    hPair hProdFits hPagesPos
  have hProdImm : x.natAbs * y.natAbs ≤ Fir.LeanIR.Impure.maxTaggedPayload := hMaxEq ▸ hProdMax
  have hMulWordEq : ResidentNatMul.immediateProductWord hPair hProdFits =
      smallNatWord (x.natAbs * y.natAbs) hProdImm := by
    apply UInt32.toNat_inj.mp
    simp only [ResidentNatMul.immediateProductWord, smallNatWord, Word32.encodeImmediate, hX64, hY64]
  have hXWordEq : UInt32.ofNat (Word32.encodeImmediate x.natAbs hXMax).value =
      smallNatWord x.natAbs hXImm := rfl
  have hYWordEq : UInt32.ofNat (Word32.encodeImmediate y.natAbs hYMax).value =
      smallNatWord y.natAbs hYImm := rfl
  rw [hXWordEq, hYWordEq, hMulWordEq, List.append_nil] at hMulRaw
  have hOfRun := intOfNat_immediate_runs (env := env) core.decCore.toNatDecisionCoreInstalled
    core.smallMake core.combCore.allocateAt core.copyFromAt core.ofNatAdapted
    core.ofNatNotImport core.ofNatInstalled memRel hPagesPos
    (.immediate _ hProdImm) hProdSmall (tail := [])
  refine terminatesWith_intMul_of_subcalls (st8 := store) core.decCore.toIntDecisionCoreInstalled
    core.natAbsAt core.natMulAt core.ofNatAt core.intNegAt core.decOnceAt
    hAdapted hNotImport hInstalled memRel lRel rRel
    hAbsL hAbsR hMulRaw
    (.inl ⟨smallNatWord_and_one _ hXImm, rfl⟩)
    (.inl ⟨smallNatWord_and_one _ hYImm, rfl⟩)
    hOfRun
    (.inl ⟨smallNatWord_and_one _ hProdImm, rfl⟩)
    ?_
  by_cases hSame : (integerSign x ^^^ integerSign y) = 0
  · left
    have hEqProd : Int.ofNat (x.natAbs * y.natAbs) = x * y := by
      cases x with
      | ofNat a =>
        cases y with
        | ofNat b => rfl
        | negSucc b => simp [integerSign] at hSame
      | negSucc a =>
        cases y with
        | ofNat b => simp [integerSign] at hSame
        | negSucc b =>
          change Int.ofNat ((a + 1) * (b + 1)) = Int.negSucc a * Int.negSucc b
          simp [Int.negSucc_mul_negSucc]
    refine ⟨hSame, rfl, ?_⟩
    exact smallIntWord_congr hResSmall hProdSmall hEqProd.symm
  · right
    have hEqProd : -(Int.ofNat (x.natAbs * y.natAbs)) = x * y := by
      cases x with
      | ofNat a =>
        cases y with
        | ofNat b => simp [integerSign] at hSame
        | negSucc b =>
          change -(Int.ofNat (a * (b + 1))) = Int.ofNat a * Int.negSucc b
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]
          push_cast; ring
      | negSucc a =>
        cases y with
        | ofNat b =>
          change -(Int.ofNat ((a + 1) * b)) = Int.negSucc a * Int.ofNat b
          rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]
          push_cast; ring
        | negSucc b => simp [integerSign] at hSame
    have hNegSmall : WordSize.bits32.isSmallInt (-(Int.ofNat (x.natAbs * y.natAbs))) = true := by
      rwa [hEqProd]
    have hNegRun := intNeg_immediate_runs (env := env) core.combCore
      core.combAt core.combAdapted core.combNotImport core.combInstalled
      core.intNegAdapted core.intNegNotImport core.intNegInstalled
      memRel hPagesPos (.immediate _ hProdSmall) hNegSmall (tail := [])
    have hWordEq := smallIntWord_congr hNegSmall hResSmall hEqProd
    rw [hWordEq] at hNegRun
    exact ⟨hSame, hNegRun, .inl ⟨smallIntWord_and_one _ hProdSmall, rfl⟩⟩

end IntMul

/-! ## 6. `HostedStoreRel` & `Linking.Operation` for ALL 7 `Int` Arithmetic Primitives -/

section PinnedHostedStore

open FirTalos.HostedSteps (hostedServices ExternalOracleReply)
open Fir.Compiler.Contract (TargetOracle Observed)
open Fir.Wasm.Concrete.SpecHeap (exactWords_of_bytes_eq cellBytes)
open FirTalos.Binary.BinaryModel (reportDescriptor)
open FirTalos.Resident.Reuse (pagesFor bumped)
open Fir.Wasm.Emit.ResidentAllocator (oomFrontierMark)
open FirTalos.Linking

/-- Pin the hosted store's external implementation (`a.host.externals = ext`)
on top of any store relation `R`. -/
def Pinned (ext : ConcreteExternalImpl) (R : Store Host → Store Unit → Prop)
    (a : Store Host) (b : Store Unit) : Prop :=
  R a b ∧ a.host.externals = ext

/-- The concrete target oracle for private `scalarTable` primitives with no public host. -/
def scalarTargetOracle (mod : Spec.Module) : TargetOracle :=
  withPublicHost mod scalarTable (fun _ _ _ _ => .refuse "no public host")

/-- A hosted heap word readable by `readNatural` is canonically admitted in `s`
and lies in the mirrored (`Own start s.released`) portion of memory. -/
def CanonicalNatOperand (start : Nat) (s : MemoryState) (w : Word32) : Prop :=
  ∀ n, readNatural s w = .ok n →
    ∃ hdr, NaturalValidatorAdmission s w n hdr ∧
      ∀ p, w.value ≤ p → p < w.value + hdr.allocationBytes.toNat → Own start s.released p

/-- Symmetric canonicality predicate for `readInteger`. -/
def CanonicalIntOperand (start : Nat) (s : MemoryState) (w : Word32) : Prop :=
  ∀ i, readInteger s w = .ok i →
    ∃ hdr, IntegerValidatorAdmission s w i hdr ∧
      ∀ p, w.value ≤ p → p < w.value + hdr.allocationBytes.toNat → Own start s.released p

/-- Every heap `Natural`/`Integer` readable in `s` is canonically admitted and
disjoint from `s.released` link words. -/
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

/-- Transport `NaturalValidatorAdmission` across `Mirrors start s t`. -/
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

/-- Transport `IntegerValidatorAdmission` across `Mirrors start s t`. -/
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
            rw [hHdr] at hObj; dsimp only at hObj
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
            rw [hHdr] at hObj; dsimp only at hObj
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

private theorem decodePhysicalLanes_one_i32 {k0 : AbiKind}
    {args : List Value} {lanes : List LaneValue}
    (hK0 : k0.valueType = .i32)
    (hOk : decodePhysicalLanes 0 [k0] args = .ok lanes) :
    ∃ w : UInt32, args = [.i32 w] ∧ lanes = [.word32 (Word32.ofUInt32 w)] := by
  rcases args with _ | ⟨v0, _ | _⟩
  · simp [decodePhysicalLanes] at hOk
  · cases v0 <;>
      simp [decodePhysicalLanes, decodePhysicalLane, hK0,
        Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    exact ⟨_, rfl, hOk.symm⟩
  · simp only [decodePhysicalLanes, Bind.bind, Except.bind] at hOk
    cases h0 : decodePhysicalLane k0 v0 with
    | error e => cases e <;> simp [h0] at hOk
    | ok l0 => simp [h0] at hOk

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

private theorem contentsAt_one_eq {s : MemoryState} {ps : Array Spec.Param}
    {a0 : ConcreteValue} {c0 : Content}
    (h : contentsAt s ps #[a0] = some [c0]) :
    ∃ p0, decode s (paramType p0) a0 = some c0 := by
  unfold contentsAt at h
  rcases hPs : ps.toList with _ | ⟨p0, _⟩
  · simp [hPs] at h
  · simp only [hPs, List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil, Bind.bind, Option.bind, Pure.pure] at h
    cases hd0 : decode s (paramType p0) a0 with
    | none => simp [hd0] at h
    | some x0 =>
      simp only [hd0, Option.some.injEq, List.cons.injEq, and_true] at h
      exact ⟨p0, by rw [hd0, h]⟩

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

private theorem scalarTable_intOfNat_some {cs : List Content} {c : Content}
    (hTab : scalarTable ``Int.ofNat cs = some c) :
    ∃ c0 n, cs = [c0] ∧ Leaf.read (α := Nat) c0 = some n ∧ c = Leaf.give (Int.ofNat n) := by
  have hLT : leafTable ``Int.ofNat = intTable ``Int.ofNat := rfl
  simp only [scalarTable, hLT, intTable, fn1, fn1?, Option.bind_eq_bind, Option.bind_some] at hTab
  rcases cs with _ | ⟨c0, _ | _⟩ <;> try cases hTab
  cases h0 : Leaf.read (α := Nat) c0 with
  | none => simp [h0] at hTab
  | some n =>
    simp only [h0, Option.bind, Pure.pure, Option.some.injEq] at hTab
    exact ⟨c0, n, rfl, h0, hTab.symm⟩

private theorem scalarTable_intNegSucc_some {cs : List Content} {c : Content}
    (hTab : scalarTable ``Int.negSucc cs = some c) :
    ∃ c0 n, cs = [c0] ∧ Leaf.read (α := Nat) c0 = some n ∧ c = Leaf.give (Int.negSucc n) := by
  have hLT : leafTable ``Int.negSucc = intTable ``Int.negSucc := rfl
  simp only [scalarTable, hLT, intTable, fn1, fn1?, Option.bind_eq_bind, Option.bind_some] at hTab
  rcases cs with _ | ⟨c0, _ | _⟩ <;> try cases hTab
  cases h0 : Leaf.read (α := Nat) c0 with
  | none => simp [h0] at hTab
  | some n =>
    simp only [h0, Option.bind, Pure.pure, Option.some.injEq] at hTab
    exact ⟨c0, n, rfl, h0, hTab.symm⟩

private theorem scalarTable_intNatAbs_some {cs : List Content} {c : Content}
    (hTab : scalarTable ``Int.natAbs cs = some c) :
    ∃ c0 i, cs = [c0] ∧ Leaf.read (α := Int) c0 = some i ∧ c = Leaf.give i.natAbs := by
  have hLT : leafTable ``Int.natAbs = intTable ``Int.natAbs := rfl
  simp only [scalarTable, hLT, intTable, fn1, fn1?, Option.bind_eq_bind, Option.bind_some] at hTab
  rcases cs with _ | ⟨c0, _ | _⟩ <;> try cases hTab
  cases h0 : Leaf.read (α := Int) c0 with
  | none => simp [h0] at hTab
  | some i =>
    simp only [h0, Option.bind, Pure.pure, Option.some.injEq] at hTab
    exact ⟨c0, i, rfl, h0, hTab.symm⟩

private theorem scalarTable_intNeg_some {cs : List Content} {c : Content}
    (hTab : scalarTable ``Int.neg cs = some c) :
    ∃ c0 i, cs = [c0] ∧ Leaf.read (α := Int) c0 = some i ∧ c = Leaf.give (-i) := by
  have hLT : leafTable ``Int.neg = intTable ``Int.neg := rfl
  simp only [scalarTable, hLT, intTable, fn1, fn1?, Option.bind_eq_bind, Option.bind_some] at hTab
  rcases cs with _ | ⟨c0, _ | _⟩ <;> try cases hTab
  cases h0 : Leaf.read (α := Int) c0 with
  | none => simp [h0] at hTab
  | some i =>
    simp only [h0, Option.bind, Pure.pure, Option.some.injEq] at hTab
    exact ⟨c0, i, rfl, h0, hTab.symm⟩

private theorem scalarTable_intAdd_some {cs : List Content} {c : Content}
    (hTab : scalarTable ``Int.add cs = some c) :
    ∃ cL cR x y, cs = [cL, cR] ∧
      Leaf.read (α := Int) cL = some x ∧ Leaf.read (α := Int) cR = some y ∧
      c = Leaf.give (x + y) := by
  have hLT : leafTable ``Int.add = intTable ``Int.add := rfl
  simp only [scalarTable, hLT, intTable, fn2, fn2?, Option.bind_eq_bind, Option.bind_some] at hTab
  rcases cs with _ | ⟨cL, _ | ⟨cR, _ | _⟩⟩ <;> try cases hTab
  cases hL : Leaf.read (α := Int) cL with
  | none => simp [hL] at hTab
  | some x =>
    cases hR : Leaf.read (α := Int) cR with
    | none => simp [hL, hR] at hTab
    | some y =>
      simp only [hL, hR, Option.bind, Pure.pure, Option.some.injEq] at hTab
      exact ⟨cL, cR, x, y, rfl, hL, hR, hTab.symm⟩

private theorem scalarTable_intSub_some {cs : List Content} {c : Content}
    (hTab : scalarTable ``Int.sub cs = some c) :
    ∃ cL cR x y, cs = [cL, cR] ∧
      Leaf.read (α := Int) cL = some x ∧ Leaf.read (α := Int) cR = some y ∧
      c = Leaf.give (x - y) := by
  have hLT : leafTable ``Int.sub = intTable ``Int.sub := rfl
  simp only [scalarTable, hLT, intTable, fn2, fn2?, Option.bind_eq_bind, Option.bind_some] at hTab
  rcases cs with _ | ⟨cL, _ | ⟨cR, _ | _⟩⟩ <;> try cases hTab
  cases hL : Leaf.read (α := Int) cL with
  | none => simp [hL] at hTab
  | some x =>
    cases hR : Leaf.read (α := Int) cR with
    | none => simp [hL, hR] at hTab
    | some y =>
      simp only [hL, hR, Option.bind, Pure.pure, Option.some.injEq] at hTab
      exact ⟨cL, cR, x, y, rfl, hL, hR, hTab.symm⟩

private theorem leafGive_int_immediate {i : Int} (hSmall : WordSize.bits32.isSmallInt i = true) :
    Leaf.give i = .tagged (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i) := by
  change (if h : WordSize.bits32.isSmallInt i = true then
      Content.tagged (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)
    else Content.leaf (.integer i)) = _
  rw [dite_eq_left hSmall]

private theorem leafGive_nat_immediate {n : Nat} (hSmall : n ≤ WordSize.bits32.maxTaggedPayload) :
    Leaf.give n = .tagged n hSmall := by
  change (if h : n ≤ WordSize.bits32.maxTaggedPayload then
      Content.tagged n h else Content.leaf (.natural n)) = _
  rw [dite_eq_left hSmall]

private theorem leafGive_int_heap {i : Int} (hBig : WordSize.bits32.isSmallInt i = false) :
    Leaf.give i = .leaf (.integer i) := by
  change (if h : WordSize.bits32.isSmallInt i = true then
      Content.tagged (WordSize.bits32.encodeSmallIntPayload i) (smallInt_bound i)
    else Content.leaf (.integer i)) = _
  rw [dite_eq_right (by rw [hBig]; decide)]

private theorem leafGive_nat_heap {n : Nat} (hBig : ¬ n ≤ WordSize.bits32.maxTaggedPayload) :
    Leaf.give n = .leaf (.natural n) := by
  change (if h : n ≤ WordSize.bits32.maxTaggedPayload then
      Content.tagged n h else Content.leaf (.natural n)) = _
  rw [dite_eq_right hBig]

private theorem trap_not_hostedExhausted_of_decode {a a' : Store Host} {f : HostFailure} {msg : String}
    (hTrap : trap (clearFailure a) f = .Trap a' msg)
    (hNotEx : ∀ r, f ≠ .runtime (.target (.memory (.addressSpaceExhausted r))))
    (hNotHost : ∀ w, f ≠ .runtime (.target (.hostExhausted w))) :
    ¬ HostedExhausted a' := by
  simp only [trap, Wasm.HostResult.Trap.injEq] at hTrap
  obtain ⟨rfl, _⟩ := hTrap
  rintro (⟨r, hEq⟩ | ⟨w, hEq⟩)
  · simp only [Option.some.injEq] at hEq; exact hNotEx r hEq
  · simp only [Option.some.injEq] at hEq; exact hNotHost w hEq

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
  | _, [], _ :: _, _, hErr, _ => by simp [decodePhysicalLanes] at hErr; subst hErr; intro h; cases h
  | _, _ :: _, [], _, hErr, _ => by simp [decodePhysicalLanes] at hErr; subst hErr; intro h; cases h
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

/-- Helper to extract the return of a pinned unary private `scalarTable` call. -/
private theorem externalStep_pinned_unary_tagged
    {mod : Spec.Module} {op : ExternalOperation} {resultKind k0 : AbiKind}
    {a a' : Store Host} {args out : List Value}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0])
    (hK0 : k0.valueType = .i32)
    (hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1)
    (hRet : externalStep op resultKind a args = .Return out a') :
    ∃ (w : UInt32) (d : Spec.Decl) (c0 resC : Content),
      args = [.i32 w] ∧
      mod.program.findDecl? op.name = some d ∧
      contentsAt a.host.runtime.heap d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] ∧
      scalarTable op.name [c0] = some resC ∧
      answerable resC = true ∧
      ((∀ n hB, resC = .tagged n hB →
        ∃ e : ConcreteExternalEvent,
          out = [.i32 (UInt32.ofNat (Word32.encodeImmediate n hB).value)] ∧
          a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e } ∧
          hostedServices.observe (scalarTargetOracle mod) e = none) ∧
       (∀ o, resC = .leaf o →
        ∃ (s' : MemoryState) (addr : Word32) (e : ConcreteExternalEvent),
          ¬ wordModulus - a.host.runtime.heap.heapCursor < cellBytes o ∧
          allocateLeaf a.host.runtime.heap o = .ok (s', addr) ∧
          out = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime a { a.host.runtime with heap := s', trace := a.host.runtime.trace.push e } ∧
          hostedServices.observe (scalarTargetOracle mod) e = none)) := by
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨w, rfl, rfl⟩ := decodePhysicalLanes_one_i32 hK0 hDec
    rw [hDec] at hRet; dsimp only at hRet; rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest op resultKind #[.word32 (Word32.ofUInt32 w)]
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable op.name #[.word32 (Word32.ofUInt32 w)]
          a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req,
        concreteExternalRequest, ConcreteValue.ofLaneValue]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hRet
    unfold leafHost at hRet
    cases hFind : mod.program.findDecl? op.name with
    | none => rw [hFind] at hRet; simp [trap] at hRet
    | some d =>
      rw [hFind] at hRet; dsimp only at hRet
      cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 w)] &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false => rw [hLent] at hRet; simp [trap] at hRet
      | true =>
        rw [hLent] at hRet; simp only [↓reduceIte] at hRet
        cases hCs : contentsAt a.host.runtime.heap d.params #[.word32 (Word32.ofUInt32 w)] with
        | none => rw [hCs] at hRet; simp [trap] at hRet
        | some cs =>
          rw [hCs] at hRet; simp only [Option.bind_some] at hRet
          cases hTab : scalarTable op.name cs with
          | none => rw [hTab] at hRet; simp [trap] at hRet
          | some resC =>
            rw [hTab] at hRet; dsimp only at hRet
            have hLen1 := hArity cs resC hTab
            rcases cs with _ | ⟨c0, _ | _⟩ <;> simp at hLen1
            cases hAnsOk : (answerable resC && (ImpureType.ofExpr? d.type).any (hasType resC)) with
            | false => rw [hAnsOk] at hRet; simp [trap] at hRet
            | true =>
              rw [hAnsOk] at hRet; simp only [↓reduceIte] at hRet
              have hAns : answerable resC = true := (Bool.and_eq_true _ _).mp hAnsOk |>.1
              refine ⟨w, d, c0, resC, rfl, rfl, hCs, hTab, hAns, ?_, ?_⟩
              · intro n hB hEq
                subst hEq
                dsimp only [answer, ConcreteValue.toLaneValue] at hRet
                split at hRet
                · simp only [Wasm.HostResult.Return.injEq] at hRet
                  obtain ⟨rfl, rfl⟩ := hRet
                  refine ⟨req.event a.host.runtime.heap a.host.runtime.world
                      (.word32 (.encodeImmediate n hB)) a.host.runtime.world,
                    rfl, by simp [ConcreteRuntimeState.applyExternalResponse], ?_⟩
                  have hMap : Array.map ConcreteValue.ofLaneValue #[LaneValue.word32 (Word32.ofUInt32 w)] =
                      #[ConcreteValue.word32 (Word32.ofUInt32 w)] := by simp [ConcreteValue.ofLaneValue]
                  simp only [hostedServices, ConcreteExternalRequest.event, hNotPanic,
                    Bool.false_eq_true, ↓reduceIte, ExternalOracleReply, scalarTargetOracle,
                    withPublicHost, hPriv, req, concreteExternalRequest, hMap,
                    leafHost, hFind, hLent, hCs, Option.bind_some, hTab, hAnsOk, answer]
                · simp [trap] at hRet
              · intro o hEq
                subst hEq
                simp only [answer] at hRet
                by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor < cellBytes o
                · rw [dite_eq_left hLack] at hRet; simp [trap] at hRet
                · rw [dite_eq_right hLack] at hRet
                  cases hAlloc : allocateLeaf a.host.runtime.heap o with
                  | error _ => rw [hAlloc] at hRet; simp [trap] at hRet
                  | ok pair =>
                    rcases pair with ⟨s', addr⟩
                    rw [hAlloc] at hRet; dsimp only [ConcreteValue.toLaneValue] at hRet
                    split at hRet
                    · simp only [Wasm.HostResult.Return.injEq] at hRet
                      obtain ⟨rfl, rfl⟩ := hRet
                      refine ⟨s', addr, req.event a.host.runtime.heap a.host.runtime.world
                          (.word32 addr) a.host.runtime.world, hLack, rfl, rfl,
                        by simp [ConcreteRuntimeState.applyExternalResponse], ?_⟩
                      have hMap : Array.map ConcreteValue.ofLaneValue #[LaneValue.word32 (Word32.ofUInt32 w)] =
                          #[ConcreteValue.word32 (Word32.ofUInt32 w)] := by simp [ConcreteValue.ofLaneValue]
                      simp only [hostedServices, ConcreteExternalRequest.event, hNotPanic,
                        Bool.false_eq_true, ↓reduceIte, ExternalOracleReply, scalarTargetOracle,
                        withPublicHost, hPriv, req, concreteExternalRequest, hMap,
                        leafHost, hFind, hLent, hCs, Option.bind_some, hTab, hAnsOk, answer,
                        dite_eq_right hLack, hAlloc]
                    · simp [trap] at hRet

/-- Helper to extract the return of a pinned binary private `scalarTable` call. -/
private theorem externalStep_pinned_binary_tagged
    {mod : Spec.Module} {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {a a' : Store Host} {args out : List Value}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 2)
    (hRet : externalStep op resultKind a args = .Return out a') :
    ∃ (lw rw : UInt32) (d : Spec.Decl) (c0 c1 resC : Content),
      args = [.i32 lw, .i32 rw] ∧
      mod.program.findDecl? op.name = some d ∧
      contentsAt a.host.runtime.heap d.params
        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] = some [c0, c1] ∧
      scalarTable op.name [c0, c1] = some resC ∧
      answerable resC = true ∧
      ((∀ n hB, resC = .tagged n hB →
        ∃ e : ConcreteExternalEvent,
          out = [.i32 (UInt32.ofNat (Word32.encodeImmediate n hB).value)] ∧
          a' = replaceRuntime a { a.host.runtime with trace := a.host.runtime.trace.push e } ∧
          hostedServices.observe (scalarTargetOracle mod) e = none) ∧
       (∀ o, resC = .leaf o →
        ∃ (s' : MemoryState) (addr : Word32) (e : ConcreteExternalEvent),
          ¬ wordModulus - a.host.runtime.heap.heapCursor < cellBytes o ∧
          allocateLeaf a.host.runtime.heap o = .ok (s', addr) ∧
          out = [.i32 (UInt32.ofNat addr.value)] ∧
          a' = replaceRuntime a { a.host.runtime with heap := s', trace := a.host.runtime.trace.push e } ∧
          hostedServices.observe (scalarTargetOracle mod) e = none)) := by
  unfold externalStep at hRet
  rw [hParams] at hRet
  cases hDec : decodePhysicalLanes 0 [k0, k1] args with
  | error f => rw [hDec] at hRet; simp [trap] at hRet
  | ok lanes =>
    obtain ⟨lw, rw, rfl, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hDec] at hRet; dsimp only at hRet; rw [hPin] at hRet
    unfold ConcreteExternalImpl.invoke at hRet
    set req := concreteExternalRequest op resultKind
      #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)]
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
      rw [hFind] at hRet; dsimp only at hRet
      cases hLent : (allLentAt d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false => rw [hLent] at hRet; simp [trap] at hRet
      | true =>
        rw [hLent] at hRet; simp only [↓reduceIte] at hRet
        cases hCs : contentsAt a.host.runtime.heap d.params
            #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] with
        | none => rw [hCs] at hRet; simp [trap] at hRet
        | some cs =>
          rw [hCs] at hRet; simp only [Option.bind_some] at hRet
          cases hTab : scalarTable op.name cs with
          | none => rw [hTab] at hRet; simp [trap] at hRet
          | some resC =>
            rw [hTab] at hRet; dsimp only at hRet
            have hLen2 := hArity cs resC hTab
            rcases cs with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hLen2
            cases hAnsOk : (answerable resC && (ImpureType.ofExpr? d.type).any (hasType resC)) with
            | false => rw [hAnsOk] at hRet; simp [trap] at hRet
            | true =>
              rw [hAnsOk] at hRet; simp only [↓reduceIte] at hRet
              have hAns : answerable resC = true := (Bool.and_eq_true _ _).mp hAnsOk |>.1
              refine ⟨lw, rw, d, c0, c1, resC, rfl, rfl, hCs, hTab, hAns, ?_, ?_⟩
              · intro n hB hEq
                subst hEq
                dsimp only [answer, ConcreteValue.toLaneValue] at hRet
                split at hRet
                · simp only [Wasm.HostResult.Return.injEq] at hRet
                  obtain ⟨rfl, rfl⟩ := hRet
                  refine ⟨req.event a.host.runtime.heap a.host.runtime.world
                      (.word32 (.encodeImmediate n hB)) a.host.runtime.world,
                    rfl, by simp [ConcreteRuntimeState.applyExternalResponse], ?_⟩
                  have hMap : Array.map ConcreteValue.ofLaneValue
                      #[LaneValue.word32 (Word32.ofUInt32 lw), LaneValue.word32 (Word32.ofUInt32 rw)] =
                      #[ConcreteValue.word32 (Word32.ofUInt32 lw), ConcreteValue.word32 (Word32.ofUInt32 rw)] := by
                    simp [ConcreteValue.ofLaneValue]
                  simp only [hostedServices, ConcreteExternalRequest.event, hNotPanic,
                    Bool.false_eq_true, ↓reduceIte, ExternalOracleReply, scalarTargetOracle,
                    withPublicHost, hPriv, req, concreteExternalRequest, hMap,
                    leafHost, hFind, hLent, hCs, Option.bind_some, hTab, hAnsOk, answer]
                · simp [trap] at hRet
              · intro o hEq
                subst hEq
                simp only [answer] at hRet
                by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor < cellBytes o
                · rw [dite_eq_left hLack] at hRet; simp [trap] at hRet
                · rw [dite_eq_right hLack] at hRet
                  cases hAlloc : allocateLeaf a.host.runtime.heap o with
                  | error _ => rw [hAlloc] at hRet; simp [trap] at hRet
                  | ok pair =>
                    rcases pair with ⟨s', addr⟩
                    rw [hAlloc] at hRet; dsimp only [ConcreteValue.toLaneValue] at hRet
                    split at hRet
                    · simp only [Wasm.HostResult.Return.injEq] at hRet
                      obtain ⟨rfl, rfl⟩ := hRet
                      refine ⟨s', addr, req.event a.host.runtime.heap a.host.runtime.world
                          (.word32 addr) a.host.runtime.world, hLack, rfl, rfl,
                        by simp [ConcreteRuntimeState.applyExternalResponse], ?_⟩
                      have hMap : Array.map ConcreteValue.ofLaneValue
                          #[LaneValue.word32 (Word32.ofUInt32 lw), LaneValue.word32 (Word32.ofUInt32 rw)] =
                          #[ConcreteValue.word32 (Word32.ofUInt32 lw), ConcreteValue.word32 (Word32.ofUInt32 rw)] := by
                        simp [ConcreteValue.ofLaneValue]
                      simp only [hostedServices, ConcreteExternalRequest.event, hNotPanic,
                        Bool.false_eq_true, ↓reduceIte, ExternalOracleReply, scalarTargetOracle,
                        withPublicHost, hPriv, req, concreteExternalRequest, hMap,
                        leafHost, hFind, hLent, hCs, Option.bind_some, hTab, hAnsOk, answer,
                        dite_eq_right hLack, hAlloc]
                    · simp [trap] at hRet

/-- Helper to extract `HostedExhausted` impossibility when a pinned private `scalarTable`
call returns only `.tagged` values on the specific inputs `args`. -/
private theorem externalStep_pinned_not_exhausted_at
    {mod : Spec.Module} {op : ExternalOperation} {resultKind : AbiKind}
    {a a' : Store Host} {args : List Value} {msg : String}
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hSmallAt : ∀ d lanes cs c,
      decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes →
      mod.program.findDecl? op.name = some d →
      contentsAt a.host.runtime.heap d.params (lanes.toArray.map ConcreteValue.ofLaneValue) = some cs →
      scalarTable op.name cs = some c →
      ∃ n hB, c = .tagged n hB)
    (hTrap : externalStep op resultKind a args = .Trap a' msg) :
    ¬ HostedExhausted a' := by
  unfold externalStep at hTrap
  cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
  | error f =>
    rw [hDec] at hTrap
    have hNotRt := decodePhysicalLanes_not_runtime hDec
    exact trap_not_hostedExhausted_of_decode hTrap (fun _ => hNotRt _) (fun _ => hNotRt _)
  | ok lanes =>
    rw [hDec] at hTrap; dsimp only at hTrap; rw [hPin] at hTrap
    unfold ConcreteExternalImpl.invoke at hTrap
    set req := concreteExternalRequest op resultKind lanes.toArray
    have hReqPanic : req.isPanicCore = false := hNotPanic
    have hReply : ExternalOracleReply (scalarTargetOracle mod) req a.host.runtime =
        leafHost mod scalarTable op.name
          (req.args.map ConcreteValue.ofLaneValue) a.host.runtime.heap a.host.runtime.world := by
      simp [ExternalOracleReply, scalarTargetOracle, withPublicHost, hPriv, req, concreteExternalRequest]
    simp only [hostedServices, hReqPanic, Bool.false_eq_true, ↓reduceIte, hReply,
      Bind.bind, Except.bind, Pure.pure, Except.pure] at hTrap
    unfold leafHost at hTrap
    cases hFind : mod.program.findDecl? op.name with
    | none =>
      rw [hFind] at hTrap
      exact trap_not_hostedExhausted_of_decode hTrap
        (fun _ h => by simp [ConcreteError.toTrap] at h)
        (fun _ h => by simp [ConcreteError.toTrap] at h)
    | some d =>
      rw [hFind] at hTrap; dsimp only at hTrap
      cases hLent : (allLentAt d.params (req.args.map ConcreteValue.ofLaneValue) &&
          ((mod.metaOf op.name).resultMode == .owned)) with
      | false =>
        rw [hLent] at hTrap
        exact trap_not_hostedExhausted_of_decode hTrap
          (fun _ h => by simp [ConcreteError.toTrap] at h)
          (fun _ h => by simp [ConcreteError.toTrap] at h)
      | true =>
        rw [hLent] at hTrap; simp only [↓reduceIte] at hTrap
        cases hCs : contentsAt a.host.runtime.heap d.params (req.args.map ConcreteValue.ofLaneValue) with
        | none =>
          rw [hCs] at hTrap
          exact trap_not_hostedExhausted_of_decode hTrap
            (fun _ h => by simp [ConcreteError.toTrap] at h)
            (fun _ h => by simp [ConcreteError.toTrap] at h)
        | some cs =>
          rw [hCs] at hTrap; simp only [Option.bind_some] at hTrap
          cases hTab : scalarTable op.name cs with
          | none =>
            rw [hTab] at hTrap
            exact trap_not_hostedExhausted_of_decode hTrap
              (fun _ h => by simp [ConcreteError.toTrap] at h)
              (fun _ h => by simp [ConcreteError.toTrap] at h)
          | some c =>
            rw [hTab] at hTrap; dsimp only at hTrap
            cases hAnsOk : (answerable c && (ImpureType.ofExpr? d.type).any (hasType c)) with
            | false =>
              rw [hAnsOk] at hTrap
              exact trap_not_hostedExhausted_of_decode hTrap
                (fun _ h => by simp [ConcreteError.toTrap] at h)
                (fun _ h => by simp [ConcreteError.toTrap] at h)
            | true =>
              rw [hAnsOk] at hTrap; simp only [↓reduceIte] at hTrap
              obtain ⟨n, hB, rfl⟩ := hSmallAt d lanes cs c hDec hFind hCs hTab
              simp only [answer, ConcreteValue.toLaneValue] at hTrap
              cases hTy : ((LaneValue.word32 (Word32.encodeImmediate n hB)).valueType == resultKind.valueType) with
              | true => rw [hTy] at hTrap; simp at hTrap
              | false =>
                rw [hTy] at hTrap; simp only [Bool.false_eq_true, ↓reduceIte] at hTrap
                exact trap_not_hostedExhausted_of_decode hTrap
                  (fun _ h => by cases h) (fun _ h => by cases h)

private theorem pagesPos_of_hostedStoreRel {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    {a : Store Host} {b : Store Unit}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b) :
    0 < b.mem.pages := by
  obtain ⟨t, hMemRel, hMir⟩ := rel.store.memory
  have hPos : 0 < t.heapCursor := by
    rw [hMir.cursor]
    have h1 := rel.startBase
    have h2 := rel.startLe
    unfold heapBase at h1; omega
  have hIn : t.heapCursor ≤ b.mem.pages * wasmPageBytes := by
    rw [← hMemRel.size_eq]; exact hMir.frontier.cursorInBounds
  unfold wasmPageBytes at hIn; omega

/-! ### 6.1 Non-Allocating Immediate-Result `Linking.Operation` for ALL 7 `Int` Primitives -/

/-- `Linking.Operation` for `Int.ofNat` on Astra's exact `Pinned` `HostedStoreRel`
whenever the result fits in a small tagged `Int` (`n < 2^30`). -/
theorem operation_intOfNat_immediate_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : ImportDecl} {op : ExternalOperation}
    {resultKind k0 : AbiKind} {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    {allocIdx copyIdx : Nat}
    (closed : n.imports = []) (emitted : Emitted n)
    (natCore : NatDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    (hAlloc : callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCopy : callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyIdx)
    (adapted : FirTalos.function sm ResidentBigNumeric.intOfNatFunction = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp) (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = ``Int.ofNat)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0]) (hK0 : k0.valueType = .i32)
    (hImm : ∀ s d w c0 x, mod.program.findDecl? ``Int.ofNat = some d →
      contentsAt s d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] →
      Leaf.read (α := Nat) c0 = some x → WordSize.bits32.isSmallInt (Int.ofNat x) = true) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, rfl, _, _⟩ := scalarTable_intOfNat_some hT; rfl
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
    obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
    obtain ⟨w, d, c0, resC, rfl, hFind, hCs, hTab, _, hTag, _⟩ :=
      externalStep_pinned_unary_tagged hPin hNotPanic hPriv hParams hK0 hArity ran
    rw [hName] at hFind hTab
    obtain ⟨c0', x, hEqC, hRead, rfl⟩ := scalarTable_intOfNat_some hTab
    cases hEqC
    obtain ⟨p0, hDec0⟩ := contentsAt_one_eq hCs
    have hWRel : NatWordRel tMem w x := by
      simpa [Word32.ofUInt32] using decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 w)) hDec0 hRead
    have hSmall : WordSize.bits32.isSmallInt (Int.ofNat x) = true := hImm _ d w c0 x hFind hCs hRead
    obtain ⟨e, rfl, rfl, hSilent⟩ := hTag _ (smallInt_bound (Int.ofNat x)) (leafGive_int_immediate hSmall)
    refine .inl ?_
    have hRuns := intOfNat_immediate_runs (env := {}) natCore smallMake hAlloc hCopy adapted
      (by rw [closed]; rfl) (by rw [closed]; exact found) hMemRel (pagesPos_of_hostedStoreRel hRel)
      hWRel hSmall (tail := tail)
    obtain ⟨N, hRuns⟩ := hRuns
    refine ⟨N, fun fuel hle => ?_⟩
    obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
    subst st
    exact ⟨out, b, hRun, by simp [hOut, resultsLen, smallIntWord],
      ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  · intro a a' b args tail msg ⟨⟨_, hPin⟩, _⟩ hTrap hEnd
    refine absurd hEnd (externalStep_pinned_not_exhausted_at hPin hNotPanic hPriv ?_ hTrap)
    intro d lanes cs c hDec hFind hCs hTab
    rw [hParams] at hDec
    obtain ⟨w, _, rfl⟩ := decodePhysicalLanes_one_i32 hK0 hDec
    rw [hName] at hFind hTab
    obtain ⟨c0, x, rfl, hRead, rfl⟩ := scalarTable_intOfNat_some hTab
    have hSmall := hImm _ d w c0 x hFind (by simpa [ConcreteValue.ofLaneValue] using hCs) hRead
    exact ⟨_, smallInt_bound (Int.ofNat x), leafGive_int_immediate hSmall⟩

/-- `Linking.Operation` for `Int.negSucc` on Astra's exact `Pinned` `HostedStoreRel`
whenever `Int.negSucc x` fits in a small tagged `Int` (`x < 2^30`). -/
theorem operation_intNegSucc_immediate_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : ImportDecl} {op : ExternalOperation}
    {resultKind k0 : AbiKind} {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    {valNatIdx natCntIdx sumCarryIdx allocObjIdx writeSumIdx : Nat}
    (closed : n.imports = []) (emitted : Emitted n)
    (smallMake : SmallMakeInstalled sm n)
    (hVal : callIndex? sm (.declaration ResidentBigNumeric.validateNaturalName) = some valNatIdx)
    (hCnt : callIndex? sm (.declaration ResidentBigNumeric.naturalCountName) = some natCntIdx)
    (hSC : callIndex? sm (.declaration ResidentBigNumeric.sumCarryFromName) = some sumCarryIdx)
    (hAl : callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocObjIdx)
    (hWS : callIndex? sm (.declaration ResidentBigNumeric.writeSumFromName) = some writeSumIdx)
    (adapted : FirTalos.function sm ResidentBigNumeric.intNegSuccFunction = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp) (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = ``Int.negSucc)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0]) (hK0 : k0.valueType = .i32)
    (hImm : ∀ s d w c0 x, mod.program.findDecl? ``Int.negSucc = some d →
      contentsAt s d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] →
      Leaf.read (α := Nat) c0 = some x → WordSize.bits32.isSmallInt (Int.negSucc x) = true) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, rfl, _, _⟩ := scalarTable_intNegSucc_some hT; rfl
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
    obtain ⟨tMem, _, hMir⟩ := hRel.store.memory
    obtain ⟨w, d, c0, resC, rfl, hFind, hCs, hTab, _, hTag, _⟩ :=
      externalStep_pinned_unary_tagged hPin hNotPanic hPriv hParams hK0 hArity ran
    rw [hName] at hFind hTab
    obtain ⟨c0', x, hEqC, hRead, hRes⟩ := scalarTable_intNegSucc_some hTab
    cases hEqC
    obtain ⟨p0, hDec0⟩ := contentsAt_one_eq hCs
    have hWRel : NatWordRel tMem w x := by
      simpa [Word32.ofUInt32] using decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 w)) hDec0 hRead
    have hSmall : WordSize.bits32.isSmallInt (Int.negSucc x) = true := hImm _ d w c0 x hFind hCs hRead
    obtain ⟨e, rfl, rfl, hSilent⟩ := hTag _ (smallInt_bound (Int.negSucc x)) (hRes.trans (leafGive_int_immediate hSmall))
    refine .inl ?_
    have hRuns := intNegSucc_immediate_runs (env := {}) smallMake hVal hCnt hSC hAl hWS adapted
      (by rw [closed]; rfl) (by rw [closed]; exact found) (pagesPos_of_hostedStoreRel hRel)
      hWRel hSmall (tail := tail)
    obtain ⟨N, hRuns⟩ := hRuns
    refine ⟨N, fun fuel hle => ?_⟩
    obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
    subst st
    exact ⟨out, b, hRun, by simp [hOut, resultsLen, smallIntWord],
      ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  · intro a a' b args tail msg ⟨⟨_, hPin⟩, _⟩ hTrap hEnd
    refine absurd hEnd (externalStep_pinned_not_exhausted_at hPin hNotPanic hPriv ?_ hTrap)
    intro d lanes cs c hDec hFind hCs hTab
    rw [hParams] at hDec
    obtain ⟨w, _, rfl⟩ := decodePhysicalLanes_one_i32 hK0 hDec
    rw [hName] at hFind hTab
    obtain ⟨c0, x, rfl, hRead, hRes⟩ := scalarTable_intNegSucc_some hTab
    have hSmall := hImm _ d w c0 x hFind (by simpa [ConcreteValue.ofLaneValue] using hCs) hRead
    exact ⟨_, smallInt_bound (Int.negSucc x), hRes.trans (leafGive_int_immediate hSmall)⟩

/-- `Linking.Operation` for `Int.natAbs` on Astra's exact `Pinned` `HostedStoreRel`
whenever the result fits in a tagged `Nat` (`x.natAbs ≤ maxTaggedPayload`, covering BOTH
all immediate `Int` inputs AND 1-limb heap `Int`s `±[2^30, 2^31)`!). -/
theorem operation_intNatAbs_immediate_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : ImportDecl} {op : ExternalOperation}
    {resultKind k0 : AbiKind} {sm : Fir.Wasm.Module} {fn : Wasm.Function}
    {allocIdx copyIdx : Nat}
    (closed : n.imports = []) (emitted : Emitted n)
    (intCore : IntDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    (hAlloc : callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCopy : callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyIdx)
    (adapted : FirTalos.function sm ResidentBigNumeric.intNatAbsFunction = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp) (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = ``Int.natAbs)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0]) (hK0 : k0.valueType = .i32)
    (hImm : ∀ s d w c0 x, mod.program.findDecl? ``Int.natAbs = some d →
      contentsAt s d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] →
      Leaf.read (α := Int) c0 = some x → x.natAbs ≤ WordSize.bits32.maxTaggedPayload) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, rfl, _, _⟩ := scalarTable_intNatAbs_some hT; rfl
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
    obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
    obtain ⟨w, d, c0, resC, rfl, hFind, hCs, hTab, _, hTag, _⟩ :=
      externalStep_pinned_unary_tagged hPin hNotPanic hPriv hParams hK0 hArity ran
    rw [hName] at hFind hTab
    obtain ⟨c0', x, hEqC, hRead, rfl⟩ := scalarTable_intNatAbs_some hTab
    cases hEqC
    obtain ⟨p0, hDec0⟩ := contentsAt_one_eq hCs
    have hWRel : IntWordRel tMem w x := by
      simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 w)) hDec0 hRead
    have hSmall : x.natAbs ≤ WordSize.bits32.maxTaggedPayload := hImm _ d w c0 x hFind hCs hRead
    have hSmall' : x.natAbs ≤ Fir.LeanIR.Impure.maxTaggedPayload := hSmall
    obtain ⟨e, rfl, rfl, hSilent⟩ := hTag _ hSmall (leafGive_nat_immediate hSmall)
    refine .inl ?_
    have hRuns := intNatAbs_immediate_runs (env := {}) intCore smallMake hAlloc hCopy adapted
      (by rw [closed]; rfl) (by rw [closed]; exact found) hMemRel (pagesPos_of_hostedStoreRel hRel)
      hWRel hSmall' (tail := tail)
    obtain ⟨N, hRuns⟩ := hRuns
    refine ⟨N, fun fuel hle => ?_⟩
    obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
    subst st
    exact ⟨out, b, hRun, by simp [hOut, resultsLen, smallNatWord],
      ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  · intro a a' b args tail msg ⟨⟨_, hPin⟩, _⟩ hTrap hEnd
    refine absurd hEnd (externalStep_pinned_not_exhausted_at hPin hNotPanic hPriv ?_ hTrap)
    intro d lanes cs c hDec hFind hCs hTab
    rw [hParams] at hDec
    obtain ⟨w, _, rfl⟩ := decodePhysicalLanes_one_i32 hK0 hDec
    rw [hName] at hFind hTab
    obtain ⟨c0, x, rfl, hRead, rfl⟩ := scalarTable_intNatAbs_some hTab
    have hSmall := hImm _ d w c0 x hFind (by simpa [ConcreteValue.ofLaneValue] using hCs) hRead
    exact ⟨_, hSmall, leafGive_nat_immediate hSmall⟩

/-- `Linking.Operation` for `Int.neg` on Astra's exact `Pinned` `HostedStoreRel`
whenever `-x` fits in a small tagged `Int` (covering BOTH all immediate `x ≠ -2^30`
AND heap `x = +2^30` whose negation `-2^30` IS immediate!). -/
theorem operation_intNeg_immediate_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : ImportDecl} {op : ExternalOperation}
    {resultKind k0 : AbiKind} {sm : Fir.Wasm.Module} {fn combFn : Wasm.Function}
    {combIdx : Nat}
    (closed : n.imports = []) (emitted : Emitted n)
    (combCore : IntCombineCoreInstalled sm n)
    (hCombAt : callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombInstalled : n.funcs[combIdx]? = some combFn)
    (adapted : FirTalos.function sm ResidentBigNumeric.intNegFunction = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp) (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = ``Int.neg)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0]) (hK0 : k0.valueType = .i32)
    (hImm : ∀ s d w c0 x, mod.program.findDecl? ``Int.neg = some d →
      contentsAt s d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] →
      Leaf.read (α := Int) c0 = some x → WordSize.bits32.isSmallInt (-x) = true) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, rfl, _, _⟩ := scalarTable_intNeg_some hT; rfl
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
    obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
    obtain ⟨w, d, c0, resC, rfl, hFind, hCs, hTab, _, hTag, _⟩ :=
      externalStep_pinned_unary_tagged hPin hNotPanic hPriv hParams hK0 hArity ran
    rw [hName] at hFind hTab
    obtain ⟨c0', x, hEqC, hRead, rfl⟩ := scalarTable_intNeg_some hTab
    cases hEqC
    obtain ⟨p0, hDec0⟩ := contentsAt_one_eq hCs
    have hWRel : IntWordRel tMem w x := by
      simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 w)) hDec0 hRead
    have hSmall : WordSize.bits32.isSmallInt (-x) = true := hImm _ d w c0 x hFind hCs hRead
    obtain ⟨e, rfl, rfl, hSilent⟩ := hTag _ (smallInt_bound (-x)) (leafGive_int_immediate hSmall)
    refine .inl ?_
    have hRuns := intNeg_immediate_runs (env := {}) combCore hCombAt hCombAdapted
      (by rw [closed]; rfl) (by rw [closed]; exact hCombInstalled) adapted
      (by rw [closed]; rfl) (by rw [closed]; exact found) hMemRel (pagesPos_of_hostedStoreRel hRel)
      hWRel hSmall (tail := tail)
    obtain ⟨N, hRuns⟩ := hRuns
    refine ⟨N, fun fuel hle => ?_⟩
    obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
    subst st
    exact ⟨out, b, hRun, by simp [hOut, resultsLen, smallIntWord],
      ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  · intro a a' b args tail msg ⟨⟨_, hPin⟩, _⟩ hTrap hEnd
    refine absurd hEnd (externalStep_pinned_not_exhausted_at hPin hNotPanic hPriv ?_ hTrap)
    intro d lanes cs c hDec hFind hCs hTab
    rw [hParams] at hDec
    obtain ⟨w, _, rfl⟩ := decodePhysicalLanes_one_i32 hK0 hDec
    rw [hName] at hFind hTab
    obtain ⟨c0, x, rfl, hRead, rfl⟩ := scalarTable_intNeg_some hTab
    have hSmall := hImm _ d w c0 x hFind (by simpa [ConcreteValue.ofLaneValue] using hCs) hRead
    exact ⟨_, smallInt_bound (-x), leafGive_int_immediate hSmall⟩

/-- `Linking.Operation` for `Int.add` on Astra's exact `Pinned` `HostedStoreRel`
for ANY canonical immediate OR multi-limb heap operands `(x, y)` whose sum `x + y`
fits in a small tagged `Int` (including full multi-limb cancellation!). -/
theorem operation_intAdd_immediate_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : ImportDecl} {op : ExternalOperation}
    {resultKind k0 k1 : AbiKind} {sm : Fir.Wasm.Module} {fn combFn : Wasm.Function}
    {combIdx : Nat}
    (closed : n.imports = []) (emitted : Emitted n)
    (combCore : IntCombineCoreInstalled sm n)
    (hCombAt : callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombInstalled : n.funcs[combIdx]? = some combFn)
    (adapted : FirTalos.function sm ResidentBigNumeric.intAddFunction = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp) (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = ``Int.add)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hImm : ∀ s d lw rw c0 c1 x y, mod.program.findDecl? ``Int.add = some d →
      contentsAt s d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] = some [c0, c1] →
      Leaf.read (α := Int) c0 = some x → Leaf.read (α := Int) c1 = some y →
      WordSize.bits32.isSmallInt (x + y) = true) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 2 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, _, _, rfl, _, _, _⟩ := scalarTable_intAdd_some hT
    rfl
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
    obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
    obtain ⟨lw, rw, d, c0, c1, resC, rfl, hFind, hCs, hTab, _, hTag, _⟩ :=
      externalStep_pinned_binary_tagged hPin hNotPanic hPriv hParams hK0 hK1 hArity ran
    rw [hName] at hFind hTab
    obtain ⟨c0', c1', x, y, hEqC, hRL, hRR, rfl⟩ := scalarTable_intAdd_some hTab
    cases hEqC
    obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
    have hL : IntWordRel tMem lw x := by
      simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 lw)) hDecL hRL
    have hR : IntWordRel tMem rw y := by
      simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 rw)) hDecR hRR
    have hSmall := hImm _ d lw rw c0 c1 x y hFind hCs hRL hRR
    obtain ⟨e, rfl, rfl, hSilent⟩ := hTag _ (smallInt_bound (x + y)) (leafGive_int_immediate hSmall)
    refine .inl ?_
    have hRuns := intAdd_immediate_runs (env := {}) combCore hCombAt hCombAdapted
      (by rw [closed]; rfl) (by rw [closed]; exact hCombInstalled) adapted
      (by rw [closed]; rfl) (by rw [closed]; exact found) hMemRel (pagesPos_of_hostedStoreRel hRel)
      hL hR hSmall (tail := tail)
    obtain ⟨N, hRuns⟩ := hRuns
    refine ⟨N, fun fuel hle => ?_⟩
    obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
    subst st
    exact ⟨out, b, hRun, by simp [hOut, resultsLen, smallIntWord],
      ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  · intro a a' b args tail msg ⟨⟨_, hPin⟩, _⟩ hTrap hEnd
    refine absurd hEnd (externalStep_pinned_not_exhausted_at hPin hNotPanic hPriv ?_ hTrap)
    intro d lanes cs c hDec hFind hCs hTab
    rw [hParams] at hDec
    obtain ⟨lw, rw, _, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hName] at hFind hTab
    obtain ⟨c0, c1, x, y, rfl, hRL, hRR, rfl⟩ := scalarTable_intAdd_some hTab
    have hSmall := hImm _ d lw rw c0 c1 x y hFind (by simpa [ConcreteValue.ofLaneValue] using hCs) hRL hRR
    exact ⟨_, smallInt_bound (x + y), leafGive_int_immediate hSmall⟩

/-- `Linking.Operation` for `Int.sub` on Astra's exact `Pinned` `HostedStoreRel`
for ANY canonical immediate OR multi-limb heap operands `(x, y)` whose difference `x - y`
fits in a small tagged `Int` (including full multi-limb cancellation!). -/
theorem operation_intSub_immediate_pinned
    {V : Type} {m n : Wasm.Module} {env : HostEnv Host}
    {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {view : Store Unit → V} {full : Store Unit → Prop}
    {z : Shape} {k i : Nat} {imp : ImportDecl} {op : ExternalOperation}
    {resultKind k0 k1 : AbiKind} {sm : Fir.Wasm.Module} {fn combFn : Wasm.Function}
    {combIdx : Nat}
    (closed : n.imports = []) (emitted : Emitted n)
    (combCore : IntCombineCoreInstalled sm n)
    (hCombAt : callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombInstalled : n.funcs[combIdx]? = some combFn)
    (adapted : FirTalos.function sm ResidentBigNumeric.intSubFunction = .ok fn)
    (found : n.funcs[i]? = some fn)
    (imported : m.imports[k]? = some imp) (resultsLen : imp.results.length = 1)
    (host : env.funcs[k]? = some (externalFn op resultKind))
    (hName : op.name = ``Int.sub)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hImm : ∀ s d lw rw c0 c1 x y, mod.program.findDecl? ``Int.sub = some d →
      contentsAt s d.params #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] = some [c0, c1] →
      Leaf.read (α := Int) c0 = some x → Leaf.read (α := Int) c1 = some y →
      WordSize.bits32.isSmallInt (x - y) = true) :
    Linking.Operation m n env
      (fun a b => Pinned (hostedServices.externals (scalarTargetOracle mod))
        (HostedStoreRel n T start g world0 dispatch descriptors
          (ReportImage n (hostedServices.observe (scalarTargetOracle mod)))) a b ∧
        CanonicalBigNums start a.host.runtime.heap)
      view full HostedExhausted z k [.call i] := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 2 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, _, _, rfl, _, _, _⟩ := scalarTable_intSub_some hT
    rfl
  refine operation_helper closed emitted found imported host ?_ ?_
  · intro a a' b args vs tail ⟨⟨hRel, hPin⟩, hCanon⟩ ran
    obtain ⟨tMem, hMemRel, hMir⟩ := hRel.store.memory
    obtain ⟨lw, rw, d, c0, c1, resC, rfl, hFind, hCs, hTab, _, hTag, _⟩ :=
      externalStep_pinned_binary_tagged hPin hNotPanic hPriv hParams hK0 hK1 hArity ran
    rw [hName] at hFind hTab
    obtain ⟨c0', c1', x, y, hEqC, hRL, hRR, rfl⟩ := scalarTable_intSub_some hTab
    cases hEqC
    obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
    have hL : IntWordRel tMem lw x := by
      simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 lw)) hDecL hRL
    have hR : IntWordRel tMem rw y := by
      simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 rw)) hDecR hRR
    have hSmall := hImm _ d lw rw c0 c1 x y hFind hCs hRL hRR
    obtain ⟨e, rfl, rfl, hSilent⟩ := hTag _ (smallInt_bound (x - y)) (leafGive_int_immediate hSmall)
    refine .inl ?_
    have hRuns := intSub_immediate_runs (env := {}) combCore hCombAt hCombAdapted
      (by rw [closed]; rfl) (by rw [closed]; exact hCombInstalled) adapted
      (by rw [closed]; rfl) (by rw [closed]; exact found) hMemRel (pagesPos_of_hostedStoreRel hRel)
      hL hR hSmall (tail := tail)
    obtain ⟨N, hRuns⟩ := hRuns
    refine ⟨N, fun fuel hle => ?_⟩
    obtain ⟨out, st, hRun, hSt, hOut⟩ := hRuns fuel hle
    subst st
    exact ⟨out, b, hRun, by simp [hOut, resultsLen, smallIntWord],
      ⟨pinned_hostedStoreRel_silent_event ⟨hRel, hPin⟩ hSilent, hCanon⟩⟩
  · intro a a' b args tail msg ⟨⟨_, hPin⟩, _⟩ hTrap hEnd
    refine absurd hEnd (externalStep_pinned_not_exhausted_at hPin hNotPanic hPriv ?_ hTrap)
    intro d lanes cs c hDec hFind hCs hTab
    rw [hParams] at hDec
    obtain ⟨lw, rw, _, rfl⟩ := decodePhysicalLanes_two_i32 hK0 hK1 hDec
    rw [hName] at hFind hTab
    obtain ⟨c0, c1, x, y, rfl, hRL, hRR, rfl⟩ := scalarTable_intSub_some hTab
    have hSmall := hImm _ d lw rw c0 c1 x y hFind (by simpa [ConcreteValue.ofLaneValue] using hCs) hRL hRR
    exact ⟨_, smallInt_bound (x - y), leafGive_int_immediate hSmall⟩

/-! ### 6.2 Bump-Allocating 1-Limb `HostedStoreRel` + OOM Bridge -/

private theorem allocate_released {s0 sRaw : MemoryState} {n : Nat} {a : Word32}
    (h : s0.allocate n = .ok (sRaw, a)) : sRaw.released = s0.released := by
  unfold MemoryState.allocate at h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' first | split at h | cases h
  rfl

private theorem writeOneLimbMem_outside {mem : Wasm.Mem} {addr : UInt32}
    {kindCode marker sign low high : UInt32} {x : Nat}
    (hFit : addr.toNat + 40 ≤ UInt32.size)
    (hOut : x < addr.toNat ∨ addr.toNat + 40 ≤ x) :
    (writeOneLimbMem mem addr kindCode liveFlag 1 marker sign low high).bytes x = mem.bytes x := by
  have hAdd : ∀ (d : UInt32) (k : Nat), d.toNat = k → k ≤ 36 → (addr + d).toNat = addr.toNat + k := fun d k hk hle => by
    rw [UInt32.toNat_add, hk, Nat.mod_eq_of_lt (by unfold UInt32.size at hFit; omega)]
  unfold writeOneLimbMem
  rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [hAdd 28 28 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [hAdd 24 24 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [hAdd 20 20 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [hAdd 16 16 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [hAdd 12 12 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [hAdd 8 8 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [hAdd 4 4 rfl (by omega)]; omega),
      mem_write32_byte_outside (by rw [UInt32.add_zero]; omega)]

private theorem writeOneLimbMem_inside {mem : Wasm.Mem} {addr : UInt32}
    {kindCode marker sign low high : UInt32}
    (hFit : addr.toNat + 40 ≤ UInt32.size) :
    let ws : List UInt32 :=
      [kindCode, liveFlag, 1, 40, marker, 1, sign, 0, low, high]
    ∀ j (hj : j < 10) r, r < 4 →
      (writeOneLimbMem mem addr kindCode liveFlag 1 marker sign low high).bytes (addr.toNat + 4 * j + r) =
        LinearMemory.byte32 ws[j] (8 * r) := by
  intro ws j hj r hr
  have hAdd : ∀ (d : UInt32) (k : Nat), d.toNat = k → k ≤ 36 → (addr + d).toNat = addr.toNat + k := fun d k hk hle => by
    rw [UInt32.toNat_add, hk, Nat.mod_eq_of_lt (by unfold UInt32.size at hFit; omega)]
  unfold writeOneLimbMem
  interval_cases j
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 28 28 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 24 24 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 20 20 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 16 16 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 12 12 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 8 8 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 4 4 rfl (by omega)]; omega),
        UInt32.add_zero]
    simpa [ws] using mem_write32_byte_inside (mem := mem) (a := addr) (v := kindCode) hr
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 28 28 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 24 24 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 20 20 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 16 16 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 12 12 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 8 8 rfl (by omega)]; omega)]
    rw [show addr.toNat + 4 * 1 + r = (addr + 4).toNat + r by rw [hAdd 4 4 rfl (by omega)]]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 28 28 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 24 24 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 20 20 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 16 16 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 12 12 rfl (by omega)]; omega)]
    rw [show addr.toNat + 4 * 2 + r = (addr + 8).toNat + r by rw [hAdd 8 8 rfl (by omega)]]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 28 28 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 24 24 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 20 20 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 16 16 rfl (by omega)]; omega)]
    rw [show addr.toNat + 4 * 3 + r = (addr + 12).toNat + r by rw [hAdd 12 12 rfl (by omega)]]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 28 28 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 24 24 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 20 20 rfl (by omega)]; omega)]
    rw [show addr.toNat + 4 * 4 + r = (addr + 16).toNat + r by rw [hAdd 16 16 rfl (by omega)]]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 28 28 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 24 24 rfl (by omega)]; omega)]
    rw [show addr.toNat + 4 * 5 + r = (addr + 20).toNat + r by rw [hAdd 20 20 rfl (by omega)]]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 28 28 rfl (by omega)]; omega)]
    rw [show addr.toNat + 4 * 6 + r = (addr + 24).toNat + r by rw [hAdd 24 24 rfl (by omega)]]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega),
        mem_write32_byte_outside (by rw [hAdd 32 32 rfl (by omega)]; omega)]
    rw [show addr.toNat + 4 * 7 + r = (addr + 28).toNat + r by rw [hAdd 28 28 rfl (by omega)]]
    exact mem_write32_byte_inside hr
  · rw [mem_write32_byte_outside (by rw [hAdd 36 36 rfl (by omega)]; omega)]
    rw [show addr.toNat + 4 * 8 + r = (addr + 32).toNat + r by rw [hAdd 32 32 rfl (by omega)]]
    exact mem_write32_byte_inside hr
  · rw [show addr.toNat + 4 * 9 + r = (addr + 36).toNat + r by rw [hAdd 36 36 rfl (by omega)]]
    exact mem_write32_byte_inside hr

private theorem allocateOneLimb_object_facts {s0 s1 : MemoryState} {addr : Word32}
    {kind : ObjectKind} {marker sign : UInt32} {limb : UInt64}
    (hInv : s0.FrontierInvariant)
    (hObj : ∃ middle,
      s0.allocateObject kind 8 false marker 1 sign 0 = .ok (middle, addr) ∧
      writeNaturalLimbs middle.memory addr.value 0 [limb] = .ok s1.memory ∧
      s1.heapCursor = middle.heapCursor ∧
      s1.released = middle.released) :
    addr.value = s0.heapCursor ∧
    s1.heapCursor = s0.heapCursor + 40 ∧
    s1.released = s0.released ∧
    s1.memory.size = (s0.memory.growToFit (s0.heapCursor + 40)).size ∧
    s0.heapCursor + 40 ≤ s1.memory.size ∧
    s0.heapCursor + 40 ≤ wordModulus ∧
    s1.FrontierInvariant ∧
    (∀ x, x < s0.heapCursor → s1.memory[x]? = s0.memory[x]?) ∧
    (∀ x, s0.heapCursor + 40 ≤ x → x < s1.memory.size → s1.memory[x]? = some 0) ∧
    (∀ off, off < 40 →
      ∀ (mem : Wasm.Mem),
        s0.heapCursor + 40 ≤ UInt32.size →
        s1.memory[s0.heapCursor + off]? =
          some ((writeOneLimbMem mem (UInt32.ofNat s0.heapCursor) kind.code liveFlag 1 marker sign
            (limbLow limb) (limbHigh limb)).bytes (s0.heapCursor + off))) := by
  obtain ⟨middle, hAllocObj, hLimbs, hCur1, hRel1⟩ := hObj
  have hAlignCursor : align8 s0.heapCursor = s0.heapCursor :=
    align8_eq_of_mod_eq_zero s0.heapCursor hInv.cursorAligned
  unfold MemoryState.allocateObject at hAllocObj
  have h40 : align8 (headerBytes + 8) = 40 := by decide
  rw [h40] at hAllocObj; dsimp only at hAllocObj
  cases hRaw : s0.allocate 40 with
  | error _ => rw [hRaw] at hAllocObj; cases hAllocObj
  | ok rawPair =>
    rcases rawPair with ⟨sRaw, addrW⟩
    rw [hRaw] at hAllocObj; simp only [Bind.bind, Except.bind] at hAllocObj
    cases hHdrWr : (Header.forAllocation kind 40 false marker 1 sign 0).write sRaw.memory addrW with
    | error _ => rw [hHdrWr] at hAllocObj; cases hAllocObj
    | ok hdrMem =>
      rw [hHdrWr] at hAllocObj
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAllocObj
      rcases hAllocObj with ⟨rfl, rfl⟩
      have hPost := MemoryState.allocate_spec s0 sRaw 40 addrW hRaw
      have hRelRaw : sRaw.released = s0.released := allocate_released hRaw
      have hAddrEq : addrW.value = s0.heapCursor := by rw [hPost.addressValue, hAlignCursor]
      have hCurEq : sRaw.heapCursor = s0.heapCursor + 40 := by
        rw [hPost.cursor, hAlignCursor, show align8 40 = 40 by decide]
      have hRawMemEq : sRaw.memory = s0.memory.growToFit (s0.heapCursor + 40) := by
        rw [hPost.memory, hAlignCursor, show align8 40 = 40 by decide]
      have hEndInRaw : s0.heapCursor + 40 ≤ sRaw.memory.size := by
        have h := hPost.endInBounds
        rw [hAddrEq, show align8 40 = 40 by decide] at h; exact h
      have hEndSpace : s0.heapCursor + 40 ≤ wordModulus := by
        have h := hPost.endWithinAddressSpace
        rw [hAddrEq, show align8 40 = 40 by decide] at h; exact h
      unfold Header.write at hHdrWr
      obtain ⟨hHdrSz, hHdrOut, hHdrIn⟩ := writeUInt32s_facts hHdrWr
      have hLimbsEq : hdrMem.writeUInt32s (s0.heapCursor + 32) [limbLow limb, limbHigh limb] =
          .ok s1.memory := by
        simp only [writeNaturalLimbs, naturalLimbBytes,
          hAddrEq, show headerBytes = 32 from rfl, LinearMemory.writeUInt64,
          Bind.bind, Except.bind] at hLimbs
        cases hLo : hdrMem.writeUInt32 (s0.heapCursor + 32) limb.toUInt32 with
        | error _ => rw [hLo] at hLimbs; cases hLimbs
        | ok mLo =>
          rw [hLo] at hLimbs; dsimp only at hLimbs
          cases hHi : mLo.writeUInt32 (s0.heapCursor + 32 + 4) (limb >>> (32 : UInt64)).toUInt32 with
          | error _ => rw [hHi] at hLimbs; cases hLimbs
          | ok mHi =>
            rw [hHi] at hLimbs; dsimp only at hLimbs; cases hLimbs
            simp [LinearMemory.writeUInt32s, limbLow, limbHigh, hLo, hHi,
              Bind.bind, Except.bind]
      obtain ⟨hFldSz, hFldOut, hFldIn⟩ := writeUInt32s_facts hLimbsEq
      have hSz1 : s1.memory.size = (s0.memory.growToFit (s0.heapCursor + 40)).size := by
        rw [hFldSz, hHdrSz, hRawMemEq]
      have hRawZero : ∀ x, s0.heapCursor ≤ x → x < sRaw.memory.size → sRaw.memory[x]? = some 0 := by
        intro x hGe hLt
        rw [hRawMemEq] at hLt ⊢
        rw [growToFit_byte hLt]
        split
        · next hx => exact hInv.unusedZero x hGe hx
        · rfl
      have hBelow1 : ∀ x, x < s0.heapCursor → s1.memory[x]? = s0.memory[x]? := by
        intro x hLt
        rw [hFldOut x (.inl (by omega)), hHdrOut x (.inl (by rw [hAddrEq]; omega)), hRawMemEq]
        have hLtS0 : x < s0.memory.size := Nat.lt_of_lt_of_le hLt hInv.cursorInBounds
        rw [growToFit_byte (by rw [← hRawMemEq]; omega)]
        simp [hLtS0]
      have hAbove1 : ∀ x, s0.heapCursor + 40 ≤ x → x < s1.memory.size → s1.memory[x]? = some 0 := by
        intro x hGe hLt
        rw [hFldOut x (.inr (by simp; omega)),
            hHdrOut x (.inr (by rw [hAddrEq]; simp [Header.words]; omega))]
        exact hRawZero x (by omega) (by omega)
      refine ⟨hAddrEq, hCur1.trans hCurEq, hRel1.trans hRelRaw, hSz1, by omega, hEndSpace,
        ⟨by rw [hCur1, hCurEq]; have := hInv.cursorAligned; change s0.heapCursor % 8 = 0 at this; change (s0.heapCursor + 40) % 8 = 0; omega,
         by rw [hCur1, hCurEq]; omega,
         fun x hGe hLt => hAbove1 x (by rw [hCur1, hCurEq] at hGe; exact hGe) hLt⟩,
        hBelow1, hAbove1, ?_⟩
      intro off hOff mem hFit
      have hCursorToNat : (UInt32.ofNat s0.heapCursor).toNat = s0.heapCursor :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have hFit' : (UInt32.ofNat s0.heapCursor).toNat + 40 ≤ UInt32.size := by
        rw [hCursorToNat]; exact hFit
      have hInside := writeOneLimbMem_inside (mem := mem) (addr := UInt32.ofNat s0.heapCursor)
        (kindCode := kind.code) (marker := marker) (sign := sign)
        (low := limbLow limb) (high := limbHigh limb) hFit'
      set j := off / 4
      set r := off % 4
      have hj : j < 10 := by omega
      have hr : r < 4 := by omega
      have hOffSplit : off = 4 * j + r := by omega
      have hWasmByte := hInside j hj r hr
      rw [hCursorToNat, Nat.add_assoc, ← hOffSplit] at hWasmByte
      rw [hWasmByte]
      by_cases hInHdr : j < 8
      · have hOutLimb : s0.heapCursor + off < s0.heapCursor + 32 := by omega
        rw [hFldOut (s0.heapCursor + off) (.inl hOutLimb)]
        have hHdrB := hHdrIn j (by simp [Header.words]; omega) r hr
        rw [hAddrEq, Nat.add_assoc, ← hOffSplit] at hHdrB
        rw [hHdrB]
        interval_cases j <;> simp [Header.words, Header.forAllocation, Header.flags, liveFlag]
      · have hj2 : j - 8 < 2 := by omega
        have hFldB := hFldIn (j - 8) (by simp; omega) r hr
        have hIdxEq : s0.heapCursor + 32 + 4 * (j - 8) + r = s0.heapCursor + off := by omega
        rw [hIdxEq] at hFldB
        rw [hFldB]
        have hJ : j = 8 ∨ j = 9 := by omega
        rcases hJ with hJ | hJ <;> simp [hJ]

/-- `HostedStoreRel` preservation for a 1-limb bump allocation + silent private event
(`s'.released = s.released`, `observe e = none`, `b' = { bumped b g (s.heapCursor + 40) with mem := mem2 }`). -/
theorem hostedStoreRel_bump_silent_event
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed}
    {a : Store Host} {b : Store Unit} {s' : MemoryState} {mem2 : Wasm.Mem}
    {e : ConcreteExternalEvent}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFitsStart : start ≤ UInt32.size)
    (hSilent : observe e = none)
    (hRelEq : s'.released = a.host.runtime.heap.released)
    (hSV2 : StoreView start g (setHeap a s' a.host.runtime.heap.released)
      { bumped b g (a.host.runtime.heap.heapCursor + 40) with mem := mem2 })
    (hCur' : s'.heapCursor = a.host.runtime.heap.heapCursor + 40)
    (hInv' : s'.FrontierInvariant)
    (hPA' : s'.memory.size % wasmPageBytes = 0)
    (hZA' : ZeroTail { bumped b g (a.host.runtime.heap.heapCursor + 40) with mem := mem2 })
    (hCap' : mem2.pages ≤ ({ bumped b g (a.host.runtime.heap.heapCursor + 40) with mem := mem2 } : Store Unit).memoryCap n 0)
    (hReport : ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x) :
    HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
      (replaceRuntime a { a.host.runtime with heap := s', trace := a.host.runtime.trace.push e })
      { bumped b g (a.host.runtime.heap.heapCursor + 40) with mem := mem2 } := by
  have hHeapEq : ({ s' with released := a.host.runtime.heap.released } : MemoryState) = s' := by
    cases s'; simp [hRelEq.symm]
  have hSV' : StoreView start g
      (replaceRuntime a { a.host.runtime with heap := s', trace := a.host.runtime.trace.push e })
      { bumped b g (a.host.runtime.heap.heapCursor + 40) with mem := mem2 } := by
    have hMem := hSV2.memory; have hLst := hSV2.lists; have hFr := hSV2.frontier
    simp only [setHeap, replaceHeap, hHeapEq] at hMem hLst hFr
    exact ⟨hMem, hLst, hFr⟩
  obtain ⟨_, _, hGOther⟩ := bumped_globals_frame b g (a.host.runtime.heap.heapCursor + 40) mem2
  exact {
    store := hSV'
    startBase := rel.startBase
    startLe := by change start ≤ s'.heapCursor; have := rel.startLe; omega
    releasedAbove := by change ∀ blk ∈ s'.released, _; rw [hRelEq]; exact rel.releasedAbove
    frontier := hInv'
    pageAlign := hPA'
    zeroTail := hZA'
    cap := hCap'
    separate := rel.separate
    distinct := rel.distinct
    globals := fun i v hLive hAt => by
      have hNe := rel.separate i hLive (List.getElem?_eq_some_iff.mp hAt).1
      rw [hGOther (T.global i) hNe]
      exact rel.globals i v hLive hAt
    world := rel.world
    low := (rel.low.frame hLow hHigh hFitsStart hReport).silent hSilent
    dispatchEq := rel.dispatchEq
    descriptorsEq := rel.descriptorsEq
    noFailure := rfl }

/-- Helper connecting `allocateInteger` (1-limb) on `HostedStoreRel` to `allocateOneLimb`
bump-or-OOM on the Wasm store `b` (when `s.released.takeExact 40 = none`). -/
theorem allocateOneLimb_integer_bump_or_oom
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {start g world0 allocFnIdx : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed}
    {a : Store Host} {b : Store Unit} {s' : MemoryState} {addr : Word32}
    {e : ConcreteExternalEvent} {res : Int} {gAlloc : Wasm.Function}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFitsStart : start ≤ UInt32.size)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hMagLt : integerMagnitude res < 2 ^ 64)
    (hAlloc : allocateInteger a.host.runtime.heap res = .ok (s', addr))
    (hSilent : observe e = none) :
    let s := a.host.runtime.heap
    let mag64 := UInt64.ofNat (integerMagnitude res)
    (∃ (b' : Store Unit),
      b' = { bumped b g (s.heapCursor + 40) with
        mem := writeOneLimbMem (bumped b g (s.heapCursor + 40)).mem
          (UInt32.ofNat s.heapCursor) ObjectKind.integer.code liveFlag 1 integerSignMagnitudeMarker
          (integerSign res) (limbLow mag64) (limbHigh mag64) } ∧
      s.heapCursor + 40 < UInt32.size ∧
      s.heapCursor + 40 ≤ (bumped b g (s.heapCursor + 40)).mem.pages * 65536 ∧
      TerminatesWith {} n allocFnIdx b [.i32 40]
        (fun final values => final = bumped b g (s.heapCursor + 40) ∧
          values = [.i32 (UInt32.ofNat s.heapCursor)]) ∧
      UInt32.ofNat addr.value = UInt32.ofNat s.heapCursor ∧
      HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
        (replaceRuntime a { a.host.runtime with heap := s', trace := a.host.runtime.trace.push e })
        b') ∨
    (∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n allocFnIdx b [.i32 40] {} =
        .Trap (ResidentAllocator.setFrontierStore b g oomFrontierMark) "unreachable") := by
  intro s mag64
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans rel.startBase rel.startLe
  have hLimbs1 : naturalLimbs (integerMagnitude res) = [mag64] :=
    naturalLimbs_eq_singleton_of_lt_pow64 hMagLt
  have hObj : ∃ middle,
      s.allocateObject .integer 8 false integerSignMagnitudeMarker 1 (integerSign res) 0 =
        .ok (middle, addr) ∧
      writeNaturalLimbs middle.memory addr.value 0 [mag64] = .ok s'.memory ∧
      s'.heapCursor = middle.heapCursor ∧
      s'.released = middle.released := by
    change allocateInteger s res = .ok (s', addr) at hAlloc
    unfold allocateInteger at hAlloc
    rw [hLimbs1] at hAlloc
    simp only [List.length_singleton, Nat.mul_one, show naturalLimbBytes = 8 from rfl,
      uint32Field, show (1 : Nat) < UInt32.size by decide, ↓reduceIte,
      show (UInt32.ofNat 1) = 1 from rfl,
      Bind.bind, Except.bind, liftMemory] at hAlloc
    cases hA : s.allocateObject .integer 8 false integerSignMagnitudeMarker 1 (integerSign res) 0 with
    | error _ => rw [hA] at hAlloc; cases hAlloc
    | ok pair =>
      rcases pair with ⟨mid, a0⟩
      rw [hA] at hAlloc; dsimp only at hAlloc
      cases hW : writeNaturalLimbs mid.memory a0.value 0 [mag64] with
      | error _ => rw [hW] at hAlloc; cases hAlloc
      | ok mem' =>
        rw [hW] at hAlloc; dsimp only at hAlloc
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlloc
        rcases hAlloc with ⟨rfl, rfl⟩
        exact ⟨mid, rfl, hW, rfl, rfl⟩
  obtain ⟨hAddrEq, hCur', hRel', hSz', _, _, hInv', hBelow', hAbove', hIn'⟩ :=
    allocateOneLimb_object_facts rel.frontier hObj
  dsimp only [s] at *
  by_cases hFits : a.host.runtime.heap.heapCursor + 40 < UInt32.size
  · by_cases hRoom : pagesFor (a.host.runtime.heap.heapCursor + 40) ≤ b.memoryCap n 0
    · left
      obtain ⟨hHere1, hLists1, hCap1, hAllocRuns⟩ :=
        allocBlock_storeView_bump rel.store hBase rel.cap allocAdapted allocNotImport allocFound
          memory32 hTake (by decide) (by decide) hFits hRoom
      let b1 := bumped b g (a.host.runtime.heap.heapCursor + 40)
      let mem2 := writeOneLimbMem b1.mem (UInt32.ofNat a.host.runtime.heap.heapCursor) ObjectKind.integer.code liveFlag 1
        integerSignMagnitudeMarker (integerSign res) (limbLow mag64) (limbHigh mag64)
      have hCurToNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat = a.host.runtime.heap.heapCursor :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have hMem2Out : ∀ x, x < a.host.runtime.heap.heapCursor ∨ a.host.runtime.heap.heapCursor + 40 ≤ x → mem2.bytes x = b1.mem.bytes x :=
        fun x hx => writeOneLimbMem_outside (by rw [hCurToNat]; omega) (by rw [hCurToNat]; exact hx)
      obtain ⟨hPA', hZA', hSV2⟩ :=
        storeView_after_block_bump rel.store hBase rel.startLe rel.frontier rel.pageAlign
          rel.zeroTail (by decide) hFits hHere1 hLists1 (writeOneLimbMem_pages ..) hMem2Out
          hCur' hSz' hBelow' hAbove' (fun off hOff => hIn' off hOff b1.mem (by omega))
      have hReport : ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x := fun x _ hHi =>
        hMem2Out x (.inl (Nat.lt_of_lt_of_le hHi rel.startLe))
      have hCap2 : mem2.pages ≤ ({ b1 with mem := mem2 } : Store Unit).memoryCap n 0 := by
        simpa [mem2, writeOneLimbMem_pages, Wasm.Store.memoryCap] using hCap1
      have hRel2 := hostedStoreRel_bump_silent_event rel hLow hHigh hFitsStart hSilent hRel'
        hSV2 hCur' hInv' hPA' hZA' hCap2 hReport
      have hInside : a.host.runtime.heap.heapCursor + 40 ≤ b1.mem.pages * 65536 := hHere1.inside
      refine ⟨{ b1 with mem := mem2 }, rfl, hFits, hInside, ?_, by rw [hAddrEq], hRel2⟩
      exact hAllocRuns
    · right
      have hPagesLt : b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + 40) := by have := rel.cap; omega
      exact allocBlock_storeView_oom rel.store hBase allocAdapted allocNotImport allocFound
        memory32 hTake (by decide) (by decide) (by decide)
        (.inr ⟨hPagesLt, by exact Nat.lt_of_not_ge hRoom⟩)
  · right
    exact allocBlock_storeView_oom (bytes := 40) rel.store hBase allocAdapted allocNotImport allocFound
      memory32 hTake (by decide) (by decide) (by decide) (.inl (Nat.le_of_not_lt hFits))

/-- Symmetric 1-limb bump-or-OOM helper for `allocateNatural` (used by `Int.natAbs` on
1-limb big `Int`s with `maxTaggedPayload < x.natAbs < 2^64`). -/
theorem allocateOneLimb_natural_bump_or_oom
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {start g world0 allocFnIdx : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed}
    {a : Store Host} {b : Store Unit} {s' : MemoryState} {addr : Word32}
    {e : ConcreteExternalEvent} {val : Nat} {gAlloc : Wasm.Function}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFitsStart : start ≤ UInt32.size)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hBig : Fir.LeanIR.Impure.maxTaggedPayload < val) (hLt : val < 2 ^ 64)
    (hAlloc : allocateNatural a.host.runtime.heap val = .ok (s', addr))
    (hSilent : observe e = none) :
    let s := a.host.runtime.heap
    let mag64 := UInt64.ofNat val
    (∃ (b' : Store Unit),
      b' = { bumped b g (s.heapCursor + 40) with
        mem := writeOneLimbMem (bumped b g (s.heapCursor + 40)).mem
          (UInt32.ofNat s.heapCursor) ObjectKind.natural.code liveFlag 1 bigNaturalMarker
          0 (limbLow mag64) (limbHigh mag64) } ∧
      s.heapCursor + 40 < UInt32.size ∧
      s.heapCursor + 40 ≤ (bumped b g (s.heapCursor + 40)).mem.pages * 65536 ∧
      TerminatesWith {} n allocFnIdx b [.i32 40]
        (fun final values => final = bumped b g (s.heapCursor + 40) ∧
          values = [.i32 (UInt32.ofNat s.heapCursor)]) ∧
      UInt32.ofNat addr.value = UInt32.ofNat s.heapCursor ∧
      HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
        (replaceRuntime a { a.host.runtime with heap := s', trace := a.host.runtime.trace.push e })
        b') ∨
    (∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n allocFnIdx b [.i32 40] {} =
        .Trap (ResidentAllocator.setFrontierStore b g oomFrontierMark) "unreachable") := by
  intro s mag64
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans rel.startBase rel.startLe
  have hLimbs1 : naturalLimbs val = [mag64] :=
    naturalLimbs_eq_singleton_of_lt_pow64 hLt
  have hObj : ∃ middle,
      s.allocateObject .natural 8 false bigNaturalMarker 1 0 0 = .ok (middle, addr) ∧
      writeNaturalLimbs middle.memory addr.value 0 [mag64] = .ok s'.memory ∧
      s'.heapCursor = middle.heapCursor ∧
      s'.released = middle.released := by
    change allocateNatural s val = .ok (s', addr) at hAlloc
    unfold allocateNatural at hAlloc
    rw [ite_eq_right (Nat.not_le.mpr hBig), hLimbs1] at hAlloc
    simp only [List.length_singleton, Nat.mul_one, show naturalLimbBytes = 8 from rfl,
      checkedPayloadCount, uint32Field, show (1 : Nat) < UInt32.size by decide, ↓reduceIte,
      show (UInt32.ofNat 1) = 1 from rfl,
      Except.mapError, Bind.bind, Except.bind, liftMemory] at hAlloc
    cases hA : s.allocateObject .natural 8 false bigNaturalMarker 1 0 0 with
    | error _ => rw [hA] at hAlloc; cases hAlloc
    | ok pair =>
      rcases pair with ⟨mid, a0⟩
      rw [hA] at hAlloc; dsimp only at hAlloc
      cases hW : writeNaturalLimbs mid.memory a0.value 0 [mag64] with
      | error _ => rw [hW] at hAlloc; cases hAlloc
      | ok mem' =>
        rw [hW] at hAlloc; dsimp only at hAlloc
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlloc
        rcases hAlloc with ⟨rfl, rfl⟩
        exact ⟨mid, rfl, hW, rfl, rfl⟩
  obtain ⟨hAddrEq, hCur', hRel', hSz', _, _, hInv', hBelow', hAbove', hIn'⟩ :=
    allocateOneLimb_object_facts rel.frontier hObj
  dsimp only [s] at *
  by_cases hFits : a.host.runtime.heap.heapCursor + 40 < UInt32.size
  · by_cases hRoom : pagesFor (a.host.runtime.heap.heapCursor + 40) ≤ b.memoryCap n 0
    · left
      obtain ⟨hHere1, hLists1, hCap1, hAllocRuns⟩ :=
        allocBlock_storeView_bump rel.store hBase rel.cap allocAdapted allocNotImport allocFound
          memory32 hTake (by decide) (by decide) hFits hRoom
      let b1 := bumped b g (a.host.runtime.heap.heapCursor + 40)
      let mem2 := writeOneLimbMem b1.mem (UInt32.ofNat a.host.runtime.heap.heapCursor) ObjectKind.natural.code liveFlag 1
        bigNaturalMarker 0 (limbLow mag64) (limbHigh mag64)
      have hCurToNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat = a.host.runtime.heap.heapCursor :=
        UInt32.toNat_ofNat_of_lt' (by omega)
      have hMem2Out : ∀ x, x < a.host.runtime.heap.heapCursor ∨ a.host.runtime.heap.heapCursor + 40 ≤ x → mem2.bytes x = b1.mem.bytes x :=
        fun x hx => writeOneLimbMem_outside (by rw [hCurToNat]; omega) (by rw [hCurToNat]; exact hx)
      obtain ⟨hPA', hZA', hSV2⟩ :=
        storeView_after_block_bump rel.store hBase rel.startLe rel.frontier rel.pageAlign
          rel.zeroTail (by decide) hFits hHere1 hLists1 (writeOneLimbMem_pages ..) hMem2Out
          hCur' hSz' hBelow' hAbove' (fun off hOff => hIn' off hOff b1.mem (by omega))
      have hReport : ∀ x, heapBase ≤ x → x < start → mem2.bytes x = b.mem.bytes x := fun x _ hHi =>
        hMem2Out x (.inl (Nat.lt_of_lt_of_le hHi rel.startLe))
      have hCap2 : mem2.pages ≤ ({ b1 with mem := mem2 } : Store Unit).memoryCap n 0 := by
        simpa [mem2, writeOneLimbMem_pages, Wasm.Store.memoryCap] using hCap1
      have hRel2 := hostedStoreRel_bump_silent_event rel hLow hHigh hFitsStart hSilent hRel'
        hSV2 hCur' hInv' hPA' hZA' hCap2 hReport
      have hInside : a.host.runtime.heap.heapCursor + 40 ≤ b1.mem.pages * 65536 := hHere1.inside
      refine ⟨{ b1 with mem := mem2 }, rfl, hFits, hInside, ?_, by rw [hAddrEq], hRel2⟩
      exact hAllocRuns
    · right
      have hPagesLt : b.mem.pages < pagesFor (a.host.runtime.heap.heapCursor + 40) := by have := rel.cap; omega
      exact allocBlock_storeView_oom rel.store hBase allocAdapted allocNotImport allocFound
        memory32 hTake (by decide) (by decide) (by decide)
        (.inr ⟨hPagesLt, by exact Nat.lt_of_not_ge hRoom⟩)
  · right
    exact allocBlock_storeView_oom (bytes := 40) rel.store hBase allocAdapted allocNotImport allocFound
      memory32 hTake (by decide) (by decide) (by decide) (.inl (Nat.le_of_not_lt hFits))

/-- End-to-end 1-limb bump-allocating `HostedStoreRel` step for `Int.add` / `Int.sub`
(works for ANY canonical immediate OR multi-limb heap operands `(x, y)` whose result
is a 1-limb heap `Int`, either bumping `HostedStoreRel` by 40 bytes or trapping on OOM!). -/
theorem intAddSub_oneLimb_bump_step
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {a a' : Store Host} {b : Store Unit}
    {op : ExternalOperation} {resultKind k0 k1 : AbiKind}
    {args out tail : List Value} {combIdx fnIdx : Nat}
    {combFn fn gAlloc : Wasm.Function} {isSub : Bool}
    (closed : n.imports = [])
    (rel : HostedStoreRel n T start g world0 dispatch descriptors
      (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a b)
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFitsStart : start ≤ UInt32.size)
    (combCore : IntCombineCoreInstalled sm n) (allocOne : AllocOneLimbInstalled sm n)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocFound : n.funcs[allocOne.allocIdx]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hCombAt : callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombInstalled : n.funcs[combIdx]? = some combFn)
    (hFnAdapted : FirTalos.function sm
      (if isSub then ResidentBigNumeric.intSubFunction else ResidentBigNumeric.intAddFunction) = .ok fn)
    (hFnInstalled : n.funcs[fnIdx]? = some fn)
    (hName : op.name = if isSub then ``Int.sub else ``Int.add)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0, k1])
    (hK0 : k0.valueType = .i32) (hK1 : k1.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a')
    (hBig1 : ∀ d lw rw c0 c1 x y, mod.program.findDecl? op.name = some d →
      contentsAt a.host.runtime.heap d.params
        #[.word32 (Word32.ofUInt32 lw), .word32 (Word32.ofUInt32 rw)] = some [c0, c1] →
      Leaf.read (α := Int) c0 = some x → Leaf.read (α := Int) c1 = some y →
      let res := if isSub then x - y else x + y
      WordSize.bits32.isSmallInt res = false ∧ integerMagnitude res < 2 ^ 64) :
    (∃ b', TerminatesWith {} n fnIdx b (args.reverse ++ tail)
        (fun final values => final = b' ∧ values = out ++ tail) ∧
      HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a' b') ∨
    (∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n allocOne.allocIdx b [.i32 40] {} =
        .Trap (ResidentAllocator.setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 2 := by
    intro cs c hT; rw [hName] at hT
    cases isSub
    · obtain ⟨_, _, _, _, rfl, _, _, _⟩ := scalarTable_intAdd_some hT; rfl
    · obtain ⟨_, _, _, _, rfl, _, _, _⟩ := scalarTable_intSub_some hT; rfl
  obtain ⟨tMem, hMemRel, hMir⟩ := rel.store.memory
  obtain ⟨lw, rw, d, c0, c1, resC, rfl, hFind, hCs, hTab, _, _, hLeaf⟩ :=
    externalStep_pinned_binary_tagged hPin hNotPanic hPriv hParams hK0 hK1 hArity hRet
  have hBinTab : ∃ x y, Leaf.read (α := Int) c0 = some x ∧ Leaf.read (α := Int) c1 = some y ∧
      resC = Leaf.give (if isSub then x - y else x + y) := by
    rw [hName] at hTab
    cases isSub
    · obtain ⟨_, _, x, y, hEq, hRL, hRR, rfl⟩ := scalarTable_intAdd_some hTab
      cases hEq; exact ⟨x, y, hRL, hRR, rfl⟩
    · obtain ⟨_, _, x, y, hEq, hRL, hRR, rfl⟩ := scalarTable_intSub_some hTab
      cases hEq; exact ⟨x, y, hRL, hRR, rfl⟩
  obtain ⟨x, y, hRL, hRR, rfl⟩ := hBinTab
  obtain ⟨p0, p1, hDecL, hDecR⟩ := contentsAt_two_eq hCs
  have hL : IntWordRel tMem lw x := by
    simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 lw)) hDecL hRL
  have hR : IntWordRel tMem rw y := by
    simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 rw)) hDecR hRR
  obtain ⟨hBig, hMagLt⟩ := hBig1 d lw rw c0 c1 x y hFind hCs hRL hRR
  obtain ⟨s', addr, e, _, hAlloc, rfl, rfl, hSilent⟩ := hLeaf _ (leafGive_int_heap hBig)
  have hAllocInt : allocateInteger a.host.runtime.heap (if isSub then x - y else x + y) = .ok (s', addr) :=
    hAlloc
  rcases allocateOneLimb_integer_bump_or_oom rel hLow hHigh hFitsStart allocAdapted
      (by rw [closed]; rfl) (by rw [closed]; exact allocFound) memory32 hTake hMagLt hAllocInt hSilent
    with ⟨b', hB'Eq, hFits, hInside, hAllocRuns, hAddrWordEq, hRel2⟩ | hOom
  · left
    refine ⟨b', ?_, hRel2⟩
    have hCurToNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat = a.host.runtime.heap.heapCursor :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hRunEq : b' = { bumped b g (a.host.runtime.heap.heapCursor + 40) with
        mem := writeOneLimbMem (bumped b g (a.host.runtime.heap.heapCursor + 40)).mem
          (UInt32.ofNat a.host.runtime.heap.heapCursor) ObjectKind.integer.code liveFlag 1
          integerSignMagnitudeMarker (integerSign (if isSub then x - y else x + y))
          (limbLow (UInt64.ofNat (integerMagnitude (if isSub then x - y else x + y))))
          (limbHigh (UInt64.ofNat (integerMagnitude (if isSub then x - y else x + y)))) } := hB'Eq
    cases isSub
    · simp only [Bool.false_eq_true, ↓reduceIte] at hFnAdapted hBig hMagLt hRunEq
      have hRuns := intAdd_oneLimb_alloc_runs (env := {}) combCore allocOne
        hCombAt hCombAdapted (by rw [closed]; rfl) (by rw [closed]; exact hCombInstalled)
        hFnAdapted (by rw [closed]; rfl) (by rw [closed]; exact hFnInstalled)
        hMemRel hL hR hBig hMagLt
        (addr := UInt32.ofNat a.host.runtime.heap.heapCursor)
        (allocStore := bumped b g (a.host.runtime.heap.heapCursor + 40))
        hAllocRuns (by rw [hCurToNat]; exact hInside) (tail := tail)
      simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        hRunEq, hAddrWordEq] using hRuns
    · simp only [↓reduceIte] at hFnAdapted hBig hMagLt hRunEq
      have hRuns := intSub_oneLimb_alloc_runs (env := {}) combCore allocOne
        hCombAt hCombAdapted (by rw [closed]; rfl) (by rw [closed]; exact hCombInstalled)
        hFnAdapted (by rw [closed]; rfl) (by rw [closed]; exact hFnInstalled)
        hMemRel hL hR hBig hMagLt
        (addr := UInt32.ofNat a.host.runtime.heap.heapCursor)
        (allocStore := bumped b g (a.host.runtime.heap.heapCursor + 40))
        hAllocRuns (by rw [hCurToNat]; exact hInside) (tail := tail)
      simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        hRunEq, hAddrWordEq] using hRuns
  · exact .inr hOom

/-- End-to-end 1-limb bump-allocating `HostedStoreRel` step for `Int.ofNat`
(on any 1-limb `Nat` with `2^30 ≤ x < 2^64` whose parameter satisfies `allLentAt`,
either bumping `HostedStoreRel` by 40 bytes or trapping on OOM; note that when `Int.ofNat`
is declared with an owned `Nat` parameter `p.borrow = false`, `allLentAt` holds for all
immediate `Nat`s `2^30 ≤ x < 2^31` and refuses heap `Nat`s `x ≥ 2^31`). -/
theorem intOfNat_oneLimb_bump_step
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {a a' : Store Host} {b : Store Unit}
    {op : ExternalOperation} {resultKind k0 : AbiKind}
    {args out tail : List Value} {allocIdx copyIdx fnIdx : Nat}
    {fn gAlloc : Wasm.Function}
    (closed : n.imports = [])
    (rel : HostedStoreRel n T start g world0 dispatch descriptors
      (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a b)
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFitsStart : start ≤ UInt32.size)
    (natCore : NatDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    (allocOne : AllocOneLimbInstalled sm n)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocFound : n.funcs[allocOne.allocIdx]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hAllocAt : callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCopyAt : callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyIdx)
    (hFnAdapted : FirTalos.function sm ResidentBigNumeric.intOfNatFunction = .ok fn)
    (hFnInstalled : n.funcs[fnIdx]? = some fn)
    (hName : op.name = ``Int.ofNat)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0]) (hK0 : k0.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a')
    (hBig1 : ∀ d w c0 x, mod.program.findDecl? ``Int.ofNat = some d →
      contentsAt a.host.runtime.heap d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] →
      Leaf.read (α := Nat) c0 = some x →
      WordSize.bits32.isSmallInt (Int.ofNat x) = false ∧ x < 2 ^ 64) :
    (∃ b', TerminatesWith {} n fnIdx b (args.reverse ++ tail)
        (fun final values => final = b' ∧ values = out ++ tail) ∧
      HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a' b') ∨
    (∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n allocOne.allocIdx b [.i32 40] {} =
        .Trap (ResidentAllocator.setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, rfl, _, _⟩ := scalarTable_intOfNat_some hT; rfl
  obtain ⟨tMem, hMemRel, hMir⟩ := rel.store.memory
  obtain ⟨w, d, c0, resC, rfl, hFind, hCs, hTab, _, _, hLeaf⟩ :=
    externalStep_pinned_unary_tagged hPin hNotPanic hPriv hParams hK0 hArity hRet
  rw [hName] at hFind hTab
  obtain ⟨c0', x, hEqC, hRead, rfl⟩ := scalarTable_intOfNat_some hTab
  cases hEqC
  obtain ⟨p0, hDec0⟩ := contentsAt_one_eq hCs
  have hWRel : NatWordRel tMem w x := by
    simpa [Word32.ofUInt32] using decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 w)) hDec0 hRead
  obtain ⟨hBig, hLt⟩ := hBig1 d w c0 x hFind hCs hRead
  have hGe30 : 2 ^ 30 ≤ x := by
    by_contra hSmallLt
    have hS : WordSize.bits32.isSmallInt (Int.ofNat x) = true :=
      (isSmallInt_iff _).mpr (by rw [Int.ofNat_eq_natCast]; omega)
    rw [hS] at hBig; cases hBig
  obtain ⟨s', addr, e, _, hAlloc, rfl, rfl, hSilent⟩ := hLeaf _ (leafGive_int_heap hBig)
  have hMagLt : integerMagnitude (Int.ofNat x) < 2 ^ 64 := hLt
  rcases allocateOneLimb_integer_bump_or_oom rel hLow hHigh hFitsStart allocAdapted
      (by rw [closed]; rfl) (by rw [closed]; exact allocFound) memory32 hTake hMagLt hAlloc hSilent
    with ⟨b', hB'Eq, hFits, hInside, hAllocRuns, hAddrWordEq, hRel2⟩ | hOom
  · left
    refine ⟨b', ?_, hRel2⟩
    have hCurToNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat = a.host.runtime.heap.heapCursor :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hRuns := intOfNat_oneLimb_alloc_runs (env := {}) natCore smallMake allocOne
      hAllocAt hCopyAt hFnAdapted (by rw [closed]; rfl) (by rw [closed]; exact hFnInstalled)
      hMemRel hWRel hGe30 hLt
      (addr := UInt32.ofNat a.host.runtime.heap.heapCursor)
      (allocStore := bumped b g (a.host.runtime.heap.heapCursor + 40))
      hAllocRuns (by rw [hCurToNat]; exact hInside) (tail := tail)
    simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      hB'Eq, hAddrWordEq, integerMagnitude, integerSign] using hRuns
  · exact .inr hOom

/-- End-to-end 1-limb bump-allocating `HostedStoreRel` step for `Int.negSucc`
(covering BOTH immediate `2^30 ≤ x < 2^31` AND 1-limb heap `2^31 ≤ x < 2^64 - 1`,
allocating a single 40-byte negative `Integer` with zero leaks or trapping on OOM). -/
theorem intNegSucc_oneLimb_bump_step
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {a a' : Store Host} {b : Store Unit}
    {op : ExternalOperation} {resultKind k0 : AbiKind}
    {args out tail : List Value} {fnIdx : Nat}
    {fn allocObjFn writeSumFn gAlloc : Wasm.Function}
    (closed : n.imports = [])
    (rel : HostedStoreRel n T start g world0 dispatch descriptors
      (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a b)
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFitsStart : start ≤ UInt32.size)
    (natCore : NatDecisionCoreInstalled sm n) (combCore : IntCombineCoreInstalled sm n)
    (allocOne : AllocOneLimbInstalled sm n)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocFound : n.funcs[allocOne.allocIdx]? = some gAlloc)
    (hObjAdapted : FirTalos.function sm ResidentBigNumeric.allocateFunction = .ok allocObjFn)
    (hObjFound : n.funcs[combCore.allocateIdx]? = some allocObjFn)
    (hWSAdapted : FirTalos.function sm ResidentBigNumeric.writeSumFromFunction = .ok writeSumFn)
    (hWSFound : n.funcs[combCore.writeSumFromIdx]? = some writeSumFn)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hFnAdapted : FirTalos.function sm ResidentBigNumeric.intNegSuccFunction = .ok fn)
    (hFnInstalled : n.funcs[fnIdx]? = some fn)
    (hName : op.name = ``Int.negSucc)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0]) (hK0 : k0.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a')
    (hBig1 : ∀ d w c0 x, mod.program.findDecl? ``Int.negSucc = some d →
      contentsAt a.host.runtime.heap d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] →
      Leaf.read (α := Nat) c0 = some x →
      WordSize.bits32.isSmallInt (Int.negSucc x) = false ∧ x + 1 < 2 ^ 64) :
    (∃ b', TerminatesWith {} n fnIdx b (args.reverse ++ tail)
        (fun final values => final = b' ∧ values = out ++ tail) ∧
      HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a' b') ∨
    (∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n allocOne.allocIdx b [.i32 40] {} =
        .Trap (ResidentAllocator.setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, rfl, _, _⟩ := scalarTable_intNegSucc_some hT; rfl
  obtain ⟨tMem, hMemRel, hMir⟩ := rel.store.memory
  obtain ⟨w, d, c0, resC, rfl, hFind, hCs, hTab, _, _, hLeaf⟩ :=
    externalStep_pinned_unary_tagged hPin hNotPanic hPriv hParams hK0 hArity hRet
  rw [hName] at hFind hTab
  obtain ⟨c0', x, hEqC, hRead, hRes⟩ := scalarTable_intNegSucc_some hTab
  cases hEqC
  obtain ⟨p0, hDec0⟩ := contentsAt_one_eq hCs
  have hWRel : NatWordRel tMem w x := by
    simpa [Word32.ofUInt32] using decode_natWordRel hMir (hCanon.1 (Word32.ofUInt32 w)) hDec0 hRead
  obtain ⟨hBig, hLt⟩ := hBig1 d w c0 x hFind hCs hRead
  have hGe30 : 2 ^ 30 ≤ x := by
    by_contra hSmallLt
    have hS : WordSize.bits32.isSmallInt (Int.negSucc x) = true :=
      (isSmallInt_iff _).mpr (by rw [Int.negSucc_eq]; omega)
    rw [hS] at hBig; cases hBig
  obtain ⟨s', addr, e, _, hAlloc, rfl, rfl, hSilent⟩ := hLeaf _ (hRes.trans (leafGive_int_heap hBig))
  have hMagLt : integerMagnitude (Int.negSucc x) < 2 ^ 64 := by
    simpa [integerMagnitude] using hLt
  rcases allocateOneLimb_integer_bump_or_oom rel hLow hHigh hFitsStart allocAdapted
      (by rw [closed]; rfl) (by rw [closed]; exact allocFound) memory32 hTake hMagLt hAlloc hSilent
    with ⟨b', hB'Eq, hFits, hInside, hAllocRuns, hAddrWordEq, hRel2⟩ | hOom
  · left
    refine ⟨b', ?_, hRel2⟩
    have hCurToNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat = a.host.runtime.heap.heapCursor :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hTCurLe : tMem.heapCursor ≤ tMem.memory.size := by
      rw [hMir.cursor]; exact Nat.le_trans rel.frontier.cursorInBounds hMir.size
    have hBumpedPages : b.mem.pages ≤ (bumped b g (a.host.runtime.heap.heapCursor + 40)).mem.pages := by
      simp [bumped, ResidentAllocator.setFrontierStore]
    have hBumpedCap : (bumped b g (a.host.runtime.heap.heapCursor + 40)).mem.pages * wasmPageBytes ≤ UInt32.size := by
      have hOld : b.mem.pages * wasmPageBytes ≤ UInt32.size := by
        rw [← hMemRel.size_eq]; exact hMemRel.size_le
      have hNeed : pagesFor (a.host.runtime.heap.heapCursor + 40) * wasmPageBytes ≤ UInt32.size := by
        simp only [pagesFor, wasmPageBytes, UInt32.size] at hFits ⊢; omega
      simp only [bumped, ResidentAllocator.setFrontierStore]
      rcases max_choice b.mem.pages (pagesFor (a.host.runtime.heap.heapCursor + 40)) with hM | hM <;>
        rw [hM]
      · exact hOld
      · exact hNeed
    have hBelowBumped : ∀ y, y < tMem.heapCursor →
        (bumped b g (a.host.runtime.heap.heapCursor + 40)).mem.bytes y = b.mem.bytes y := fun _ _ => by
      simp [bumped, ResidentAllocator.setFrontierStore]
    have hRuns := intNegSucc_oneLimb_alloc_runs (env := {}) natCore combCore allocOne
      hObjAdapted (by rw [closed]; rfl) (by rw [closed]; exact hObjFound)
      hWSAdapted (by rw [closed]; rfl) (by rw [closed]; exact hWSFound)
      hFnAdapted (by rw [closed]; rfl) (by rw [closed]; exact hFnInstalled)
      hMemRel hTCurLe hWRel hGe30 hLt hAllocRuns hBumpedPages hBumpedCap
      (by rw [hMir.cursor, hCurToNat]) hBelowBumped (by rw [hCurToNat]; exact hInside) (tail := tail)
    simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      hB'Eq, hAddrWordEq, integerMagnitude, integerSign] using hRuns
  · exact .inr hOom

/-- End-to-end 1-limb bump-allocating `HostedStoreRel` step for `Int.natAbs`
(on any 1-limb big `Int` with `maxTaggedPayload < x.natAbs < 2^64`). -/
theorem intNatAbs_oneLimb_bump_step
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {a a' : Store Host} {b : Store Unit}
    {op : ExternalOperation} {resultKind k0 : AbiKind}
    {args out tail : List Value} {allocIdx copyIdx fnIdx : Nat}
    {fn gAlloc : Wasm.Function}
    (closed : n.imports = [])
    (rel : HostedStoreRel n T start g world0 dispatch descriptors
      (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a b)
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFitsStart : start ≤ UInt32.size)
    (intCore : IntDecisionCoreInstalled sm n) (smallMake : SmallMakeInstalled sm n)
    (allocOne : AllocOneLimbInstalled sm n)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocFound : n.funcs[allocOne.allocIdx]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hAllocAt : callIndex? sm (.declaration ResidentBigNumeric.allocateName) = some allocIdx)
    (hCopyAt : callIndex? sm (.declaration ResidentBigNumeric.copyFromName) = some copyIdx)
    (hFnAdapted : FirTalos.function sm ResidentBigNumeric.intNatAbsFunction = .ok fn)
    (hFnInstalled : n.funcs[fnIdx]? = some fn)
    (hName : op.name = ``Int.natAbs)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0]) (hK0 : k0.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a')
    (hBig1 : ∀ d w c0 x, mod.program.findDecl? ``Int.natAbs = some d →
      contentsAt a.host.runtime.heap d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] →
      Leaf.read (α := Int) c0 = some x →
      Fir.LeanIR.Impure.maxTaggedPayload < x.natAbs ∧ x.natAbs < 2 ^ 64) :
    (∃ b', TerminatesWith {} n fnIdx b (args.reverse ++ tail)
        (fun final values => final = b' ∧ values = out ++ tail) ∧
      HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a' b') ∨
    (∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n allocOne.allocIdx b [.i32 40] {} =
        .Trap (ResidentAllocator.setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, rfl, _, _⟩ := scalarTable_intNatAbs_some hT; rfl
  obtain ⟨tMem, hMemRel, hMir⟩ := rel.store.memory
  obtain ⟨w, d, c0, resC, rfl, hFind, hCs, hTab, _, _, hLeaf⟩ :=
    externalStep_pinned_unary_tagged hPin hNotPanic hPriv hParams hK0 hArity hRet
  rw [hName] at hFind hTab
  obtain ⟨c0', x, hEqC, hRead, rfl⟩ := scalarTable_intNatAbs_some hTab
  cases hEqC
  obtain ⟨p0, hDec0⟩ := contentsAt_one_eq hCs
  have hWRel : IntWordRel tMem w x := by
    simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 w)) hDec0 hRead
  obtain ⟨hBig, hLt⟩ := hBig1 d w c0 x hFind hCs hRead
  have hGe31 : 2 ^ 31 ≤ x.natAbs := by
    have hM : Fir.LeanIR.Impure.maxTaggedPayload = 2 ^ 31 - 1 := by decide
    omega
  have hNotSmall : ¬ x.natAbs ≤ WordSize.bits32.maxTaggedPayload := Nat.not_le.mpr hBig
  obtain ⟨s', addr, e, _, hAlloc, rfl, rfl, hSilent⟩ := hLeaf _ (leafGive_nat_heap hNotSmall)
  rcases allocateOneLimb_natural_bump_or_oom rel hLow hHigh hFitsStart allocAdapted
      (by rw [closed]; rfl) (by rw [closed]; exact allocFound) memory32 hTake hBig hLt hAlloc hSilent
    with ⟨b', hB'Eq, hFits, hInside, hAllocRuns, hAddrWordEq, hRel2⟩ | hOom
  · left
    refine ⟨b', ?_, hRel2⟩
    have hCurToNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat = a.host.runtime.heap.heapCursor :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hRuns := intNatAbs_oneLimb_alloc_runs (env := {}) intCore smallMake allocOne
      hAllocAt hCopyAt hFnAdapted (by rw [closed]; rfl) (by rw [closed]; exact hFnInstalled)
      hMemRel hWRel hGe31 hLt
      (addr := UInt32.ofNat a.host.runtime.heap.heapCursor)
      (allocStore := bumped b g (a.host.runtime.heap.heapCursor + 40))
      hAllocRuns (by rw [hCurToNat]; exact hInside) (tail := tail)
    simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      hB'Eq, hAddrWordEq] using hRuns
  · exact .inr hOom

/-- End-to-end 1-limb bump-allocating `HostedStoreRel` step for `Int.neg`
(covering BOTH immediate `x = -2^30` → heap `+2^30` AND any 1-limb heap `x` with `-x` big!). -/
theorem intNeg_oneLimb_bump_step
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {mod : Spec.Module} {a a' : Store Host} {b : Store Unit}
    {op : ExternalOperation} {resultKind k0 : AbiKind}
    {args out tail : List Value} {combIdx fnIdx : Nat}
    {combFn fn gAlloc : Wasm.Function}
    (closed : n.imports = [])
    (rel : HostedStoreRel n T start g world0 dispatch descriptors
      (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a b)
    (hPin : a.host.externals = hostedServices.externals (scalarTargetOracle mod))
    (hCanon : CanonicalBigNums start a.host.runtime.heap)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFitsStart : start ≤ UInt32.size)
    (combCore : IntCombineCoreInstalled sm n) (allocOne : AllocOneLimbInstalled sm n)
    (allocAdapted : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (allocFound : n.funcs[allocOne.allocIdx]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hTake : ReleasedBlockIndex.takeExact a.host.runtime.heap.released 40 = none)
    (hCombAt : callIndex? sm (.declaration ResidentBigNumeric.integerCombineName) = some combIdx)
    (hCombAdapted : FirTalos.function sm ResidentBigNumeric.integerCombineFunction = .ok combFn)
    (hCombInstalled : n.funcs[combIdx]? = some combFn)
    (hFnAdapted : FirTalos.function sm ResidentBigNumeric.intNegFunction = .ok fn)
    (hFnInstalled : n.funcs[fnIdx]? = some fn)
    (hName : op.name = ``Int.neg)
    (hNotPanic : op.isPanicCore = false)
    (hPriv : (mod.metaOf op.name).publicIO = false)
    (hParams : op.signature.params.toList = [k0]) (hK0 : k0.valueType = .i32)
    (hRet : externalStep op resultKind a args = .Return out a')
    (hBig1 : ∀ d w c0 x, mod.program.findDecl? ``Int.neg = some d →
      contentsAt a.host.runtime.heap d.params #[.word32 (Word32.ofUInt32 w)] = some [c0] →
      Leaf.read (α := Int) c0 = some x →
      WordSize.bits32.isSmallInt (-x) = false ∧ integerMagnitude (-x) < 2 ^ 64) :
    (∃ b', TerminatesWith {} n fnIdx b (args.reverse ++ tail)
        (fun final values => final = b' ∧ values = out ++ tail) ∧
      HostedStoreRel n T start g world0 dispatch descriptors
        (ReportImage n (hostedServices.observe (scalarTargetOracle mod))) a' b') ∨
    (∃ fuel, ∀ more ≥ fuel,
      Wasm.run more n allocOne.allocIdx b [.i32 40] {} =
        .Trap (ResidentAllocator.setFrontierStore b g oomFrontierMark) "unreachable") := by
  have hArity : ∀ cs c, scalarTable op.name cs = some c → cs.length = 1 := by
    intro cs c hT; rw [hName] at hT
    obtain ⟨_, _, rfl, _, _⟩ := scalarTable_intNeg_some hT; rfl
  obtain ⟨tMem, hMemRel, hMir⟩ := rel.store.memory
  obtain ⟨w, d, c0, resC, rfl, hFind, hCs, hTab, _, _, hLeaf⟩ :=
    externalStep_pinned_unary_tagged hPin hNotPanic hPriv hParams hK0 hArity hRet
  rw [hName] at hFind hTab
  obtain ⟨c0', x, hEqC, hRead, rfl⟩ := scalarTable_intNeg_some hTab
  cases hEqC
  obtain ⟨p0, hDec0⟩ := contentsAt_one_eq hCs
  have hWRel : IntWordRel tMem w x := by
    simpa [Word32.ofUInt32] using decode_intWordRel hMir (hCanon.2 (Word32.ofUInt32 w)) hDec0 hRead
  obtain ⟨hBig, hMagLt⟩ := hBig1 d w c0 x hFind hCs hRead
  obtain ⟨s', addr, e, _, hAlloc, rfl, rfl, hSilent⟩ := hLeaf _ (leafGive_int_heap hBig)
  rcases allocateOneLimb_integer_bump_or_oom rel hLow hHigh hFitsStart allocAdapted
      (by rw [closed]; rfl) (by rw [closed]; exact allocFound) memory32 hTake hMagLt hAlloc hSilent
    with ⟨b', hB'Eq, hFits, hInside, hAllocRuns, hAddrWordEq, hRel2⟩ | hOom
  · left
    refine ⟨b', ?_, hRel2⟩
    have hCurToNat : (UInt32.ofNat a.host.runtime.heap.heapCursor).toNat = a.host.runtime.heap.heapCursor :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    have hRuns := intNeg_oneLimb_alloc_runs (env := {}) combCore allocOne
      hCombAt hCombAdapted (by rw [closed]; rfl) (by rw [closed]; exact hCombInstalled)
      hFnAdapted (by rw [closed]; rfl) (by rw [closed]; exact hFnInstalled)
      hMemRel hWRel hBig hMagLt
      (addr := UInt32.ofNat a.host.runtime.heap.heapCursor)
      (allocStore := bumped b g (a.host.runtime.heap.heapCursor + 40))
      hAllocRuns (by rw [hCurToNat]; exact hInside) (tail := tail)
    simpa [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      hB'Eq, hAddrWordEq] using hRuns
  · exact .inr hOom

end PinnedHostedStore

/-! ## 7. Joint-Table Interface: Placement, Memory-Bound & Frame Lemmas (6 Clean `Int` Ops) -/

section JointTableInterface

open Fir.Wasm.Concrete.SpecHeap (cellBytes)
open FirTalos.Binary.HelperStays (Still)
open private natAddCallSiteRewriteFor natSubCallSiteRewriteFor natDecisionCallSiteRewriteFor
  from Fir.Wasm.Emit.ResidentBigNumeric

/-- All six clean `Int` arithmetic primitives whose emitted Wasm satisfies the
contract's memory bound and non-mutating frame discipline (`Int.ofNat`, `Int.negSucc`,
`Int.natAbs`, `Int.neg`, `Int.add`, `Int.sub`). Excludes only `Int.mul` (calls `Nat.mul`). -/
def IsCleanIntArithDecl (n : Name) : Prop :=
  n = ``Int.ofNat ∨ n = ``Int.negSucc ∨ n = ``Int.natAbs ∨
  n = ``Int.neg ∨ n = ``Int.add ∨ n = ``Int.sub

/-- Direct target call emitted by `ResidentBigNumeric.internalizeAvailable` for each
clean `Int` arithmetic declaration (zero call-site rewrites, zero scratch locals). -/
def cleanIntArithTargetCode (n : Name) : List Fir.Wasm.Instruction :=
  [.call (.declaration (ResidentBigNumeric.externalName n))]

theorem IsCleanIntArithDecl.owned {n : Name} (h : IsCleanIntArithDecl n) :
    Spec.resultModeFor n = .owned := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem IsCleanIntArithDecl.still {n : Name} (_h : IsCleanIntArithDecl n) :
    Still (cleanIntArithTargetCode n) :=
  FirTalos.Binary.HelperStays.Still.cons
    (fun _ => by rw [FirTalos.Linker.reglOne] <;> simp)
    FirTalos.Binary.HelperStays.Still.nil

theorem IsCleanIntArithDecl.inExternalDeclarations {n : Name} (h : IsCleanIntArithDecl n) :
    n ∈ ResidentNumeric.externalDeclarations := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
      ResidentNumeric.additionalExternalDeclarations]

/-- None of the 6 clean `Int` arithmetic declarations appear in
`ResidentBigNumeric.callSiteRewrites`, so linking them requires ZERO call-site scratch locals. -/
theorem IsCleanIntArithDecl.noCallSiteRewrite {n : Name} (h : IsCleanIntArithDecl n) :
    ∀ r ∈ ResidentBigNumeric.callSiteRewrites, r.target ≠ .declaration n := by
  intro r hr
  simp only [ResidentBigNumeric.callSiteRewrites, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [natAddCallSiteRewriteFor, natSubCallSiteRewriteFor, natDecisionCallSiteRewriteFor]
     rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
       (intro hEq; injection hEq with hName; revert hName; decide))

/-- Every clean `Int` arithmetic declaration maps to its exact resident function inside
`intArithBigHelpers`, which ships unconditionally in every compiled binary via
`compiled_intArithBig_ships` / `compiled_intArithCore_ships`. -/
theorem IsCleanIntArithDecl.helper_in_core {n : Name} (h : IsCleanIntArithDecl n) :
    ∃ fn ∈ intArithBigHelpers, fn.name = ResidentBigNumeric.externalName n := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨ResidentBigNumeric.intOfNatFunction, by simp [intArithBigHelpers], rfl⟩
  · exact ⟨ResidentBigNumeric.intNegSuccFunction, by simp [intArithBigHelpers], rfl⟩
  · exact ⟨ResidentBigNumeric.intNatAbsFunction, by simp [intArithBigHelpers], rfl⟩
  · exact ⟨ResidentBigNumeric.intNegFunction, by simp [intArithBigHelpers], rfl⟩
  · exact ⟨ResidentBigNumeric.intAddFunction, by simp [intArithBigHelpers], rfl⟩
  · exact ⟨ResidentBigNumeric.intSubFunction, by simp [intArithBigHelpers], rfl⟩

/-- Exact 40-byte memory bound for a 1-limb heap `Integer` (`¬ isSmallInt i ∧ |i| < 2^64`). -/
theorem cellBytes_integer_oneLimb {i : Int} (hLt : integerMagnitude i < 2 ^ 64) :
    cellBytes (.integer i) = 40 := by
  dsimp only [cellBytes, Fir.Wasm.Concrete.SpecHeap.payloadBytes]
  rw [naturalLimbs_length_one_of_lt_pow64 hLt]
  decide

/-- Exact 40-byte memory bound for a 1-limb heap `Natural` (`n < 2^64`). -/
theorem cellBytes_natural_oneLimb {n : Nat} (hLt : n < 2 ^ 64) :
    cellBytes (.natural n) = 40 := by
  dsimp only [cellBytes, Fir.Wasm.Concrete.SpecHeap.payloadBytes]
  rw [naturalLimbs_length_one_of_lt_pow64 hLt]
  decide

/-- Exact frame & 40-byte cursor growth for 1-limb `allocateInteger`: advances `heapCursor`
by `40`, preserves `released`, and leaves every byte `< s.heapCursor` bit-for-bit unchanged. -/
theorem allocateInteger_oneLimb_frame {s s' : MemoryState} {addr : Word32} {i : Int}
    (hInv : s.FrontierInvariant) (hLt : integerMagnitude i < 2 ^ 64)
    (hAlloc : allocateInteger s i = .ok (s', addr)) :
    addr.value = s.heapCursor ∧
    s'.heapCursor = s.heapCursor + 40 ∧
    s'.released = s.released ∧
    s'.FrontierInvariant ∧
    ∀ x, x < s.heapCursor → s'.memory[x]? = s.memory[x]? := by
  have hLimbs1 : naturalLimbs (integerMagnitude i) = [UInt64.ofNat (integerMagnitude i)] :=
    naturalLimbs_eq_singleton_of_lt_pow64 hLt
  have hObj : ∃ middle,
      s.allocateObject .integer 8 false integerSignMagnitudeMarker 1 (integerSign i) 0 =
        .ok (middle, addr) ∧
      writeNaturalLimbs middle.memory addr.value 0 [UInt64.ofNat (integerMagnitude i)] = .ok s'.memory ∧
      s'.heapCursor = middle.heapCursor ∧
      s'.released = middle.released := by
    unfold allocateInteger at hAlloc
    rw [hLimbs1] at hAlloc
    simp only [List.length_singleton, Nat.mul_one, show naturalLimbBytes = 8 from rfl,
      uint32Field, show (1 : Nat) < UInt32.size by decide, ↓reduceIte,
      show (UInt32.ofNat 1) = 1 from rfl,
      Bind.bind, Except.bind, liftMemory] at hAlloc
    cases hA : s.allocateObject .integer 8 false integerSignMagnitudeMarker 1 (integerSign i) 0 with
    | error _ => rw [hA] at hAlloc; cases hAlloc
    | ok pair =>
      rcases pair with ⟨mid, a0⟩
      rw [hA] at hAlloc; dsimp only at hAlloc
      cases hW : writeNaturalLimbs mid.memory a0.value 0 [UInt64.ofNat (integerMagnitude i)] with
      | error _ => rw [hW] at hAlloc; cases hAlloc
      | ok mem' =>
        rw [hW] at hAlloc; dsimp only at hAlloc
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlloc
        rcases hAlloc with ⟨rfl, rfl⟩
        exact ⟨mid, rfl, hW, rfl, rfl⟩
  obtain ⟨hA, hC, hR, _, _, _, hI, hB, _, _⟩ := allocateOneLimb_object_facts hInv hObj
  exact ⟨hA, hC, hR, hI, hB⟩

/-- Exact frame & 40-byte cursor growth for 1-limb `allocateNatural`: advances `heapCursor`
by `40`, preserves `released`, and leaves every byte `< s.heapCursor` bit-for-bit unchanged. -/
theorem allocateNatural_oneLimb_frame {s s' : MemoryState} {addr : Word32} {n : Nat}
    (hInv : s.FrontierInvariant) (hBig : Fir.LeanIR.Impure.maxTaggedPayload < n) (hLt : n < 2 ^ 64)
    (hAlloc : allocateNatural s n = .ok (s', addr)) :
    addr.value = s.heapCursor ∧
    s'.heapCursor = s.heapCursor + 40 ∧
    s'.released = s.released ∧
    s'.FrontierInvariant ∧
    ∀ x, x < s.heapCursor → s'.memory[x]? = s.memory[x]? := by
  have hLimbs1 : naturalLimbs n = [UInt64.ofNat n] :=
    naturalLimbs_eq_singleton_of_lt_pow64 hLt
  have hObj : ∃ middle,
      s.allocateObject .natural 8 false bigNaturalMarker 1 0 0 = .ok (middle, addr) ∧
      writeNaturalLimbs middle.memory addr.value 0 [UInt64.ofNat n] = .ok s'.memory ∧
      s'.heapCursor = middle.heapCursor ∧
      s'.released = middle.released := by
    unfold allocateNatural at hAlloc
    rw [ite_eq_right (Nat.not_le.mpr hBig), hLimbs1] at hAlloc
    simp only [List.length_singleton, Nat.mul_one, show naturalLimbBytes = 8 from rfl,
      checkedPayloadCount, uint32Field, show (1 : Nat) < UInt32.size by decide, ↓reduceIte,
      show (UInt32.ofNat 1) = 1 from rfl,
      Except.mapError, Bind.bind, Except.bind, liftMemory] at hAlloc
    cases hA : s.allocateObject .natural 8 false bigNaturalMarker 1 0 0 with
    | error _ => rw [hA] at hAlloc; cases hAlloc
    | ok pair =>
      rcases pair with ⟨mid, a0⟩
      rw [hA] at hAlloc; dsimp only at hAlloc
      cases hW : writeNaturalLimbs mid.memory a0.value 0 [UInt64.ofNat n] with
      | error _ => rw [hW] at hAlloc; cases hAlloc
      | ok mem' =>
        rw [hW] at hAlloc; dsimp only at hAlloc
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlloc
        rcases hAlloc with ⟨rfl, rfl⟩
        exact ⟨mid, rfl, hW, rfl, rfl⟩
  obtain ⟨hA, hC, hR, _, _, _, hI, hB, _, _⟩ := allocateOneLimb_object_facts hInv hObj
  exact ⟨hA, hC, hR, hI, hB⟩

/-- General memory-bound & non-mutating frame characterization of `leafHost mod scalarTable`
for all 6 clean `Int` arithmetic operations (`Int.ofNat`, `Int.negSucc`, `Int.natAbs`,
`Int.neg`, `Int.add`, `Int.sub`): every `.ok` reply preserves `world`, emits no public event,
never mutates any released block or byte below `s.heapCursor`, and grows `heapCursor` by `0`
(immediate) or `cellBytes o` (`40` for 1-limb results). -/
theorem cleanIntArith_leafHost_frame
    {mod : Spec.Module} {n : Name} {args : Array ConcreteValue}
    {s s' : MemoryState} {w w' : Nat} {val : ConcreteValue} {ev? : Option Fir.Compiler.Contract.Observed}
    (hClean : IsCleanIntArithDecl n)
    (hInv : s.FrontierInvariant)
    (hOk : leafHost mod scalarTable n args s w = .ok val s' w' ev?) :
    w' = w ∧ ev? = none ∧ s'.released = s.released ∧
    (s' = s ∨
      (∃ i, WordSize.bits32.isSmallInt i = false ∧
        ∃ addr, allocateInteger s i = .ok (s', addr) ∧ val = .word32 addr ∧
          s'.heapCursor = s.heapCursor + cellBytes (.integer i)) ∨
      (∃ k, Fir.LeanIR.Impure.maxTaggedPayload < k ∧
        ∃ addr, allocateNatural s k = .ok (s', addr) ∧ val = .word32 addr ∧
          s'.heapCursor = s.heapCursor + cellBytes (.natural k))) := by
  unfold leafHost at hOk
  cases hFind : mod.program.findDecl? n with
  | none => rw [hFind] at hOk; cases hOk
  | some d =>
    rw [hFind] at hOk; dsimp only at hOk
    split at hOk
    swap
    · cases hOk
    cases hCs : contentsAt s d.params args with
    | none => rw [hCs] at hOk; cases hOk
    | some cs =>
      rw [hCs] at hOk; simp only [Option.bind_some] at hOk
      cases hTab : scalarTable n cs with
      | none => rw [hTab] at hOk; cases hOk
      | some c =>
        rw [hTab] at hOk; dsimp only at hOk
        split at hOk
        swap
        · cases hOk
        have hShape : (∃ k hB, c = .tagged k hB) ∨
            (∃ i, WordSize.bits32.isSmallInt i = false ∧ c = .leaf (.integer i)) ∨
            (∃ k, Fir.LeanIR.Impure.maxTaggedPayload < k ∧ c = .leaf (.natural k)) := by
          rcases hClean with rfl | rfl | rfl | rfl | rfl | rfl
          · obtain ⟨_, k, _, _, rfl⟩ := scalarTable_intOfNat_some hTab
            by_cases hs : WordSize.bits32.isSmallInt (Int.ofNat k) = true
            · exact .inl ⟨_, _, leafGive_int_immediate hs⟩
            · exact .inr (.inl ⟨Int.ofNat k, Bool.eq_false_iff.mpr hs, leafGive_int_heap (Bool.eq_false_iff.mpr hs)⟩)
          · obtain ⟨_, k, _, _, hRes⟩ := scalarTable_intNegSucc_some hTab
            by_cases hs : WordSize.bits32.isSmallInt (Int.negSucc k) = true
            · exact .inl ⟨_, _, hRes.trans (leafGive_int_immediate hs)⟩
            · exact .inr (.inl ⟨Int.negSucc k, Bool.eq_false_iff.mpr hs, hRes.trans (leafGive_int_heap (Bool.eq_false_iff.mpr hs))⟩)
          · obtain ⟨_, i, _, _, rfl⟩ := scalarTable_intNatAbs_some hTab
            by_cases hs : i.natAbs ≤ WordSize.bits32.maxTaggedPayload
            · exact .inl ⟨_, _, leafGive_nat_immediate hs⟩
            · exact .inr (.inr ⟨i.natAbs, Nat.lt_of_not_ge hs, leafGive_nat_heap hs⟩)
          · obtain ⟨_, i, _, _, rfl⟩ := scalarTable_intNeg_some hTab
            by_cases hs : WordSize.bits32.isSmallInt (-i) = true
            · exact .inl ⟨_, _, leafGive_int_immediate hs⟩
            · exact .inr (.inl ⟨-i, Bool.eq_false_iff.mpr hs, leafGive_int_heap (Bool.eq_false_iff.mpr hs)⟩)
          · obtain ⟨_, _, x, y, _, _, _, rfl⟩ := scalarTable_intAdd_some hTab
            by_cases hs : WordSize.bits32.isSmallInt (x + y) = true
            · exact .inl ⟨_, _, leafGive_int_immediate hs⟩
            · exact .inr (.inl ⟨x + y, Bool.eq_false_iff.mpr hs, leafGive_int_heap (Bool.eq_false_iff.mpr hs)⟩)
          · obtain ⟨_, _, x, y, _, _, _, rfl⟩ := scalarTable_intSub_some hTab
            by_cases hs : WordSize.bits32.isSmallInt (x - y) = true
            · exact .inl ⟨_, _, leafGive_int_immediate hs⟩
            · exact .inr (.inl ⟨x - y, Bool.eq_false_iff.mpr hs, leafGive_int_heap (Bool.eq_false_iff.mpr hs)⟩)
        rcases hShape with ⟨k, hB, rfl⟩ | ⟨i, hBig, rfl⟩ | ⟨k, hBig, rfl⟩
        · simp only [answer, Fir.Compiler.Contract.TargetReply.ok.injEq] at hOk
          obtain ⟨_, rfl, rfl, rfl⟩ := hOk
          exact ⟨rfl, rfl, rfl, .inl rfl⟩
        · simp only [answer] at hOk
          split at hOk
          · cases hOk
          cases hAl : allocateLeaf s (.integer i) with
          | error _ => rw [hAl] at hOk; cases hOk
          | ok pair =>
            rcases pair with ⟨t, addr⟩
            rw [hAl] at hOk
            simp only [Fir.Compiler.Contract.TargetReply.ok.injEq] at hOk
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hOk
            have hAlInt : allocateInteger s i = .ok (t, addr) := hAl
            obtain ⟨_, mid, _, hObj, _, hCurEq⟩ := allocateInteger_decompose s t i addr hAlInt
            have hRelEq : t.released = s.released := by
              unfold allocateInteger at hAlInt
              simp only [Bind.bind, Except.bind, liftMemory] at hAlInt
              cases hU : uint32Field "integer limb count" (naturalLimbs (integerMagnitude i)).length with
              | error _ => rw [hU] at hAlInt; cases hAlInt
              | ok cnt =>
                rw [hU] at hAlInt; dsimp only at hAlInt
                cases hO : s.allocateObject .integer (naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length)
                    false integerSignMagnitudeMarker cnt (integerSign i) 0 with
                | error _ => rw [hO] at hAlInt; cases hAlInt
                | ok p =>
                  rcases p with ⟨m0, a0⟩; rw [hO] at hAlInt; dsimp only at hAlInt
                  cases hW : writeNaturalLimbs m0.memory a0.value 0 (naturalLimbs (integerMagnitude i)) with
                  | error _ => rw [hW] at hAlInt; cases hAlInt
                  | ok mem0 =>
                    rw [hW] at hAlInt; dsimp only at hAlInt
                    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlInt
                    obtain ⟨rfl, _⟩ := hAlInt
                    unfold MemoryState.allocateObject at hO
                    simp only [Bind.bind, Except.bind] at hO
                    cases hR : s.allocate (align8 (headerBytes + naturalLimbBytes * (naturalLimbs (integerMagnitude i)).length)) with
                    | error _ => rw [hR] at hO; cases hO
                    | ok rp =>
                      rcases rp with ⟨sr, ar⟩; rw [hR] at hO; dsimp only at hO
                      cases hH : (Header.forAllocation _ _ _ _ _ _ _).write sr.memory ar with
                      | error _ => rw [hH] at hO; cases hO
                      | ok hm =>
                        rw [hH] at hO; dsimp only at hO
                        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hO
                        obtain ⟨rfl, _⟩ := hO
                        dsimp only
                        exact allocate_released hR
            have hCurGrowth : t.heapCursor = s.heapCursor + cellBytes (.integer i) := by
              have hExt := MemoryState.allocateObject_extent hObj
              have hAddr := hInv.allocateObject_address hObj
              rw [hCurEq, hExt, hAddr]
              rfl
            exact ⟨rfl, rfl, hRelEq, .inr (.inl ⟨i, hBig, addr, hAlInt, rfl, hCurGrowth⟩)⟩
        · simp only [answer] at hOk
          split at hOk
          · cases hOk
          cases hAl : allocateLeaf s (.natural k) with
          | error _ => rw [hAl] at hOk; cases hOk
          | ok pair =>
            rcases pair with ⟨t, addr⟩
            rw [hAl] at hOk
            simp only [Fir.Compiler.Contract.TargetReply.ok.injEq] at hOk
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hOk
            have hAlNat : allocateNatural s k = .ok (t, addr) := hAl
            obtain ⟨_, mid, _, hObj, _, hCurEq⟩ := allocateNatural_heap_decompose s t k addr hBig hAlNat
            have hRelEq : t.released = s.released := by
              unfold allocateNatural at hAlNat
              rw [ite_eq_right (Nat.not_le.mpr hBig)] at hAlNat
              simp only [checkedPayloadCount, Except.mapError, Bind.bind, Except.bind, liftMemory] at hAlNat
              cases hU : uint32Field "natural limb count" (naturalLimbs k).length with
              | error _ => rw [hU] at hAlNat; cases hAlNat
              | ok cnt =>
                rw [hU] at hAlNat; dsimp only at hAlNat
                cases hO : s.allocateObject .natural (naturalLimbBytes * (naturalLimbs k).length)
                    false bigNaturalMarker cnt with
                | error _ => rw [hO] at hAlNat; cases hAlNat
                | ok p =>
                  rcases p with ⟨m0, a0⟩; rw [hO] at hAlNat; dsimp only at hAlNat
                  cases hW : writeNaturalLimbs m0.memory a0.value 0 (naturalLimbs k) with
                  | error _ => rw [hW] at hAlNat; cases hAlNat
                  | ok mem0 =>
                    rw [hW] at hAlNat; dsimp only at hAlNat
                    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAlNat
                    obtain ⟨rfl, _⟩ := hAlNat
                    unfold MemoryState.allocateObject at hO
                    simp only [Bind.bind, Except.bind] at hO
                    cases hR : s.allocate (align8 (headerBytes + naturalLimbBytes * (naturalLimbs k).length)) with
                    | error _ => rw [hR] at hO; cases hO
                    | ok rp =>
                      rcases rp with ⟨sr, ar⟩; rw [hR] at hO; dsimp only at hO
                      cases hH : (Header.forAllocation _ _ _ _ _ _ _).write sr.memory ar with
                      | error _ => rw [hH] at hO; cases hO
                      | ok hm =>
                        rw [hH] at hO; dsimp only at hO
                        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hO
                        obtain ⟨rfl, _⟩ := hO
                        dsimp only
                        exact allocate_released hR
            have hCurGrowth : t.heapCursor = s.heapCursor + cellBytes (.natural k) := by
              have hExt := MemoryState.allocateObject_extent hObj
              have hAddr := hInv.allocateObject_address hObj
              rw [hCurEq, hExt, hAddr]
              rfl
            exact ⟨rfl, rfl, hRelEq, .inr (.inr ⟨k, hBig, addr, hAlNat, rfl, hCurGrowth⟩)⟩

end JointTableInterface

end FirTalos.Linking.IntArith
