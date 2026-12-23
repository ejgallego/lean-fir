import Fir.LeanIR.Arch
import Fir.Wasm.ABI

/-!
# Pure Wasm32 (`arch = .bits32`) Concrete Data Layout

Total, `PromotedTag`-free data layout model for Pure Wasm32 (`wasm32-lean32`),
directly grounded in `Fir.LeanIR.WordSize.bits32`, `Fir.LeanIR.ObjectLayoutLimits.leanC`,
`Fir.LeanIR.ScalarType.boxIsTagged .bits32`, `Fir.LeanIR.ImpureType`, and
`Fir.Wasm.ValueType`.

Key differences from the retired `wasm32-lean64` hybrid:
- `USize` is 32-bit (`.i32`), matching `WordSize.bits32.bits = 32`.
- Constructor pointer and `USize` slots are 4 bytes (`slotBytes = 4`), with
  zero pointer-slot padding.
- `maxImmediatePayload = WordSize.bits32.maxTaggedPayload = 2^31 - 1`, so
  there is no `PromotedTag` representation mismatch between source and target.
- `UInt8` and `UInt16` box to immediate tagged words; `UInt32`, `UInt64`,
  `USize`, `Float32`, and `Float` box on the heap, matching
  `ScalarType.boxIsTagged .bits32`.
- Object headers remain the private Wasm runtime's 8-word (32-byte) physical
  header matching `Fir.Wasm.Concrete.Layout` (`kind`, `flags`, `refCount`,
  `allocationBytes`, `aux0`..`aux3`), aligned to `heapAlignment = 8` for clean
  Wasm `i64`/`f64` alignment and low-3-bit pointer invariants. Because the
  physical header is private to the Wasm runtime, it remains 32 bytes for the
  `bits32` migration (preserving the header slots required by arrays, strings,
  closures, bignums, and constructors); shrinking it is an orthogonal future
  optimization.
-/

namespace Fir.Wasm.Bits32

open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm

/-- Pure Wasm32 target configuration anchored to `WordSize.bits32`. -/
structure TargetConfig where
  name : String
  arch : WordSize
  pointerLane : ValueType
  pointerBits : Nat
  usizeLane : ValueType
  usizeBits : Nat
  slotBytes : Nat
  heapAlignment : Nat
  maxImmediatePayload : Nat
  layoutLimits : ObjectLayoutLimits
  deriving Inhabited, BEq, Repr

/-- Canonical Pure Wasm32 (`wasm32-lean32`) target configuration. -/
def target : TargetConfig where
  name := "wasm32-lean32"
  arch := .bits32
  pointerLane := .i32
  pointerBits := WordSize.bits32.bits
  usizeLane := .i32
  usizeBits := WordSize.bits32.bits
  slotBytes := WordSize.bits32.wordBytes
  heapAlignment := 8
  maxImmediatePayload := WordSize.bits32.maxTaggedPayload
  layoutLimits := ObjectLayoutLimits.leanC

@[simp] theorem target_arch : target.arch = .bits32 := rfl
@[simp] theorem target_pointerLane : target.pointerLane = .i32 := rfl
@[simp] theorem target_pointerBits : target.pointerBits = 32 := rfl
@[simp] theorem target_usizeLane : target.usizeLane = .i32 := rfl
@[simp] theorem target_usizeBits : target.usizeBits = 32 := rfl
@[simp] theorem target_slotBytes : target.slotBytes = 4 := rfl
@[simp] theorem target_heapAlignment : target.heapAlignment = 8 := rfl
@[simp] theorem target_maxImmediatePayload :
    target.maxImmediatePayload = WordSize.bits32.maxTaggedPayload := rfl
@[simp] theorem target_layoutLimits :
    target.layoutLimits = ObjectLayoutLimits.leanC := rfl

@[simp] theorem target_slotBytes_eq_pointerBytes :
    target.slotBytes = target.pointerBits / 8 := rfl

@[simp] theorem target_slotBytes_eq_usizeBytes :
    target.slotBytes = target.usizeBits / 8 := rfl

/-- Physical Wasm32 value type for an unboxed scalar type (`USize` is `.i32`). -/
def scalarValueType : ScalarType → ValueType
  | .uint8   => .i32
  | .uint16  => .i32
  | .uint32  => .i32
  | .uint64  => .i64
  | .usize   => .i32
  | .float32 => .f32
  | .float   => .f64

/-- Pure Wasm32 physical value type for every Final Impure LCNF type.
`void` occupies no physical Wasm lane (`none`); `USize` maps to `.i32`. -/
def pureWasm32ValueType : ImpureType → Option ValueType
  | .object | .tagged | .tobject | .erased => some .i32
  | .void                                  => none
  | .scalar st                             => some (scalarValueType st)

@[simp] theorem pureWasm32ValueType_object :
    pureWasm32ValueType .object = some .i32 := rfl
@[simp] theorem pureWasm32ValueType_tagged :
    pureWasm32ValueType .tagged = some .i32 := rfl
@[simp] theorem pureWasm32ValueType_tobject :
    pureWasm32ValueType .tobject = some .i32 := rfl
@[simp] theorem pureWasm32ValueType_erased :
    pureWasm32ValueType .erased = some .i32 := rfl
@[simp] theorem pureWasm32ValueType_void :
    pureWasm32ValueType .void = none := rfl
@[simp] theorem pureWasm32ValueType_uint8 :
    pureWasm32ValueType (.scalar .uint8) = some .i32 := rfl
@[simp] theorem pureWasm32ValueType_uint16 :
    pureWasm32ValueType (.scalar .uint16) = some .i32 := rfl
@[simp] theorem pureWasm32ValueType_uint32 :
    pureWasm32ValueType (.scalar .uint32) = some .i32 := rfl
@[simp] theorem pureWasm32ValueType_uint64 :
    pureWasm32ValueType (.scalar .uint64) = some .i64 := rfl
@[simp] theorem pureWasm32ValueType_usize :
    pureWasm32ValueType (.scalar .usize) = some .i32 := rfl
@[simp] theorem pureWasm32ValueType_float32 :
    pureWasm32ValueType (.scalar .float32) = some .f32 := rfl
@[simp] theorem pureWasm32ValueType_float :
    pureWasm32ValueType (.scalar .float) = some .f64 := rfl

theorem pureWasm32ValueType_of_refines {actual expected : ImpureType}
    (h : actual.refines expected = true) :
    pureWasm32ValueType actual = pureWasm32ValueType expected := by
  cases actual with
  | scalar a =>
    cases expected with
    | scalar b => cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
    | _ => cases a <;> exact absurd h (by decide)
  | _ =>
    cases expected with
    | scalar b => cases b <;> exact absurd h (by decide)
    | _ => first | rfl | exact absurd h (by decide)

theorem pureWasm32ValueType_eq_none_iff (ty : ImpureType) :
    pureWasm32ValueType ty = none ↔ ty = .void := by
  cases ty <;> simp [pureWasm32ValueType]

/-! ## 32-bit Machine Words and Tagged Immediate Encoding -/

def wordModulus : Nat := 2 ^ 32

def maxImmediatePayload : Nat := WordSize.bits32.maxTaggedPayload

theorem wordModulus_eq : wordModulus = 4294967296 := rfl

theorem maxImmediatePayload_eq : maxImmediatePayload = 2 ^ 31 - 1 := rfl

theorem maxImmediatePayload_eq_val : maxImmediatePayload = 2147483647 := rfl

/-- Mathematical model of one 32-bit Wasm word (`value < 2^32`). -/
structure Word32 where
  value : Nat
  isLt : value < wordModulus
  deriving Repr

@[ext] theorem Word32.ext {a b : Word32} (h : a.value = b.value) : a = b := by
  cases a
  cases b
  simp only [mk.injEq]
  exact h

instance : DecidableEq Word32 := fun a b =>
  if h : a.value = b.value then
    isTrue (Word32.ext h)
  else
    isFalse (fun eq => h (congrArg Word32.value eq))

instance : BEq Word32 where
  beq a b := a.value == b.value

instance : LawfulBEq Word32 where
  eq_of_beq h := Word32.ext (Nat.eq_of_beq_eq_true h)
  rfl := Nat.beq_refl _

def Word32.zero : Word32 := ⟨0, by decide⟩

instance : Inhabited Word32 := ⟨Word32.zero⟩

def Word32.ofNat? (value : Nat) : Option Word32 :=
  if h : value < wordModulus then some ⟨value, h⟩ else none

def Word32.ofNatMod (value : Nat) : Word32 :=
  ⟨value % wordModulus, Nat.mod_lt value (by decide)⟩

def Word32.ofUInt8 (value : UInt8) : Word32 :=
  ⟨value.toNat, by
    have h := value.toNat_lt
    unfold wordModulus
    omega⟩

def Word32.ofUInt16 (value : UInt16) : Word32 :=
  ⟨value.toNat, by
    have h := value.toNat_lt
    unfold wordModulus
    omega⟩

def Word32.ofUInt32 (value : UInt32) : Word32 :=
  ⟨value.toNat, by
    have h := value.toNat_lt
    simpa [wordModulus, UInt32.size] using h⟩

def Word32.toUInt32 (word : Word32) : UInt32 :=
  UInt32.ofNat word.value

def Word32.ofBitVec (value : BitVec 32) : Word32 :=
  ⟨value.toNat, by
    have h := value.isLt
    simpa [wordModulus] using h⟩

def Word32.toBitVec (word : Word32) : BitVec 32 :=
  BitVec.ofNat 32 word.value

@[simp] theorem Word32.zero_value : Word32.zero.value = 0 := rfl
@[simp] theorem Word32.ofNatMod_value (n : Nat) :
    (Word32.ofNatMod n).value = n % wordModulus := rfl
@[simp] theorem Word32.ofUInt8_value (v : UInt8) :
    (Word32.ofUInt8 v).value = v.toNat := rfl
@[simp] theorem Word32.ofUInt16_value (v : UInt16) :
    (Word32.ofUInt16 v).value = v.toNat := rfl
@[simp] theorem Word32.ofUInt32_value (v : UInt32) :
    (Word32.ofUInt32 v).value = v.toNat := rfl
@[simp] theorem Word32.ofBitVec_value (v : BitVec 32) :
    (Word32.ofBitVec v).value = v.toNat := rfl

theorem Word32.ofNat?_eq_some_iff (n : Nat) (w : Word32) :
    Word32.ofNat? n = some w ↔ w.value = n := by
  unfold Word32.ofNat?
  split
  · constructor
    · intro h
      cases h
      rfl
    · intro h
      congr 1
      exact Word32.ext h.symm
  · constructor
    · intro h; cases h
    · intro h
      have hLt : n < wordModulus := h ▸ w.isLt
      contradiction

@[simp] theorem Word32.ofUInt32_toUInt32 (word : Word32) :
    Word32.ofUInt32 word.toUInt32 = word := by
  apply Word32.ext
  have hLt : word.value < UInt32.size := by
    simpa [wordModulus, UInt32.size] using word.isLt
  simp [Word32.ofUInt32, Word32.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hLt]

@[simp] theorem Word32.toUInt32_ofUInt32 (value : UInt32) :
    (Word32.ofUInt32 value).toUInt32 = value := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [Word32.ofUInt32, Word32.toUInt32]

@[simp] theorem Word32.ofBitVec_toBitVec (word : Word32) :
    Word32.ofBitVec word.toBitVec = word := by
  apply Word32.ext
  have hLt : word.value < 2 ^ 32 := by
    simpa [wordModulus] using word.isLt
  simp [Word32.ofBitVec, Word32.toBitVec, Nat.mod_eq_of_lt hLt]

@[simp] theorem Word32.toBitVec_ofBitVec (value : BitVec 32) :
    (Word32.ofBitVec value).toBitVec = value := by
  apply BitVec.eq_of_toNat_eq
  simp [Word32.ofBitVec, Word32.toBitVec]

/-- Disjoint classification of every 32-bit object word in Pure Wasm32. -/
inductive ObjectWordClass where
  | sentinel
  | immediate
  | heap
  | invalid
  deriving Inhabited, BEq, DecidableEq, Repr

/-- Zero is reserved as the sentinel (erased / empty reuse token); all odd
words are 31-bit tagged immediates; nonzero 8-byte-aligned words are heap
object addresses; all other even words are invalid. -/
def Word32.classify (word : Word32) : ObjectWordClass :=
  if word.value = 0 then
    .sentinel
  else if word.value % 2 = 1 then
    .immediate
  else if word.value % target.heapAlignment = 0 then
    .heap
  else
    .invalid

@[simp] theorem Word32.classify_zero : Word32.zero.classify = .sentinel := rfl

theorem Word32.classify_sentinel_iff (word : Word32) :
    word.classify = .sentinel ↔ word = Word32.zero := by
  unfold Word32.classify
  split
  · rename_i h0
    exact ⟨fun _ => Word32.ext h0, fun _ => rfl⟩
  · rename_i h0
    have hNe : word ≠ Word32.zero := fun h => h0 (congrArg Word32.value h)
    split
    · exact Iff.intro (fun h => nomatch h) (fun h => absurd h hNe)
    · split
      · exact Iff.intro (fun h => nomatch h) (fun h => absurd h hNe)
      · exact Iff.intro (fun h => nomatch h) (fun h => absurd h hNe)

theorem Word32.classify_immediate_iff (word : Word32) :
    word.classify = .immediate ↔ word.value % 2 = 1 := by
  unfold Word32.classify
  split
  · rename_i h0
    constructor
    · intro h; cases h
    · intro hOdd; omega
  · split
    · rename_i _ hOdd
      exact ⟨fun _ => hOdd, fun _ => rfl⟩
    · rename_i _ hNotOdd
      split
      · constructor
        · intro h; cases h
        · intro hOdd; exact absurd hOdd hNotOdd
      · constructor
        · intro h; cases h
        · intro hOdd; exact absurd hOdd hNotOdd

theorem Word32.classify_heap_iff (word : Word32) :
    word.classify = .heap ↔ word.value ≠ 0 ∧ word.value % target.heapAlignment = 0 := by
  unfold Word32.classify
  split
  · rename_i h0
    constructor
    · intro h; cases h
    · intro ⟨hNe, _⟩; exact absurd h0 hNe
  · rename_i hNe
    split
    · rename_i hOdd
      constructor
      · intro h; cases h
      · intro ⟨_, hAlign⟩
        simp only [target_heapAlignment] at hAlign
        omega
    · split
      · rename_i _ hAlign
        exact ⟨fun _ => ⟨hNe, hAlign⟩, fun _ => rfl⟩
      · rename_i _ hNotAlign
        constructor
        · intro h; cases h
        · intro ⟨_, hAlign⟩; exact absurd hAlign hNotAlign

theorem Word32.heap_even {word : Word32} (h : word.classify = .heap) :
    word.value % 2 = 0 := by
  have ⟨_, hAlign⟩ := (Word32.classify_heap_iff word).mp h
  simp only [target_heapAlignment] at hAlign
  omega

/-- Encode a 31-bit natural payload `payload ≤ 2^31 - 1` into a tagged immediate word. -/
def Word32.encodeImmediate (payload : Nat) (fits : payload ≤ maxImmediatePayload) : Word32 :=
  ⟨payload * 2 + 1, by
    rw [maxImmediatePayload_eq] at fits
    unfold wordModulus
    omega⟩

def Word32.encodeImmediate? (payload : Nat) : Option Word32 :=
  if fits : payload ≤ maxImmediatePayload then
    some (Word32.encodeImmediate payload fits)
  else
    none

def Word32.decodeImmediate? (word : Word32) : Option Nat :=
  if word.classify = .immediate then some (word.value / 2) else none

@[simp] theorem Word32.encodeImmediate_value (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    (Word32.encodeImmediate payload fits).value = payload * 2 + 1 := rfl

@[simp] theorem Word32.classify_encodeImmediate (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    (Word32.encodeImmediate payload fits).classify = .immediate := by
  rw [Word32.classify_immediate_iff]
  simp only [Word32.encodeImmediate_value]
  omega

@[simp] theorem Word32.decodeImmediate?_encodeImmediate (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    (Word32.encodeImmediate payload fits).decodeImmediate? = some payload := by
  simp only [Word32.decodeImmediate?, Word32.classify_encodeImmediate, ↓reduceIte,
    Word32.encodeImmediate_value]
  congr 1
  omega

theorem Word32.encodeImmediate_decodeImmediate {word : Word32} {payload : Nat}
    (h : word.decodeImmediate? = some payload) :
    ∃ (fits : payload ≤ maxImmediatePayload), Word32.encodeImmediate payload fits = word := by
  unfold Word32.decodeImmediate? at h
  split at h
  · rename_i hImm
    injection h with hVal
    have hOdd : word.value % 2 = 1 := (Word32.classify_immediate_iff word).mp hImm
    have hLt := word.isLt
    have fits : payload ≤ maxImmediatePayload := by
      rw [maxImmediatePayload_eq]
      unfold wordModulus at hLt
      omega
    refine ⟨fits, Word32.ext ?_⟩
    simp only [Word32.encodeImmediate_value]
    omega
  · cases h

theorem Word32.encodeImmediate?_eq_some_iff (payload : Nat) (word : Word32) :
    Word32.encodeImmediate? payload = some word ↔
      payload ≤ maxImmediatePayload ∧ word.value = payload * 2 + 1 := by
  unfold Word32.encodeImmediate?
  split
  · rename_i fits
    constructor
    · intro h
      cases h
      exact ⟨fits, rfl⟩
    · intro ⟨_, hVal⟩
      congr 1
      exact Word32.ext hVal.symm
  · rename_i hNot
    constructor
    · intro h; cases h
    · intro ⟨fits, _⟩; exact absurd fits hNot

theorem Word32.encodeImmediate_injective {p₁ p₂ : Nat}
    {h₁ : p₁ ≤ maxImmediatePayload} {h₂ : p₂ ≤ maxImmediatePayload}
    (hEq : Word32.encodeImmediate p₁ h₁ = Word32.encodeImmediate p₂ h₂) :
    p₁ = p₂ := by
  have hVal := congrArg Word32.value hEq
  simp only [Word32.encodeImmediate_value] at hVal
  omega

theorem Word32.immediate_ne_zero (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    Word32.encodeImmediate payload fits ≠ Word32.zero := by
  intro hEq
  have hVal := congrArg Word32.value hEq
  simp only [Word32.encodeImmediate_value, Word32.zero_value] at hVal
  omega

theorem Word32.immediate_not_heap (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    (Word32.encodeImmediate payload fits).classify ≠ .heap := by
  simp

theorem Word32.decodeImmediate?_eq_none_of_heap {word : Word32}
    (h : word.classify = .heap) :
    word.decodeImmediate? = none := by
  simp [Word32.decodeImmediate?, h]

/-! ## Small Signed `Int` Immediate Encoding (`WordSize.bits32`) -/

/-- Encode a signed `Int` payload using `WordSize.bits32.encodeSmallIntPayload`. -/
def Word32.encodeSmallInt (value : Int) : Word32 :=
  Word32.encodeImmediate
    (WordSize.bits32.encodeSmallIntPayload value)
    (by
      have h := WordSize.encodeSmallIntPayload_le_maxTaggedPayload .bits32 value
      simpa [maxImmediatePayload] using h)

/-- Total checked encoder for small signed `Int` values in `[-2^30, 2^30 - 1]`. -/
def Word32.encodeSmallInt? (value : Int) : Option Word32 :=
  if WordSize.bits32.isSmallInt value then
    some (Word32.encodeSmallInt value)
  else
    none

/-- Decode an immediate tagged `Word32` as a signed small `Int` using
`WordSize.bits32.decodeSmallIntPayload`. -/
def Word32.decodeSmallInt? (word : Word32) : Option Int :=
  word.decodeImmediate?.map WordSize.bits32.decodeSmallIntPayload

@[simp] theorem Word32.classify_encodeSmallInt (value : Int) :
    (Word32.encodeSmallInt value).classify = .immediate :=
  Word32.classify_encodeImmediate _ _

theorem Word32.decodeSmallInt?_encodeSmallInt (value : Int)
    (hSmall : WordSize.bits32.isSmallInt value = true) :
    (Word32.encodeSmallInt value).decodeSmallInt? = some value := by
  simp only [Word32.decodeSmallInt?, Word32.encodeSmallInt,
    Word32.decodeImmediate?_encodeImmediate, Option.map_some]
  congr 1
  exact WordSize.decodeSmallIntPayload_encodeSmallIntPayload .bits32 value hSmall

theorem Word32.decodeSmallInt?_encodeSmallInt? (value : Int)
    (hSmall : WordSize.bits32.isSmallInt value = true) :
    (Word32.encodeSmallInt? value).bind Word32.decodeSmallInt? = some value := by
  simp [Word32.encodeSmallInt?, hSmall, Word32.decodeSmallInt?_encodeSmallInt]

theorem Word32.encodeSmallInt_decodeSmallInt {word : Word32} {value : Int}
    (hDec : word.decodeSmallInt? = some value) :
    WordSize.bits32.isSmallInt value = true ∧ Word32.encodeSmallInt value = word := by
  unfold Word32.decodeSmallInt? at hDec
  cases hImm : word.decodeImmediate? with
  | none => simp [hImm] at hDec
  | some payload =>
    simp only [hImm, Option.map_some, Option.some.injEq] at hDec
    have ⟨fits, hEnc⟩ := Word32.encodeImmediate_decodeImmediate hImm
    have hPayloadLt : payload < 2 ^ 31 := by
      rw [maxImmediatePayload_eq] at fits
      omega
    have hSmall : WordSize.bits32.isSmallInt value = true := by
      rw [← hDec]
      simp only [WordSize.isSmallInt, WordSize.smallIntMin, WordSize.smallIntMax,
        WordSize.decodeSmallIntPayload, Int.ofNat_eq_natCast]
      split <;> apply decide_eq_true <;> omega
    refine ⟨hSmall, ?_⟩
    rw [← hEnc]
    apply Word32.ext
    simp only [Word32.encodeSmallInt, Word32.encodeImmediate_value]
    have hPayloadEq : WordSize.bits32.encodeSmallIntPayload value = payload := by
      rw [← hDec]
      simp only [WordSize.encodeSmallIntPayload, WordSize.decodeSmallIntPayload,
        Int.ofNat_eq_natCast]
      split
      · rename_i hLow
        have hMod : (payload : Int) % (2 ^ 31 : Int) = (payload : Int) := by omega
        rw [hMod]
        omega
      · rename_i hHigh
        have hMod : ((payload : Int) - (2 ^ 31 : Int)) % (2 ^ 31 : Int) = (payload : Int) := by
          omega
        rw [hMod]
        omega
    rw [hPayloadEq]

/-! ## Alignment and `ScalarType.boxIsTagged .bits32` Layout Rules -/

def align8 (bytes : Nat) : Nat := ((bytes + 7) / 8) * 8

@[simp] theorem align8_mod (bytes : Nat) : align8 bytes % 8 = 0 := by
  simp [align8]

@[simp] theorem align8_mod_heapAlignment (bytes : Nat) :
    align8 bytes % target.heapAlignment = 0 :=
  align8_mod bytes

theorem align8_ge (bytes : Nat) : bytes ≤ align8 bytes := by
  unfold align8
  omega

theorem align8_le_add_seven (bytes : Nat) : align8 bytes ≤ bytes + 7 := by
  unfold align8
  omega

theorem align8_mono {a b : Nat} (h : a ≤ b) : align8 a ≤ align8 b := by
  unfold align8
  omega

/-- Pure Wasm32 boxing representation determined by `ScalarType.boxIsTagged .bits32`. -/
inductive ScalarBoxRepr where
  | immediateTagged
  | heapBoxed (payloadBytes : Nat)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Whether a scalar boxes to an immediate tagged word or a heap cell on Pure Wasm32. -/
def scalarBoxRepr (st : ScalarType) : ScalarBoxRepr :=
  if st.boxIsTagged .bits32 then
    .immediateTagged
  else
    .heapBoxed (st.byteWidth .bits32)

@[simp] theorem scalarBoxRepr_uint8 : scalarBoxRepr .uint8 = .immediateTagged := rfl
@[simp] theorem scalarBoxRepr_uint16 : scalarBoxRepr .uint16 = .immediateTagged := rfl
@[simp] theorem scalarBoxRepr_uint32 : scalarBoxRepr .uint32 = .heapBoxed 4 := rfl
@[simp] theorem scalarBoxRepr_uint64 : scalarBoxRepr .uint64 = .heapBoxed 8 := rfl
@[simp] theorem scalarBoxRepr_usize : scalarBoxRepr .usize = .heapBoxed 4 := rfl
@[simp] theorem scalarBoxRepr_float32 : scalarBoxRepr .float32 = .heapBoxed 4 := rfl
@[simp] theorem scalarBoxRepr_float : scalarBoxRepr .float = .heapBoxed 8 := rfl

theorem scalarBoxRepr_immediate_iff (st : ScalarType) :
    scalarBoxRepr st = .immediateTagged ↔ st.boxIsTagged .bits32 = true := by
  cases st <;> decide

theorem boxIsTagged_bits32_iff (st : ScalarType) :
    st.boxIsTagged .bits32 = true ↔ st = .uint8 ∨ st = .uint16 := by
  cases st <;> decide

theorem boxIsHeap_bits32_iff (st : ScalarType) :
    st.boxIsTagged .bits32 = false ↔
      st = .uint32 ∨ st = .uint64 ∨ st = .usize ∨ st = .float32 ∨ st = .float := by
  cases st <;> decide

/-- Immediate tagged encoding of `UInt8` on Pure Wasm32. -/
def Word32.encodeTaggedUInt8 (v : UInt8) : Word32 :=
  Word32.encodeImmediate v.toNat (by
    have h := v.toNat_lt
    rw [maxImmediatePayload_eq]
    omega)

def Word32.decodeTaggedUInt8? (word : Word32) : Option UInt8 :=
  match word.decodeImmediate? with
  | some p => if p < UInt8.size then some (UInt8.ofNat p) else none
  | none   => none

@[simp] theorem Word32.decodeTaggedUInt8?_encodeTaggedUInt8 (v : UInt8) :
    (Word32.encodeTaggedUInt8 v).decodeTaggedUInt8? = some v := by
  unfold Word32.decodeTaggedUInt8? Word32.encodeTaggedUInt8
  rw [Word32.decodeImmediate?_encodeImmediate]
  have hLt := v.toNat_lt
  simp only [hLt, ↓reduceIte]
  congr 1
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

/-- Immediate tagged encoding of `UInt16` on Pure Wasm32. -/
def Word32.encodeTaggedUInt16 (v : UInt16) : Word32 :=
  Word32.encodeImmediate v.toNat (by
    have h := v.toNat_lt
    rw [maxImmediatePayload_eq]
    omega)

def Word32.decodeTaggedUInt16? (word : Word32) : Option UInt16 :=
  match word.decodeImmediate? with
  | some p => if p < UInt16.size then some (UInt16.ofNat p) else none
  | none   => none

@[simp] theorem Word32.decodeTaggedUInt16?_encodeTaggedUInt16 (v : UInt16) :
    (Word32.encodeTaggedUInt16 v).decodeTaggedUInt16? = some v := by
  unfold Word32.decodeTaggedUInt16? Word32.encodeTaggedUInt16
  rw [Word32.decodeImmediate?_encodeImmediate]
  have hLt := v.toNat_lt
  simp only [hLt, ↓reduceIte]
  congr 1
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## Physical Runtime Object Header (32-Byte / 8-Word Wasm Runtime Layout)

The physical object header is private to the Wasm runtime and remains 32 bytes
(8 `i32` words) for the `bits32` migration, matching `Fir.Wasm.Concrete.Layout`
(`kind`, `flags`, `refCount`, `allocationBytes`, `aux0`..`aux3`). Keeping the
existing 32-byte header preserves the metadata slots required by arrays,
strings, closures, bignums, and constructors while adapting `Concrete`, `Emit`,
and `FirTalos` in place; shrinking the private runtime header is an orthogonal
future optimization. -/

/-- Exact byte size of the 8-word physical Wasm runtime object header matching
`Fir.Wasm.Concrete.headerBytes`:
- bytes `0..3`: `kind` (`ObjectKind.code`)
- bytes `4..7`: `flags` (`persistent = 1`, `live = 2`)
- bytes `8..11`: `refCount` (32-bit `m_rc`, with sticky-frozen encoded as `≥ 2^31`)
- bytes `12..15`: `allocationBytes` (aligned total allocation size including header)
- bytes `16..19`: `aux0` (constructor `tag`, boxed scalar kind, array marker, ...)
- bytes `20..23`: `aux1` (constructor `numObjs`, string/array length, ...)
- bytes `24..27`: `aux2` (constructor `numUSizes`, array capacity, ...)
- bytes `28..31`: `aux3` (constructor `scalarBytes`, ...) -/
def headerBytes : Nat := 32

def headerKindOffset : Nat := 0
def headerFlagsOffset : Nat := 4
def headerRefCountOffset : Nat := 8
def headerAllocationBytesOffset : Nat := 12
def headerAux0Offset : Nat := 16
def headerAux1Offset : Nat := 20
def headerAux2Offset : Nat := 24
def headerAux3Offset : Nat := 28

@[simp] theorem headerBytes_mod_heapAlignment :
    headerBytes % target.heapAlignment = 0 := rfl

@[simp] theorem headerBytes_mod_slotBytes :
    headerBytes % target.slotBytes = 0 := rfl

/-- Decoded 32-byte (8-word) physical runtime header matching
`Fir.Wasm.Concrete.Header`. -/
structure ObjectHeader where
  kind : Word32
  flags : Word32
  refCount : Word32
  allocationBytes : Word32
  aux0 : Word32 := Word32.zero
  aux1 : Word32 := Word32.zero
  aux2 : Word32 := Word32.zero
  aux3 : Word32 := Word32.zero
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Serialize a 32-byte physical runtime header into its 8 little-endian
`Word32` words in exact `Fir.Wasm.Concrete.Header.words` order. -/
def ObjectHeader.words (header : ObjectHeader) : List Word32 :=
  [header.kind, header.flags, header.refCount, header.allocationBytes,
    header.aux0, header.aux1, header.aux2, header.aux3]

/-- Deserialize 8 `Word32` words into an `ObjectHeader`. -/
def ObjectHeader.ofWords? : List Word32 → Option ObjectHeader
  | [kind, flags, refCount, allocationBytes, aux0, aux1, aux2, aux3] =>
    some { kind, flags, refCount, allocationBytes, aux0, aux1, aux2, aux3 }
  | _ => none

@[simp] theorem ObjectHeader.words_length (header : ObjectHeader) :
    header.words.length = 8 := rfl

@[simp] theorem ObjectHeader.words_byteWidth (header : ObjectHeader) :
    header.words.length * target.slotBytes = headerBytes := rfl

@[simp] theorem ObjectHeader.ofWords?_words (header : ObjectHeader) :
    ObjectHeader.ofWords? header.words = some header := by
  cases header
  rfl

theorem ObjectHeader.words_ofWords? {ws : List Word32} {header : ObjectHeader}
    (h : ObjectHeader.ofWords? ws = some header) :
    header.words = ws := by
  match ws with
  | [kind, flags, refCount, allocationBytes, aux0, aux1, aux2, aux3] =>
    simp only [ObjectHeader.ofWords?, Option.some.injEq] at h
    subst h
    rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [ObjectHeader.ofWords?] at h

/-- Aligned allocation size of a heap-boxed scalar object. -/
def boxedAllocationBytes (st : ScalarType) : Nat :=
  align8 (headerBytes + st.byteWidth .bits32)

@[simp] theorem boxedAllocationBytes_mod_heapAlignment (st : ScalarType) :
    boxedAllocationBytes st % target.heapAlignment = 0 :=
  align8_mod _

theorem boxedAllocationBytes_ge (st : ScalarType) :
    headerBytes + st.byteWidth .bits32 ≤ boxedAllocationBytes st :=
  align8_ge _

/-! ## Byte Ranges and Constructor Layout Math -/

/-- Half-open byte interval `[start, start + len)`. -/
structure ByteRange where
  start : Nat
  len : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def ByteRange.stop (r : ByteRange) : Nat := r.start + r.len

def ByteRange.contains (r : ByteRange) (addr : Nat) : Prop :=
  r.start ≤ addr ∧ addr < r.stop

def ByteRange.disjoint (r₁ r₂ : ByteRange) : Prop :=
  r₁.stop ≤ r₂.start ∨ r₂.stop ≤ r₁.start

def ByteRange.within (r outer : ByteRange) : Prop :=
  outer.start ≤ r.start ∧ r.stop ≤ outer.stop

theorem ByteRange.disjoint_symm {r₁ r₂ : ByteRange} (h : r₁.disjoint r₂) :
    r₂.disjoint r₁ :=
  h.symm

theorem ByteRange.not_contains_both_of_disjoint {r₁ r₂ : ByteRange}
    (h : r₁.disjoint r₂) (addr : Nat) :
    ¬ (r₁.contains addr ∧ r₂.contains addr) := by
  intro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
  rcases h with h12 | h21 <;> omega

theorem ByteRange.disjoint_of_within {a b outerA outerB : ByteRange}
    (ha : a.within outerA) (hb : b.within outerB) (hDisj : outerA.disjoint outerB) :
    a.disjoint b := by
  rcases ha with ⟨ha1, ha2⟩
  rcases hb with ⟨hb1, hb2⟩
  rcases hDisj with hAB | hBA
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Pure Wasm32 constructor layout descriptor. All field offsets and allocation
sizes are derived directly from `(tag, numObjs, numUSizes, scalarBytes)` with
4-byte object and `USize` slots and zero pointer-slot padding. -/
structure ConstructorLayout where
  tag : Nat
  numObjs : Nat
  numUSizes : Nat
  scalarBytes : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def ConstructorLayout.ofInfo (info : LCNF.CtorInfo) : ConstructorLayout where
  tag := info.cidx
  numObjs := info.size
  numUSizes := info.usize
  scalarBytes := info.ssize

def ConstructorLayout.isNullary (layout : ConstructorLayout) : Bool :=
  layout.numObjs == 0 && layout.numUSizes == 0 && layout.scalarBytes == 0

def ConstructorLayout.objectFieldsOffset (_layout : ConstructorLayout) : Nat :=
  headerBytes

def ConstructorLayout.usizeFieldsOffset (layout : ConstructorLayout) : Nat :=
  headerBytes + target.slotBytes * layout.numObjs

def ConstructorLayout.scalarAreaOffset (layout : ConstructorLayout) : Nat :=
  headerBytes + target.slotBytes * (layout.numObjs + layout.numUSizes)

def ConstructorLayout.unalignedBytes (layout : ConstructorLayout) : Nat :=
  layout.scalarAreaOffset + layout.scalarBytes

def ConstructorLayout.allocationBytes (layout : ConstructorLayout) : Nat :=
  align8 layout.unalignedBytes

def ConstructorLayout.objectFieldOffset (_layout : ConstructorLayout) (objIdx : Nat) : Nat :=
  headerBytes + target.slotBytes * objIdx

def ConstructorLayout.objectFieldOffset? (layout : ConstructorLayout) (objIdx : Nat) :
    Option Nat :=
  if objIdx < layout.numObjs then some (layout.objectFieldOffset objIdx) else none

def ConstructorLayout.usizeFieldOffset (layout : ConstructorLayout) (usizeIdx : Nat) : Nat :=
  headerBytes + target.slotBytes * (layout.numObjs + usizeIdx)

def ConstructorLayout.usizeFieldOffset? (layout : ConstructorLayout) (usizeIdx : Nat) :
    Option Nat :=
  if usizeIdx < layout.numUSizes then some (layout.usizeFieldOffset usizeIdx) else none

/-- LCNF `uproj`/`uset` uses `slotIdx = numObjs + usizeIdx`. -/
def ConstructorLayout.usizeSlotOffset? (layout : ConstructorLayout) (slotIdx : Nat) :
    Option Nat :=
  if layout.numObjs ≤ slotIdx ∧ slotIdx - layout.numObjs < layout.numUSizes then
    some (headerBytes + target.slotBytes * slotIdx)
  else
    none

def ConstructorLayout.scalarFieldOffset (layout : ConstructorLayout) (byteOffset : Nat) : Nat :=
  headerBytes + target.slotBytes * (layout.numObjs + layout.numUSizes) + byteOffset

/-- Checked LCNF `sproj`/`sset` byte offset: verifies `slotIdx = numObjs + numUSizes`,
`ty ≠ .usize`, and `byteOffset + ty.byteWidth .bits32 ≤ scalarBytes`. -/
def ConstructorLayout.scalarFieldOffset? (layout : ConstructorLayout)
    (slotIdx byteOffset : Nat) (ty : ScalarType) : Option Nat :=
  if slotIdx = layout.numObjs + layout.numUSizes ∧
     ty ≠ .usize ∧
     byteOffset + ty.byteWidth .bits32 ≤ layout.scalarBytes then
    some (headerBytes + target.slotBytes * slotIdx + byteOffset)
  else
    none

@[simp] theorem ConstructorLayout.objectFieldOffset_eq (layout : ConstructorLayout)
    (objIdx : Nat) :
    layout.objectFieldOffset objIdx = headerBytes + 4 * objIdx := rfl

@[simp] theorem ConstructorLayout.usizeFieldOffset_eq (layout : ConstructorLayout)
    (usizeIdx : Nat) :
    layout.usizeFieldOffset usizeIdx = headerBytes + 4 * (layout.numObjs + usizeIdx) := rfl

@[simp] theorem ConstructorLayout.scalarFieldOffset_eq (layout : ConstructorLayout)
    (byteOffset : Nat) :
    layout.scalarFieldOffset byteOffset =
      headerBytes + 4 * (layout.numObjs + layout.numUSizes) + byteOffset := rfl

theorem ConstructorLayout.usizeSlotOffset?_eq_usizeFieldOffset?
    (layout : ConstructorLayout) (usizeIdx : Nat) :
    layout.usizeSlotOffset? (layout.numObjs + usizeIdx) =
      layout.usizeFieldOffset? usizeIdx := by
  unfold ConstructorLayout.usizeSlotOffset? ConstructorLayout.usizeFieldOffset?
    ConstructorLayout.usizeFieldOffset
  have hGe : layout.numObjs ≤ layout.numObjs + usizeIdx := Nat.le_add_right _ _
  have hSub : layout.numObjs + usizeIdx - layout.numObjs = usizeIdx := Nat.add_sub_cancel_left _ _
  simp [hGe, hSub]

theorem ConstructorLayout.scalarFieldOffset?_eq_some_iff (layout : ConstructorLayout)
    (slotIdx byteOffset : Nat) (ty : ScalarType) (off : Nat) :
    layout.scalarFieldOffset? slotIdx byteOffset ty = some off ↔
      slotIdx = layout.numObjs + layout.numUSizes ∧
      ty ≠ .usize ∧
      byteOffset + ty.byteWidth .bits32 ≤ layout.scalarBytes ∧
      off = layout.scalarFieldOffset byteOffset := by
  unfold ConstructorLayout.scalarFieldOffset? ConstructorLayout.scalarFieldOffset
  split
  · rename_i h
    rcases h with ⟨hSlot, hTy, hBound⟩
    subst hSlot
    simp [hTy, hBound, eq_comm]
  · rename_i hNot
    constructor
    · intro h; cases h
    · rintro ⟨hSlot, hTy, hBound, _⟩
      exact absurd ⟨hSlot, hTy, hBound⟩ hNot

@[simp] theorem ConstructorLayout.allocationBytes_mod_heapAlignment
    (layout : ConstructorLayout) :
    layout.allocationBytes % target.heapAlignment = 0 :=
  align8_mod _

theorem ConstructorLayout.unalignedBytes_le_allocationBytes
    (layout : ConstructorLayout) :
    layout.unalignedBytes ≤ layout.allocationBytes :=
  align8_ge _

@[simp] theorem ConstructorLayout.objectFieldOffset_mod_slotBytes
    (layout : ConstructorLayout) (objIdx : Nat) :
    layout.objectFieldOffset objIdx % target.slotBytes = 0 := by
  simp only [ConstructorLayout.objectFieldOffset, headerBytes, target_slotBytes]
  omega

@[simp] theorem ConstructorLayout.usizeFieldOffset_mod_slotBytes
    (layout : ConstructorLayout) (usizeIdx : Nat) :
    layout.usizeFieldOffset usizeIdx % target.slotBytes = 0 := by
  simp only [ConstructorLayout.usizeFieldOffset, headerBytes, target_slotBytes]
  omega

/-! ## Disjointness and Containment Theorems -/

def ConstructorLayout.headerRange (_layout : ConstructorLayout) : ByteRange :=
  ⟨0, headerBytes⟩

def ConstructorLayout.objectRegion (layout : ConstructorLayout) : ByteRange :=
  ⟨layout.objectFieldsOffset, target.slotBytes * layout.numObjs⟩

def ConstructorLayout.usizeRegion (layout : ConstructorLayout) : ByteRange :=
  ⟨layout.usizeFieldsOffset, target.slotBytes * layout.numUSizes⟩

def ConstructorLayout.scalarRegion (layout : ConstructorLayout) : ByteRange :=
  ⟨layout.scalarAreaOffset, layout.scalarBytes⟩

def ConstructorLayout.allocationRange (layout : ConstructorLayout) : ByteRange :=
  ⟨0, layout.allocationBytes⟩

def ConstructorLayout.objectFieldRange (layout : ConstructorLayout) (objIdx : Nat) : ByteRange :=
  ⟨layout.objectFieldOffset objIdx, target.slotBytes⟩

def ConstructorLayout.usizeFieldRange (layout : ConstructorLayout) (usizeIdx : Nat) : ByteRange :=
  ⟨layout.usizeFieldOffset usizeIdx, target.slotBytes⟩

def ConstructorLayout.scalarFieldRange (layout : ConstructorLayout)
    (byteOffset : Nat) (ty : ScalarType) : ByteRange :=
  ⟨layout.scalarFieldOffset byteOffset, ty.byteWidth .bits32⟩

def ConstructorLayout.scalarByteRange (layout : ConstructorLayout) (byteOffset : Nat) : ByteRange :=
  ⟨layout.scalarFieldOffset byteOffset, 1⟩

theorem ConstructorLayout.header_disjoint_objectRegion (layout : ConstructorLayout) :
    layout.headerRange.disjoint layout.objectRegion := by
  exact Or.inl (by simp [headerRange, objectRegion, objectFieldsOffset, ByteRange.stop])

theorem ConstructorLayout.header_disjoint_usizeRegion (layout : ConstructorLayout) :
    layout.headerRange.disjoint layout.usizeRegion := by
  exact Or.inl (by
    simp [headerRange, usizeRegion, usizeFieldsOffset, ByteRange.stop, headerBytes, target])

theorem ConstructorLayout.header_disjoint_scalarRegion (layout : ConstructorLayout) :
    layout.headerRange.disjoint layout.scalarRegion := by
  exact Or.inl (by
    simp [headerRange, scalarRegion, scalarAreaOffset, ByteRange.stop, headerBytes, target])

theorem ConstructorLayout.objectRegion_disjoint_usizeRegion (layout : ConstructorLayout) :
    layout.objectRegion.disjoint layout.usizeRegion := by
  exact Or.inl (by
    simp [objectRegion, usizeRegion, objectFieldsOffset, usizeFieldsOffset, ByteRange.stop])

theorem ConstructorLayout.objectRegion_disjoint_scalarRegion (layout : ConstructorLayout) :
    layout.objectRegion.disjoint layout.scalarRegion := by
  exact Or.inl (by
    simp only [objectRegion, scalarRegion, objectFieldsOffset, scalarAreaOffset, ByteRange.stop,
      target_slotBytes]
    omega)

theorem ConstructorLayout.usizeRegion_disjoint_scalarRegion (layout : ConstructorLayout) :
    layout.usizeRegion.disjoint layout.scalarRegion := by
  exact Or.inl (by
    simp only [usizeRegion, scalarRegion, usizeFieldsOffset, scalarAreaOffset, ByteRange.stop,
      target_slotBytes]
    omega)

theorem ConstructorLayout.objectFieldRange_within_objectRegion (layout : ConstructorLayout)
    {objIdx : Nat} (h : objIdx < layout.numObjs) :
    (layout.objectFieldRange objIdx).within layout.objectRegion := by
  simp only [ByteRange.within, ByteRange.stop, objectFieldRange, objectRegion,
    objectFieldOffset, objectFieldsOffset, target_slotBytes]
  omega

theorem ConstructorLayout.usizeFieldRange_within_usizeRegion (layout : ConstructorLayout)
    {usizeIdx : Nat} (h : usizeIdx < layout.numUSizes) :
    (layout.usizeFieldRange usizeIdx).within layout.usizeRegion := by
  simp only [ByteRange.within, ByteRange.stop, usizeFieldRange, usizeRegion,
    usizeFieldOffset, usizeFieldsOffset, target_slotBytes]
  omega

theorem ConstructorLayout.scalarFieldRange_within_scalarRegion (layout : ConstructorLayout)
    {byteOffset : Nat} {ty : ScalarType}
    (h : byteOffset + ty.byteWidth .bits32 ≤ layout.scalarBytes) :
    (layout.scalarFieldRange byteOffset ty).within layout.scalarRegion := by
  simp only [ByteRange.within, ByteRange.stop, scalarFieldRange, scalarRegion,
    scalarFieldOffset, scalarAreaOffset, target_slotBytes]
  omega

theorem ConstructorLayout.scalarByteRange_within_scalarRegion (layout : ConstructorLayout)
    {byteOffset : Nat} (h : byteOffset < layout.scalarBytes) :
    (layout.scalarByteRange byteOffset).within layout.scalarRegion := by
  simp only [ByteRange.within, ByteRange.stop, scalarByteRange, scalarRegion,
    scalarFieldOffset, scalarAreaOffset, target_slotBytes]
  omega

theorem ConstructorLayout.objectField_disjoint_objectField (layout : ConstructorLayout)
    {i j : Nat} (hNe : i ≠ j) :
    (layout.objectFieldRange i).disjoint (layout.objectFieldRange j) := by
  simp only [ByteRange.disjoint, ByteRange.stop, objectFieldRange, objectFieldOffset,
    target_slotBytes]
  omega

theorem ConstructorLayout.usizeField_disjoint_usizeField (layout : ConstructorLayout)
    {i j : Nat} (hNe : i ≠ j) :
    (layout.usizeFieldRange i).disjoint (layout.usizeFieldRange j) := by
  simp only [ByteRange.disjoint, ByteRange.stop, usizeFieldRange, usizeFieldOffset,
    target_slotBytes]
  omega

theorem ConstructorLayout.scalarByte_disjoint_scalarByte (layout : ConstructorLayout)
    {b₁ b₂ : Nat} (hNe : b₁ ≠ b₂) :
    (layout.scalarByteRange b₁).disjoint (layout.scalarByteRange b₂) := by
  simp only [ByteRange.disjoint, ByteRange.stop, scalarByteRange, scalarFieldOffset]
  omega

theorem ConstructorLayout.objectField_disjoint_header (layout : ConstructorLayout)
    {objIdx : Nat} (h : objIdx < layout.numObjs) :
    (layout.objectFieldRange objIdx).disjoint layout.headerRange :=
  (ByteRange.disjoint_of_within
    (layout.objectFieldRange_within_objectRegion h)
    ⟨Nat.le_refl _, Nat.le_refl _⟩
    layout.header_disjoint_objectRegion.symm)

theorem ConstructorLayout.usizeField_disjoint_header (layout : ConstructorLayout)
    {usizeIdx : Nat} (h : usizeIdx < layout.numUSizes) :
    (layout.usizeFieldRange usizeIdx).disjoint layout.headerRange :=
  (ByteRange.disjoint_of_within
    (layout.usizeFieldRange_within_usizeRegion h)
    ⟨Nat.le_refl _, Nat.le_refl _⟩
    layout.header_disjoint_usizeRegion.symm)

theorem ConstructorLayout.scalarField_disjoint_header (layout : ConstructorLayout)
    {byteOffset : Nat} {ty : ScalarType}
    (h : byteOffset + ty.byteWidth .bits32 ≤ layout.scalarBytes) :
    (layout.scalarFieldRange byteOffset ty).disjoint layout.headerRange :=
  (ByteRange.disjoint_of_within
    (layout.scalarFieldRange_within_scalarRegion h)
    ⟨Nat.le_refl _, Nat.le_refl _⟩
    layout.header_disjoint_scalarRegion.symm)

theorem ConstructorLayout.objectField_disjoint_usizeField (layout : ConstructorLayout)
    {objIdx usizeIdx : Nat} (hObj : objIdx < layout.numObjs) (hUsize : usizeIdx < layout.numUSizes) :
    (layout.objectFieldRange objIdx).disjoint (layout.usizeFieldRange usizeIdx) :=
  ByteRange.disjoint_of_within
    (layout.objectFieldRange_within_objectRegion hObj)
    (layout.usizeFieldRange_within_usizeRegion hUsize)
    layout.objectRegion_disjoint_usizeRegion

theorem ConstructorLayout.objectField_disjoint_scalarField (layout : ConstructorLayout)
    {objIdx byteOffset : Nat} {ty : ScalarType}
    (hObj : objIdx < layout.numObjs)
    (hScalar : byteOffset + ty.byteWidth .bits32 ≤ layout.scalarBytes) :
    (layout.objectFieldRange objIdx).disjoint (layout.scalarFieldRange byteOffset ty) :=
  ByteRange.disjoint_of_within
    (layout.objectFieldRange_within_objectRegion hObj)
    (layout.scalarFieldRange_within_scalarRegion hScalar)
    layout.objectRegion_disjoint_scalarRegion

theorem ConstructorLayout.usizeField_disjoint_scalarField (layout : ConstructorLayout)
    {usizeIdx byteOffset : Nat} {ty : ScalarType}
    (hUsize : usizeIdx < layout.numUSizes)
    (hScalar : byteOffset + ty.byteWidth .bits32 ≤ layout.scalarBytes) :
    (layout.usizeFieldRange usizeIdx).disjoint (layout.scalarFieldRange byteOffset ty) :=
  ByteRange.disjoint_of_within
    (layout.usizeFieldRange_within_usizeRegion hUsize)
    (layout.scalarFieldRange_within_scalarRegion hScalar)
    layout.usizeRegion_disjoint_scalarRegion

theorem ConstructorLayout.headerRange_within_allocation (layout : ConstructorLayout) :
    layout.headerRange.within layout.allocationRange := by
  have hAlign := layout.unalignedBytes_le_allocationBytes
  simp only [ByteRange.within, ByteRange.stop, headerRange, allocationRange]
  unfold unalignedBytes scalarAreaOffset at hAlign
  omega

theorem ConstructorLayout.objectFieldRange_within_allocation (layout : ConstructorLayout)
    {objIdx : Nat} (hObj : objIdx < layout.numObjs) :
    (layout.objectFieldRange objIdx).within layout.allocationRange := by
  have hAlign := layout.unalignedBytes_le_allocationBytes
  simp only [ByteRange.within, ByteRange.stop, objectFieldRange, allocationRange,
    objectFieldOffset, target_slotBytes]
  unfold unalignedBytes scalarAreaOffset at hAlign
  simp only [target_slotBytes] at hAlign
  omega

theorem ConstructorLayout.usizeFieldRange_within_allocation (layout : ConstructorLayout)
    {usizeIdx : Nat} (hUsize : usizeIdx < layout.numUSizes) :
    (layout.usizeFieldRange usizeIdx).within layout.allocationRange := by
  have hAlign := layout.unalignedBytes_le_allocationBytes
  simp only [ByteRange.within, ByteRange.stop, usizeFieldRange, allocationRange,
    usizeFieldOffset, target_slotBytes]
  unfold unalignedBytes scalarAreaOffset at hAlign
  simp only [target_slotBytes] at hAlign
  omega

theorem ConstructorLayout.scalarFieldRange_within_allocation (layout : ConstructorLayout)
    {byteOffset : Nat} {ty : ScalarType}
    (hScalar : byteOffset + ty.byteWidth .bits32 ≤ layout.scalarBytes) :
    (layout.scalarFieldRange byteOffset ty).within layout.allocationRange := by
  have hAlign := layout.unalignedBytes_le_allocationBytes
  simp only [ByteRange.within, ByteRange.stop, scalarFieldRange, allocationRange,
    scalarFieldOffset, target_slotBytes]
  unfold unalignedBytes scalarAreaOffset at hAlign
  simp only [target_slotBytes] at hAlign
  omega

/-! ## `ObjectLayoutLimits.leanC` Bounds -/

/-- Heap constructor layout bounds relative to an `ObjectLayoutLimits` profile. -/
def ConstructorLayout.withinLimits (limits : ObjectLayoutLimits)
    (layout : ConstructorLayout) : Prop :=
  layout.tag ≤ limits.maxHeapCtorTag ∧
  layout.numObjs ≤ limits.maxObjectFields ∧
  target.slotBytes * layout.numUSizes + layout.scalarBytes ≤ limits.maxScalarAreaBytes

/-- Pure Wasm32 heap constructor bounds matching `ObjectLayoutLimits.leanC`:
`tag ≤ 243`, `numObjs ≤ 255`, `4 * numUSizes + scalarBytes ≤ 1023`. -/
def ConstructorLayout.withinLeanCLimits (layout : ConstructorLayout) : Prop :=
  layout.withinLimits ObjectLayoutLimits.leanC

def ConstructorLayout.checkWithinLeanCLimits (layout : ConstructorLayout) : Bool :=
  decide (layout.tag ≤ ObjectLayoutLimits.leanC.maxHeapCtorTag) &&
  decide (layout.numObjs ≤ ObjectLayoutLimits.leanC.maxObjectFields) &&
  decide (target.slotBytes * layout.numUSizes + layout.scalarBytes ≤
    ObjectLayoutLimits.leanC.maxScalarAreaBytes)

theorem ConstructorLayout.checkWithinLeanCLimits_iff (layout : ConstructorLayout) :
    layout.checkWithinLeanCLimits = true ↔ layout.withinLeanCLimits := by
  simp only [checkWithinLeanCLimits, withinLeanCLimits, withinLimits,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem ConstructorLayout.withinLeanCLimits_iff (layout : ConstructorLayout) :
    layout.withinLeanCLimits ↔
      layout.tag ≤ 243 ∧ layout.numObjs ≤ 255 ∧ 4 * layout.numUSizes + layout.scalarBytes ≤ 1023 := by
  rfl

theorem ConstructorLayout.withinLeanCLimits_unalignedBytes_le {layout : ConstructorLayout}
    (h : layout.withinLeanCLimits) :
    layout.unalignedBytes ≤ 2075 := by
  have ⟨_, hObjs, hScalar⟩ := (layout.withinLeanCLimits_iff).mp h
  unfold unalignedBytes scalarAreaOffset
  simp only [headerBytes, target_slotBytes]
  omega

theorem ConstructorLayout.withinLeanCLimits_allocationBytes_le {layout : ConstructorLayout}
    (h : layout.withinLeanCLimits) :
    layout.allocationBytes ≤ 2080 := by
  have hUnaligned := layout.withinLeanCLimits_unalignedBytes_le h
  unfold allocationBytes align8
  omega

theorem ConstructorLayout.withinLeanCLimits_allocationBytes_fits_uint16
    {layout : ConstructorLayout} (h : layout.withinLeanCLimits) :
    layout.allocationBytes < UInt16.size := by
  have hLe := layout.withinLeanCLimits_allocationBytes_le h
  simp only [UInt16.size]
  omega

theorem ConstructorLayout.withinLeanCLimits_tag_fits_uint8
    {layout : ConstructorLayout} (h : layout.withinLeanCLimits) :
    layout.tag < UInt8.size := by
  have ⟨hTag, _, _⟩ := (layout.withinLeanCLimits_iff).mp h
  simp only [UInt8.size]
  omega

theorem ConstructorLayout.withinLeanCLimits_numObjs_fits_uint8
    {layout : ConstructorLayout} (h : layout.withinLeanCLimits) :
    layout.numObjs < UInt8.size := by
  have ⟨_, hObjs, _⟩ := (layout.withinLeanCLimits_iff).mp h
  simp only [UInt8.size]
  omega

theorem ConstructorLayout.withinLeanCLimits_numUSizes_le
    {layout : ConstructorLayout} (h : layout.withinLeanCLimits) :
    layout.numUSizes ≤ 255 := by
  have ⟨_, _, hScalar⟩ := (layout.withinLeanCLimits_iff).mp h
  omega

theorem ConstructorLayout.withinLeanCLimits_scalarBytes_le
    {layout : ConstructorLayout} (h : layout.withinLeanCLimits) :
    layout.scalarBytes ≤ 1023 := by
  have ⟨_, _, hScalar⟩ := (layout.withinLeanCLimits_iff).mp h
  omega

/-- Construct the canonical 32-byte physical `ObjectHeader` for a heap
constructor (`kind = 1`, `aux0 = tag`, `aux1 = numObjs`, `aux2 = numUSizes`,
`aux3 = scalarBytes`), matching `Fir.Wasm.Concrete.Header`. -/
def ConstructorLayout.toHeader (layout : ConstructorLayout)
    (flags rcWord : Word32) : ObjectHeader where
  kind := ⟨1, by decide⟩
  flags := flags
  refCount := rcWord
  allocationBytes := Word32.ofNatMod layout.allocationBytes
  aux0 := Word32.ofNatMod layout.tag
  aux1 := Word32.ofNatMod layout.numObjs
  aux2 := Word32.ofNatMod layout.numUSizes
  aux3 := Word32.ofNatMod layout.scalarBytes

theorem ConstructorLayout.toHeader_exact {layout : ConstructorLayout}
    (h : layout.withinLeanCLimits) (flags rcWord : Word32) :
    let hdr := layout.toHeader flags rcWord
    hdr.allocationBytes.value = layout.allocationBytes ∧
    hdr.aux0.value = layout.tag ∧
    hdr.aux1.value = layout.numObjs ∧
    hdr.aux2.value = layout.numUSizes ∧
    hdr.aux3.value = layout.scalarBytes := by
  have hAlloc := layout.withinLeanCLimits_allocationBytes_le h
  have ⟨hTag, hObjs, _⟩ := (layout.withinLeanCLimits_iff).mp h
  have hUsize := layout.withinLeanCLimits_numUSizes_le h
  have hScalar := layout.withinLeanCLimits_scalarBytes_le h
  simp only [toHeader, Word32.ofNatMod_value]
  refine ⟨Nat.mod_eq_of_lt ?_, Nat.mod_eq_of_lt ?_, Nat.mod_eq_of_lt ?_,
    Nat.mod_eq_of_lt ?_, Nat.mod_eq_of_lt ?_⟩ <;>
    (unfold wordModulus; omega)

/-- Nullary constructor immediate tag bound (`tag ≤ 2^31 - 1`), distinct from
the heap constructor tag bound (`tag ≤ 243`). -/
def ConstructorLayout.nullaryFitsImmediate (layout : ConstructorLayout) : Prop :=
  layout.tag ≤ maxImmediatePayload

end Fir.Wasm.Bits32
