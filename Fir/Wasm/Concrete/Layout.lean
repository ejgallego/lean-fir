import Fir.Wasm.ABI
import Fir.LeanIR.Runtime
import Fir.Wasm.Bits32.StickyRC

namespace Fir.Wasm.Concrete

open Lean.Compiler

/-!
# W6 concrete Wasm32 data model

Object words, linear-memory addresses and `USize` use `i32`. The constructor
layout places packed scalars after four-byte object and `USize` slots.
The byte offset of a scalar relative to the allocation base is

`headerBytes + semanticSlotBytes * slotIndex + byteOffset`.

The low bit of an object word distinguishes immediate values from heap
addresses. A tagged word has a 31-bit payload. Larger natural numbers
use heap objects with 64-bit limbs. Individual slots can start four
bytes apart even though whole allocations are eight-byte aligned.
-/

/-- Frozen concrete target configuration for W6. -/
structure TargetConfig where
  name : String
  pointerLane : ValueType
  pointerBits : Nat
  usizeLane : ValueType
  usizeBits : Nat
  semanticSlotBytes : Nat
  heapAlignment : Nat
  deriving Inhabited, BEq, Repr

def target : TargetConfig := {
  name := "wasm32-lean32"
  pointerLane := .i32
  pointerBits := 32
  usizeLane := .i32
  usizeBits := 32
  semanticSlotBytes := 4
  heapAlignment := 8 }

@[simp] theorem target_pointer_lane : target.pointerLane = .i32 := rfl

@[simp] theorem target_usize_lane : target.usizeLane = .i32 := rfl

@[simp] theorem target_usize_agrees_with_semantic_abi :
    target.usizeLane = AbiKind.usize.valueType := rfl

@[simp] theorem target_slot_covers_pointer :
    target.pointerBits / 8 ≤ target.semanticSlotBytes := by decide

@[simp] theorem target_slot_covers_usize :
    target.usizeBits / 8 = target.semanticSlotBytes := rfl

/-- Physical byte width of one constructor object or `USize` field and
one generic Array element. Number limbs, boxes and closure captures have
their own widths. -/
def objectSlotBytes : Nat := target.semanticSlotBytes

/-- Physical byte width of one 64-bit natural/integer limb (`8` bytes).
Independent of target object-slot width. -/
def naturalLimbBytes : Nat := 8

/-- Physical byte width of one canonical boxed-scalar payload slot (`8` bytes),
covering 64-bit `UInt64` and `Float` payloads as well as zero-padded
32-bit `UInt32`, `USize` and `Float32` payloads. -/
def boxedPayloadBytes : Nat := 8

/-- Physical byte width of one fixed-stride closure capture slot (`8` bytes),
wide enough for every `AbiKind` via `concreteBytes_le_captureSlot`. -/
def captureSlotBytes : Nat := 8

@[simp] theorem objectSlotBytes_eq : objectSlotBytes = 4 := rfl

@[simp] theorem naturalLimbBytes_eq : naturalLimbBytes = 8 := rfl

@[simp] theorem boxedPayloadBytes_eq : boxedPayloadBytes = 8 := rfl

@[simp] theorem captureSlotBytes_eq : captureSlotBytes = 8 := rfl

def wordModulus : Nat := 4294967296

def maxImmediatePayload : Nat := 2147483647

/-- Bytes that a string or byte array of `n` bytes asks for. Such an object has
at most `maxImmediatePayload` bytes, so that its size is an immediate number. A
longer one asks for the whole address space. No heap can hold it, so the
allocator reports that memory is exhausted. -/
def containerExtent (n : Nat) : Nat :=
  if n ≤ maxImmediatePayload then n else max n wordModulus

theorem containerExtent_eq {n : Nat} (small : n ≤ maxImmediatePayload) : containerExtent n = n :=
  if_pos small

theorem containerExtent_small {n : Nat} (fits : containerExtent n < wordModulus) :
    n ≤ maxImmediatePayload := by
  unfold containerExtent at fits
  split at fits
  · assumption
  · omega

theorem le_containerExtent (n : Nat) : n ≤ containerExtent n := by
  unfold containerExtent; split <;> omega

/-- The source charge counts each byte twice, so it covers the extent. -/
theorem containerExtent_le_double (n : Nat) : containerExtent n ≤ 2 * n := by
  unfold containerExtent maxImmediatePayload wordModulus; split <;> omega

/-- Mathematical model of one concrete wasm32 word. The proof prevents silent
host-Nat wraparound in layout and refinement statements. -/
structure Word32 where
  value : Nat
  isLt : value < wordModulus
  deriving Repr

instance : BEq Word32 where
  beq left right := left.value == right.value

def Word32.zero : Word32 := ⟨0, by decide⟩

def Word32.ofNat? (value : Nat) : Option Word32 :=
  if h : value < wordModulus then some ⟨value, h⟩ else none

/-- Canonical wasm32 lane for one source `UInt8`. -/
def Word32.ofUInt8 (value : UInt8) : Word32 :=
  ⟨value.toNat, by
    have bound := value.toNat_lt
    simp [wordModulus] at bound ⊢
    omega⟩

/-- Canonical wasm32 lane for one source `UInt16`. -/
def Word32.ofUInt16 (value : UInt16) : Word32 :=
  ⟨value.toNat, by
    have bound := value.toNat_lt
    simp [wordModulus] at bound ⊢
    omega⟩

/-- Canonical wasm32 lane for one source `UInt32`. -/
def Word32.ofUInt32 (value : UInt32) : Word32 :=
  ⟨value.toNat, by simpa [wordModulus] using value.toNat_lt⟩

@[simp] theorem Word32.ofUInt8_value (value : UInt8) :
    (Word32.ofUInt8 value).value = value.toNat := rfl

@[simp] theorem Word32.ofUInt16_value (value : UInt16) :
    (Word32.ofUInt16 value).value = value.toNat := rfl

@[simp] theorem Word32.ofUInt32_value (value : UInt32) :
    (Word32.ofUInt32 value).value = value.toNat := rfl

/-- Crossing the Talos `i32` boundary and rebuilding the mathematical wasm32
word preserves the exact concrete address/tag bits. -/
@[simp] theorem Word32.ofUInt32_ofNat_value (word : Word32) :
    Word32.ofUInt32 (UInt32.ofNat word.value) = word := by
  cases word with
  | mk value isLt =>
      have isLtWord : value < 4294967296 := by
        simpa [wordModulus] using isLt
      simp [Word32.ofUInt32, Nat.mod_eq_of_lt isLtWord]

inductive ObjectWordClass where
  | sentinel
  | immediate
  | heap
  | invalid
  deriving Inhabited, BEq, DecidableEq, Repr

/-- Zero is reserved for erased values and empty reuse tokens. Valid heap
addresses are nonzero and eight-byte aligned; all odd words are immediates. -/
def Word32.classify (word : Word32) : ObjectWordClass :=
  if word.value = 0 then
    .sentinel
  else if word.value % 2 = 1 then
    .immediate
  else if word.value % target.heapAlignment = 0 then
    .heap
  else
    .invalid

def Word32.encodeImmediate (payload : Nat) (fits : payload ≤ maxImmediatePayload) : Word32 :=
  ⟨payload * 2 + 1, by
    unfold maxImmediatePayload at fits
    unfold wordModulus
    omega⟩

def Word32.encodeImmediate? (payload : Nat) : Option Word32 :=
  if fits : payload ≤ maxImmediatePayload then
    some (encodeImmediate payload fits)
  else
    none

def Word32.decodeImmediate? (word : Word32) : Option Nat :=
  if word.classify = .immediate then some (word.value / 2) else none

@[simp] theorem Word32.classify_encodeImmediate (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    (Word32.encodeImmediate payload fits).classify = .immediate := by
  simp [Word32.classify, Word32.encodeImmediate]

@[simp] theorem Word32.decode_encodeImmediate (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    (Word32.encodeImmediate payload fits).decodeImmediate? = some payload := by
  simp only [Word32.decodeImmediate?, Word32.classify_encodeImmediate, if_true]
  congr 1
  simp only [Word32.encodeImmediate]
  omega

theorem Word32.immediate_ne_zero (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    Word32.encodeImmediate payload fits ≠ Word32.zero := by
  intro equal
  have values := congrArg Word32.value equal
  simp [Word32.encodeImmediate, Word32.zero] at values

theorem Word32.immediate_not_heap (payload : Nat)
    (fits : payload ≤ maxImmediatePayload) :
    (Word32.encodeImmediate payload fits).classify ≠ .heap := by
  simp

/-- Stable tags stored in the first header word. These are deliberately not
Lean's native C runtime tags: W6 has a checked, self-describing memory format
that can report structured target faults. -/
inductive ObjectKind where
  | constructor
  | closure
  | boxed
  | string
  | natural
  | integer
  | byteArray
  | opaque
  | freed
  deriving Inhabited, BEq, Repr

def ObjectKind.code : ObjectKind → UInt32
  | .constructor => 1
  | .closure => 2
  | .boxed => 3
  | .string => 4
  | .natural => 5
  | .integer => 6
  | .byteArray => 7
  | .opaque => 8
  | .freed => 255

/-- ASCII `ARRY`, stored in `opaque.aux0` for the canonical resident generic
Array representation. This is a physical-layout discriminator, not a new
`ObjectKind`: generic Arrays remain ordinary opaque runtime allocations. -/
def residentArrayMarker : UInt32 := 0x41525259

/-- Scalar kinds accepted by FIR's semantic boxing operation. The codes are
stored in `boxed` header `aux0`. Floating-point kinds retain exact IEEE payload
bits and, like `UInt64` and `USize`, always use the heap representation. -/
inductive BoxedScalarKind where
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | float32
  | float
  deriving Inhabited, BEq, DecidableEq, Repr

def BoxedScalarKind.code : BoxedScalarKind → UInt32
  | .uint8 => 1
  | .uint16 => 2
  | .uint32 => 3
  | .uint64 => 4
  | .usize => 5
  | .float32 => 6
  | .float => 7

def BoxedScalarKind.ofCode? (code : UInt32) : Option BoxedScalarKind :=
  if code == BoxedScalarKind.uint8.code then some .uint8
  else if code == BoxedScalarKind.uint16.code then some .uint16
  else if code == BoxedScalarKind.uint32.code then some .uint32
  else if code == BoxedScalarKind.uint64.code then some .uint64
  else if code == BoxedScalarKind.usize.code then some .usize
  else if code == BoxedScalarKind.float32.code then some .float32
  else if code == BoxedScalarKind.float.code then some .float
  else none

def BoxedScalarKind.abiKind : BoxedScalarKind → AbiKind
  | .uint8 => .uint8
  | .uint16 => .uint16
  | .uint32 => .uint32
  | .uint64 => .uint64
  | .usize => .usize
  | .float32 => .float32
  | .float => .float

/-- Number of meaningful low payload bytes in an eight-byte boxed slot. -/
def BoxedScalarKind.payloadBytes : BoxedScalarKind → Nat
  | .uint8 | .uint16 | .uint32 | .usize | .float32 => 4
  | .uint64 | .float => 8

@[simp] theorem BoxedScalarKind.ofCode_code (kind : BoxedScalarKind) :
    BoxedScalarKind.ofCode? kind.code = some kind := by
  cases kind <;> decide

def headerBytes : Nat := 32

def headerKindOffset : Nat := 0
def headerFlagsOffset : Nat := 4
def headerRefCountOffset : Nat := 8
def headerAllocationBytesOffset : Nat := 12
def headerAux0Offset : Nat := 16
def headerAux1Offset : Nat := 20
def headerAux2Offset : Nat := 24
def headerAux3Offset : Nat := 28

def persistentFlag : UInt32 := 1
def liveFlag : UInt32 := 2

/-- Maximum finite positive single-threaded reference count (`2^31 - 1 = 0x7fffffff`),
matching `Fir.Wasm.Bits32.stickyThreshold` and `ObjectLayoutLimits.leanC`. -/
def stickyRefCountThreshold : Nat := Fir.Wasm.Bits32.stickyThreshold

/-- 32-bit unsigned encoding of `stickyRefCountThreshold` (`0x7fffffff`). -/
def stickyRefCountThresholdU32 : UInt32 := UInt32.ofNat stickyRefCountThreshold

/-- Canonical sticky-frozen 32-bit header reference count (`0x80000000 = 2^31`). -/
def frozenRefCount : UInt32 := UInt32.ofNat Fir.Wasm.Bits32.frozenWord.value

@[simp] theorem stickyRefCountThreshold_eq :
    stickyRefCountThreshold = 2147483647 := rfl

@[simp] theorem stickyRefCountThresholdU32_toNat :
    stickyRefCountThresholdU32.toNat = stickyRefCountThreshold := rfl

@[simp] theorem frozenRefCount_toNat :
    frozenRefCount.toNat = 2147483648 := rfl

theorem stickyRefCountThreshold_lt_uint32_size :
    stickyRefCountThreshold < UInt32.size := by decide

/-- Decoded common header. The four auxiliary words are interpreted by the
object kind; `allocationBytes` includes the header and final alignment. -/
structure Header where
  kind : ObjectKind
  persistent : Bool
  live : Bool
  refCount : UInt32
  allocationBytes : UInt32
  aux0 : UInt32 := 0
  aux1 : UInt32 := 0
  aux2 : UInt32 := 0
  aux3 : UInt32 := 0
  deriving Inhabited, BEq, Repr

/-- Whether a header carries a sticky-frozen reference count
(`refCount > 2^31 - 1`, i.e., `refCount ≥ 0x80000000`). Encoded in the
`refCount` word rather than `flags` so whole-word `flags` comparisons in
resident helpers remain unchanged. -/
def Header.isFrozen (header : Header) : Bool :=
  decide (stickyRefCountThreshold < header.refCount.toNat)

@[simp] theorem Header.isFrozen_iff (header : Header) :
    header.isFrozen = true ↔ stickyRefCountThreshold < header.refCount.toNat := by
  simp only [Header.isFrozen, decide_eq_true_eq]

@[simp] theorem Header.isFrozen_eq_false_iff (header : Header) :
    header.isFrozen = false ↔ header.refCount.toNat ≤ stickyRefCountThreshold := by
  simp only [Header.isFrozen, decide_eq_false_iff_not]
  omega

theorem Header.isFrozen_eq_bits32 (header : Header) :
    header.isFrozen =
      Fir.Wasm.Bits32.isFrozen ⟨header.refCount.toNat, header.refCount.toNat_lt⟩ := by
  rfl

@[simp] theorem Header.isFrozen_frozenRefCount (header : Header) :
    ({ header with refCount := frozenRefCount }).isFrozen = true := by
  simp only [Header.isFrozen_iff, frozenRefCount_toNat, stickyRefCountThreshold_eq]
  omega

theorem Header.refCount_ne_zero_of_isFrozen {header : Header}
    (frozen : header.isFrozen = true) :
    header.refCount ≠ 0 := by
  intro zero
  have gt := (Header.isFrozen_iff header).mp frozen
  rw [zero, stickyRefCountThreshold_eq] at gt
  exact absurd gt (by decide)

theorem Header.refCount_ne_one_of_isFrozen {header : Header}
    (frozen : header.isFrozen = true) :
    header.refCount ≠ 1 := by
  intro one
  have gt := (Header.isFrozen_iff header).mp frozen
  rw [one, stickyRefCountThreshold_eq] at gt
  exact absurd gt (by decide)

theorem Header.one_lt_refCount_of_isFrozen {header : Header}
    (frozen : header.isFrozen = true) :
    1 < header.refCount.toNat := by
  have gt := (Header.isFrozen_iff header).mp frozen
  rw [stickyRefCountThreshold_eq] at gt
  omega

/-- Canonical released-allocation header. The extent remains self-describing,
while all live payload metadata is erased behind the dedicated kind. -/
def Header.forRelease (header : Header) : Header := {
  header with
  kind := .freed
  persistent := false
  live := false
  refCount := 0
  aux0 := 0
  aux1 := 0
  aux2 := 0
  aux3 := 0 }

def align8 (bytes : Nat) : Nat := ((bytes + 7) / 8) * 8

/-- Exact retained extent of a resident generic Array with `capacity`
`tobject` slots. Only the logical-size prefix is live and owned. -/
def residentArrayAllocationBytes (capacity : Nat) : Nat :=
  align8 (headerBytes + target.semanticSlotBytes * capacity)

@[simp] theorem align8_mod (bytes : Nat) : align8 bytes % 8 = 0 := by
  simp [align8]

theorem align8_ge (bytes : Nat) : bytes ≤ align8 bytes := by
  unfold align8
  omega

/-- Physical byte width of one value when stored in a closure capture slot or
boxed payload. Constructor scalar fields instead use their declared packed
width. -/
def concreteBytes : AbiKind → Nat
  | .object | .tagged | .tobject | .erased | .reuseToken
  | .uint8 | .uint16 | .uint32 | .usize | .float32 => 4
  | .uint64 | .float => 8

@[simp] theorem BoxedScalarKind.payloadBytes_eq_concreteBytes
    (kind : BoxedScalarKind) :
    kind.payloadBytes = concreteBytes kind.abiKind := by
  cases kind <;> rfl

theorem concreteBytes_le_captureSlot (kind : AbiKind) :
    concreteBytes kind ≤ captureSlotBytes := by
  cases kind <;> decide

/-- Packed scalar width used by LCNF `sproj`/`sset`. -/
def scalarBytes? : AbiKind → Option Nat
  | .uint8 => some 1
  | .uint16 => some 2
  | .uint32 | .usize | .float32 => some 4
  | .uint64 | .float => some 8
  | _ => none

/-- Each object and `USize` field occupies one four-byte slot. Scalar bytes
follow the slots at the exact LCNF byte offsets. -/
structure ConstructorLayout where
  objectFields : Nat
  usizeFields : Nat
  scalarBytes : Nat
  objectFieldsOffset : Nat
  usizeFieldsOffset : Nat
  scalarFieldsOffset : Nat
  allocationBytes : Nat
  deriving Inhabited, BEq, Repr

def ConstructorLayout.ofInfo (info : LCNF.CtorInfo) : ConstructorLayout :=
  let objectFieldsOffset := headerBytes
  let usizeFieldsOffset :=
    headerBytes + target.semanticSlotBytes * info.size
  let scalarFieldsOffset :=
    headerBytes + target.semanticSlotBytes * (info.size + info.usize)
  { objectFields := info.size
    usizeFields := info.usize
    scalarBytes := info.ssize
    objectFieldsOffset
    usizeFieldsOffset
    scalarFieldsOffset
    allocationBytes := align8 (scalarFieldsOffset + info.ssize) }

def ConstructorLayout.objectFieldOffset? (layout : ConstructorLayout)
    (index : Nat) : Option Nat :=
  if index < layout.objectFields then
    some (layout.objectFieldsOffset + target.semanticSlotBytes * index)
  else
    none

def ConstructorLayout.usizeFieldOffset? (layout : ConstructorLayout)
    (index : Nat) : Option Nat :=
  if index < layout.usizeFields then
    some (layout.usizeFieldsOffset + target.semanticSlotBytes * index)
  else
    none

/-- Translate the two numeric operands carried by LCNF scalar operations.
`slotIndex` is normally `CtorInfo.size + CtorInfo.usize`; `byteOffset` is
relative to the packed scalar region. -/
def ConstructorLayout.scalarFieldOffset? (layout : ConstructorLayout)
    (slotIndex byteOffset : Nat) (kind : AbiKind) : Option Nat := do
  guard (slotIndex = layout.objectFields + layout.usizeFields)
  let width ← scalarBytes? kind
  guard (byteOffset + width ≤ layout.scalarBytes)
  return headerBytes + target.semanticSlotBytes * slotIndex + byteOffset

@[simp] theorem ConstructorLayout.ofInfo_object_offset (info : LCNF.CtorInfo) :
    (ConstructorLayout.ofInfo info).objectFieldsOffset = headerBytes := rfl

@[simp] theorem ConstructorLayout.ofInfo_usize_offset (info : LCNF.CtorInfo) :
    (ConstructorLayout.ofInfo info).usizeFieldsOffset =
      headerBytes + target.semanticSlotBytes * info.size := rfl

@[simp] theorem ConstructorLayout.ofInfo_scalar_offset (info : LCNF.CtorInfo) :
    (ConstructorLayout.ofInfo info).scalarFieldsOffset =
      headerBytes + target.semanticSlotBytes * (info.size + info.usize) := rfl

@[simp] theorem ConstructorLayout.ofInfo_allocation_aligned
    (info : LCNF.CtorInfo) :
    (ConstructorLayout.ofInfo info).allocationBytes % target.heapAlignment = 0 := by
  simp [ConstructorLayout.ofInfo, target]

/-- Captures use fixed eight-byte slots so the statically typed W5 trampoline
can project heterogeneous values without a second dynamic descriptor format. -/
structure ClosureLayout where
  captures : Array AbiKind
  capturesOffset : Nat
  allocationBytes : Nat
  deriving Inhabited, BEq

def closureCaptureAddress (base index : Nat) : Nat :=
  base + headerBytes + captureSlotBytes * index

def ClosureLayout.ofCaptures (captures : Array AbiKind) : ClosureLayout := {
  captures
  capturesOffset := headerBytes
  allocationBytes := align8 (headerBytes + captureSlotBytes * captures.size) }

def ClosureLayout.captureOffset? (layout : ClosureLayout) (index : Nat) : Option Nat :=
  if index < layout.captures.size then
    some (layout.capturesOffset + captureSlotBytes * index)
  else
    none

@[simp] theorem ClosureLayout.ofCaptures_aligned (captures : Array AbiKind) :
    (ClosureLayout.ofCaptures captures).allocationBytes % target.heapAlignment = 0 := by
  simp [ClosureLayout.ofCaptures, target]

end Fir.Wasm.Concrete
