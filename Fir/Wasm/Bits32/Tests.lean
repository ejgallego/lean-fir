module

public import Fir.Wasm.Bits32.Layout
public import Fir.Wasm.Bits32.StickyRC
meta import Fir.Wasm.Bits32.Layout
meta import Fir.Wasm.Bits32.StickyRC

/-!
# Sanity and Boundary Tests for Pure Wasm32 Layout and Sticky RC

Covers boundary values for 31-bit tagged immediates, signed small `Int`s,
`ScalarType.boxIsTagged .bits32`, 4-byte constructor field offsets,
`ObjectLayoutLimits.leanC`, and 32-bit sticky RC transitions including bulk
overflow.
-/

@[expose] public section

namespace Fir.Wasm.Bits32.Tests

open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Bits32

/-! ## Target Configuration and Physical Value Types -/

#guard target.arch == .bits32
#guard target.pointerBits == 32
#guard target.usizeBits == 32
#guard target.slotBytes == 4
#guard target.heapAlignment == 8
#guard target.maxImmediatePayload == 2 ^ 31 - 1

#guard pureWasm32ValueType .object == some .i32
#guard pureWasm32ValueType .tagged == some .i32
#guard pureWasm32ValueType .tobject == some .i32
#guard pureWasm32ValueType .erased == some .i32
#guard pureWasm32ValueType .void == none
#guard pureWasm32ValueType (.scalar .uint8) == some .i32
#guard pureWasm32ValueType (.scalar .uint16) == some .i32
#guard pureWasm32ValueType (.scalar .uint32) == some .i32
#guard pureWasm32ValueType (.scalar .usize) == some .i32
#guard pureWasm32ValueType (.scalar .uint64) == some .i64
#guard pureWasm32ValueType (.scalar .float32) == some .f32
#guard pureWasm32ValueType (.scalar .float) == some .f64

/-! ## Tagged Immediate and Small Signed `Int` Boundaries -/

#guard (Word32.encodeImmediate? 0).bind Word32.decodeImmediate? == some 0
#guard (Word32.encodeImmediate? 1).bind Word32.decodeImmediate? == some 1
#guard (Word32.encodeImmediate? (2 ^ 30 - 1)).bind Word32.decodeImmediate? == some (2 ^ 30 - 1)
#guard (Word32.encodeImmediate? (2 ^ 31 - 1)).bind Word32.decodeImmediate? == some (2 ^ 31 - 1)
#guard Word32.encodeImmediate? (2 ^ 31) == none

#guard (Word32.encodeSmallInt? 0).bind Word32.decodeSmallInt? == some 0
#guard (Word32.encodeSmallInt? 1).bind Word32.decodeSmallInt? == some 1
#guard (Word32.encodeSmallInt? (-1)).bind Word32.decodeSmallInt? == some (-1)
#guard (Word32.encodeSmallInt? (2 ^ 30 - 1)).bind Word32.decodeSmallInt? == some (2 ^ 30 - 1)
#guard (Word32.encodeSmallInt? (-(2 ^ 30 : Int))).bind Word32.decodeSmallInt? ==
  some (-(2 ^ 30 : Int))
#guard Word32.encodeSmallInt? (2 ^ 30) == none
#guard Word32.encodeSmallInt? (-(2 ^ 30 : Int) - 1) == none
#guard (Word32.encodeSmallInt (-1)).value == 2 ^ 32 - 1

#guard Word32.zero.classify == .sentinel
#guard (Word32.encodeImmediate 0 (by decide)).classify == .immediate
#guard (Word32.ofNatMod 8).classify == .heap
#guard (Word32.ofNatMod 4).classify == .invalid
#guard (Word32.ofNatMod 6).classify == .invalid

/-! ## `ScalarType.boxIsTagged .bits32`: Boxed `UInt32` vs Tagged `UInt16` -/

#guard scalarBoxRepr .uint8 == .immediateTagged
#guard scalarBoxRepr .uint16 == .immediateTagged
#guard scalarBoxRepr .uint32 == .heapBoxed 4
#guard scalarBoxRepr .usize == .heapBoxed 4
#guard scalarBoxRepr .float32 == .heapBoxed 4
#guard scalarBoxRepr .uint64 == .heapBoxed 8
#guard scalarBoxRepr .float == .heapBoxed 8

#guard boxedAllocationBytes .uint32 == 40
#guard boxedAllocationBytes .usize == 40
#guard boxedAllocationBytes .float32 == 40
#guard boxedAllocationBytes .uint64 == 40
#guard boxedAllocationBytes .float == 40

#guard (Word32.encodeTaggedUInt8 0).decodeTaggedUInt8? == some 0
#guard (Word32.encodeTaggedUInt8 255).decodeTaggedUInt8? == some 255
#guard (Word32.encodeTaggedUInt16 0).decodeTaggedUInt16? == some 0
#guard (Word32.encodeTaggedUInt16 65535).decodeTaggedUInt16? == some 65535

/-! ## 32-Byte Physical Header, 4-Byte Constructor Offsets, and `ObjectLayoutLimits.leanC` -/

#guard headerBytes == 32
#guard headerKindOffset == 0
#guard headerFlagsOffset == 4
#guard headerRefCountOffset == 8
#guard headerAllocationBytesOffset == 12
#guard headerAux0Offset == 16
#guard headerAux1Offset == 20
#guard headerAux2Offset == 24
#guard headerAux3Offset == 28

private def sampleCtor : ConstructorLayout :=
  { tag := 7, numObjs := 2, numUSizes := 3, scalarBytes := 10 }

#guard sampleCtor.objectFieldsOffset == 32
#guard sampleCtor.objectFieldOffset? 0 == some 32
#guard sampleCtor.objectFieldOffset? 1 == some 36
#guard sampleCtor.objectFieldOffset? 2 == none

#guard sampleCtor.usizeFieldsOffset == 40
#guard sampleCtor.usizeFieldOffset? 0 == some 40
#guard sampleCtor.usizeFieldOffset? 1 == some 44
#guard sampleCtor.usizeFieldOffset? 2 == some 48
#guard sampleCtor.usizeFieldOffset? 3 == none
#guard sampleCtor.usizeSlotOffset? 2 == some 40
#guard sampleCtor.usizeSlotOffset? 4 == some 48
#guard sampleCtor.usizeSlotOffset? 5 == none

#guard sampleCtor.scalarAreaOffset == 52
#guard sampleCtor.scalarFieldOffset? 5 0 .uint16 == some 52
#guard sampleCtor.scalarFieldOffset? 5 2 .uint64 == some 54
#guard sampleCtor.scalarFieldOffset? 5 3 .uint64 == none
#guard sampleCtor.scalarFieldOffset? 5 0 .usize == none
#guard sampleCtor.unalignedBytes == 62
#guard sampleCtor.allocationBytes == 64
#guard sampleCtor.checkWithinLeanCLimits == true

private def maxLeanCCtor : ConstructorLayout :=
  { tag := 243, numObjs := 255, numUSizes := 255, scalarBytes := 3 }

#guard maxLeanCCtor.checkWithinLeanCLimits == true
#guard maxLeanCCtor.unalignedBytes == 2075
#guard maxLeanCCtor.allocationBytes == 2080

#guard ({ maxLeanCCtor with tag := 244 }).checkWithinLeanCLimits == false
#guard ({ maxLeanCCtor with numObjs := 256 }).checkWithinLeanCLimits == false
#guard ({ maxLeanCCtor with scalarBytes := 4 }).checkWithinLeanCLimits == false

private def liveFlagsWord : Word32 := ⟨2, by decide⟩

#guard
  let hdr := maxLeanCCtor.toHeader liveFlagsWord exclusiveWord
  ObjectHeader.ofWords? hdr.words == some hdr &&
  hdr.kind.value == 1 &&
  hdr.flags == liveFlagsWord &&
  hdr.refCount == exclusiveWord &&
  hdr.allocationBytes.value == 2080 &&
  hdr.aux0.value == 243 &&
  hdr.aux1.value == 255 &&
  hdr.aux2.value == 255 &&
  hdr.aux3.value == 3

example : (sampleCtor.objectFieldRange 1).disjoint (sampleCtor.usizeFieldRange 0) :=
  sampleCtor.objectField_disjoint_usizeField (by decide) (by decide)

example : (sampleCtor.usizeFieldRange 2).disjoint (sampleCtor.scalarFieldRange 2 .uint64) :=
  sampleCtor.usizeField_disjoint_scalarField (by decide) (by decide)

/-! ## Sticky RC Boundary Transitions and Bulk Overflow -/

private def thresholdWord : Word32 := ⟨stickyThreshold, by decide⟩
private def twoWord : Word32 := ⟨2, by decide⟩

#guard isPersistent persistentWord == true
#guard isFrozen persistentWord == false
#guard isExclusive persistentWord == false
#guard incWord persistentWord 1 == persistentWord
#guard incWord persistentWord (2 ^ 31) == persistentWord
#guard decWord persistentWord == .keep persistentWord

#guard isExclusive exclusiveWord == true
#guard isSharedWord exclusiveWord == false
#guard decWord exclusiveWord == .release
#guard incWord exclusiveWord 1 == twoWord
#guard decWord twoWord == .keep exclusiveWord

#guard isPersistent thresholdWord == false
#guard isFrozen thresholdWord == false
#guard isExclusive thresholdWord == false
#guard incWord thresholdWord 0 == thresholdWord
#guard incWord thresholdWord 1 == frozenWord
#guard isFrozen (incWord thresholdWord 1) == true
#guard decWord thresholdWord == .keep ⟨stickyThreshold - 1, by decide⟩

-- Bulk inc exact threshold hit vs overflow-to-frozen
#guard incWord exclusiveWord (2 ^ 31 - 2) == thresholdWord
#guard incWord exclusiveWord (2 ^ 31 - 1) == frozenWord
#guard incWord ⟨100, by decide⟩ (2 ^ 32) == frozenWord
#guard incWord (incWord ⟨10, by decide⟩ (2 ^ 30)) (2 ^ 30) == frozenWord

-- Frozen word is absorbing under inc and dec
#guard isFrozen frozenWord == true
#guard isExclusive frozenWord == false
#guard incWord frozenWord 1 == frozenWord
#guard incWord frozenWord (2 ^ 31) == frozenWord
#guard decWord frozenWord == .keep frozenWord
#guard runRcOps frozenWord [.inc 1, .dec, .inc (2 ^ 31), .dec] == .keep frozenWord

-- markPersistent transitions any live state to persistent (m_rc = 0)
#guard markPersistentWord exclusiveWord == persistentWord
#guard markPersistentWord thresholdWord == persistentWord
#guard markPersistentWord frozenWord == persistentWord
#guard markPersistentWord persistentWord == persistentWord

-- End-to-end refinement witness across bulk saturation + absorbing dec
example :
    let w1 := incWord exclusiveWord (2 ^ 31 - 1)
    RcWordRefines w1 1 false true ∧ decWord w1 = .keep w1 := by
  have hInc := incWord_refines freshCell_refines (2 ^ 31 - 1)
  have hRef : RcWordRefines (incWord exclusiveWord (2 ^ 31 - 1)) 1 false true := by
    simpa [RcState.inc, stickyThreshold] using hInc
  have hFrozen : isFrozen (incWord exclusiveWord (2 ^ 31 - 1)) = true :=
    isFrozen_refines hRef
  exact ⟨hRef, decWord_frozen hFrozen⟩

end Fir.Wasm.Bits32.Tests
