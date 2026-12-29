import Fir.Wasm.Emit.ResidentArray
import Fir.Wasm.Emit.ResidentScalarBox

namespace Fir.Wasm.Emit.ResidentByteArray

open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.Wasm.Emit.ResidentContainerLayout (maxContainerBytes)
open Lean
open Lean.Compiler

/-!
# Wasm-resident packed ByteArrays

The representation is a module-private packed scalar array, not a boxed
`Array UInt8`: a checked FIR header is followed immediately by `capacity` raw
bytes.  The first generation slice implements the exact generic operations
needed by stored DEFLATE.  Every operation runs in Wasm and allocates from the
instance-lifetime arena; no host callback sees a Lean object address.
-/

inductive LinkError where
  | invalidInput (error : SymbolicError)
  | missingAllocator
  | missingNumericHelper (name : Name)
  | missingScalarHelper (name : Name)
  | missingOwnershipHelper (name : Name)
  | scalarHelperLink (error : ResidentScalarBox.LinkError)
  | reservedDeclaration (name : Name)
  | missingExternal (name : Name)
  | incompatibleExternal (name : Name)
  | incompatibleMemory
  | invalidOutput (error : SymbolicError)
  deriving Inhabited, Repr

private def u32 (value : Nat) : UInt32 := UInt32.ofNat value

/-- ASCII `BYTE`, stored in `byteArray.aux0`. -/
def byteArrayMarker : UInt32 := ResidentContainerLayout.byteArrayMarker

def validateName : Name := `fir_byte_array_validate
def expectedAllocationName : Name := `fir_byte_array_expected_allocation
def allocateName : Name := `fir_byte_array_allocate
def retypeObjectName : Name := `fir_byte_array_retype_object
def decodeNatural32Name : Name := `fir_byte_array_decode_natural32
def copyBytesName : Name := `fir_byte_array_copy_bytes
def releaseConsumedName : Name := `fir_byte_array_release_consumed

def internalHelperNames : Array Name := #[
  validateName,
  expectedAllocationName,
  allocateName,
  retypeObjectName,
  decodeNatural32Name,
  copyBytesName,
  releaseConsumedName]

def externalDeclarations : Array Name := #[
  `ByteArray.copySlice,
  `ByteArray.size,
  `ByteArray.mk,
  `ByteArray.emptyWithCapacity,
  `ByteArray.usetUInt32LE,
  `ByteArray.usetUInt64LE,
  `ByteArray.ugetUInt64LE,
  `ByteArray.pushUInt64LE,
  `ByteArray.get,
  `ByteArray.ugetUInt32LE,
  `ByteArray.uget,
  `ByteArray.push]

def externalName (declaration : Name) : Name :=
  Name.mkSimple s!"fir_ext_{declaration.toString.replace "." "_"}"

def externalHelperNames : Array Name := externalDeclarations.map externalName
def helperNames : Array Name := internalHelperNames ++ externalHelperNames

private inductive InputValidation where
  /-- Validate a raw/public ByteArray address before inspecting its header. -/
  | checked
  /-- Consume the resident ByteArray invariant carried by typed compiled code. -/
  | trusted

private inductive ProofIndexValidation where
  /-- Reconstruct and check an erased proof premise for a raw/public call. -/
  | checked
  /-- Consume the erased proof premise carried by well-typed compiled code. -/
  | trusted

private structure CallValidation where
  input : InputValidation
  proofIndex : ProofIndexValidation

private def checkedCalls : CallValidation := {
  input := .checked
  proofIndex := .checked }

private def trustedCalls : CallValidation := {
  input := .trusted
  proofIndex := .trusted }

private def usesInputValidator : InputValidation → Bool
  | .checked => true
  | .trusted => false

private def selectedInternalHelperNames (declarations : Array Name)
    (callValidation : CallValidation) : Array Name :=
  let needsRead := declarations.any fun declaration => #[
    `ByteArray.size,
    `ByteArray.copySlice,
    `ByteArray.usetUInt32LE,
    `ByteArray.usetUInt64LE,
    `ByteArray.ugetUInt64LE,
    `ByteArray.pushUInt64LE,
    `ByteArray.get,
    `ByteArray.ugetUInt32LE,
    `ByteArray.uget,
    `ByteArray.push].contains declaration
  let needsMutation := declarations.any fun declaration => #[
    `ByteArray.usetUInt32LE,
    `ByteArray.usetUInt64LE,
    `ByteArray.pushUInt64LE,
    `ByteArray.push].contains declaration
  let needsAllocation :=
    declarations.contains `ByteArray.mk ||
      declarations.contains `ByteArray.emptyWithCapacity ||
      declarations.contains `ByteArray.copySlice || needsMutation
  let needsNaturalDecode :=
    declarations.contains `ByteArray.copySlice ||
      declarations.contains `ByteArray.get
  let needsCheckedRead :=
    needsRead && usesInputValidator callValidation.input
  let names := if needsCheckedRead then
    #[validateName]
  else #[]
  let names := if needsCheckedRead || needsAllocation then
    names.push expectedAllocationName else names
  let names := if needsAllocation then names.push allocateName else names
  let names := if needsAllocation then names.push retypeObjectName else names
  let names := if needsNaturalDecode then
    names.push decodeNatural32Name else names
  if declarations.contains `ByteArray.copySlice || needsMutation then
    (names.push copyBytesName).push releaseConsumedName else names

private def sourceParam : FVarId := ⟨`source⟩
private def sourceOffsetParam : FVarId := ⟨`sourceOffset⟩
private def destinationParam : FVarId := ⟨`destination⟩
private def destinationOffsetParam : FVarId := ⟨`destinationOffset⟩
private def lengthParam : FVarId := ⟨`length⟩
private def exactParam : FVarId := ⟨`exact⟩
private def capacityParam : FVarId := ⟨`capacity⟩
private def sizeParam : FVarId := ⟨`size⟩
private def arrayParam : FVarId := ⟨`array⟩
private def rawParam : FVarId := ⟨`raw⟩
private def countParam : FVarId := ⟨`count⟩
private def indexParam : FVarId := ⟨`index⟩
private def proofParam : FVarId := ⟨`proof⟩
private def valueParam : FVarId := ⟨`value⟩

private def addressLocal : FVarId := ⟨`address⟩
private def rawLocal : FVarId := ⟨`rawValue⟩
private def savedScratchLocal : FVarId := ⟨`savedScratch⟩
private def objectResultLocal : FVarId := ⟨`objectResult⟩
private def arrayTobjectLocal : FVarId := ⟨`arrayTobject⟩
private def taggedResultLocal : FVarId := ⟨`taggedResult⟩
private def allocationLocal : FVarId := ⟨`allocationBytes⟩
private def unitsLocal : FVarId := ⟨`allocationUnits⟩
private def sizeLocal : FVarId := ⟨`sizeValue⟩
private def capacityLocal : FVarId := ⟨`capacityValue⟩
private def sourceSizeLocal : FVarId := ⟨`sourceSize⟩
private def destinationSizeLocal : FVarId := ⟨`destinationSize⟩
private def sourceOffsetLocal : FVarId := ⟨`sourceOffsetValue⟩
private def destinationOffsetLocal : FVarId := ⟨`destinationOffsetValue⟩
private def requestedLengthLocal : FVarId := ⟨`requestedLength⟩
private def copyLengthLocal : FVarId := ⟨`copyLength⟩
private def availableLocal : FVarId := ⟨`available⟩
private def endLocal : FVarId := ⟨`endOffset⟩
private def newSizeLocal : FVarId := ⟨`newSize⟩
private def newCapacityLocal : FVarId := ⟨`newCapacity⟩
private def sourceCursorLocal : FVarId := ⟨`sourceCursor⟩
private def destinationCursorLocal : FVarId := ⟨`destinationCursor⟩
private def elementLocal : FVarId := ⟨`element⟩
private def flagsLocal : FVarId := ⟨`flags⟩
private def refCountLocal : FVarId := ⟨`refCount⟩
private def reuseLocal : FVarId := ⟨`reuseDestination⟩
private def indexLocal : FVarId := ⟨`indexValue⟩
private def appendCountLocal : FVarId := ⟨`appendCount⟩
private def wideValueLocal : FVarId := ⟨`wideValue⟩

private def copyLoopLabel : FVarId := ⟨`copyLoop⟩
private def copyBackwardLoopLabel : FVarId := ⟨`copyBackwardLoop⟩
private def packLoopLabel : FVarId := ⟨`packLoop⟩
private def appendLoopLabel : FVarId := ⟨`appendLoop⟩
private def appendAllocatedLoopLabel : FVarId := ⟨`appendAllocatedLoop⟩
private def zeroTailLoopLabel : FVarId := ⟨`byteArrayZeroTailLoop⟩

private def scalarPrerequisiteName : Name := `fir_byte_array_scalar_prerequisite

private def equalsConst (kind : AbiKind) (value : UInt32) :
    List Instruction :=
  [.i32Const kind value, .i32Eq]

private def trapWhenTrue (condition : List Instruction) : List Instruction :=
  condition ++ [.ifElse [.unreachable] []]

private def trapUnlessTrue (condition : List Instruction) : List Instruction :=
  trapWhenTrue (condition ++ equalsConst .uint32 0)

private def oomWhenTrue (condition : List Instruction) : List Instruction :=
  condition ++ [.ifElse [.call (.declaration ResidentAllocator.oomTrapName)] []]

private def load32 (object : FVarId) (offset : Nat) : List Instruction :=
  [.localGet object, .i32Load .uint32 (u32 offset)]

private def requireHeapAddress (object : FVarId) : List Instruction :=
  trapWhenTrue [
    .localGet object,
    .i32Const .uint32 (u32 heapBase),
    .i32LtU] ++
  trapWhenTrue [
    .localGet object,
    .i32Const .uint32 (u32 (target.heapAlignment - 1)),
    .i32And]

private def retypeRaw (result : AbiKind) (resultLocal : FVarId) :
    List Instruction := [
  .localSet rawLocal,
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet rawLocal,
  .i32Store .uint32 0,
  .i32Const .uint32 0,
  .i32Load result 0,
  .localSet resultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet resultLocal,
  .ret]

def expectedAllocationFunction : Function := {
  name := expectedAllocationName
  params := #[(capacityParam, .uint32)]
  results := #[.uint32]
  locals := #[(allocationLocal, .uint32), (unitsLocal, .uint32)]
  body := [
    .localGet capacityParam,
    .i32Const .uint32 (u32 (headerBytes + target.heapAlignment - 1)),
    .i32Add,
    .localSet allocationLocal] ++
    trapWhenTrue [
      .localGet allocationLocal,
      .localGet capacityParam,
      .i32LtU] ++ [
    .localGet allocationLocal,
    .i32Const .uint32 3,
    .i32ShrU,
    .localSet unitsLocal,
    .localGet unitsLocal,
    .localGet unitsLocal,
    .i32Add,
    .localSet allocationLocal,
    .localGet allocationLocal,
    .localGet allocationLocal,
    .i32Add,
    .localSet allocationLocal,
    .localGet allocationLocal,
    .localGet allocationLocal,
    .i32Add,
    .ret] }

def validateFunction : Function := {
  name := validateName
  params := #[(sourceParam, .object)]
  results := #[]
  locals := #[(sizeLocal, .uint32), (capacityLocal, .uint32),
    (flagsLocal, .uint32), (refCountLocal, .uint32)]
  body := requireHeapAddress sourceParam ++
    trapUnlessTrue (load32 sourceParam headerKindOffset ++
      equalsConst .uint32 ObjectKind.byteArray.code) ++
    load32 sourceParam headerFlagsOffset ++ [.localSet flagsLocal] ++
    ([.localGet flagsLocal] ++ equalsConst .uint32 liveFlag ++
      [.ifElse []
        (trapUnlessTrue ([.localGet flagsLocal] ++
          equalsConst .uint32 (persistentFlag + liveFlag)))]) ++
    load32 sourceParam headerRefCountOffset ++ [.localSet refCountLocal] ++
    ([.localGet flagsLocal] ++ equalsConst .uint32 liveFlag ++
      [.ifElse
        (trapWhenTrue ([.localGet refCountLocal] ++
          equalsConst .uint32 0))
        (trapWhenTrue [.localGet refCountLocal])]) ++
    trapUnlessTrue (load32 sourceParam headerAux0Offset ++
      equalsConst .uint32 byteArrayMarker) ++
    trapWhenTrue (load32 sourceParam headerAux3Offset) ++ [
      .localGet sourceParam,
      .i32Load .uint32 (u32 headerAux1Offset),
      .localSet sizeLocal,
      .localGet sourceParam,
      .i32Load .uint32 (u32 headerAux2Offset),
      .localSet capacityLocal] ++
    trapWhenTrue [
      .localGet capacityLocal,
      .localGet sizeLocal,
      .i32LtU] ++
    trapUnlessTrue (
      load32 sourceParam headerAllocationBytesOffset ++ [
        .localGet capacityLocal,
        .call (.declaration expectedAllocationName),
        .i32Eq]) ++ [.ret] }

private def validateByteArrayInput (validation : InputValidation)
    (array : FVarId) : List Instruction :=
  match validation with
  | .checked => [
      .localGet array,
      .call (.declaration validateName)]
  | .trusted => []

def allocateFunction : Function := {
  name := allocateName
  params := #[(sizeParam, .uint32), (capacityParam, .uint32)]
  results := #[.uint32]
  locals := #[(addressLocal, .uint32), (allocationLocal, .uint32),
    (destinationCursorLocal, .uint32)]
  body := trapWhenTrue [
    .localGet capacityParam,
    .localGet sizeParam,
    .i32LtU] ++
    oomWhenTrue [
      .i32Const .uint32 (u32 maxContainerBytes),
      .localGet capacityParam,
      .i32LtU] ++ [
    .localGet capacityParam,
    .call (.declaration expectedAllocationName),
    .localSet allocationLocal,
    .localGet allocationLocal,
    .call (.declaration ResidentAllocator.allocateName),
    .localSet addressLocal,
    .localGet addressLocal,
    .i32Const .uint32 ObjectKind.byteArray.code,
    .i32Store .uint32 (u32 headerKindOffset),
    .localGet addressLocal,
    .i32Const .uint32 liveFlag,
    .i32Store .uint32 (u32 headerFlagsOffset),
    .localGet addressLocal,
    .i32Const .uint32 1,
    .i32Store .uint32 (u32 headerRefCountOffset),
    .localGet addressLocal,
    .localGet allocationLocal,
    .i32Store .uint32 (u32 headerAllocationBytesOffset),
    .localGet addressLocal,
    .i32Const .uint32 byteArrayMarker,
    .i32Store .uint32 (u32 headerAux0Offset),
    .localGet addressLocal,
    .localGet sizeParam,
    .i32Store .uint32 (u32 headerAux1Offset),
    .localGet addressLocal,
    .localGet capacityParam,
    .i32Store .uint32 (u32 headerAux2Offset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerAux3Offset),
    -- Zero spare capacity and trailing alignment padding
    -- `[headerBytes + sizeParam .. allocationLocal)` derived from the exact
    -- `allocationLocal` passed to `ResidentAllocator.allocateName`, clearing
    -- stale free-list links and previous payload bytes on block reuse.
    .i32Const .uint32 (u32 headerBytes),
    .localGet sizeParam,
    .i32Add,
    .localSet destinationCursorLocal,
    .loop zeroTailLoopLabel [
      .localGet destinationCursorLocal,
      .localGet allocationLocal,
      .i32LtU,
      .ifElse [
        .localGet addressLocal,
        .localGet destinationCursorLocal,
        .i32Add,
        .i32Const .uint32 0,
        .i32Store8 .uint32 0,
        .localGet destinationCursorLocal,
        .i32Const .uint32 1,
        .i32Add,
        .localSet destinationCursorLocal,
        .br zeroTailLoopLabel] []],
    .localGet addressLocal,
    .ret] }

def retypeObjectFunction : Function := {
  name := retypeObjectName
  params := #[(rawParam, .uint32)]
  results := #[.object]
  locals := #[(rawLocal, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .object)]
  body := [.localGet rawParam] ++ retypeRaw .object objectResultLocal }

def decodeNatural32Function : Function := {
  name := decodeNatural32Name
  params := #[(rawParam, .tobject)]
  results := #[.uint32]
  locals := #[]
  body := [
    .localGet rawParam,
    .call (.declaration ResidentNumeric.validateNaturalName),
    .localGet rawParam,
    .call (.declaration ResidentNumeric.naturalHighName),
    .i32Const .uint32 0,
    .i32Eq,
    .ifElse [] [.unreachable],
    .localGet rawParam,
    .call (.declaration ResidentNumeric.naturalLowName),
    .ret] }

def copyBytesFunction : Function := {
  name := copyBytesName
  params := #[(destinationParam, .uint32), (sourceParam, .uint32),
    (countParam, .uint32)]
  results := #[]
  locals := #[]
  body := [
    .localGet sourceParam,
    .localGet destinationParam,
    .i32LtU,
    .ifElse [
      .loop copyBackwardLoopLabel [
        .localGet countParam,
        .i32Const .uint32 0,
        .i32Eq,
        .ifElse [.ret] [],
        .localGet countParam,
        .i32Const .uint32 1,
        .i32Sub,
        .localSet countParam,
        .localGet destinationParam,
        .localGet countParam,
        .i32Add,
        .localGet sourceParam,
        .localGet countParam,
        .i32Add,
        .i32Load8U .uint32 0,
        .i32Store8 .uint32 0,
        .br copyBackwardLoopLabel]]
      [.loop copyLoopLabel [
        .localGet countParam,
        .i32Const .uint32 0,
        .i32Eq,
        .ifElse [.ret] [],
        .localGet destinationParam,
        .localGet sourceParam,
        .i32Load8U .uint32 0,
        .i32Store8 .uint32 0,
        .localGet destinationParam,
        .i32Const .uint32 1,
        .i32Add,
        .localSet destinationParam,
        .localGet sourceParam,
        .i32Const .uint32 1,
        .i32Add,
        .localSet sourceParam,
        .localGet countParam,
        .i32Const .uint32 1,
        .i32Sub,
        .localSet countParam,
        .br copyLoopLabel]]] }

/-- Consume one ByteArray reference after copying it to a fresh destination. -/
private def releaseConsumedFunctionFor (validation : InputValidation) : Function := {
  name := releaseConsumedName
  params := #[(destinationParam, .object)]
  results := #[]
  locals := #[(addressLocal, .uint32), (flagsLocal, .uint32),
    (refCountLocal, .uint32)]
  body := validateByteArrayInput validation destinationParam ++ [
    .localGet destinationParam,
    .i32Const .uint32 0,
    .i32Add,
    .localSet addressLocal,
    .localGet addressLocal,
    .i32Load .uint32 (u32 headerFlagsOffset),
    .localSet flagsLocal,
    .localGet flagsLocal,
    .i32Const .uint32 persistentFlag,
    .i32And] ++ equalsConst .uint32 persistentFlag ++ [
    .ifElse [.ret] [],
    .localGet addressLocal,
    .i32Load .uint32 (u32 headerRefCountOffset),
    .localSet refCountLocal] ++
    trapWhenTrue ([.localGet refCountLocal] ++ equalsConst .uint32 0) ++ [
    .i32Const .uint32 1,
    .localGet refCountLocal,
    .i32LtU,
    .ifElse [
      .i32Const .uint32 stickyRefCountThresholdU32,
      .localGet refCountLocal,
      .i32LtU,
      .ifElse [.ret] [
        .localGet addressLocal,
        .localGet refCountLocal,
        .i32Const .uint32 1,
        .i32Sub,
        .i32Store .uint32 (u32 headerRefCountOffset),
        .ret]] [],
    .localGet addressLocal,
    .i32Const .uint32 ObjectKind.freed.code,
    .i32Store .uint32 (u32 headerKindOffset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerFlagsOffset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerRefCountOffset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerAux0Offset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerAux1Offset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerAux2Offset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerAux3Offset),
    .localGet addressLocal,
    .call (.declaration ResidentAllocator.recycleName),
    .ret] }

def releaseConsumedFunction : Function := releaseConsumedFunctionFor .checked

private def sizeFunctionFor (validation : InputValidation) : Function := {
  name := externalName `ByteArray.size
  params := #[(sourceParam, .object)]
  results := #[.tagged]
  locals := #[(sizeLocal, .uint32), (rawLocal, .uint32),
    (savedScratchLocal, .uint32), (taggedResultLocal, .tagged)]
  body := validateByteArrayInput validation sourceParam ++ [
    .localGet sourceParam,
    .i32Load .uint32 (u32 headerAux1Offset),
    .localSet sizeLocal,
    .localGet sizeLocal,
    .i32Const .uint32 0,
    .call (.declaration ResidentNumeric.makeNaturalName)] ++
    retypeRaw .tagged taggedResultLocal }

def sizeFunction : Function := sizeFunctionFor .checked

private def requireLiveNatural (value : FVarId) : List Instruction :=
  requireHeapAddress value ++
  (load32 value headerFlagsOffset ++ equalsConst .uint32 liveFlag ++
    [.ifElse
      (trapWhenTrue (load32 value headerRefCountOffset ++
        equalsConst .uint32 0))
      (trapUnlessTrue (load32 value headerFlagsOffset ++
          equalsConst .uint32 (persistentFlag + liveFlag)) ++
        trapWhenTrue (load32 value headerRefCountOffset))]) ++
  trapUnlessTrue (load32 value headerKindOffset ++
    equalsConst .uint32 ObjectKind.natural.code) ++
  trapUnlessTrue (load32 value headerAux0Offset ++
    equalsConst .uint32 bigNaturalMarker) ++
  trapWhenTrue (load32 value headerAux3Offset) ++
  trapWhenTrue (load32 value headerAux1Offset ++ equalsConst .uint32 0)

/-- Decode a requested ByteArray capacity Nat. Malformed Nats trap unmarked;
valid Nats `≥ 2^32` (one-limb with nonzero high word or multi-limb) trap
through `ResidentAllocator.oomTrapName`. -/
private def decodeRequestedCapacity : List Instruction := [
  .localGet capacityParam,
  .i32Const .uint32 1,
  .i32And,
  .ifElse
    [.localGet capacityParam,
      .i32Const .uint32 1,
      .i32ShrU,
      .localSet capacityLocal]
    (requireLiveNatural capacityParam ++
      load32 capacityParam headerAux1Offset ++ equalsConst .uint32 1 ++ [
      .ifElse
        (trapUnlessTrue (load32 capacityParam headerAllocationBytesOffset ++
            equalsConst .uint32 (u32 (headerBytes + naturalLimbBytes))) ++
          load32 capacityParam (headerBytes + 4) ++ equalsConst .uint32 0 ++ [
          .ifElse
            (trapUnlessTrue ([
              .i32Const .uint32 (u32 maxImmediatePayload)] ++
              load32 capacityParam headerBytes ++ [.i32LtU]) ++
              load32 capacityParam headerBytes ++ [.localSet capacityLocal])
            [.call (.declaration ResidentAllocator.oomTrapName)]])
        [.call (.declaration ResidentAllocator.oomTrapName)]])]

def emptyWithCapacityFunction : Function := {
  name := externalName `ByteArray.emptyWithCapacity
  params := #[(capacityParam, .tobject)]
  results := #[.object]
  locals := #[(capacityLocal, .uint32), (addressLocal, .uint32),
    (rawLocal, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .object)]
  body := decodeRequestedCapacity ++ [
    .i32Const .uint32 0,
    .localGet capacityLocal,
    .call (.declaration allocateName),
    .call (.declaration retypeObjectName),
    .ret] }

private def requireArray : List Instruction :=
  requireHeapAddress arrayParam ++
  trapUnlessTrue (load32 arrayParam headerKindOffset ++
    equalsConst .uint32 ObjectKind.opaque.code) ++
  (load32 arrayParam headerFlagsOffset ++ equalsConst .uint32 liveFlag ++
    [.ifElse
      (trapWhenTrue (load32 arrayParam headerRefCountOffset ++
        equalsConst .uint32 0))
      (trapUnlessTrue (load32 arrayParam headerFlagsOffset ++
          equalsConst .uint32 (persistentFlag + liveFlag)) ++
        trapWhenTrue (load32 arrayParam headerRefCountOffset))]) ++
  trapUnlessTrue (load32 arrayParam headerAux0Offset ++
    equalsConst .uint32 ResidentArray.arrayMarker) ++
  trapWhenTrue (load32 arrayParam headerAux3Offset) ++
  trapWhenTrue (load32 arrayParam headerAux2Offset ++
    load32 arrayParam headerAux1Offset ++ [.i32LtU])

private def captureArrayTobject : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet arrayParam,
  .i32Store .object 0,
  .i32Const .uint32 0,
  .i32Load .tobject 0,
  .localSet arrayTobjectLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0]

def mkFunction : Function := {
  name := externalName `ByteArray.mk
  params := #[(arrayParam, .object)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (sourceCursorLocal, .uint32), (destinationCursorLocal, .uint32),
    (countParam, .uint32), (elementLocal, .tobject),
    (rawLocal, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .object), (arrayTobjectLocal, .tobject)]
  body := requireArray ++ captureArrayTobject ++ [
    .localGet arrayParam,
    .i32Load .uint32 (u32 headerAux1Offset),
    .localSet sizeLocal,
    .localGet sizeLocal,
    .localGet sizeLocal,
    .call (.declaration allocateName),
    .localSet addressLocal,
    .localGet arrayParam,
    .i32Const .uint32 (u32 headerBytes),
    .i32Add,
    .localSet sourceCursorLocal,
    .localGet addressLocal,
    .i32Const .uint32 (u32 headerBytes),
    .i32Add,
    .localSet destinationCursorLocal,
    .i32Const .uint32 0,
    .localSet countParam,
    .loop packLoopLabel [
      .localGet countParam,
      .localGet sizeLocal,
      .i32LtU,
      .ifElse [
        .localGet sourceCursorLocal,
        .i32Load .tobject 0,
        .localSet elementLocal,
        .localGet destinationCursorLocal,
        .localGet elementLocal,
        .call (.declaration ResidentScalarBox.unboxUInt8Name),
        .i32Store8 .uint8 0,
        .localGet sourceCursorLocal,
        .i32Const .uint32 (u32 target.semanticSlotBytes),
        .i32Add,
        .localSet sourceCursorLocal,
        .localGet destinationCursorLocal,
        .i32Const .uint32 1,
        .i32Add,
        .localSet destinationCursorLocal,
        .localGet countParam,
        .i32Const .uint32 1,
        .i32Add,
        .localSet countParam,
        .br packLoopLabel] []]] ++
    ResidentRelease.checkedDecrementLocal arrayTobjectLocal ++ [
    .localGet addressLocal,
    .call (.declaration retypeObjectName),
    .ret] }

private def selectReusableDestination : List Instruction := [
  .localGet capacityLocal,
  .localGet newSizeLocal,
  .i32LtU,
  .ifElse [] (
    [.localGet destinationParam,
      .i32Load .uint32 (u32 headerFlagsOffset)] ++
    equalsConst .uint32 liveFlag ++ [
      .ifElse (
        [.localGet destinationParam,
          .i32Load .uint32 (u32 headerRefCountOffset)] ++
        equalsConst .uint32 1 ++ [
          .ifElse [
            .i32Const .uint32 1,
            .localSet reuseLocal] []]) []])]

private def decodeProofNaturalIndex (validation : ProofIndexValidation) :
    List Instruction :=
  match validation with
  | .checked => [
      .localGet indexParam,
      .call (.declaration decodeNatural32Name),
      .localSet indexLocal] ++
      trapUnlessTrue [
        .localGet indexLocal,
        .localGet sizeLocal,
        .i32LtU]
  /-
  Unlike an Array, a byte-packed ByteArray can theoretically have more than
  `2^31 - 1` elements while still fitting wasm32 memory. Preserve the Nat
  representation decode, but consume the erased source proof instead of
  rebuilding its bounds check.
  -/
  | .trusted => [
      .localGet indexParam,
      .call (.declaration decodeNatural32Name),
      .localSet indexLocal]

private def decodeUSizeOffset (validation : ProofIndexValidation)
    (width : Nat) : List Instruction :=
  match validation with
  | .checked =>
      [.localGet indexParam,
        .i64ExtendI32U .uint64,
        .i32WrapI64 .uint32,
        .localSet indexLocal] ++
      trapWhenTrue [
        .localGet sizeLocal,
        .i32Const .uint32 (u32 width),
        .i32LtU] ++
      trapWhenTrue [
        .localGet sizeLocal,
        .i32Const .uint32 (u32 width),
        .i32Sub,
        .localGet indexLocal,
        .i32LtU]
  | .trusted => [
      .localGet indexParam,
      .i64ExtendI32U .uint64,
      .i32WrapI64 .uint32,
      .localSet indexLocal]

private def dataAddress (object index : FVarId) : List Instruction := [
  .localGet object,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localGet index,
  .i32Add]

private def getFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `ByteArray.get
  params := #[(sourceParam, .object), (indexParam, .tobject),
    (proofParam, .erased)]
  results := #[.uint8]
  locals := #[(sizeLocal, .uint32), (indexLocal, .uint32)]
  body := validateByteArrayInput inputValidation sourceParam ++
    (match proofIndexValidation with
    | .checked => [
        .localGet sourceParam,
        .i32Load .uint32 (u32 headerAux1Offset),
        .localSet sizeLocal]
    | .trusted => []) ++
    decodeProofNaturalIndex proofIndexValidation ++
    dataAddress sourceParam indexLocal ++ [
      .i32Load8U .uint8 0,
      .ret] }

def getFunction : Function := getFunctionFor .checked .checked

private def ugetFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation)
    (declaration : Name) (width : Nat)
    (result : AbiKind) (load : Instruction) : Function := {
  name := externalName declaration
  params := #[(sourceParam, .object), (indexParam, .usize),
    (proofParam, .erased)]
  results := #[result]
  locals := #[(sizeLocal, .uint32), (indexLocal, .uint32)]
  body := validateByteArrayInput inputValidation sourceParam ++
    (match proofIndexValidation with
    | .checked => [
        .localGet sourceParam,
        .i32Load .uint32 (u32 headerAux1Offset),
        .localSet sizeLocal]
    | .trusted => []) ++
    decodeUSizeOffset proofIndexValidation width ++
    dataAddress sourceParam indexLocal ++
    [load, .ret] }

def ugetByteFunction : Function :=
  ugetFunctionFor .checked .checked `ByteArray.uget 1 .uint8
    (.i32Load8U .uint8 0)

def ugetUInt32LEFunction : Function :=
  ugetFunctionFor .checked .checked `ByteArray.ugetUInt32LE 4 .uint32
    (.i32Load .uint32 0)

def ugetUInt64LEFunction : Function :=
  ugetFunctionFor .checked .checked `ByteArray.ugetUInt64LE 8 .uint64
    (.i64Load .uint64 0)

private def wideSetFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation)
    (declaration : Name) (width : Nat)
    (valueKind : AbiKind) (store : Instruction) : Function := {
  name := externalName declaration
  params := #[(destinationParam, .object), (indexParam, .usize),
    (valueParam, valueKind), (proofParam, .erased)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (capacityLocal, .uint32), (newSizeLocal, .uint32),
    (reuseLocal, .uint32), (indexLocal, .uint32),
    (rawLocal, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .object)]
  body := validateByteArrayInput inputValidation destinationParam ++ [
    .localGet destinationParam,
    .i32Load .uint32 (u32 headerAux1Offset),
    .localSet sizeLocal,
    .localGet destinationParam,
    .i32Load .uint32 (u32 headerAux2Offset),
    .localSet capacityLocal] ++
    decodeUSizeOffset proofIndexValidation width ++ [
    .localGet sizeLocal,
    .localSet newSizeLocal,
    .i32Const .uint32 0,
    .localSet reuseLocal] ++
    selectReusableDestination ++ [
    .localGet reuseLocal,
    .ifElse
      (dataAddress destinationParam indexLocal ++ [
        .localGet valueParam,
        store,
        .localGet destinationParam,
        .ret])
      ([.localGet sizeLocal,
        .localGet sizeLocal,
        .call (.declaration allocateName),
        .localSet addressLocal,
        .localGet addressLocal,
        .i32Const .uint32 (u32 headerBytes),
        .i32Add,
        .localGet destinationParam,
        .i32Const .uint32 (u32 headerBytes),
        .i32Add,
        .localGet sizeLocal,
        .call (.declaration copyBytesName)] ++
        dataAddress addressLocal indexLocal ++ [
        .localGet valueParam,
        store,
        .localGet destinationParam,
        .call (.declaration releaseConsumedName),
        .localGet addressLocal,
        .call (.declaration retypeObjectName),
        .ret])] }

def usetUInt32LEFunction : Function :=
  wideSetFunctionFor .checked .checked `ByteArray.usetUInt32LE 4 .uint32
    (.i32Store .uint32 0)

def usetUInt64LEFunction : Function :=
  wideSetFunctionFor .checked .checked `ByteArray.usetUInt64LE 8 .uint64
    (.i64Store .uint64 0)

/-- Compute doubled growth capacity clamped to `maxContainerBytes` (`2^31 - 1`),
trapping via marked OOM only when `requiredSize` itself exceeds `maxContainerBytes`. -/
private def selectDoubledCapacity (requiredSize targetCapacity : FVarId) :
    List Instruction :=
  oomWhenTrue [
    .i32Const .uint32 (u32 maxContainerBytes),
    .localGet requiredSize,
    .i32LtU] ++ [
  .localGet requiredSize,
  .localGet requiredSize,
  .i32Add,
  .localSet targetCapacity,
  .i32Const .uint32 (u32 maxContainerBytes),
  .localGet targetCapacity,
  .i32LtU,
  .ifElse [
    .i32Const .uint32 (u32 maxContainerBytes),
    .localSet targetCapacity] []]

private def prepareAppend (validation : InputValidation) : List Instruction :=
  validateByteArrayInput validation destinationParam ++ [
  .localGet destinationParam,
  .i32Load .uint32 (u32 headerAux1Offset),
  .localSet sizeLocal,
  .localGet destinationParam,
  .i32Load .uint32 (u32 headerAux2Offset),
  .localSet capacityLocal,
  .localGet sizeLocal,
  .localGet appendCountLocal,
  .i32Add,
  .localSet newSizeLocal] ++
  oomWhenTrue [
    .localGet newSizeLocal,
    .localGet sizeLocal,
    .i32LtU] ++ [
  .localGet appendCountLocal] ++ equalsConst .uint32 0 ++ [
  .ifElse [.localGet destinationParam, .ret] [],
  .i32Const .uint32 0,
  .localSet reuseLocal] ++
  selectReusableDestination ++ [
  .localGet reuseLocal,
  .ifElse [] (selectDoubledCapacity newSizeLocal newCapacityLocal)]

private def appendByteAddress (object : FVarId) : List Instruction := [
  .localGet object,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localGet sizeLocal,
  .i32Add]

private def pushFunctionFor (validation : InputValidation) : Function := {
  name := externalName `ByteArray.push
  params := #[(destinationParam, .object), (valueParam, .uint8)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (capacityLocal, .uint32), (newSizeLocal, .uint32),
    (newCapacityLocal, .uint32), (appendCountLocal, .uint32),
    (reuseLocal, .uint32), (rawLocal, .uint32),
    (savedScratchLocal, .uint32), (objectResultLocal, .object)]
  body := [
    .i32Const .uint32 1,
    .localSet appendCountLocal] ++ prepareAppend validation ++ [
    .localGet reuseLocal,
    .ifElse
      (appendByteAddress destinationParam ++ [
        .localGet valueParam,
        .i32Store8 .uint8 0,
        .localGet destinationParam,
        .i32Const .uint32 0,
        .i32Add,
        .localGet newSizeLocal,
        .i32Store .uint32 (u32 headerAux1Offset),
        .localGet destinationParam,
        .ret])
      ([.localGet newSizeLocal,
        .localGet newCapacityLocal,
        .call (.declaration allocateName),
        .localSet addressLocal,
        .localGet addressLocal,
        .i32Const .uint32 (u32 headerBytes),
        .i32Add,
        .localGet destinationParam,
        .i32Const .uint32 (u32 headerBytes),
        .i32Add,
        .localGet sizeLocal,
        .call (.declaration copyBytesName)] ++
        appendByteAddress addressLocal ++ [
        .localGet valueParam,
        .i32Store8 .uint8 0,
        .localGet destinationParam,
        .call (.declaration releaseConsumedName),
        .localGet addressLocal,
        .call (.declaration retypeObjectName),
        .ret])] }

def pushFunction : Function := pushFunctionFor .checked

private def appendWideBytes (object loopLabel : FVarId) : List Instruction :=
  appendByteAddress object ++ [.localSet destinationCursorLocal] ++ [
  .loop loopLabel (
    [.localGet appendCountLocal] ++ equalsConst .uint32 0 ++ [
    .ifElse [] [
      .localGet destinationCursorLocal,
      .localGet wideValueLocal,
      .i32WrapI64 .uint8,
      .i32Store8 .uint8 0,
      .localGet destinationCursorLocal,
      .i32Const .uint32 1,
      .i32Add,
      .localSet destinationCursorLocal,
      .localGet wideValueLocal,
      .i64Const .uint64 8,
      .i64ShrU,
      .localSet wideValueLocal,
      .localGet appendCountLocal,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet appendCountLocal,
      .br loopLabel]])]

private def hasEightByteSlack (capacity : FVarId) : List Instruction := [
  .localGet capacity,
  .localGet sizeLocal,
  .i32Sub,
  .i32Const .uint32 8,
  .i32LtU]

/-
Match the native wide-push fast path after `prepareAppend` has established
exclusive reuse.  An eight-byte store may write beyond the new logical size
when fewer than eight bytes are appended, but only into allocated capacity
slack; subsequent logical extension overwrites that slack before exposing it.
Tight-capacity inputs retain the byte-wise reference path.
-/
private def appendWideBytesForReuse (object loopLabel capacity : FVarId) :
    List Instruction :=
  hasEightByteSlack capacity ++ [
    .ifElse
      (appendWideBytes object loopLabel)
      (appendByteAddress object ++ [
        .localGet wideValueLocal,
        .i64Store .uint64 0])]

private def decodeAppendCount (validation : ProofIndexValidation) :
    List Instruction :=
  [.localGet countParam,
    .i64ExtendI32U .uint64,
    .i32WrapI64 .uint32,
    .localSet appendCountLocal] ++
  (match validation with
  | .checked => trapWhenTrue [
      .i32Const .uint32 8,
      .localGet appendCountLocal,
      .i32LtU]
  | .trusted => [])

private def pushUInt64LEFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `ByteArray.pushUInt64LE
  params := #[(destinationParam, .object), (valueParam, .uint64),
    (countParam, .usize), (proofParam, .erased)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (capacityLocal, .uint32), (newSizeLocal, .uint32),
    (newCapacityLocal, .uint32), (appendCountLocal, .uint32),
    (reuseLocal, .uint32), (destinationCursorLocal, .uint32),
    (wideValueLocal, .uint64), (rawLocal, .uint32),
    (savedScratchLocal, .uint32), (objectResultLocal, .object)]
  body := decodeAppendCount proofIndexValidation ++ [
    .localGet valueParam,
    .localSet wideValueLocal] ++ prepareAppend inputValidation ++ [
    .localGet reuseLocal,
    .ifElse
      (appendWideBytesForReuse destinationParam appendLoopLabel
          capacityLocal ++ [
        .localGet destinationParam,
        .i32Const .uint32 0,
        .i32Add,
        .localGet newSizeLocal,
        .i32Store .uint32 (u32 headerAux1Offset),
        .localGet destinationParam,
        .ret])
      ([.localGet newSizeLocal,
        .localGet newCapacityLocal,
        .call (.declaration allocateName),
        .localSet addressLocal,
        .localGet addressLocal,
        .i32Const .uint32 (u32 headerBytes),
        .i32Add,
        .localGet destinationParam,
        .i32Const .uint32 (u32 headerBytes),
        .i32Add,
        .localGet sizeLocal,
        .call (.declaration copyBytesName)] ++
        appendWideBytes addressLocal appendAllocatedLoopLabel ++ [
        .localGet destinationParam,
        .call (.declaration releaseConsumedName),
        .localGet addressLocal,
        .call (.declaration retypeObjectName),
        .ret])] }

def pushUInt64LEFunction : Function :=
  pushUInt64LEFunctionFor .checked .checked

/-- Decode a canonical `Nat` into a `uint32`, saturating valid naturals
`≥ 2^32` (one-limb with nonzero high word or multi-limb) to `0xFFFFFFFF`.
Because every live wasm32 `ByteArray` has `size ≤ 2^32 - 40 < 0xFFFFFFFF`,
saturating `srcOff`, `destOff`, and `len` at `0xFFFFFFFF` is exact for
`ByteArray.copySlice` bounds and clamping. -/
private def decodeSaturatingNatural32 (value dest : FVarId) : List Instruction := [
  .localGet value,
  .i32Const .uint32 1,
  .i32And,
  .ifElse
    [.localGet value,
      .i32Const .uint32 1,
      .i32ShrU,
      .localSet dest]
    (requireLiveNatural value ++
      load32 value headerAux1Offset ++ equalsConst .uint32 1 ++ [
      .ifElse
        (trapUnlessTrue (load32 value headerAllocationBytesOffset ++
            equalsConst .uint32 (u32 (headerBytes + naturalLimbBytes))) ++
          load32 value (headerBytes + 4) ++ equalsConst .uint32 0 ++ [
          .ifElse
            (trapUnlessTrue ([
              .i32Const .uint32 (u32 maxImmediatePayload)] ++
              load32 value headerBytes ++ [.i32LtU]) ++
              load32 value headerBytes ++ [.localSet dest])
            [.i32Const .uint32 0xffffffff, .localSet dest]])
        [.i32Const .uint32 0xffffffff, .localSet dest]])]

private def copySliceFunctionFor (validation : InputValidation) : Function := {
  name := externalName `ByteArray.copySlice
  params := #[(sourceParam, .object), (sourceOffsetParam, .tobject),
    (destinationParam, .object), (destinationOffsetParam, .tobject),
    (lengthParam, .tobject), (exactParam, .uint8)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sourceSizeLocal, .uint32),
    (destinationSizeLocal, .uint32), (capacityLocal, .uint32),
    (sourceOffsetLocal, .uint32), (destinationOffsetLocal, .uint32),
    (requestedLengthLocal, .uint32), (copyLengthLocal, .uint32),
    (availableLocal, .uint32), (endLocal, .uint32),
    (newSizeLocal, .uint32), (newCapacityLocal, .uint32),
    (reuseLocal, .uint32),
    (rawLocal, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .object)]
  body := validateByteArrayInput validation sourceParam ++
    validateByteArrayInput validation destinationParam ++ [
    .localGet sourceParam,
    .i32Load .uint32 (u32 headerAux1Offset),
    .localSet sourceSizeLocal,
    .localGet destinationParam,
    .i32Load .uint32 (u32 headerAux1Offset),
    .localSet destinationSizeLocal,
    .localGet destinationParam,
    .i32Load .uint32 (u32 headerAux2Offset),
    .localSet capacityLocal] ++
    decodeSaturatingNatural32 sourceOffsetParam sourceOffsetLocal ++
    decodeSaturatingNatural32 destinationOffsetParam destinationOffsetLocal ++
    decodeSaturatingNatural32 lengthParam requestedLengthLocal ++
    ResidentRelease.checkedDecrementLocal sourceOffsetParam ++
    ResidentRelease.checkedDecrementLocal destinationOffsetParam ++
    ResidentRelease.checkedDecrementLocal lengthParam ++ [
    .localGet sourceSizeLocal,
    .localGet sourceOffsetLocal,
    .i32LtU,
    .ifElse [.localGet destinationParam, .ret] [],
    .localGet sourceSizeLocal,
    .localGet sourceOffsetLocal,
    .i32Sub,
    .localSet availableLocal,
    .localGet availableLocal,
    .localGet requestedLengthLocal,
    .i32LtU,
    .ifElse
      [.localGet availableLocal, .localSet copyLengthLocal]
      [.localGet requestedLengthLocal, .localSet copyLengthLocal],
    .localGet destinationSizeLocal,
    .localGet destinationOffsetLocal,
    .i32LtU,
    .ifElse [.localGet destinationSizeLocal, .localSet destinationOffsetLocal] [],
    .localGet destinationOffsetLocal,
    .localGet copyLengthLocal,
    .i32Add,
    .localSet endLocal] ++
    oomWhenTrue [
      .localGet endLocal,
      .localGet destinationOffsetLocal,
      .i32LtU] ++ [
    .localGet destinationSizeLocal,
    .localSet newSizeLocal,
    .localGet destinationSizeLocal,
    .localGet endLocal,
    .i32LtU,
    .ifElse [.localGet endLocal, .localSet newSizeLocal] [],
    .i32Const .uint32 0,
    .localSet reuseLocal] ++
    selectReusableDestination ++ [
    .localGet reuseLocal,
    .ifElse [] (
      oomWhenTrue [
        .i32Const .uint32 (u32 maxContainerBytes),
        .localGet newSizeLocal,
        .i32LtU] ++ [
      .localGet exactParam,
      .i32Const .uint8 0,
      .i32Eq,
      .ifElse (selectDoubledCapacity newSizeLocal newCapacityLocal) [
        .localGet newSizeLocal,
        .localSet newCapacityLocal]]),
    .localGet reuseLocal,
    .ifElse [
      .localGet destinationParam,
      .i32Const .uint32 0,
      .i32Add,
      .localGet newSizeLocal,
      .i32Store .uint32 (u32 headerAux1Offset),
      .localGet destinationParam,
      .i32Const .uint32 (u32 headerBytes),
      .i32Add,
      .localGet destinationOffsetLocal,
      .i32Add,
      .localGet sourceParam,
      .i32Const .uint32 (u32 headerBytes),
      .i32Add,
      .localGet sourceOffsetLocal,
      .i32Add,
      .localGet copyLengthLocal,
      .call (.declaration copyBytesName),
      .localGet destinationParam,
      .ret] [
      .localGet newSizeLocal,
      .localGet newCapacityLocal,
      .call (.declaration allocateName),
      .localSet addressLocal,
      .localGet addressLocal,
      .i32Const .uint32 (u32 headerBytes),
      .i32Add,
      .localGet destinationParam,
      .i32Const .uint32 (u32 headerBytes),
      .i32Add,
      .localGet destinationSizeLocal,
      .call (.declaration copyBytesName),
      .localGet addressLocal,
      .i32Const .uint32 (u32 headerBytes),
      .i32Add,
      .localGet destinationOffsetLocal,
      .i32Add,
      .localGet sourceParam,
      .i32Const .uint32 (u32 headerBytes),
      .i32Add,
      .localGet sourceOffsetLocal,
      .i32Add,
      .localGet copyLengthLocal,
      .call (.declaration copyBytesName),
      .localGet destinationParam,
      .call (.declaration releaseConsumedName),
      .localGet addressLocal,
      .call (.declaration retypeObjectName),
      .ret]] }

def copySliceFunction : Function := copySliceFunctionFor .checked

private def functionsFor (validation : CallValidation) : Array Function := #[
  validateFunction,
  expectedAllocationFunction,
  allocateFunction,
  retypeObjectFunction,
  decodeNatural32Function,
  copyBytesFunction,
  releaseConsumedFunctionFor validation.input,
  getFunctionFor validation.input validation.proofIndex,
  ugetFunctionFor validation.input validation.proofIndex
    `ByteArray.uget 1 .uint8 (.i32Load8U .uint8 0),
  ugetFunctionFor validation.input validation.proofIndex
    `ByteArray.ugetUInt32LE 4 .uint32 (.i32Load .uint32 0),
  ugetFunctionFor validation.input validation.proofIndex
    `ByteArray.ugetUInt64LE 8 .uint64 (.i64Load .uint64 0),
  wideSetFunctionFor validation.input validation.proofIndex
    `ByteArray.usetUInt32LE 4 .uint32 (.i32Store .uint32 0),
  wideSetFunctionFor validation.input validation.proofIndex
    `ByteArray.usetUInt64LE 8 .uint64 (.i64Store .uint64 0),
  pushFunctionFor validation.input,
  pushUInt64LEFunctionFor validation.input validation.proofIndex,
  copySliceFunctionFor validation.input,
  sizeFunctionFor validation.input,
  mkFunction,
  emptyWithCapacityFunction]

/-- Checked helper bodies used by the standalone/public ByteArray surface. -/
def functions : Array Function := functionsFor checkedCalls

private def inputValidatorDelta (param : FVarId)
    (checked trusted : Function) : Bool :=
  let validation := validateByteArrayInput .checked param
  checked.body.take validation.length == validation &&
    checked.body.drop validation.length == trusted.body

private def inputValidatorAfterPrefixDelta (prefixLength : Nat)
    (param : FVarId) (checked trusted : Function) : Bool :=
  let validation := validateByteArrayInput .checked param
  checked.body.take prefixLength == trusted.body.take prefixLength &&
    (checked.body.drop prefixLength).take validation.length == validation &&
    (checked.body.drop (prefixLength + validation.length)) ==
      trusted.body.drop prefixLength

#guard inputValidatorDelta sourceParam
  (sizeFunctionFor .checked) (sizeFunctionFor .trusted)
#guard inputValidatorDelta destinationParam
  (releaseConsumedFunctionFor .checked) (releaseConsumedFunctionFor .trusted)
#guard inputValidatorAfterPrefixDelta 2 destinationParam
  (pushFunctionFor .checked) (pushFunctionFor .trusted)

private def callsInputValidator : Instruction → Bool
  | .call (.declaration declaration) =>
      declaration == validateName
  | _ => false

private def trustedProofIndexedFunctions : Array Function := #[
  getFunctionFor .trusted .trusted,
  ugetFunctionFor .trusted .trusted
    `ByteArray.uget 1 .uint8 (.i32Load8U .uint8 0),
  ugetFunctionFor .trusted .trusted
    `ByteArray.ugetUInt32LE 4 .uint32 (.i32Load .uint32 0),
  ugetFunctionFor .trusted .trusted
    `ByteArray.ugetUInt64LE 8 .uint64 (.i64Load .uint64 0),
  wideSetFunctionFor .trusted .trusted
    `ByteArray.usetUInt32LE 4 .uint32 (.i32Store .uint32 0),
  wideSetFunctionFor .trusted .trusted
    `ByteArray.usetUInt64LE 8 .uint64 (.i64Store .uint64 0),
  pushUInt64LEFunctionFor .trusted .trusted]

#guard trustedProofIndexedFunctions.all fun function =>
  !function.body.any callsInputValidator

#guard (getFunctionFor .trusted .trusted).body.take 3 ==
  decodeProofNaturalIndex .trusted
#guard (ugetFunctionFor .trusted .trusted
  `ByteArray.uget 1 .uint8 (.i32Load8U .uint8 0)).body.take 4 ==
  decodeUSizeOffset .trusted 1
#guard (pushUInt64LEFunctionFor .trusted .trusted).body.take 4 ==
  decodeAppendCount .trusted

private partial def instructionContains (target : Instruction) :
    Instruction → Bool
  | instruction@(.block _ body) | instruction@(.loop _ body) =>
      instruction == target || body.any (instructionContains target)
  | instruction@(.ifElse thenBody elseBody) =>
      instruction == target || thenBody.any (instructionContains target) ||
        elseBody.any (instructionContains target)
  | instruction => instruction == target

#guard (pushUInt64LEFunctionFor .trusted .trusted).body.any
  (instructionContains (.i64Store .uint64 0))
#guard (pushUInt64LEFunctionFor .trusted .trusted).body.any
  (instructionContains (.i32Store8 .uint8 0))

def expectedSignature? (declaration : Name) : Option Signature :=
  if declaration == `ByteArray.copySlice then
    some {
      params := #[.object, .tobject, .object, .tobject, .tobject, .uint8]
      results := #[.object] }
  else if declaration == `ByteArray.size then
    some { params := #[.object], results := #[.tagged] }
  else if declaration == `ByteArray.mk then
    some { params := #[.object], results := #[.object] }
  else if declaration == `ByteArray.emptyWithCapacity then
    some { params := #[.tobject], results := #[.object] }
  else if declaration == `ByteArray.usetUInt32LE then
    some {
      params := #[.object, .usize, .uint32, .erased]
      results := #[.object] }
  else if declaration == `ByteArray.usetUInt64LE then
    some {
      params := #[.object, .usize, .uint64, .erased]
      results := #[.object] }
  else if declaration == `ByteArray.ugetUInt64LE then
    some {
      params := #[.object, .usize, .erased]
      results := #[.uint64] }
  else if declaration == `ByteArray.pushUInt64LE then
    some {
      params := #[.object, .uint64, .usize, .erased]
      results := #[.object] }
  else if declaration == `ByteArray.get then
    some {
      params := #[.object, .tobject, .erased]
      results := #[.uint8] }
  else if declaration == `ByteArray.ugetUInt32LE then
    some {
      params := #[.object, .usize, .erased]
      results := #[.uint32] }
  else if declaration == `ByteArray.uget then
    some {
      params := #[.object, .usize, .erased]
      results := #[.uint8] }
  else if declaration == `ByteArray.push then
    some { params := #[.object, .uint8], results := #[.object] }
  else none

private def rewriteInstruction (declarations : Array Name) :
    Instruction → Instruction :=
  Instruction.mapCalls (fun n => if declarations.contains n then externalName n else n) (fun _ => none)

private def internalizeSelected (module : Module) (declarations : Array Name)
    (callValidation : CallValidation) (validate : Bool) :
    Except LinkError Module := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  unless module.functions.any (·.name == ResidentAllocator.allocateName) &&
      module.functions.any (·.name == ResidentAllocator.recycleName) &&
      module.functions.any (·.name == ResidentAllocator.oomTrapName) do
    throw .missingAllocator
  unless !declarations.contains `ByteArray.size ||
      module.functions.any (·.name == ResidentNumeric.makeNaturalName) do
    throw (.missingNumericHelper ResidentNumeric.makeNaturalName)
  if declarations.contains `ByteArray.emptyWithCapacity ||
      declarations.contains `ByteArray.copySlice ||
      declarations.contains `ByteArray.get then
    for name in #[ResidentNumeric.validateNaturalName,
        ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName] do
      unless module.functions.any (·.name == name) do
        throw (.missingNumericHelper name)
  if declarations.contains `ByteArray.mk then
    unless module.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) do
      throw (.missingScalarHelper ResidentScalarBox.unboxUInt8Name)
  if declarations.contains `ByteArray.mk || declarations.contains `ByteArray.copySlice then
    unless module.functions.any (·.name == ResidentRelease.decrementOnceName) do
      throw (.missingOwnershipHelper ResidentRelease.decrementOnceName)
  let selectedExternalHelperNames := declarations.map externalName
  let selectedHelperNames :=
    selectedInternalHelperNames declarations callValidation ++
      selectedExternalHelperNames
  for name in selectedHelperNames do
    if module.imports.any (·.declaration? == some name) ||
        module.functions.any (·.name == name) || module.exports.contains name then
      throw (.reservedDeclaration name)
  for declaration in declarations do
    let imports := module.imports.filter (·.declaration? == some declaration)
    unless imports.size == 1 do
      throw (.missingExternal declaration)
    let some signature := expectedSignature? declaration |
      throw (.incompatibleExternal declaration)
    unless signature.params == imports[0]!.signature.params &&
        Fir.Wasm.kindsRefine signature.results imports[0]!.signature.results do
      throw (.incompatibleExternal declaration)
  let linkedFunctions := module.functions.map fun function =>
    { function with body := function.body.map (rewriteInstruction declarations) }
  let selectedFunctions := (functionsFor callValidation).filter fun function =>
    selectedHelperNames.contains function.name
  let linkedFunctions := linkedFunctions ++ selectedFunctions
  let imports := module.imports.filter fun import_ =>
    match import_.declaration? with
    | some declaration => !declarations.contains declaration
    | none => true
  let result : Module := {
    module with
    functions := linkedFunctions
    imports
    exports := selectedHelperNames.foldl Fir.Wasm.addUnique module.exports
    runtimeOperations := Fir.Wasm.collectRuntimeOps linkedFunctions }
  if validate then
    match Fir.Wasm.validateModule result with
    | .ok () => return result
    | .error error => throw (.invalidOutput error)
  else return result

/-- Internalize exactly the supported ByteArray operations present. -/
def internalizeAvailable (module : Module) (validate : Bool := true) : Except LinkError Module :=
  let declarations := externalDeclarations.filter fun declaration =>
    module.imports.any (·.declaration? == some declaration)
  if declarations.isEmpty then pure module else do
    let module ← if !declarations.contains `ByteArray.mk ||
        module.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) then
      pure module
    else
      ResidentScalarBox.internalizeOperations module #[.unbox .uint8] validate
        |>.mapError .scalarHelperLink
    internalizeSelected module declarations checkedCalls validate

/--
Internalize the ByteArray operations imported by a typed closed application.
The generated bodies consume the resident ByteArray invariant and erased proof
premises, while retaining dynamic slice, overflow, ownership, uniqueness, and
copy-on-write behavior. Raw/public callers use `internalizeAvailable`.
-/
def internalizeAvailableTrusted (module : Module) (validate : Bool := true) :
    Except LinkError Module :=
  let declarations := externalDeclarations.filter fun declaration =>
    module.imports.any (·.declaration? == some declaration)
  if declarations.isEmpty then pure module else do
    let module ← if !declarations.contains `ByteArray.mk ||
        module.functions.any (·.name == ResidentScalarBox.unboxUInt8Name) then
      pure module
    else
      ResidentScalarBox.internalizeOperations module #[.unbox .uint8] validate
        |>.mapError .scalarHelperLink
    internalizeSelected module declarations trustedCalls validate

private def externalTypes (declaration : Name) : ExternalTypes :=
  if declaration == `ByteArray.copySlice then
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.tobject,
        LCNF.ImpureType.object, LCNF.ImpureType.tobject,
        LCNF.ImpureType.tobject, LCNF.ImpureType.uint8],
      result := LCNF.ImpureType.object }
  else if declaration == `ByteArray.size then
    { params := #[LCNF.ImpureType.object], result := LCNF.ImpureType.tagged }
  else if declaration == `ByteArray.mk then
    { params := #[LCNF.ImpureType.object], result := LCNF.ImpureType.object }
  else if declaration == `ByteArray.emptyWithCapacity then
    { params := #[LCNF.ImpureType.tobject], result := LCNF.ImpureType.object }
  else if declaration == `ByteArray.usetUInt32LE then
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.usize,
        LCNF.ImpureType.uint32, LCNF.ImpureType.erased],
      result := LCNF.ImpureType.object }
  else if declaration == `ByteArray.usetUInt64LE then
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.usize,
        LCNF.ImpureType.uint64, LCNF.ImpureType.erased],
      result := LCNF.ImpureType.object }
  else if declaration == `ByteArray.ugetUInt64LE then
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.usize,
        LCNF.ImpureType.erased], result := LCNF.ImpureType.uint64 }
  else if declaration == `ByteArray.pushUInt64LE then
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.uint64,
        LCNF.ImpureType.usize, LCNF.ImpureType.erased],
      result := LCNF.ImpureType.object }
  else if declaration == `ByteArray.get then
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.tobject,
        LCNF.ImpureType.erased], result := LCNF.ImpureType.uint8 }
  else if declaration == `ByteArray.ugetUInt32LE then
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.usize,
        LCNF.ImpureType.erased], result := LCNF.ImpureType.uint32 }
  else if declaration == `ByteArray.uget then
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.usize,
        LCNF.ImpureType.erased], result := LCNF.ImpureType.uint8 }
  else
    { params := #[LCNF.ImpureType.object, LCNF.ImpureType.uint8],
      result := LCNF.ImpureType.object }

private def externalImport (declaration : Name) : Import := {
  key := .external declaration
  moduleName := "lean.extern"
  itemName := declaration.toString
  signature := (expectedSignature? declaration).get!
  externalTypes? := some (externalTypes declaration) }

private def scalarPrerequisiteFunction : Function := {
  name := scalarPrerequisiteName
  params := #[(rawParam, .tobject)]
  results := #[.uint8]
  locals := #[]
  body := [
    .localGet rawParam,
    .call (.runtime (.unbox .uint8)),
    .ret] }

private def residentExampleInput : Except String Module := do
  let numeric ← ResidentNumeric.residentExampleModule
  let unboxOperation : RuntimeOp := .unbox .uint8
  let scalarInput : Module := {
    numeric with
    imports := numeric.imports.push (Fir.Wasm.runtimeImport numeric.imports.size
      unboxOperation)
    functions := numeric.functions.push scalarPrerequisiteFunction
    runtimeOperations := numeric.runtimeOperations.push unboxOperation }
  let scalar ← ResidentScalarBox.internalizeAvailable scalarInput
    |>.mapError fun error => s!"byte-array scalar prerequisite: {repr error}"
  return {
    scalar with
    imports := scalar.imports ++ externalDeclarations.map externalImport }

def residentExampleModule : Except String Module := do
  let module ← residentExampleInput
  internalizeSelected module externalDeclarations checkedCalls true
    |>.mapError fun error => s!"byte-array: {repr error}"

def residentTrustedExampleModule : Except String Module := do
  let module ← residentExampleInput
  internalizeSelected module externalDeclarations trustedCalls true
    |>.mapError fun error => s!"trusted byte-array: {repr error}"

def manifest : Json :=
  Json.mkObj [
    ("entries", Json.arr <| externalDeclarations.map fun declaration =>
      Json.mkObj [
        ("sourceEntry", declaration.toString),
        ("entry", externalName declaration |>.toString)]),
    ("layout", "fir.wasm.byte-array/v2"),
    ("ownership", "module-owned Lean reference counts; copied host output"),
    ("imports", Json.arr #[]),
    ("status", "generation-ready; W6 ByteArray contract proofs pending")]

#guard match residentExampleModule with
  | .ok module =>
      module.imports.isEmpty && module.runtimeOperations.isEmpty &&
      (externalDeclarations.all fun declaration =>
        module.exports.contains (externalName declaration)) &&
      module.memory == some ResidentRuntime.residentMemory &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false

#guard match residentTrustedExampleModule with
  | .ok module =>
      module.imports.isEmpty && module.runtimeOperations.isEmpty &&
      (externalDeclarations.all fun declaration =>
        module.exports.contains (externalName declaration)) &&
      !(module.functions.any fun function => function.name == validateName) &&
      !module.exports.contains validateName &&
      module.memory == some ResidentRuntime.residentMemory &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false

/-- Shared-copy capacity chosen by `wideSetFunctionFor` and exact
`copySliceFunctionFor` for a copy resulting in `newSize` bytes. -/
def sharedExactCapacity (newSize : Nat) : Nat := newSize

/-- Shared-copy capacity chosen by `prepareAppend` (`push`, `pushUInt64LE`) and
non-exact `copySliceFunctionFor` for a copy resulting in `newSize` bytes,
clamped to `maxContainerBytes` (`2^31 - 1`). -/
def sharedGrowthCapacity (newSize : Nat) : Nat :=
  min (2 * newSize) maxContainerBytes

theorem sharedByteArrayAllocation_le (newSize capacity : Nat)
    (hcap : capacity ≤ 2 * newSize) :
    align8 (headerBytes + capacity) ≤ 48 + 2 * newSize := by
  simp only [align8, headerBytes]; omega

theorem sharedExactCapacity_allocation_le (newSize : Nat) :
    align8 (headerBytes + sharedExactCapacity newSize) ≤ 48 + 2 * newSize :=
  sharedByteArrayAllocation_le newSize (sharedExactCapacity newSize)
    (by simp only [sharedExactCapacity]; omega)

theorem sharedGrowthCapacity_allocation_le (newSize : Nat) :
    align8 (headerBytes + sharedGrowthCapacity newSize) ≤ 48 + 2 * newSize :=
  sharedByteArrayAllocation_le newSize (sharedGrowthCapacity newSize)
    (by simp only [sharedGrowthCapacity]; omega)

private def containsSequence (needle haystack : List Instruction) : Bool :=
  match haystack with
  | [] => needle.isEmpty
  | _ :: tail =>
      haystack.take needle.length == needle || containsSequence needle tail
termination_by haystack.length

#guard #[wideSetFunctionFor .checked .checked `ByteArray.usetUInt32LE 4 .uint32
      (.i32Store .uint32 0),
    wideSetFunctionFor .trusted .trusted `ByteArray.usetUInt32LE 4 .uint32
      (.i32Store .uint32 0),
    wideSetFunctionFor .checked .checked `ByteArray.usetUInt64LE 8 .uint64
      (.i64Store .uint64 0),
    wideSetFunctionFor .trusted .trusted `ByteArray.usetUInt64LE 8 .uint64
      (.i64Store .uint64 0)].all fun function =>
  function.body.any fun instruction =>
    match instruction with
    | .ifElse _ elseBody =>
        elseBody.take 3 == [
          .localGet sizeLocal,
          .localGet sizeLocal,
          .call (.declaration allocateName)]
    | _ => false

#guard #[prepareAppend .checked, prepareAppend .trusted].all fun body =>
  !containsSequence [.localGet capacityLocal, .localSet newCapacityLocal] body &&
    containsSequence (selectReusableDestination ++ [
      .localGet reuseLocal,
      .ifElse [] (selectDoubledCapacity newSizeLocal newCapacityLocal)]) body

#guard #[copySliceFunctionFor .checked, copySliceFunctionFor .trusted].all
  fun function =>
    !containsSequence [.localGet capacityLocal, .localSet newCapacityLocal]
      function.body &&
      containsSequence (selectReusableDestination ++ [
        .localGet reuseLocal,
        .ifElse [] (
          oomWhenTrue [
            .i32Const .uint32 (u32 maxContainerBytes),
            .localGet newSizeLocal,
            .i32LtU] ++ [
          .localGet exactParam,
          .i32Const .uint8 0,
          .i32Eq,
          .ifElse (selectDoubledCapacity newSizeLocal newCapacityLocal) [
            .localGet newSizeLocal,
            .localSet newCapacityLocal]])]) function.body

#guard sharedExactCapacity 1 == 1 && sharedExactCapacity 1 ≤ 2
#guard sharedGrowthCapacity 2 == 4 && sharedGrowthCapacity 2 ≤ 2 * 2
#guard sharedGrowthCapacity 11 == 22 && sharedGrowthCapacity 11 ≤ 2 * 11
#guard sharedGrowthCapacity (2 ^ 30 + 1) == maxContainerBytes
#guard allocateFunction.body.any
  (instructionContains (.i32Const .uint32 (u32 maxContainerBytes)))
#guard allocateFunction.body.any fun
  | .loop label _ => label == zeroTailLoopLabel
  | _ => false
#guard #[allocateFunction.body, emptyWithCapacityFunction.body,
    prepareAppend .checked, (copySliceFunctionFor .checked).body].all fun body =>
  body.any (instructionContains (.call (.declaration ResidentAllocator.oomTrapName)))
#guard !validateFunction.body.any
  (instructionContains (.call (.declaration ResidentAllocator.oomTrapName)))
#guard !expectedAllocationFunction.body.any
  (instructionContains (.call (.declaration ResidentAllocator.oomTrapName)))

end Fir.Wasm.Emit.ResidentByteArray
