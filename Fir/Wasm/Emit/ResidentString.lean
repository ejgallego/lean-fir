module

public import Fir.Wasm.Emit.ResidentContainerLayout
public import Fir.Wasm.Emit.ResidentLiteral
public import Fir.Wasm.Emit.ResidentBigNumeric
public import Fir.Wasm.Emit.ResidentNumeric
public import Fir.Wasm.Emit.ResidentReferenceCount
public import Fir.Wasm.Emit.ResidentRelease
public import Fir.Wasm.Emit.ResidentScalarBox
meta import Fir.Wasm.Emit.ResidentContainerLayout
meta import Fir.Wasm.Emit.ResidentLiteral
meta import Fir.Wasm.Emit.ResidentBigNumeric
meta import Fir.Wasm.Emit.ResidentNumeric
meta import Fir.Wasm.Emit.ResidentReferenceCount
meta import Fir.Wasm.Emit.ResidentRelease
meta import Fir.Wasm.Emit.ResidentScalarBox

@[expose] public section

namespace Fir.Wasm.Emit.ResidentString

open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.Wasm.Emit.ResidentContainerLayout (maxContainerBytes zeroTailBytesBody)
open Lean
open Lean.Compiler

/-!
# Wasm-resident `prettyM` UTF-8 frontier

This generation slice internalizes the String declarations selected by a
captured source closure. It consumes and produces the W6 concrete UTF-8 String
layout directly and reuses the resident one-limb Natural helpers for String
positions and results.

The byte walkers use structured Wasm loops. Their stack usage is therefore
independent of String size while preserving the same concrete W6 layout and
helper signatures.

The helper is intentionally independent from its W6 refinement theorem.
-/

inductive LinkError where
  | invalidInput (error : SymbolicError)
  | missingAllocator
  | missingNumericHelper (name : Name)
  | missingOwnershipHelper (name : Name)
  | reservedDeclaration (name : Name)
  | missingExternal (name : Name)
  | incompatibleExternal (name : Name)
  | incompatibleMemory
  | invalidOutput (error : SymbolicError)
  deriving Inhabited, Repr

private def u32 (value : Nat) : UInt32 := UInt32.ofNat value

private def sourceParam : FVarId := ⟨`source⟩
private def leftParam : FVarId := ⟨`left⟩
private def rightParam : FVarId := ⟨`right⟩
private def codePointParam : FVarId := ⟨`codePoint⟩
private def proofParam : FVarId := ⟨`proof⟩
private def countParam : FVarId := ⟨`count⟩
private def positionParam : FVarId := ⟨`position⟩
private def beginParam : FVarId := ⟨`begin⟩
private def endParam : FVarId := ⟨`end⟩
private def rawParam : FVarId := ⟨`raw⟩
private def byteCountParam : FVarId := ⟨`byteCount⟩
private def capacityParam : FVarId := ⟨`capacity⟩
private def destinationParam : FVarId := ⟨`destination⟩
private def indexParam : FVarId := ⟨`index⟩
private def widthParam : FVarId := ⟨`width⟩
private def byte0Param : FVarId := ⟨`byte0⟩
private def byte1Param : FVarId := ⟨`byte1⟩
private def byte2Param : FVarId := ⟨`byte2⟩
private def byte3Param : FVarId := ⟨`byte3⟩
private def usizeParam : FVarId := ⟨`usize⟩
private def listParam : FVarId := ⟨`list⟩
private def leftPositionParam : FVarId := ⟨`leftPosition⟩
private def rightPositionParam : FVarId := ⟨`rightPosition⟩
private def lengthParam : FVarId := ⟨`length⟩

private def copyBytesLoop : FVarId := ⟨`copyBytesLoop⟩
private def countLeadingLoop : FVarId := ⟨`countLeadingLoop⟩
private def fillCodePointLoop : FVarId := ⟨`fillCodePointLoop⟩
private def findCodePointLoop : FVarId := ⟨`findCodePointLoop⟩
private def stringCompareLoop : FVarId := ⟨`stringCompareLoop⟩
private def stringMemcmpLoop : FVarId := ⟨`stringMemcmpLoop⟩
private def stringPrevLoop : FVarId := ⟨`stringPrevLoop⟩
private def listSizeLoop : FVarId := ⟨`stringOfListSizeLoop⟩
private def listEncodeLoop : FVarId := ⟨`stringOfListEncodeLoop⟩
private def zeroTailAlignLoopLabel : FVarId := ⟨`stringZeroTailAlignLoop⟩
private def zeroTailLoopLabel : FVarId := ⟨`stringZeroTailLoop⟩

private def addressLocal : FVarId := ⟨`address⟩
private def inputAddressLocal : FVarId := ⟨`inputAddress⟩
private def savedScratchLocal : FVarId := ⟨`savedScratch⟩
private def objectResultLocal : FVarId := ⟨`objectResult⟩
private def tobjectResultLocal : FVarId := ⟨`tobjectResult⟩
private def inputTobjectLocal : FVarId := ⟨`inputTobject⟩
private def taggedResultLocal : FVarId := ⟨`taggedResult⟩
private def rawLocal : FVarId := ⟨`rawValue⟩
private def allocationLocal : FVarId := ⟨`allocationBytes⟩
private def capacityLocal : FVarId := ⟨`capacityValue⟩
private def newCapacityLocal : FVarId := ⟨`newCapacity⟩
private def exclusiveLocal : FVarId := ⟨`exclusive⟩
private def reuseLocal : FVarId := ⟨`reuse⟩
private def unitsLocal : FVarId := ⟨`allocationUnits⟩
private def byteLocal : FVarId := ⟨`byte⟩
private def incrementLocal : FVarId := ⟨`increment⟩
private def widthLocal : FVarId := ⟨`widthValue⟩
private def byte0Local : FVarId := ⟨`byte0Value⟩
private def byte1Local : FVarId := ⟨`byte1Value⟩
private def byte2Local : FVarId := ⟨`byte2Value⟩
private def byte3Local : FVarId := ⟨`byte3Value⟩
private def leftLengthLocal : FVarId := ⟨`leftLength⟩
private def rightLengthLocal : FVarId := ⟨`rightLength⟩
private def sourceLengthLocal : FVarId := ⟨`sourceLength⟩
private def totalLengthLocal : FVarId := ⟨`totalLength⟩
private def extraLengthLocal : FVarId := ⟨`extraLength⟩
private def lowLocal : FVarId := ⟨`lowValue⟩
private def highLocal : FVarId := ⟨`highValue⟩
private def limitLocal : FVarId := ⟨`limit⟩
private def remainingLocal : FVarId := ⟨`remaining⟩
private def matchLocal : FVarId := ⟨`matches⟩
private def leadingCountLocal : FVarId := ⟨`leadingCount⟩
private def effectiveEndLocal : FVarId := ⟨`effectiveEnd⟩
private def copyLengthLocal : FVarId := ⟨`copyLength⟩
private def decodeIndexLocal : FVarId := ⟨`decodeIndex⟩
private def decodedCodePointLocal : FVarId := ⟨`decodedCodePoint⟩
private def decimalRemainderLocal : FVarId := ⟨`decimalRemainder⟩
private def decimalLengthLocal : FVarId := ⟨`decimalLength⟩
private def decimalDigitLocal : FVarId := ⟨`decimalDigit⟩
private def listLocal : FVarId := ⟨`listValue⟩
private def tailLocal : FVarId := ⟨`tailValue⟩
private def charLocal : FVarId := ⟨`charValue⟩
private def codePointLocal : FVarId := ⟨`codePointValue⟩
private def cursorLocal : FVarId := ⟨`cursor⟩
private def comparisonResultLocal : FVarId := ⟨`comparisonResult⟩
private def decisionResultLocal : FVarId := ⟨`decisionResult⟩
private def leftPositionLocal : FVarId := ⟨`leftPositionValue⟩
private def rightPositionLocal : FVarId := ⟨`rightPositionValue⟩
private def lengthLocal : FVarId := ⟨`lengthValue⟩

def validateName : Name := `fir_string_validate
def byteLengthName : Name := `fir_string_byte_length
def expectedAllocationName : Name := `fir_string_expected_allocation
def capacityName : Name := `fir_string_capacity
def allocateName : Name := `fir_string_allocate
def allocateCapacityName : Name := `fir_string_allocate_capacity
def retypeObjectName : Name := `fir_string_retype_object
def makeNatural32Name : Name := `fir_string_make_natural32
def copyBytesName : Name := `fir_string_copy_bytes
def countLeadingName : Name := `fir_string_count_leading_bytes
def utf8WidthName : Name := `fir_string_utf8_width
def isBoundaryName : Name := `fir_string_is_boundary
def encodeCodePointName : Name := `fir_string_encode_code_point
def scaledCountName : Name := `fir_string_scaled_count
def fillCodePointName : Name := `fir_string_fill_code_point
def findCodePointName : Name := `fir_string_find_code_point

def internalHelperNames : Array Name := #[
  validateName,
  byteLengthName,
  expectedAllocationName,
  capacityName,
  allocateName,
  allocateCapacityName,
  retypeObjectName,
  makeNatural32Name,
  copyBytesName,
  countLeadingName,
  utf8WidthName,
  isBoundaryName,
  encodeCodePointName,
  scaledCountName,
  fillCodePointName,
  findCodePointName]

def externalDeclarations : Array Name := #[
  `String.Internal.pushn,
  `String.Internal.append,
  `String.Internal.length,
  `String.Internal.posOf,
  `String.Internal.offsetOfPos,
  `String.utf8ByteSize,
  `String.Internal.extract,
  `String.Internal.next]

/--
Additional exposed String APIs linked only when a captured source
closure imports them. The historical strict frontier above remains stable.
-/
def availableExternalDeclarations : Array Name :=
  externalDeclarations ++ #[
    `String.append,
    `String.push,
    `String.Pos.next,
    `String.decodeChar,
    `String.ofList,
    `String.length,
    `String.decEq,
    `String.decidableLT,
    `String.compare,
    `USize.repr,
    `String.Pos.Raw.prev,
    `String.Pos.Raw.get,
    `String.Pos.Raw.extract,
    `String.Pos.Raw.next,
    `String.getUTF8Byte,
    `String.extract,
    `String.Pos.Raw.isValid,
    `String.Internal.contains,
    `String.Slice.Pattern.Internal.memcmpStr]

def externalName (declaration : Name) : Name :=
  ResidentNumeric.externalName declaration

def externalHelperNames : Array Name := externalDeclarations.map externalName

def availableExternalHelperNames : Array Name :=
  availableExternalDeclarations.map externalName

def helperNames : Array Name := internalHelperNames ++ availableExternalHelperNames

private def equalsConst (kind : AbiKind) (value : UInt32) :
    List Instruction :=
  [.i32Const kind value, .i32Eq]

private def trapWhenTrue (condition : List Instruction) : List Instruction :=
  condition ++ [.ifElse [.unreachable] []]

private def trapUnlessTrue (condition : List Instruction) : List Instruction :=
  trapWhenTrue (condition ++ equalsConst .uint32 0)

private def oomWhenTrue (condition : List Instruction) : List Instruction :=
  condition ++ [.ifElse [.call (.declaration ResidentAllocator.oomTrapName)] []]

private def load32 (object : FVarId) (offset : Nat) :
    List Instruction :=
  [.localGet object, .i32Load .uint32 (u32 offset)]

private def dynamicByteLoad (object index : FVarId) : List Instruction := [
  .localGet object,
  .localGet index,
  .i32Add,
  .i32Load8U .uint32 (u32 headerBytes)]

private def requireHeapAddress (object : FVarId) : List Instruction :=
  trapWhenTrue [
    .localGet object,
    .i32Const .uint32 (u32 heapBase),
    .i32LtU] ++
  trapWhenTrue [
    .localGet object,
    .i32Const .uint32 (u32 (target.heapAlignment - 1)),
    .i32And]

private def listConsAllocationBytes : Nat :=
  headerBytes + 2 * objectSlotBytes

private def requireListCons (list : FVarId) : List Instruction :=
  requireHeapAddress list ++
  (load32 list headerFlagsOffset ++ equalsConst .uint32 liveFlag ++
    [.ifElse
      (trapWhenTrue (load32 list headerRefCountOffset ++
        equalsConst .uint32 0))
      (trapUnlessTrue (load32 list headerFlagsOffset ++
          equalsConst .uint32 (persistentFlag + liveFlag)) ++
        trapWhenTrue (load32 list headerRefCountOffset))]) ++
  trapUnlessTrue (load32 list headerKindOffset ++
    equalsConst .uint32 ObjectKind.constructor.code) ++
  trapWhenTrue (load32 list headerAllocationBytesOffset ++ [
    .i32Const .uint32 (u32 listConsAllocationBytes),
    .i32LtU]) ++
  trapUnlessTrue (load32 list headerAux0Offset ++ equalsConst .uint32 1) ++
  trapUnlessTrue (load32 list headerAux1Offset ++ equalsConst .uint32 2) ++
  trapWhenTrue (load32 list headerAux2Offset) ++
  trapWhenTrue (load32 list headerAux3Offset)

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

@[no_expose] def expectedAllocationFunction : Function := {
  name := expectedAllocationName
  params := #[(byteCountParam, .uint32)]
  results := #[.uint32]
  locals := #[
    (allocationLocal, .uint32),
    (unitsLocal, .uint32)]
  body := [
    .localGet byteCountParam,
    .i32Const .uint32 (u32 (headerBytes + target.heapAlignment - 1)),
    .i32Add,
    .localSet allocationLocal] ++
    trapWhenTrue [
      .localGet allocationLocal,
      .localGet byteCountParam,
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

@[no_expose] def validateFunction : Function := {
  name := validateName
  params := #[(sourceParam, .object)]
  results := #[]
  locals := #[(sourceLengthLocal, .uint32)]
  body :=
    requireHeapAddress sourceParam ++
    trapUnlessTrue (
      load32 sourceParam headerKindOffset ++
      equalsConst .uint32 ObjectKind.string.code) ++
    trapUnlessTrue (
      load32 sourceParam headerAux0Offset ++
      equalsConst .uint32 stringUtf8Marker) ++
    trapWhenTrue (load32 sourceParam headerAux2Offset) ++
    trapWhenTrue (load32 sourceParam headerAux3Offset) ++ [
      .localGet sourceParam,
      .i32Load .uint32 (u32 headerAux1Offset),
      .localSet sourceLengthLocal] ++
    trapWhenTrue [
      .localGet sourceParam,
      .i32Load .uint32 (u32 headerAllocationBytesOffset),
      .localGet sourceLengthLocal,
      .call (.declaration expectedAllocationName),
      .i32LtU] ++
    load32 sourceParam headerFlagsOffset ++
    equalsConst .uint32 liveFlag ++ [
      .ifElse
        (trapUnlessTrue (
          load32 sourceParam headerRefCountOffset ++
          equalsConst .uint32 0 ++
          equalsConst .uint32 0) ++ [.ret])
        (trapUnlessTrue (
          load32 sourceParam headerFlagsOffset ++
          equalsConst .uint32 (liveFlag + persistentFlag)) ++
          trapWhenTrue (load32 sourceParam headerRefCountOffset) ++
          [.ret])] }

@[no_expose] def byteLengthFunction : Function := {
  name := byteLengthName
  params := #[(sourceParam, .object)]
  results := #[.uint32]
  locals := #[]
  body := load32 sourceParam headerAux1Offset ++ [.ret] }

@[no_expose] def capacityFunction : Function := {
  name := capacityName
  params := #[(sourceParam, .object)]
  results := #[.uint32]
  locals := #[(capacityLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .i32Load .uint32 (u32 headerAllocationBytesOffset),
    .i32Const .uint32 (u32 headerBytes),
    .i32Sub,
    .localSet capacityLocal,
    .i32Const .uint32 (u32 maxContainerBytes),
    .localGet capacityLocal,
    .i32LtU,
    .ifElse [
      .i32Const .uint32 (u32 maxContainerBytes),
      .localSet capacityLocal] [],
    .localGet capacityLocal,
    .ret] }

@[no_expose] def allocateCapacityFunction : Function := {
  name := allocateCapacityName
  params := #[(byteCountParam, .uint32), (capacityParam, .uint32)]
  results := #[.uint32]
  locals := #[
    (addressLocal, .uint32),
    (allocationLocal, .uint32),
    (cursorLocal, .uint32)]
  body := trapWhenTrue [
    .localGet capacityParam,
    .localGet byteCountParam,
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
    .i32Const .uint32 ObjectKind.string.code,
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
    .i32Const .uint32 stringUtf8Marker,
    .i32Store .uint32 (u32 headerAux0Offset),
    .localGet addressLocal,
    .localGet byteCountParam,
    .i32Store .uint32 (u32 headerAux1Offset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerAux2Offset),
    .localGet addressLocal,
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 headerAux3Offset),
    -- Zero spare capacity and trailing alignment padding
    -- `[headerBytes + byteCountParam .. allocationLocal)` derived from the
    -- same `allocationLocal` passed to `ResidentAllocator.allocateName`,
    -- clearing 0–7 leading bytes to 8-byte alignment and the rest via
    -- 8-byte `i64.store 0` words.
    .i32Const .uint32 (u32 headerBytes),
    .localGet byteCountParam,
    .i32Add,
    .localSet cursorLocal] ++
    zeroTailBytesBody addressLocal cursorLocal allocationLocal
      zeroTailAlignLoopLabel zeroTailLoopLabel ++ [
    .localGet addressLocal,
    .ret] }

@[no_expose] def allocateFunction : Function := {
  name := allocateName
  params := #[(byteCountParam, .uint32)]
  results := #[.uint32]
  locals := #[]
  body := [
    .localGet byteCountParam,
    .localGet byteCountParam,
    .call (.declaration allocateCapacityName),
    .ret] }

@[no_expose] def retypeObjectFunction : Function := {
  name := retypeObjectName
  params := #[(rawParam, .uint32)]
  results := #[.object]
  locals := #[
    (rawLocal, .uint32),
    (savedScratchLocal, .uint32),
    (objectResultLocal, .object)]
  body := [.localGet rawParam] ++ retypeRaw .object objectResultLocal }

@[no_expose] def makeNatural32Function : Function := {
  name := makeNatural32Name
  params := #[(rawParam, .uint32)]
  results := #[.tobject]
  locals := #[
    (rawLocal, .uint32),
    (savedScratchLocal, .uint32),
    (tobjectResultLocal, .tobject)]
  body := [
    .localGet rawParam,
    .i32Const .uint32 0,
    .call (.declaration ResidentNumeric.makeNaturalName)] ++
    retypeRaw .tobject tobjectResultLocal }

@[no_expose] def copyBytesFunction : Function := {
  name := copyBytesName
  params := #[
    (destinationParam, .uint32),
    (sourceParam, .uint32),
    (countParam, .uint32)]
  results := #[]
  locals := #[]
  body := [
    .loop copyBytesLoop [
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
      .br copyBytesLoop]] }

@[no_expose] def countLeadingFunction : Function := {
  name := countLeadingName
  params := #[
    (sourceParam, .uint32),
    (countParam, .uint32)]
  results := #[.uint32]
  locals := #[
    (byteLocal, .uint32),
    (incrementLocal, .uint32),
    (leadingCountLocal, .uint32)]
  body := [
    .i32Const .uint32 0,
    .localSet leadingCountLocal,
    .loop countLeadingLoop [
      .localGet countParam,
      .i32Const .uint32 0,
      .i32Eq,
      .ifElse [.localGet leadingCountLocal, .ret] [],
      .localGet sourceParam,
      .i32Load8U .uint32 0,
      .localSet byteLocal,
      .localGet byteLocal,
      .i32Const .uint32 192,
      .i32And,
      .i32Const .uint32 128,
      .i32Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet incrementLocal]
        [.i32Const .uint32 1, .localSet incrementLocal],
      .localGet leadingCountLocal,
      .localGet incrementLocal,
      .i32Add,
      .localSet leadingCountLocal,
      .localGet sourceParam,
      .i32Const .uint32 1,
      .i32Add,
      .localSet sourceParam,
      .localGet countParam,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet countParam,
      .br countLeadingLoop]] }

private def widthBranch (threshold width : UInt32)
    (fallback : List Instruction) : List Instruction := [
  .localGet byte0Param,
  .i32Const .uint32 threshold,
  .i32LtU,
  .ifElse [.i32Const .uint32 width, .ret] fallback]

@[no_expose] def utf8WidthFunction : Function := {
  name := utf8WidthName
  params := #[(byte0Param, .uint32)]
  results := #[.uint32]
  locals := #[]
  body :=
    widthBranch 128 1 <|
    widthBranch 192 1 <|
    widthBranch 224 2 <|
    widthBranch 240 3 <|
    widthBranch 248 4 [.i32Const .uint32 1, .ret] }

@[no_expose] def isBoundaryFunction : Function := {
  name := isBoundaryName
  params := #[
    (sourceParam, .object),
    (byteCountParam, .uint32),
    (positionParam, .uint32)]
  results := #[.uint32]
  locals := #[]
  body := [
    .localGet positionParam,
    .localGet byteCountParam,
    .i32Eq,
    .ifElse
      [.i32Const .uint32 1, .ret]
      [.localGet positionParam,
        .localGet byteCountParam,
        .i32LtU,
        .ifElse
          (dynamicByteLoad sourceParam positionParam ++ [
            .i32Const .uint32 192,
            .i32And,
            .i32Const .uint32 128,
            .i32Eq,
            .i32Const .uint32 0,
            .i32Eq,
            .ret])
          [.i32Const .uint32 0, .ret]]] }

private def setEncodedByte (target : FVarId)
    (prefixValue shift mask : UInt32) :
    List Instruction := [
  .i32Const .uint32 prefixValue,
  .localGet codePointParam,
  .i32Const .uint32 shift,
  .i32ShrU,
  .i32Const .uint32 mask,
  .i32And,
  .i32Add,
  .localSet target]

private def setFinalEncodedByte : List Instruction := [
  .i32Const .uint32 128,
  .localGet codePointParam,
  .i32Const .uint32 63,
  .i32And,
  .i32Add,
  .localSet byte3Local]

private def encodeOneByte : List Instruction := [
  .i32Const .uint32 1,
  .localSet widthLocal,
  .localGet codePointParam,
  .localSet byte0Local]

private def encodeTwoBytes : List Instruction :=
  [.i32Const .uint32 2, .localSet widthLocal] ++
    setEncodedByte byte0Local 192 6 31 ++ [
    .i32Const .uint32 128,
    .localGet codePointParam,
    .i32Const .uint32 63,
    .i32And,
    .i32Add,
    .localSet byte1Local]

private def encodeThreeBytes : List Instruction :=
  [.i32Const .uint32 3, .localSet widthLocal] ++
    setEncodedByte byte0Local 224 12 15 ++
    setEncodedByte byte1Local 128 6 63 ++ [
    .i32Const .uint32 128,
    .localGet codePointParam,
    .i32Const .uint32 63,
    .i32And,
    .i32Add,
    .localSet byte2Local]

private def encodeFourBytes : List Instruction :=
  [.i32Const .uint32 4, .localSet widthLocal] ++
    setEncodedByte byte0Local 240 18 7 ++
    setEncodedByte byte1Local 128 12 63 ++
    setEncodedByte byte2Local 128 6 63 ++
    setFinalEncodedByte

private def selectEncodedCodePoint : List Instruction := [
  .localGet codePointParam,
  .i32Const .uint32 128,
  .i32LtU,
  .ifElse encodeOneByte [
    .localGet codePointParam,
    .i32Const .uint32 2048,
    .i32LtU,
    .ifElse encodeTwoBytes [
      .localGet codePointParam,
      .i32Const .uint32 65536,
      .i32LtU,
      .ifElse encodeThreeBytes encodeFourBytes]]]

@[no_expose] def encodeCodePointFunction : Function := {
  name := encodeCodePointName
  params := #[(codePointParam, .uint32)]
  results := #[
    .uint32, .uint32, .uint32, .uint32, .uint32]
  locals := #[
    (widthLocal, .uint32),
    (byte0Local, .uint32),
    (byte1Local, .uint32),
    (byte2Local, .uint32),
    (byte3Local, .uint32)]
  body :=
    trapUnlessTrue [
      .localGet codePointParam,
      .i32Const .uint32 1114112,
      .i32LtU] ++
    trapWhenTrue [
      .localGet codePointParam,
      .i32Const .uint32 55296,
      .i32LtU,
      .i32Const .uint32 0,
      .i32Eq,
      .localGet codePointParam,
      .i32Const .uint32 57344,
      .i32LtU,
      .i32And] ++ [
      .i32Const .uint32 0,
      .localSet byte0Local,
      .i32Const .uint32 0,
      .localSet byte1Local,
      .i32Const .uint32 0,
      .localSet byte2Local,
      .i32Const .uint32 0,
      .localSet byte3Local] ++
      selectEncodedCodePoint ++ [
      .localGet widthLocal,
      .localGet byte0Local,
      .localGet byte1Local,
      .localGet byte2Local,
      .localGet byte3Local,
      .ret] }

private def checkedAdd (left right result : FVarId) : List Instruction := [
  .localGet left,
  .localGet right,
  .i32Add,
  .localSet result] ++
  oomWhenTrue [
    .localGet result,
    .localGet left,
    .i32LtU]

private def scaledTwo : List Instruction :=
  checkedAdd countParam countParam extraLengthLocal ++
    [.localGet extraLengthLocal, .ret]

private def scaledThree : List Instruction :=
  checkedAdd countParam countParam extraLengthLocal ++
    checkedAdd extraLengthLocal countParam totalLengthLocal ++
    [.localGet totalLengthLocal, .ret]

private def scaledFour : List Instruction :=
  checkedAdd countParam countParam extraLengthLocal ++
    checkedAdd extraLengthLocal extraLengthLocal totalLengthLocal ++
    [.localGet totalLengthLocal, .ret]

private def scaleBranch (width : UInt32) (value fallback : List Instruction) :
    List Instruction := [
  .localGet widthParam,
  .i32Const .uint32 width,
  .i32Eq,
  .ifElse value fallback]

@[no_expose] def scaledCountFunction : Function := {
  name := scaledCountName
  params := #[
    (countParam, .uint32),
    (widthParam, .uint32)]
  results := #[.uint32]
  locals := #[
    (extraLengthLocal, .uint32),
    (totalLengthLocal, .uint32)]
  body :=
    scaleBranch 1 [.localGet countParam, .ret] <|
    scaleBranch 2 scaledTwo <|
    scaleBranch 3 scaledThree <|
    scaleBranch 4 scaledFour [.unreachable] }

private def storeEncodedByte (byte : FVarId) (offset : Nat) :
    List Instruction := [
  .localGet destinationParam,
  .localGet byte,
  .i32Store8 .uint32 (u32 offset)]

@[no_expose] def fillCodePointFunction : Function := {
  name := fillCodePointName
  params := #[
    (destinationParam, .uint32),
    (widthParam, .uint32),
    (byte0Param, .uint32),
    (byte1Param, .uint32),
    (byte2Param, .uint32),
    (byte3Param, .uint32),
    (countParam, .uint32)]
  results := #[]
  locals := #[]
  body := [
    .loop fillCodePointLoop <|
      [
        .localGet countParam,
        .i32Const .uint32 0,
        .i32Eq,
        .ifElse [.ret] []] ++
      storeEncodedByte byte0Param 0 ++ [
        .i32Const .uint32 1,
        .localGet widthParam,
        .i32LtU,
        .ifElse (storeEncodedByte byte1Param 1) [],
        .i32Const .uint32 2,
        .localGet widthParam,
        .i32LtU,
        .ifElse (storeEncodedByte byte2Param 2) [],
        .i32Const .uint32 3,
        .localGet widthParam,
        .i32LtU,
        .ifElse (storeEncodedByte byte3Param 3) [],
        .localGet destinationParam,
        .localGet widthParam,
        .i32Add,
        .localSet destinationParam,
        .localGet countParam,
        .i32Const .uint32 1,
        .i32Sub,
        .localSet countParam,
        .br fillCodePointLoop]] }

private def compareDynamicByte (offset : Nat) (expected : FVarId) :
    List Instruction := [
  .localGet sourceParam,
  .localGet indexParam,
  .i32Add,
  .i32Load8U .uint32 (u32 (headerBytes + offset)),
  .localGet expected,
  .i32Eq,
  .localGet matchLocal,
  .i32And,
  .localSet matchLocal]

@[no_expose] def findCodePointFunction : Function := {
  name := findCodePointName
  params := #[
    (sourceParam, .object),
    (byteCountParam, .uint32),
    (indexParam, .uint32),
    (widthParam, .uint32),
    (byte0Param, .uint32),
    (byte1Param, .uint32),
    (byte2Param, .uint32),
    (byte3Param, .uint32)]
  results := #[.uint32]
  locals := #[
    (remainingLocal, .uint32),
    (matchLocal, .uint32)]
  body := [
    .loop findCodePointLoop <|
      [
        .localGet byteCountParam,
        .localGet indexParam,
        .i32Sub,
        .localSet remainingLocal,
        .localGet remainingLocal,
        .localGet widthParam,
        .i32LtU,
        .ifElse [.localGet byteCountParam, .ret] [],
        .i32Const .uint32 1,
        .localSet matchLocal] ++
      compareDynamicByte 0 byte0Param ++ [
        .i32Const .uint32 1,
        .localGet widthParam,
        .i32LtU,
        .ifElse (compareDynamicByte 1 byte1Param) [],
        .i32Const .uint32 2,
        .localGet widthParam,
        .i32LtU,
        .ifElse (compareDynamicByte 2 byte2Param) [],
        .i32Const .uint32 3,
        .localGet widthParam,
        .i32LtU,
        .ifElse (compareDynamicByte 3 byte3Param) [],
        .localGet matchLocal,
        .ifElse
          [.localGet indexParam, .ret]
          [.localGet indexParam,
            .i32Const .uint32 1,
            .i32Add,
            .localSet indexParam,
            .br findCodePointLoop]]] }

@[no_expose] def stringCompareFunction : Function := {
  name := externalName `String.compare
  params := #[(leftParam, .object), (rightParam, .object)]
  results := #[.uint8]
  locals := #[
    (leftLengthLocal, .uint32),
    (rightLengthLocal, .uint32),
    (indexParam, .uint32)]
  body := [
    .localGet leftParam,
    .call (.declaration validateName),
    .localGet rightParam,
    .call (.declaration validateName),
    .localGet leftParam,
    .call (.declaration byteLengthName),
    .localSet leftLengthLocal,
    .localGet rightParam,
    .call (.declaration byteLengthName),
    .localSet rightLengthLocal,
    .i32Const .uint32 0,
    .localSet indexParam,
    .loop stringCompareLoop [
      .localGet indexParam,
      .localGet leftLengthLocal,
      .i32Eq,
      .ifElse
        [.localGet indexParam,
          .localGet rightLengthLocal,
          .i32Eq,
          .ifElse [.i32Const .uint8 1, .ret]
            [.i32Const .uint8 0, .ret]]
        [],
      .localGet indexParam,
      .localGet rightLengthLocal,
      .i32Eq,
      .ifElse [.i32Const .uint8 2, .ret] [],
      .localGet leftParam,
      .localGet indexParam,
      .i32Add,
      .i32Load8U .uint32 (u32 headerBytes),
      .localGet rightParam,
      .localGet indexParam,
      .i32Add,
      .i32Load8U .uint32 (u32 headerBytes),
      .i32Eq,
      .ifElse [] [
        .localGet leftParam,
        .localGet indexParam,
        .i32Add,
        .i32Load8U .uint32 (u32 headerBytes),
        .localGet rightParam,
        .localGet indexParam,
        .i32Add,
        .i32Load8U .uint32 (u32 headerBytes),
        .i32LtU,
        .ifElse [.i32Const .uint8 0, .ret]
          [.i32Const .uint8 2, .ret]],
      .localGet indexParam,
      .i32Const .uint32 1,
      .i32Add,
      .localSet indexParam,
      .br stringCompareLoop]] }

private def stringDecisionFunction (name : Name) (expected : UInt32) : Function := {
  name := externalName name
  params := #[(leftParam, .object), (rightParam, .object)]
  results := #[.uint8]
  locals := #[
    (comparisonResultLocal, .uint8),
    (decisionResultLocal, .uint8),
    (savedScratchLocal, .uint32),
    (rawLocal, .uint32)]
  body := [
    .localGet leftParam,
    .localGet rightParam,
    .call (.declaration (externalName `String.compare)),
    .localSet comparisonResultLocal,
    .localGet comparisonResultLocal,
    .i32Const .uint8 expected,
    .i32Eq] ++
    retypeRaw .uint8 decisionResultLocal }

@[no_expose] def stringDecEqFunction : Function :=
  stringDecisionFunction `String.decEq 1

@[no_expose] def stringDecidableLTFunction : Function :=
  stringDecisionFunction `String.decidableLT 0

private def encodedLocals : Array (FVarId × AbiKind) := #[
  (widthLocal, .uint32),
  (byte0Local, .uint32),
  (byte1Local, .uint32),
  (byte2Local, .uint32),
  (byte3Local, .uint32)]

private def receiveEncodedCodePoint : List Instruction := [
  .localGet codePointParam,
  .call (.declaration encodeCodePointName),
  .localSet byte3Local,
  .localSet byte2Local,
  .localSet byte1Local,
  .localSet byte0Local,
  .localSet widthLocal]

private def objectResultLocals : Array (FVarId × AbiKind) := #[
  (rawLocal, .uint32),
  (savedScratchLocal, .uint32),
  (objectResultLocal, .object)]

private def naturalResultLocals : Array (FVarId × AbiKind) := #[
  (rawLocal, .uint32),
  (savedScratchLocal, .uint32),
  (tobjectResultLocal, .tobject)]

@[no_expose] def validateNatural (value : FVarId) : List Instruction := [
  .localGet value,
  .call (.declaration ResidentNumeric.validateNaturalName)]

private def loadNaturalParts (value : FVarId) : List Instruction := [
  .localGet value,
  .call (.declaration ResidentNumeric.naturalLowName),
  .localSet lowLocal,
  .localGet value,
  .call (.declaration ResidentNumeric.naturalHighName),
  .localSet highLocal]

private def validateBigNatural (value : FVarId) : List Instruction := [
  .localGet value,
  .call (.declaration ResidentBigNumeric.validateNaturalName)]

/-- Load a canonical arbitrary-precision `Nat` position into `(lowTarget, highTarget)`
so that `highTarget == 0` iff the value fits in `UInt32` (with `lowTarget` holding the
exact 32-bit byte offset), and `highTarget ≠ 0` iff the value is `≥ 2^32` (including
multi-limb `Nat`s `≥ 2^64`). -/
private def loadPositionParts (value lowTarget highTarget : FVarId) :
    List Instruction := [
  .i32Const .uint32 1,
  .localGet value,
  .call (.declaration ResidentBigNumeric.naturalCountName),
  .i32LtU,
  .ifElse
    [.i32Const .uint32 0,
      .localSet lowTarget,
      .i32Const .uint32 1,
      .localSet highTarget]
    [.localGet value,
      .call (.declaration ResidentNumeric.naturalLowName),
      .localSet lowTarget,
      .localGet value,
      .call (.declaration ResidentNumeric.naturalHighName),
      .localSet highTarget]]

private def callCopyPayload
    (destinationObject sourceObject : FVarId)
    (destinationOffset : List Instruction)
    (sourceOffset : List Instruction)
    (count : FVarId) : List Instruction :=
  [.localGet destinationObject] ++ destinationOffset ++
    [.i32Add, .localGet sourceObject] ++ sourceOffset ++
    [.i32Add, .localGet count, .call (.declaration copyBytesName)]

private def captureOwnedObject (object : FVarId) : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet object,
  .i32Store .object 0,
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet inputAddressLocal,
  .i32Const .uint32 0,
  .i32Load .tobject 0,
  .localSet inputTobjectLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0]

private def selectExclusive (object : FVarId) : List Instruction := [
  .i32Const .uint32 0,
  .localSet exclusiveLocal] ++
  load32 object headerFlagsOffset ++
  equalsConst .uint32 liveFlag ++ [
  .ifElse
    (load32 object headerRefCountOffset ++
      equalsConst .uint32 1 ++ [
      .ifElse [
        .i32Const .uint32 1,
        .localSet exclusiveLocal] []])
    []]

private def selectReusable : List Instruction := [
  .i32Const .uint32 0,
  .localSet reuseLocal,
  .localGet exclusiveLocal,
  .ifElse [
    .localGet capacityLocal,
    .localGet totalLengthLocal,
    .i32LtU,
    .ifElse [] [
      .i32Const .uint32 1,
      .localSet reuseLocal]] []]

private def selectGrowthCapacity : List Instruction :=
  oomWhenTrue [
    .i32Const .uint32 (u32 maxContainerBytes),
    .localGet totalLengthLocal,
    .i32LtU] ++ [
  .localGet exclusiveLocal,
  .ifElse [
    .localGet capacityLocal,
    .localGet totalLengthLocal,
    .i32Add,
    .localSet newCapacityLocal] [
    .localGet totalLengthLocal,
    .localGet totalLengthLocal,
    .i32Add,
    .localSet newCapacityLocal],
  .localGet newCapacityLocal,
  .localGet totalLengthLocal,
  .i32LtU,
  .ifElse [
    .i32Const .uint32 (u32 maxContainerBytes),
    .localSet newCapacityLocal] [],
  .i32Const .uint32 (u32 maxContainerBytes),
  .localGet newCapacityLocal,
  .i32LtU,
  .ifElse [
    .i32Const .uint32 (u32 maxContainerBytes),
    .localSet newCapacityLocal] []]

private def setInputLength : List Instruction := [
  .localGet inputAddressLocal,
  .localGet totalLengthLocal,
  .i32Store .uint32 (u32 headerAux1Offset)]

private def releaseOwnedInput : List Instruction :=
  ResidentRelease.checkedDecrementLocal inputTobjectLocal

@[no_expose] def appendFunction : Function := {
  name := externalName `String.Internal.append
  params := #[
    (leftParam, .object),
    (rightParam, .object)]
  results := #[.object]
  locals := objectResultLocals ++ #[
    (inputAddressLocal, .uint32),
    (inputTobjectLocal, .tobject),
    (leftLengthLocal, .uint32),
    (rightLengthLocal, .uint32),
    (totalLengthLocal, .uint32),
    (capacityLocal, .uint32),
    (newCapacityLocal, .uint32),
    (exclusiveLocal, .uint32),
    (reuseLocal, .uint32),
    (addressLocal, .uint32)]
  body := [
    .localGet leftParam,
    .call (.declaration validateName),
    .localGet rightParam,
    .call (.declaration validateName),
    ] ++ captureOwnedObject leftParam ++ [
    .localGet leftParam,
    .call (.declaration byteLengthName),
    .localSet leftLengthLocal,
    .localGet rightParam,
    .call (.declaration byteLengthName),
    .localSet rightLengthLocal] ++
    checkedAdd leftLengthLocal rightLengthLocal totalLengthLocal ++ [
    .localGet leftParam,
    .call (.declaration capacityName),
    .localSet capacityLocal] ++
    selectExclusive leftParam ++ selectReusable ++ [
    .localGet leftParam,
    .localGet rightParam,
    .i32Eq,
    .ifElse [
      .i32Const .uint32 0,
      .localSet reuseLocal,
      .i32Const .uint32 0,
      .localSet exclusiveLocal] [],
    .localGet reuseLocal,
    .ifElse
      (callCopyPayload inputAddressLocal rightParam
        [.i32Const .uint32 (u32 headerBytes),
          .localGet leftLengthLocal, .i32Add]
        [.i32Const .uint32 (u32 headerBytes)]
        rightLengthLocal ++ setInputLength ++ [
        .localGet leftParam,
        .ret])
      []] ++
    selectGrowthCapacity ++ [
    .localGet totalLengthLocal,
    .localGet newCapacityLocal,
    .call (.declaration allocateCapacityName),
    .localSet addressLocal] ++
    callCopyPayload addressLocal leftParam
      [.i32Const .uint32 (u32 headerBytes)]
      [.i32Const .uint32 (u32 headerBytes)]
      leftLengthLocal ++
    callCopyPayload addressLocal rightParam
      [.i32Const .uint32 (u32 headerBytes), .localGet leftLengthLocal, .i32Add]
      [.i32Const .uint32 (u32 headerBytes)]
      rightLengthLocal ++
    releaseOwnedInput ++
    [.localGet addressLocal] ++ retypeRaw .object objectResultLocal }

@[no_expose] def pushnFunction : Function := {
  name := externalName `String.Internal.pushn
  params := #[
    (sourceParam, .object),
    (codePointParam, .uint32),
    (countParam, .tobject)]
  results := #[.object]
  locals := objectResultLocals ++ encodedLocals ++ #[
    (inputAddressLocal, .uint32),
    (inputTobjectLocal, .tobject),
    (sourceLengthLocal, .uint32),
    (extraLengthLocal, .uint32),
    (totalLengthLocal, .uint32),
    (capacityLocal, .uint32),
    (newCapacityLocal, .uint32),
    (exclusiveLocal, .uint32),
    (reuseLocal, .uint32),
    (addressLocal, .uint32),
    (lowLocal, .uint32),
    (highLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    captureOwnedObject sourceParam ++
    -- Validate the entire Nat before classifying a valid, oversized repeat count.
    [.localGet countParam, .call (.declaration ResidentBigNumeric.validateNaturalName)] ++
    oomWhenTrue [
      .i32Const .uint32 1, .localGet countParam,
      .call (.declaration ResidentBigNumeric.naturalCountName), .i32LtU] ++
    loadNaturalParts countParam ++
    ResidentRelease.checkedDecrementLocal countParam ++
    oomWhenTrue [.localGet highLocal] ++ [
    .localGet lowLocal] ++ equalsConst .uint32 0 ++ [
    .ifElse [.localGet sourceParam, .ret] []] ++
    receiveEncodedCodePoint ++ [
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet lowLocal,
    .localGet widthLocal,
    .call (.declaration scaledCountName),
    .localSet extraLengthLocal] ++
    checkedAdd sourceLengthLocal extraLengthLocal totalLengthLocal ++ [
    .localGet sourceParam,
    .call (.declaration capacityName),
    .localSet capacityLocal] ++
    selectExclusive sourceParam ++ selectReusable ++ [
    .localGet reuseLocal,
    .ifElse ([
      .localGet inputAddressLocal,
      .i32Const .uint32 (u32 headerBytes),
      .i32Add,
      .localGet sourceLengthLocal,
      .i32Add,
      .localGet widthLocal,
      .localGet byte0Local,
      .localGet byte1Local,
      .localGet byte2Local,
      .localGet byte3Local,
      .localGet lowLocal,
      .call (.declaration fillCodePointName)] ++ setInputLength ++ [
      .localGet sourceParam,
      .ret]) []] ++
    selectGrowthCapacity ++ [
    .localGet totalLengthLocal,
    .localGet newCapacityLocal,
    .call (.declaration allocateCapacityName),
    .localSet addressLocal] ++
    callCopyPayload addressLocal sourceParam
      [.i32Const .uint32 (u32 headerBytes)]
      [.i32Const .uint32 (u32 headerBytes)]
      sourceLengthLocal ++ [
    .localGet addressLocal,
    .i32Const .uint32 (u32 headerBytes),
    .i32Add,
    .localGet sourceLengthLocal,
    .i32Add,
    .localGet widthLocal,
    .localGet byte0Local,
    .localGet byte1Local,
    .localGet byte2Local,
    .localGet byte3Local,
    .localGet lowLocal,
    .call (.declaration fillCodePointName),
    ] ++ releaseOwnedInput ++ [
    .localGet addressLocal] ++
    retypeRaw .object objectResultLocal }

@[no_expose] def lengthFunction : Function := {
  name := externalName `String.Internal.length
  params := #[(sourceParam, .object)]
  results := #[.tobject]
  locals := naturalResultLocals ++ #[(sourceLengthLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName),
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet sourceParam,
    .i32Const .uint32 (u32 headerBytes),
    .i32Add,
    .localGet sourceLengthLocal,
    .call (.declaration countLeadingName),
    .call (.declaration makeNatural32Name),
    .ret] }

@[no_expose] def posOfFunction : Function := {
  name := externalName `String.Internal.posOf
  params := #[
    (sourceParam, .object),
    (codePointParam, .uint32)]
  results := #[.tobject]
  locals := naturalResultLocals ++ encodedLocals ++ #[
    (inputTobjectLocal, .tobject),
    (sourceLengthLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    receiveEncodedCodePoint ++ [
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet sourceParam,
    .localGet sourceLengthLocal,
    .i32Const .uint32 0,
    .localGet widthLocal,
    .localGet byte0Local,
    .localGet byte1Local,
    .localGet byte2Local,
    .localGet byte3Local,
    .call (.declaration findCodePointName),
    .localSet sourceLengthLocal,
    .localGet sourceParam,
    .i64ExtendI32U .uint64,
    .i32WrapI64 .tobject,
    .localSet inputTobjectLocal] ++
    ResidentRelease.checkedDecrementLocal inputTobjectLocal ++ [
    .localGet sourceLengthLocal,
    .call (.declaration makeNatural32Name),
    .ret] }

@[no_expose] def offsetOfPosFunction : Function := {
  name := externalName `String.Internal.offsetOfPos
  params := #[
    (sourceParam, .object),
    (positionParam, .tobject)]
  results := #[.tobject]
  locals := naturalResultLocals ++ #[
    (inputTobjectLocal, .tobject),
    (sourceLengthLocal, .uint32),
    (lowLocal, .uint32),
    (highLocal, .uint32),
    (limitLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    validateBigNatural positionParam ++
    loadPositionParts positionParam lowLocal highLocal ++ [
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet highLocal,
    .ifElse
      [.localGet sourceLengthLocal, .localSet limitLocal]
      [.localGet sourceLengthLocal,
        .localGet lowLocal,
        .i32LtU,
        .ifElse
          [.localGet sourceLengthLocal, .localSet limitLocal]
          [.localGet lowLocal, .localSet limitLocal]],
    .localGet sourceParam,
    .i32Const .uint32 (u32 headerBytes),
    .i32Add,
    .localGet limitLocal,
    .call (.declaration countLeadingName),
    .localSet limitLocal,
    .localGet sourceParam,
    .i64ExtendI32U .uint64,
    .i32WrapI64 .tobject,
    .localSet inputTobjectLocal] ++
    ResidentRelease.checkedDecrementLocal inputTobjectLocal ++
    ResidentRelease.checkedDecrementLocal positionParam ++ [
    .localGet limitLocal,
    .call (.declaration makeNatural32Name),
    .ret] }

@[no_expose] def utf8ByteSizeFunction : Function := {
  name := externalName `String.utf8ByteSize
  params := #[(sourceParam, .object)]
  results := #[.tagged]
  locals := #[
    (sourceLengthLocal, .uint32),
    (rawLocal, .uint32),
    (savedScratchLocal, .uint32),
    (taggedResultLocal, .tagged)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName),
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet sourceLengthLocal,
    .i32Const .uint32 0,
    .call (.declaration ResidentNumeric.makeNaturalName)] ++
    retypeRaw .tagged taggedResultLocal }

private def allocateEmptyResult : List Instruction := [
  .i32Const .uint32 0,
  .call (.declaration allocateName)] ++
  retypeRaw .object objectResultLocal

@[no_expose] def extractFunction : Function := {
  name := externalName `String.Internal.extract
  params := #[
    (sourceParam, .object),
    (beginParam, .tobject),
    (endParam, .tobject)]
  results := #[.object]
  locals := objectResultLocals ++ #[
    (sourceLengthLocal, .uint32),
    (lowLocal, .uint32),
    (highLocal, .uint32),
    (effectiveEndLocal, .uint32),
    (copyLengthLocal, .uint32),
    (addressLocal, .uint32),
    (leftLengthLocal, .uint32),
    (rightLengthLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    validateBigNatural beginParam ++
    validateBigNatural endParam ++ [
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal] ++
    loadPositionParts beginParam leftLengthLocal highLocal ++ [
    .localGet highLocal,
    .ifElse allocateEmptyResult []] ++
    loadPositionParts endParam rightLengthLocal highLocal ++ [
    .localGet highLocal,
    .i32Const .uint32 0,
    .i32Eq,
    .ifElse
      [.localGet leftLengthLocal,
        .localGet rightLengthLocal,
        .i32LtU,
        .i32Const .uint32 0,
        .i32Eq,
        .ifElse allocateEmptyResult []]
      [],
    .localGet leftLengthLocal,
    .localGet sourceLengthLocal,
    .i32LtU,
    .i32Const .uint32 0,
    .i32Eq,
    .ifElse allocateEmptyResult [],
    .localGet sourceParam,
    .localGet sourceLengthLocal,
    .localGet leftLengthLocal,
    .call (.declaration isBoundaryName),
    .i32Const .uint32 0,
    .i32Eq,
    .ifElse allocateEmptyResult [],
    .localGet highLocal,
    .ifElse
      [.localGet sourceLengthLocal, .localSet effectiveEndLocal]
      [.localGet sourceLengthLocal,
        .localGet rightLengthLocal,
        .i32LtU,
        .ifElse
          [.localGet sourceLengthLocal, .localSet effectiveEndLocal]
          [.localGet sourceParam,
            .localGet sourceLengthLocal,
            .localGet rightLengthLocal,
            .call (.declaration isBoundaryName),
            .ifElse
              [.localGet rightLengthLocal, .localSet effectiveEndLocal]
              [.localGet sourceLengthLocal, .localSet effectiveEndLocal]]],
    .localGet effectiveEndLocal,
    .localGet leftLengthLocal,
    .i32Sub,
    .localSet copyLengthLocal,
    .localGet copyLengthLocal,
    .call (.declaration allocateName),
    .localSet addressLocal] ++
    callCopyPayload addressLocal sourceParam
      [.i32Const .uint32 (u32 headerBytes)]
      [.i32Const .uint32 (u32 headerBytes), .localGet leftLengthLocal, .i32Add]
      copyLengthLocal ++
    [.localGet addressLocal] ++ retypeRaw .object objectResultLocal }

@[no_expose] def nextFunction : Function := {
  name := externalName `String.Internal.next
  params := #[
    (sourceParam, .object),
    (positionParam, .tobject)]
  results := #[.tobject]
  locals := naturalResultLocals ++ #[
    (sourceLengthLocal, .uint32),
    (lowLocal, .uint32),
    (highLocal, .uint32),
    (widthLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    validateBigNatural positionParam ++
    loadPositionParts positionParam lowLocal highLocal ++ [
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet highLocal,
    .ifElse
      [.localGet positionParam,
        .i32Const .tobject 3,
        .call (.declaration (ResidentBigNumeric.externalName `Nat.add)),
        .ret]
      [.localGet lowLocal,
        .localGet sourceLengthLocal,
        .i32LtU,
        .ifElse
          (dynamicByteLoad sourceParam lowLocal ++ [
            .call (.declaration utf8WidthName),
            .localSet widthLocal,
            .localGet lowLocal,
            .localGet widthLocal,
            .i32Add,
            .call (.declaration makeNatural32Name),
            .ret])
          [.localGet positionParam,
            .i32Const .tobject 3,
            .call (.declaration (ResidentBigNumeric.externalName `Nat.add)),
            .ret]]] }

private def extractAliasFunction (declaration : Name) : Function := {
  name := externalName declaration
  params := #[(sourceParam, .object), (beginParam, .tobject),
    (endParam, .tobject)]
  results := #[.object]
  locals := #[]
  body := [
    .localGet sourceParam,
    .localGet beginParam,
    .localGet endParam,
    .call (.declaration (externalName `String.Internal.extract)),
    .ret] }

@[no_expose] def rawExtractFunction : Function :=
  extractAliasFunction `String.Pos.Raw.extract

@[no_expose] def publicExtractFunction : Function :=
  extractAliasFunction `String.extract

@[no_expose] def rawNextFunction : Function := {
  name := externalName `String.Pos.Raw.next
  params := #[(sourceParam, .object), (positionParam, .tobject)]
  results := #[.tobject]
  locals := #[]
  body := [
    .localGet sourceParam,
    .localGet positionParam,
    .call (.declaration (externalName `String.Internal.next)),
    .ret] }

@[no_expose] def getUTF8ByteFunction : Function := {
  name := externalName `String.getUTF8Byte
  params := #[(sourceParam, .object), (positionParam, .tobject),
    (proofParam, .erased)]
  results := #[.uint8]
  locals := #[(sourceLengthLocal, .uint32), (lowLocal, .uint32),
    (highLocal, .uint32), (rawLocal, .uint32),
    (savedScratchLocal, .uint32),
    (decisionResultLocal, .uint8)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    validateNatural positionParam ++ loadNaturalParts positionParam ++
    trapUnlessTrue [
      .localGet highLocal,
      .i32Eqz] ++ [
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal] ++
    trapUnlessTrue [
      .localGet lowLocal,
      .localGet sourceLengthLocal,
      .i32LtU] ++
    dynamicByteLoad sourceParam lowLocal ++ [
    .localSet rawLocal] ++
    ResidentRelease.checkedDecrementLocal positionParam ++ [
    .localGet rawLocal] ++
    retypeRaw .uint8 decisionResultLocal }

@[no_expose] def rawIsValidFunction : Function := {
  name := externalName `String.Pos.Raw.isValid
  params := #[(sourceParam, .object), (positionParam, .tobject)]
  results := #[.uint8]
  locals := #[(sourceLengthLocal, .uint32), (lowLocal, .uint32),
    (highLocal, .uint32), (rawLocal, .uint32),
    (savedScratchLocal, .uint32),
    (decisionResultLocal, .uint8)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    validateBigNatural positionParam ++
    loadPositionParts positionParam lowLocal highLocal ++ [
    .i32Const .uint32 0,
    .localSet rawLocal,
    .localGet highLocal,
    .i32Eqz,
    .ifElse
      [.localGet sourceParam,
        .call (.declaration byteLengthName),
        .localSet sourceLengthLocal,
        .localGet lowLocal,
        .localGet sourceLengthLocal,
        .i32Eq,
        .ifElse
          [.i32Const .uint32 1,
            .localSet rawLocal]
          [.localGet lowLocal,
            .localGet sourceLengthLocal,
            .i32LtU,
            .ifElse
              [.localGet sourceParam,
                .localGet sourceLengthLocal,
                .localGet lowLocal,
                .call (.declaration isBoundaryName),
                .localSet rawLocal]
              []]]
      [],
    .localGet rawLocal] ++
    retypeRaw .uint8 decisionResultLocal }

@[no_expose] def rawGetFunction : Function := {
  name := externalName `String.Pos.Raw.get
  params := #[(sourceParam, .object), (positionParam, .tobject)]
  results := #[.uint32]
  locals := #[(sourceLengthLocal, .uint32), (lowLocal, .uint32),
    (highLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    validateBigNatural positionParam ++
    loadPositionParts positionParam lowLocal highLocal ++ [
    .localGet highLocal,
    .ifElse [.i32Const .uint32 65, .ret] [],
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet lowLocal,
    .localGet sourceLengthLocal,
    .i32LtU,
    .i32Eqz,
    .ifElse [.i32Const .uint32 65, .ret] [],
    .localGet sourceParam,
    .localGet sourceLengthLocal,
    .localGet lowLocal,
    .call (.declaration isBoundaryName),
    .i32Eqz,
    .ifElse [.i32Const .uint32 65, .ret] [],
    .localGet sourceParam,
    .localGet positionParam,
    .i32Const .erased 0,
    .call (.declaration (externalName `String.decodeChar)),
    .ret] }

@[no_expose] def rawPrevFunction : Function := {
  name := externalName `String.Pos.Raw.prev
  params := #[(sourceParam, .object), (positionParam, .tobject)]
  results := #[.tobject]
  locals := naturalResultLocals ++ #[(sourceLengthLocal, .uint32),
    (lowLocal, .uint32), (highLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    validateBigNatural positionParam ++
    loadPositionParts positionParam lowLocal highLocal ++ [
    .localGet highLocal,
    .ifElse
      [.localGet positionParam,
        .i32Const .tobject 3,
        .call (.declaration (ResidentBigNumeric.externalName `Nat.sub)),
        .ret]
      [],
    .localGet lowLocal,
    .i32Eqz,
    .ifElse [.i32Const .tobject 1, .ret] [],
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet lowLocal,
    .localGet sourceLengthLocal,
    .i32GtU,
    .ifElse
      [.localGet lowLocal,
        .i32Const .uint32 1,
        .i32Sub,
        .call (.declaration makeNatural32Name),
        .ret]
      [],
    .localGet lowLocal,
    .i32Const .uint32 1,
    .i32Sub,
    .localSet lowLocal,
    .loop stringPrevLoop [
      .localGet sourceParam,
      .localGet sourceLengthLocal,
      .localGet lowLocal,
      .call (.declaration isBoundaryName),
      .ifElse
        [.localGet lowLocal,
          .call (.declaration makeNatural32Name),
          .ret]
        [.localGet lowLocal,
          .i32Const .uint32 1,
          .i32Sub,
          .localSet lowLocal,
          .br stringPrevLoop]]] }

@[no_expose] def containsFunction : Function := {
  name := externalName `String.Internal.contains
  params := #[(sourceParam, .object), (codePointParam, .uint32)]
  results := #[.uint8]
  locals := encodedLocals ++ #[(sourceLengthLocal, .uint32),
    (indexParam, .uint32), (rawLocal, .uint32),
    (savedScratchLocal, .uint32),
    (decisionResultLocal, .uint8),
    (inputTobjectLocal, .tobject)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++ receiveEncodedCodePoint ++ [
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal,
    .localGet sourceParam,
    .localGet sourceLengthLocal,
    .i32Const .uint32 0,
    .localGet widthLocal,
    .localGet byte0Local,
    .localGet byte1Local,
    .localGet byte2Local,
    .localGet byte3Local,
    .call (.declaration findCodePointName),
    .localGet sourceLengthLocal,
    .i32LtU,
    .localSet rawLocal,
    .localGet sourceParam,
    .i64ExtendI32U .uint64,
    .i32WrapI64 .tobject,
    .localSet inputTobjectLocal] ++
    ResidentRelease.checkedDecrementLocal inputTobjectLocal ++ [
    .localGet rawLocal] ++
    retypeRaw .uint8 decisionResultLocal }

@[no_expose] def memcmpStrFunction : Function := {
  name := externalName `String.Slice.Pattern.Internal.memcmpStr
  params := #[(leftParam, .object), (rightParam, .object),
    (leftPositionParam, .tobject), (rightPositionParam, .tobject),
    (lengthParam, .tobject), (proofParam, .erased),
    (FVarId.mk `proof2, .erased)]
  results := #[.uint8]
  locals := #[(leftLengthLocal, .uint32), (rightLengthLocal, .uint32),
    (leftPositionLocal, .uint32), (rightPositionLocal, .uint32),
    (lengthLocal, .uint32), (lowLocal, .uint32), (highLocal, .uint32),
    (indexParam, .uint32), (rawLocal, .uint32),
    (savedScratchLocal, .uint32),
    (decisionResultLocal, .uint8)]
  body := [
    .localGet leftParam,
    .call (.declaration validateName),
    .localGet rightParam,
    .call (.declaration validateName)] ++
    validateNatural leftPositionParam ++ validateNatural rightPositionParam ++
    validateNatural lengthParam ++
    loadNaturalParts leftPositionParam ++
    trapUnlessTrue [.localGet highLocal, .i32Eqz] ++ [
    .localGet lowLocal,
    .localSet leftPositionLocal] ++
    loadNaturalParts rightPositionParam ++
    trapUnlessTrue [.localGet highLocal, .i32Eqz] ++ [
    .localGet lowLocal,
    .localSet rightPositionLocal] ++
    loadNaturalParts lengthParam ++
    trapUnlessTrue [.localGet highLocal, .i32Eqz] ++ [
    .localGet lowLocal,
    .localSet lengthLocal,
    .localGet leftParam,
    .call (.declaration byteLengthName),
    .localSet leftLengthLocal,
    .localGet rightParam,
    .call (.declaration byteLengthName),
    .localSet rightLengthLocal] ++
    trapWhenTrue [
      .localGet leftPositionLocal,
      .localGet leftLengthLocal,
      .i32GtU] ++
    trapWhenTrue [
      .localGet lengthLocal,
      .localGet leftLengthLocal,
      .localGet leftPositionLocal,
      .i32Sub,
      .i32GtU] ++
    trapWhenTrue [
      .localGet rightPositionLocal,
      .localGet rightLengthLocal,
      .i32GtU] ++
    trapWhenTrue [
      .localGet lengthLocal,
      .localGet rightLengthLocal,
      .localGet rightPositionLocal,
      .i32Sub,
      .i32GtU] ++ [
    .i32Const .uint32 0,
    .localSet indexParam,
    .loop stringMemcmpLoop [
      .localGet indexParam,
      .localGet lengthLocal,
      .i32Eq,
      .ifElse
        ([.i32Const .uint32 1] ++ retypeRaw .uint8 decisionResultLocal)
        [],
      .localGet leftParam,
      .localGet leftPositionLocal,
      .i32Add,
      .localGet indexParam,
      .i32Add,
      .i32Load8U .uint32 (u32 headerBytes),
      .localGet rightParam,
      .localGet rightPositionLocal,
      .i32Add,
      .localGet indexParam,
      .i32Add,
      .i32Load8U .uint32 (u32 headerBytes),
      .i32Eq,
      .i32Eqz,
      .ifElse
        ([.i32Const .uint32 0] ++ retypeRaw .uint8 decisionResultLocal)
        [],
      .localGet indexParam,
      .i32Const .uint32 1,
      .i32Add,
      .localSet indexParam,
      .br stringMemcmpLoop]] }

/-- Exposed `String.append` delegates to the same resident implementation as
the historical `String.Internal.append` primitive. -/
@[no_expose] def publicAppendFunction : Function := {
  name := externalName `String.append
  params := #[(leftParam, .object), (rightParam, .object)]
  results := #[.object]
  locals := #[]
  body := [
    .localGet leftParam,
    .localGet rightParam,
    .call (.declaration (externalName `String.Internal.append)),
    .ret] }

/-- Exposed `String.push` is the one-character specialization of `pushn`. -/
@[no_expose] def publicPushFunction : Function := {
  name := externalName `String.push
  params := #[(sourceParam, .object), (codePointParam, .uint32)]
  results := #[.object]
  locals := #[]
  body := [
    .localGet sourceParam,
    .localGet codePointParam,
    .i32Const .tobject 3,
    .call (.declaration (externalName `String.Internal.pushn)),
    .ret] }

private def retypeTobjectAsTagged : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet tobjectResultLocal,
  .i32Store .tobject 0,
  .i32Const .uint32 0,
  .i32Load .tagged 0,
  .localSet taggedResultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet taggedResultLocal,
  .ret]

/-- Exposed `String.length` delegates to the same resident Unicode-code-point
walker as the historical `String.Internal.length` primitive. Upstream marks
the public declaration `tagged_return`, while a direct final-LCNF capture may
retain the coarser `tobject` result. Returning the precise tagged value refines
either compiler-produced object-family surface. -/
@[no_expose] def publicLengthFunction : Function := {
  name := externalName `String.length
  params := #[(sourceParam, .object)]
  results := #[.tagged]
  locals := #[(tobjectResultLocal, .tobject),
    (savedScratchLocal, .uint32), (taggedResultLocal, .tagged)]
  body := [
    .localGet sourceParam,
    .call (.declaration (externalName `String.Internal.length)),
    .localSet tobjectResultLocal] ++ retypeTobjectAsTagged }

/-- Proof-carrying `String.Pos.next` shares the resident UTF-8 walker. -/
@[no_expose] def positionNextFunction : Function := {
  name := externalName `String.Pos.next
  params := #[(sourceParam, .object), (positionParam, .tobject),
    (proofParam, .erased)]
  results := #[.tagged]
  locals := #[(tobjectResultLocal, .tobject), (savedScratchLocal, .uint32),
    (taggedResultLocal, .tagged)]
  body := [
    .localGet sourceParam,
    .localGet positionParam,
    .call (.declaration (externalName `String.Internal.next)),
    .localSet tobjectResultLocal] ++ retypeTobjectAsTagged }

private def loadDecodeByte (offset : UInt32) (target : FVarId) :
    List Instruction := [
  .localGet lowLocal,
  .i32Const .uint32 offset,
  .i32Add,
  .localSet decodeIndexLocal] ++
  trapUnlessTrue [
    .localGet decodeIndexLocal,
    .localGet sourceLengthLocal,
    .i32LtU] ++
  dynamicByteLoad sourceParam decodeIndexLocal ++ [
    .localSet target]

private def doubleDecodedCodePoint : List Instruction := [
  .localGet decodedCodePointLocal,
  .localGet decodedCodePointLocal,
  .i32Add,
  .localSet decodedCodePointLocal]

private def scaleDecodedCodePointBy64 : List Instruction :=
  doubleDecodedCodePoint ++ doubleDecodedCodePoint ++
  doubleDecodedCodePoint ++ doubleDecodedCodePoint ++
  doubleDecodedCodePoint ++ doubleDecodedCodePoint

private def appendContinuationByte (byte : FVarId) : List Instruction :=
  scaleDecodedCodePointBy64 ++ [
    .localGet decodedCodePointLocal,
    .localGet byte,
    .i32Const .uint32 63,
    .i32And,
    .i32Add,
    .localSet decodedCodePointLocal]

private def decodeTwoBytes : List Instruction := [
  .localGet byte0Local,
  .i32Const .uint32 31,
  .i32And,
  .localSet decodedCodePointLocal] ++
  loadDecodeByte 1 byte1Local ++ appendContinuationByte byte1Local ++ [
  .localGet decodedCodePointLocal,
  .ret]

private def decodeThreeBytes : List Instruction := [
  .localGet byte0Local,
  .i32Const .uint32 15,
  .i32And,
  .localSet decodedCodePointLocal] ++
  loadDecodeByte 1 byte1Local ++ appendContinuationByte byte1Local ++
  loadDecodeByte 2 byte2Local ++ appendContinuationByte byte2Local ++ [
  .localGet decodedCodePointLocal,
  .ret]

private def decodeFourBytes : List Instruction := [
  .localGet byte0Local,
  .i32Const .uint32 7,
  .i32And,
  .localSet decodedCodePointLocal] ++
  loadDecodeByte 1 byte1Local ++ appendContinuationByte byte1Local ++
  loadDecodeByte 2 byte2Local ++ appendContinuationByte byte2Local ++
  loadDecodeByte 3 byte3Local ++ appendContinuationByte byte3Local ++ [
  .localGet decodedCodePointLocal,
  .ret]

private def decodeWidthBranch (width : UInt32) (value fallback : List Instruction) :
    List Instruction := [
  .localGet widthLocal,
  .i32Const .uint32 width,
  .i32Eq,
  .ifElse value fallback]

/-- Decode the Unicode scalar at a proof-carrying Lean String position. -/
@[no_expose] def decodeCharFunction : Function := {
  name := externalName `String.decodeChar
  params := #[(sourceParam, .object), (positionParam, .tobject),
    (proofParam, .erased)]
  results := #[.uint32]
  locals := #[(sourceLengthLocal, .uint32), (lowLocal, .uint32),
    (highLocal, .uint32), (decodeIndexLocal, .uint32),
    (widthLocal, .uint32), (byte0Local, .uint32),
    (byte1Local, .uint32), (byte2Local, .uint32),
    (byte3Local, .uint32), (decodedCodePointLocal, .uint32)]
  body := [
    .localGet sourceParam,
    .call (.declaration validateName)] ++
    validateNatural positionParam ++ loadNaturalParts positionParam ++
    trapUnlessTrue [
      .localGet highLocal,
      .i32Const .uint32 0,
      .i32Eq] ++ [
    .localGet sourceParam,
    .call (.declaration byteLengthName),
    .localSet sourceLengthLocal] ++
    loadDecodeByte 0 byte0Local ++ [
    .localGet byte0Local,
    .call (.declaration utf8WidthName),
    .localSet widthLocal] ++
    (decodeWidthBranch 1 [.localGet byte0Local, .ret] <|
      decodeWidthBranch 2 decodeTwoBytes <|
      decodeWidthBranch 3 decodeThreeBytes <|
      decodeWidthBranch 4 decodeFourBytes [.unreachable]) }

private def decimalCountLoopLabel : FVarId :=
  ⟨Name.mkSimple "usizeReprCountLoop"⟩

private def decimalWriteLoopLabel : FVarId :=
  ⟨Name.mkSimple "usizeReprWriteLoop"⟩

/-- Decimal rendering for the native word-sized integer frontier (`USize`).
Uses a two-pass 32-bit decimal encoding: pass 1 counts the exact ASCII digit
length (`1..10`), allocates an exact-size resident String via
`allocateCapacityName` (`40` bytes for `1..8` digits, `48` bytes for `9..10`
digits, matching `Concrete.allocateString`), and pass 2 writes the ASCII digits
backward from `len - 1` down to `0`. -/
@[no_expose] def usizeReprFunction : Function := {
  name := externalName `USize.repr
  params := #[(usizeParam, .usize)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (decimalRemainderLocal, .uint32),
    (decimalLengthLocal, .uint32), (decimalDigitLocal, .uint32),
    (lowLocal, .uint32)]
  body := [
    .localGet usizeParam,
    .i64ExtendI32U .uint64,
    .i32WrapI64 .uint32,
    .localSet lowLocal,
    .localGet lowLocal,
    .localSet decimalRemainderLocal,
    .i32Const .uint32 1,
    .localSet decimalLengthLocal,
    .loop decimalCountLoopLabel [
      .localGet decimalRemainderLocal,
      .i32Const .uint32 10,
      .i32LtU,
      .ifElse [] [
        .localGet decimalRemainderLocal,
        .i32Const .uint32 10,
        .i32DivU,
        .localSet decimalRemainderLocal,
        .localGet decimalLengthLocal,
        .i32Const .uint32 1,
        .i32Add,
        .localSet decimalLengthLocal,
        .br decimalCountLoopLabel]],
    .localGet decimalLengthLocal,
    .localGet decimalLengthLocal,
    .call (.declaration allocateCapacityName),
    .localSet addressLocal,
    .localGet lowLocal,
    .localSet decimalRemainderLocal,
    .loop decimalWriteLoopLabel [
      .localGet decimalLengthLocal,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet decimalLengthLocal,
      .localGet decimalRemainderLocal,
      .i32Const .uint32 10,
      .i32RemU,
      .localSet decimalDigitLocal,
      .localGet addressLocal,
      .localGet decimalLengthLocal,
      .i32Add,
      .localGet decimalDigitLocal,
      .i32Const .uint32 48,
      .i32Add,
      .i32Store8 .uint32 (u32 headerBytes),
      .localGet decimalRemainderLocal,
      .i32Const .uint32 10,
      .i32DivU,
      .localSet decimalRemainderLocal,
      .i32Const .uint32 0,
      .localGet decimalLengthLocal,
      .i32LtU,
      .ifElse [.br decimalWriteLoopLabel] []],
    .localGet addressLocal,
    .call (.declaration retypeObjectName),
    .ret] }

private def receiveListCodePoint : List Instruction := [
  .localGet listLocal,
  .i32Load .tobject (u32 headerBytes),
  .localSet charLocal,
  .localGet charLocal,
  .call (.declaration ResidentScalarBox.unboxUInt32Name),
  .localSet codePointLocal,
  .localGet codePointLocal,
  .call (.declaration encodeCodePointName),
  .localSet byte3Local,
  .localSet byte2Local,
  .localSet byte1Local,
  .localSet byte0Local,
  .localSet widthLocal]

/-- Move to the tail, giving up our reference to the current node.
`exclusiveLocal` says whether we still own the rest of the List. The tail of an
exclusive node is moved out before the node is freed, so its count does not
change. The first shared node loses one reference, and the rest is only
borrowed from its other owners. -/
private def advanceList : List Instruction := [
  .localGet listLocal,
  .i32Load .tobject (u32 (headerBytes + objectSlotBytes)),
  .localSet tailLocal,
  .localGet exclusiveLocal,
  .ifElse (selectExclusive listLocal ++ [
    .localGet exclusiveLocal,
    .ifElse [
      .localGet listLocal,
      .i32Const .uint32 0,
      .i32Add,
      .i32Const .tobject 1,
      .i32Store .tobject (u32 (headerBytes + objectSlotBytes))] []] ++
    ResidentRelease.checkedDecrementLocal listLocal) [],
  .localGet tailLocal,
  .localSet listLocal]

private def measureListChars : List Instruction := [
  .localGet listParam,
  .localSet listLocal,
  .i32Const .uint32 0,
  .localSet totalLengthLocal,
  .loop listSizeLoop [
    .localGet listLocal,
    .i32Const .uint32 1,
    .i32And,
    .ifElse
      (trapUnlessTrue ([.localGet listLocal] ++ equalsConst .tobject 1))
      (requireListCons listLocal ++ receiveListCodePoint ++ [
        .localGet totalLengthLocal,
        .localGet widthLocal,
        .i32Add,
        .localSet extraLengthLocal] ++
        oomWhenTrue [
          .localGet extraLengthLocal,
          .localGet totalLengthLocal,
          .i32LtU] ++ [
        .localGet extraLengthLocal,
        .localSet totalLengthLocal,
        .localGet listLocal,
        .i32Load .tobject (u32 (headerBytes + objectSlotBytes)),
        .localSet listLocal,
        .br listSizeLoop])]]

private def storeListEncodedByte (byte : FVarId) (offset : UInt32) :
    List Instruction := [
  .localGet cursorLocal,
  .localGet byte,
  .i32Store8 .uint32 offset]

private def storeListCodePoint : List Instruction :=
  storeListEncodedByte byte0Local 0 ++ [
    .i32Const .uint32 1,
    .localGet widthLocal,
    .i32LtU,
    .ifElse (storeListEncodedByte byte1Local 1) [],
    .i32Const .uint32 2,
    .localGet widthLocal,
    .i32LtU,
    .ifElse (storeListEncodedByte byte2Local 2) [],
    .i32Const .uint32 3,
    .localGet widthLocal,
    .i32LtU,
    .ifElse (storeListEncodedByte byte3Local 3) [],
    .localGet cursorLocal,
    .localGet widthLocal,
    .i32Add,
    .localSet cursorLocal]

private def encodeAndConsumeListChars : List Instruction := [
  .localGet listParam,
  .localSet listLocal,
  .localGet addressLocal,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet cursorLocal,
  .i32Const .uint32 1,
  .localSet exclusiveLocal,
  .loop listEncodeLoop [
    .localGet listLocal,
    .i32Const .uint32 1,
    .i32And,
    .ifElse
      (trapUnlessTrue ([.localGet listLocal] ++ equalsConst .tobject 1))
      (requireListCons listLocal ++ receiveListCodePoint ++ advanceList ++
        storeListCodePoint ++ [.br listEncodeLoop])]]

/-- Upstream `lean_string_mk`: consume a resident `List Char`, compute its
UTF-8 extent without an intermediate ByteArray, then encode into one exactly
sized resident String allocation. -/
@[no_expose] def ofListFunction : Function := {
  name := externalName `String.ofList
  params := #[(listParam, .tobject)]
  results := #[.object]
  locals := #[(listLocal, .tobject), (tailLocal, .tobject),
    (charLocal, .tobject), (codePointLocal, .uint32),
    (widthLocal, .uint32), (byte0Local, .uint32),
    (byte1Local, .uint32), (byte2Local, .uint32),
    (byte3Local, .uint32), (totalLengthLocal, .uint32),
    (extraLengthLocal, .uint32), (addressLocal, .uint32),
    (cursorLocal, .uint32), (exclusiveLocal, .uint32)]
  body := measureListChars ++ [
    .localGet totalLengthLocal,
    .call (.declaration allocateName),
    .localSet addressLocal] ++ encodeAndConsumeListChars ++ [
    .localGet addressLocal,
    .call (.declaration retypeObjectName),
    .ret] }

def externalFunctions : Array Function := #[
  pushnFunction,
  appendFunction,
  lengthFunction,
  posOfFunction,
  offsetOfPosFunction,
  utf8ByteSizeFunction,
  extractFunction,
  nextFunction,
  publicAppendFunction,
  publicPushFunction,
  publicLengthFunction,
  positionNextFunction,
  decodeCharFunction,
  ofListFunction,
  stringCompareFunction,
  stringDecEqFunction,
  stringDecidableLTFunction,
  usizeReprFunction,
  rawPrevFunction,
  rawGetFunction,
  rawExtractFunction,
  rawNextFunction,
  getUTF8ByteFunction,
  publicExtractFunction,
  rawIsValidFunction,
  containsFunction,
  memcmpStrFunction]

def internalFunctions : Array Function := #[
  expectedAllocationFunction,
  validateFunction,
  byteLengthFunction,
  capacityFunction,
  allocateCapacityFunction,
  allocateFunction,
  retypeObjectFunction,
  makeNatural32Function,
  copyBytesFunction,
  countLeadingFunction,
  utf8WidthFunction,
  isBoundaryFunction,
  encodeCodePointFunction,
  scaledCountFunction,
  fillCodePointFunction,
  findCodePointFunction]

private def rewriteInstruction (declarations : Array Name) :
    Instruction → Instruction :=
  Instruction.mapCalls (fun n => if declarations.contains n then externalName n else n) (fun _ => none)

private def rewriteFunction (declarations : Array Name)
    (function : Function) : Function :=
  { function with body := function.body.map (rewriteInstruction declarations) }

def expectedSignature? (declaration : Name) : Option Signature :=
  if declaration == `String.Internal.pushn then
    some {
      params := #[.object, .uint32, .tobject]
      results := #[.object] }
  else if declaration == `String.Internal.append then
    some { params := #[.object, .object], results := #[.object] }
  else if declaration == `String.Internal.length then
    some { params := #[.object], results := #[.tobject] }
  else if declaration == `String.Internal.posOf then
    some { params := #[.object, .uint32], results := #[.tobject] }
  else if declaration == `String.Internal.offsetOfPos ||
      declaration == `String.Internal.next then
    some { params := #[.object, .tobject], results := #[.tobject] }
  else if declaration == `String.utf8ByteSize then
    some { params := #[.object], results := #[.tagged] }
  else if declaration == `String.Internal.extract then
    some {
      params := #[.object, .tobject, .tobject]
      results := #[.object] }
  else if declaration == `String.append then
    some { params := #[.object, .object], results := #[.object] }
  else if declaration == `String.push then
    some { params := #[.object, .uint32], results := #[.object] }
  else if declaration == `String.length then
    some { params := #[.object], results := #[.tagged] }
  else if declaration == `String.Pos.next then
    some {
      params := #[.object, .tobject, .erased]
      results := #[.tagged] }
  else if declaration == `String.decodeChar then
    some {
      params := #[.object, .tobject, .erased]
      results := #[.uint32] }
  else if declaration == `String.ofList then
    some { params := #[.tobject], results := #[.object] }
  else if declaration == `String.decEq then
    some { params := #[.object, .object], results := #[.uint8] }
  else if declaration == `String.decidableLT || declaration == `String.compare then
    some { params := #[.object, .object], results := #[.uint8] }
  else if declaration == `USize.repr then
    some { params := #[.usize], results := #[.object] }
  else if declaration == `String.Pos.Raw.prev ||
      declaration == `String.Pos.Raw.get ||
      declaration == `String.Pos.Raw.next ||
      declaration == `String.Pos.Raw.isValid then
    if declaration == `String.Pos.Raw.get then
      some { params := #[.object, .tobject], results := #[.uint32] }
    else if declaration == `String.Pos.Raw.isValid then
      some { params := #[.object, .tobject], results := #[.uint8] }
    else
      some { params := #[.object, .tobject], results := #[.tobject] }
  else if declaration == `String.Pos.Raw.extract ||
      declaration == `String.extract then
    some { params := #[.object, .tobject, .tobject], results := #[.object] }
  else if declaration == `String.getUTF8Byte then
    some { params := #[.object, .tobject, .erased], results := #[.uint8] }
  else if declaration == `String.Internal.contains then
    some { params := #[.object, .uint32], results := #[.uint8] }
  else if declaration == `String.Slice.Pattern.Internal.memcmpStr then
    some {
      params := #[.object, .object, .tobject, .tobject, .tobject,
        .erased, .erased]
      results := #[.uint8] }
  else
    none

private def functionSignature (function : Function) : Signature := {
  params := function.params.map (·.2)
  results := function.results }

private def sourceProviderCompatible (helper provider : Signature) : Bool :=
  helper.params == provider.params &&
    Fir.Wasm.kindsRefine helper.results provider.results

/-- Helpers of the given operations, with the helpers that they call. -/
def implementationHelperNames (declarations : Array Name) : Array Name :=
  let names := declarations.map externalName
  let names := if declarations.contains `String.append then
    Fir.Wasm.addUnique names (externalName `String.Internal.append)
  else names
  let names := if declarations.contains `String.push then
    Fir.Wasm.addUnique names (externalName `String.Internal.pushn)
  else names
  let names := if declarations.contains `String.length then
    Fir.Wasm.addUnique names (externalName `String.Internal.length)
  else names
  let names := if declarations.contains `String.decEq ||
      declarations.contains `String.decidableLT then
    Fir.Wasm.addUnique names (externalName `String.compare)
  else names
  let names := if declarations.contains `String.Pos.next ||
      declarations.contains `String.Pos.Raw.next then
    Fir.Wasm.addUnique names (externalName `String.Internal.next)
  else names
  let names := if declarations.contains `String.Pos.Raw.extract ||
      declarations.contains `String.extract then
    Fir.Wasm.addUnique names (externalName `String.Internal.extract)
  else names
  if declarations.contains `String.Pos.Raw.get then
    Fir.Wasm.addUnique names (externalName `String.decodeChar)
  else names

private def checkPrerequisites (module : Module) : Except LinkError Unit := do
  for name in ResidentNumeric.helperNames do
    unless module.functions.any (·.name == name) do
      throw (.missingNumericHelper name)
  unless module.functions.any (·.name == ResidentRelease.decrementOnceName) do
    throw (.missingOwnershipHelper ResidentRelease.decrementOnceName)

private def checkUnreserved (module : Module) (names : Array Name) : Except LinkError Unit := do
  for name in names do
    if module.imports.any (·.declaration? == some name) ||
        module.functions.any (·.name == name) ||
        module.exports.contains name then
      throw (.reservedDeclaration name)

@[no_expose] def internalizeSelected (module : Module) (declarations : Array Name)
    (validate : Bool) :
    Except LinkError Module := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  unless module.functions.any (·.name == ResidentAllocator.allocateName) &&
      module.functions.any (·.name == ResidentAllocator.oomTrapName) do
    throw .missingAllocator
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  let module ←
    if declarations.contains `String.ofList &&
        !module.functions.any
          (·.name == ResidentReferenceCount.incrementOnceName) then
      ResidentReferenceCount.internalizeIncrements module validate
        |>.mapError fun _ =>
          .missingOwnershipHelper ResidentReferenceCount.incrementOnceName
    else pure module
  let module ←
    if declarations.contains `String.ofList &&
        !module.functions.any (·.name == ResidentScalarBox.unboxUInt32Name) then
      ResidentScalarBox.internalizeOperations module #[.unbox .uint32] validate
        |>.mapError fun _ =>
          .missingOwnershipHelper ResidentScalarBox.unboxUInt32Name
    else pure module
  checkPrerequisites module
  if declarations.contains `String.ofList then
    unless module.functions.any
        (·.name == ResidentReferenceCount.incrementOnceName) do
      throw (.missingOwnershipHelper ResidentReferenceCount.incrementOnceName)
    unless module.functions.any (·.name == ResidentScalarBox.unboxUInt32Name) do
      throw (.missingOwnershipHelper ResidentScalarBox.unboxUInt32Name)
  let selectedImplementationHelperNames := implementationHelperNames declarations
  let selectedHelperNames :=
    internalHelperNames ++ selectedImplementationHelperNames
  checkUnreserved module selectedHelperNames
  for declaration in declarations do
    let imports := module.imports.filter (·.declaration? == some declaration)
    unless imports.size == 1 do
      throw (.missingExternal declaration)
    let some signature := expectedSignature? declaration |
      throw (.incompatibleExternal declaration)
    let some helper := externalFunctions.find?
        (·.name == externalName declaration) |
      throw (.incompatibleExternal declaration)
    unless sourceProviderCompatible (functionSignature helper) signature &&
        sourceProviderCompatible (functionSignature helper)
          imports[0]!.signature do
      throw (.incompatibleExternal declaration)
  let selectedExternalFunctions := externalFunctions.filter fun function =>
    selectedImplementationHelperNames.contains function.name
  let functions :=
    module.functions.map (rewriteFunction declarations) ++ internalFunctions ++
      selectedExternalFunctions
  let imports := module.imports.filter fun import_ =>
    match import_.declaration? with
    | some declaration => !declarations.contains declaration
    | none => true
  let result : Module := {
    module with
    imports
    functions
    exports := selectedHelperNames.foldl Fir.Wasm.addUnique module.exports
    runtimeOperations := Fir.Wasm.collectRuntimeOps functions }
  if validate then
    match Fir.Wasm.validateModule result with
    | .ok () => return result
    | .error error => throw (.invalidOutput error)
  else return result

/-- Internalize the complete historical String frontier, rejecting omissions. -/
@[no_expose] def internalize (module : Module) (validate : Bool := true) : Except LinkError Module :=
  internalizeSelected module externalDeclarations validate

/-- Internalize exactly the supported String operations imported by a source
closure, including any resident implementation dependencies of exposed API
wrappers. Each source import retains fail-closed signature checking. -/
@[no_expose] def internalizeAvailable (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  let declarations := availableExternalDeclarations.filter fun declaration =>
    module.imports.any (·.declaration? == some declaration)
  if declarations.isEmpty then return module
  internalizeSelected module declarations validate

/-- Install the internal helpers, and those of the given operations, that the
module does not have yet. A helper family calls this for the String helpers in
its own bodies, since the source program need not use a String operation.
`String.ofList` has more prerequisites and is not available here. -/
@[no_expose] def ensureHelpers (module : Module) (declarations : Array Name := #[]) :
    Except LinkError Module := do
  if declarations.contains `String.ofList then
    throw (.missingOwnershipHelper ResidentReferenceCount.incrementOnceName)
  let required := implementationHelperNames declarations
  let internal := if module.functions.any (·.name == validateName) then #[]
    else internalFunctions
  let external := externalFunctions.filter fun function =>
    required.contains function.name &&
      !module.functions.any (·.name == function.name)
  let added := internal ++ external
  if added.isEmpty then return module
  checkPrerequisites module
  let names := added.map (·.name)
  checkUnreserved module names
  let functions := module.functions ++ added
  return {
    module with
    functions
    exports := names.foldl Fir.Wasm.addUnique module.exports
    runtimeOperations := Fir.Wasm.collectRuntimeOps functions }

private def externalTypes? (declaration : Name) : Option ExternalTypes :=
  let object := LCNF.ImpureType.object
  let tobject := LCNF.ImpureType.tobject
  let uint32 := LCNF.ImpureType.uint32
  let uint8 := LCNF.ImpureType.uint8
  let tagged := LCNF.ImpureType.tagged
  if declaration == `String.Internal.pushn then
    some {
      params := #[object, uint32, tobject]
      result := object }
  else if declaration == `String.Internal.append then
    some { params := #[object, object], result := object }
  else if declaration == `String.Internal.length then
    some { params := #[object], result := tobject }
  else if declaration == `String.Internal.posOf then
    some { params := #[object, uint32], result := tobject }
  else if declaration == `String.Internal.offsetOfPos ||
      declaration == `String.Internal.next then
    some { params := #[object, tobject], result := tobject }
  else if declaration == `String.utf8ByteSize then
    some { params := #[object], result := tagged }
  else if declaration == `String.Internal.extract then
    some {
      params := #[object, tobject, tobject]
      result := object }
  else if declaration == `String.append then
    some { params := #[object, object], result := object }
  else if declaration == `String.push then
    some { params := #[object, uint32], result := object }
  else if declaration == `String.length then
    some { params := #[object], result := LCNF.ImpureType.tagged }
  else if declaration == `String.Pos.next then
    some {
      params := #[object, tobject, LCNF.ImpureType.erased]
      result := tagged }
  else if declaration == `String.decodeChar then
    some {
      params := #[object, tobject, LCNF.ImpureType.erased]
      result := uint32 }
  else if declaration == `String.ofList then
    some { params := #[tobject], result := object }
  else if declaration == `String.decEq then
    some { params := #[object, object], result := uint8 }
  else if declaration == `String.decidableLT || declaration == `String.compare then
    some { params := #[object, object], result := uint8 }
  else if declaration == `USize.repr then
    some { params := #[LCNF.ImpureType.usize], result := object }
  else if declaration == `String.Pos.Raw.prev ||
      declaration == `String.Pos.Raw.next then
    some { params := #[object, tobject], result := tobject }
  else if declaration == `String.Pos.Raw.get then
    some { params := #[object, tobject], result := uint32 }
  else if declaration == `String.Pos.Raw.isValid then
    some { params := #[object, tobject], result := uint8 }
  else if declaration == `String.Pos.Raw.extract ||
      declaration == `String.extract then
    some { params := #[object, tobject, tobject], result := object }
  else if declaration == `String.getUTF8Byte then
    some {
      params := #[object, tobject, LCNF.ImpureType.erased]
      result := uint8 }
  else if declaration == `String.Internal.contains then
    some { params := #[object, uint32], result := uint8 }
  else if declaration == `String.Slice.Pattern.Internal.memcmpStr then
    some {
      params := #[object, object, tobject, tobject, tobject,
        LCNF.ImpureType.erased, LCNF.ImpureType.erased]
      result := uint8 }
  else
    none

private def exampleExternalImport (declaration : Name) : Import := {
  key := .external declaration
  moduleName := "lean.extern"
  itemName := declaration.toString
  signature := (expectedSignature? declaration).get!
  externalTypes? := externalTypes? declaration }

def exampleStringOperations : Array RuntimeOp := #[
  .literal (.str "") .object,
  .literal (.str "λ\n") .object]

private def exampleStringCaller (index : Nat) (name : Name) : Function := {
  name
  params := #[]
  results := #[.object]
  locals := #[]
  body := [
    .call (.runtime exampleStringOperations[index]!),
    .ret] }

@[no_expose] def exampleStringFunctions : Array Function := #[
  exampleStringCaller 0 `resident_string_empty_literal,
  exampleStringCaller 1 `resident_string_unicode_literal]

@[no_expose] def exampleModule : Module := {
  imports :=
    exampleStringOperations.mapIdx Fir.Wasm.runtimeImport ++
    ResidentNumeric.externalDeclarations.map
      (fun declaration =>
        let signature := (ResidentNumeric.exampleModule.imports.find?
          (·.declaration? == some declaration)).get!.signature
        let types := (ResidentNumeric.exampleModule.imports.find?
          (·.declaration? == some declaration)).get!.externalTypes?
        {
          key := .external declaration
          moduleName := "lean.extern"
          itemName := declaration.toString
          signature
          externalTypes? := types }) ++
    availableExternalDeclarations.map exampleExternalImport
  functions := exampleStringFunctions
  exports := exampleStringFunctions.map (·.name)
  initializers := #[]
  runtimeOperations := exampleStringOperations }

def residentExampleModule : Except String Module := do
  let module ← ResidentAllocator.install exampleModule
    |>.mapError fun error => s!"allocator: {repr error}"
  let module ← ResidentRelease.internalizeReleases module
    |>.mapError fun error => s!"releases: {repr error}"
  let module ← ResidentNumeric.internalize module
    |>.mapError fun error => s!"numeric: {repr error}"
  let module ← ResidentBigNumeric.internalize module
    |>.mapError fun error => s!"big numeric: {repr error}"
  let module ← internalizeAvailable module
    |>.mapError fun error => s!"string: {repr error}"
  ResidentLiteral.internalizeStrings module
    |>.mapError fun error => s!"literal: {repr error}"

def manifest : Json :=
  Json.mkObj [
    ("sourceEntry", externalName `String.Internal.append |>.toString),
    ("entry", externalName `String.Internal.append |>.toString),
    ("params", Json.arr #["object", "object"]),
    ("result", "object"),
    ("closureDispatch", Json.arr #[]),
    ("closureDescriptors", Json.arr #[]),
    ("imports", Json.arr #[]),
    ("stringEncoding", "UTF-8"),
    ("walkerImplementation", "structured-loop"),
    ("status", "generation-only; W6 String contract proofs pending")]

#guard match residentExampleModule with
  | .ok module =>
      module.imports.isEmpty &&
      module.runtimeOperations.isEmpty &&
      availableExternalHelperNames.all module.exports.contains &&
      module.memory == some ResidentRuntime.residentMemory &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false

#guard match internalizeAvailable {
    imports := #[]
    functions := #[]
    exports := #[]
    initializers := #[]
    runtimeOperations := #[] } with
  | .ok module => module.imports.isEmpty && module.functions.isEmpty
  | .error _ => false

theorem sharedStringAllocation_le (newSize capacity : Nat)
    (hcap : capacity ≤ 2 * newSize) :
    align8 (headerBytes + capacity) ≤ headerBytes + 2 * newSize + 24 := by
  simp only [align8, headerBytes]; omega

#guard appendFunction.body.contains (.ifElse [
  .i32Const .uint32 0,
  .localSet reuseLocal,
  .i32Const .uint32 0,
  .localSet exclusiveLocal] [])

private partial def instructionContains (target : Instruction) :
    Instruction → Bool
  | instruction@(.block _ body) | instruction@(.loop _ body) =>
      instruction == target || body.any (instructionContains target)
  | instruction@(.ifElse thenBody elseBody) =>
      instruction == target || thenBody.any (instructionContains target) ||
        elseBody.any (instructionContains target)
  | instruction => instruction == target

#guard #[allocateCapacityFunction.body, scaledCountFunction.body,
    appendFunction.body, pushnFunction.body, ofListFunction.body].all fun body =>
  body.any (instructionContains (.call (.declaration ResidentAllocator.oomTrapName)))
#guard allocateCapacityFunction.body.any
  (instructionContains (.i32Const .uint32 (u32 maxContainerBytes)))
#guard capacityFunction.body.any
  (instructionContains (.i32Const .uint32 (u32 maxContainerBytes)))
#guard allocateCapacityFunction.body.any fun
  | .loop label _ => label == zeroTailLoopLabel
  | _ => false
#guard allocateCapacityFunction.body.any
  (instructionContains (.i64Store .uint64 0))
#guard selectGrowthCapacity.any
  (instructionContains (.i32Const .uint32 (u32 maxContainerBytes)))
#guard !validateFunction.body.any
  (instructionContains (.call (.declaration ResidentAllocator.oomTrapName)))
#guard !expectedAllocationFunction.body.any
  (instructionContains (.call (.declaration ResidentAllocator.oomTrapName)))

-- Regression check (`FIR-BUG-wasm-none-string-pos-multilimb-nat`): all six
-- arbitrary-position String helpers validate positions via arbitrary-precision
-- `ResidentBigNumeric.validateNaturalName` and branch on `naturalCountName > 1`,
-- never calling the one-limb `ResidentNumeric.validateNaturalName`.
#guard #[offsetOfPosFunction.body, extractFunction.body, nextFunction.body,
    rawIsValidFunction.body, rawGetFunction.body, rawPrevFunction.body].all fun body =>
  body.any (instructionContains (.call (.declaration ResidentBigNumeric.validateNaturalName))) &&
  body.any (instructionContains (.call (.declaration ResidentBigNumeric.naturalCountName))) &&
  !body.any (instructionContains (.call (.declaration ResidentNumeric.validateNaturalName)))

-- Regression (`FIR-BUG-wasm-none-list-consume-retain-before-release`):
-- `String.ofList` moves the tails of the nodes it frees and retains nothing.
#guard !ofListFunction.body.any (instructionContains
  (.call (.declaration ResidentReferenceCount.incrementOnceName)))

-- Regression (`FIR-BUG-wasm-none-string-contains-owned-leak`):
-- `String.Internal.contains` owns its String parameter and must release it.
#guard containsFunction.body.any
  (instructionContains (.call (.declaration ResidentRelease.decrementOnceName)))

-- Regression (`FIR-BUG-wasm-none-require-list-cons-exact-allocation-trap`):
-- `requireListCons` must accept reused blocks with `allocationBytes ≥ 40`
-- (checking `<u 40`, never `== 40`).
private def containsSublist (needle haystack : List Instruction) : Bool :=
  match haystack with
  | [] => needle.isEmpty
  | _ :: rest =>
      (haystack.take needle.length == needle) || containsSublist needle rest
#guard containsSublist
  (load32 listLocal headerAllocationBytesOffset ++ [
    .i32Const .uint32 (u32 listConsAllocationBytes),
    .i32LtU])
  (requireListCons listLocal)
#guard !containsSublist
  (load32 listLocal headerAllocationBytesOffset ++
    equalsConst .uint32 (u32 listConsAllocationBytes))
  (requireListCons listLocal)

end Fir.Wasm.Emit.ResidentString
