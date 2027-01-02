module

public import Fir.Wasm.Emit.ResidentCallSite
public import Fir.Wasm.Emit.ResidentNumeric
public import Fir.Wasm.Emit.ResidentReferenceCount
public import Fir.Wasm.Emit.ResidentRelease
public import Fir.Wasm.Emit.ResidentContainerLayout
meta import Fir.Wasm.Emit.ResidentCallSite
meta import Fir.Wasm.Emit.ResidentNumeric
meta import Fir.Wasm.Emit.ResidentReferenceCount
meta import Fir.Wasm.Emit.ResidentRelease
meta import Fir.Wasm.Emit.ResidentContainerLayout

@[expose] public section

namespace Fir.Wasm.Emit.ResidentArray

open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.Wasm.Emit.ResidentContainerLayout (zeroTailWords32Body)
open Lean
open Lean.Compiler

/-!
# Reference-counted resident arrays

Closed applications transfer a complete input graph and decode copied output
values. Boundary arrays may be persistent, while arrays allocated by compiled
Lean are ordinary live values with reference count one. Mutating operations
follow Lean's exclusive-update and copy-on-write discipline inside the Wasm
module; hosts only write the documented boundary layout.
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
  | callSite (error : ResidentCallSite.Error)
  deriving Inhabited, Repr

private def u32 (value : Nat) : UInt32 := UInt32.ofNat value

/-- ASCII `ARRY`, stored in `opaque.aux0`. -/
def arrayMarker : UInt32 := ResidentContainerLayout.arrayMarker

def allocateEmptyName : Name := `fir_array_allocate_empty
def allocateListConsName : Name := `fir_array_allocate_list_cons
def swapElementsName : Name := `fir_array_swap_elements

def externalDeclarations : Array Name := #[
  `Array.size,
  `Array.get!InternalBorrowed,
  `Array.emptyWithCapacity,
  `Array.mkEmpty,
  `Array.getInternalBorrowed,
  `Array.push,
  `Array.get!Internal]

/--
Additional array operations linked only when the captured source closure needs
them.  They are deliberately not part of `externalDeclarations`, so the
historical strict `internalize` frontier remains source-compatible.
-/
def availableExternalDeclarations : Array Name :=
  externalDeclarations ++ #[`Array.usize, `Array.ugetBorrowed, `Array.uget,
    `Array.uset, `Array.replicate, `Array.pop, `Array.getInternal,
    `Array.set, `Array.set!, `Array.swap, `Array.mk, `Array.toList]

def externalName (declaration : Name) : Name :=
  Name.mkSimple s!"fir_ext_{declaration.toString.replace "." "_"}"

def externalHelperNames : Array Name :=
  availableExternalDeclarations.map externalName
def helperNames : Array Name :=
  #[allocateEmptyName, allocateListConsName, swapElementsName] ++ externalHelperNames

private def erasedParam : FVarId := ⟨`erased⟩
private def defaultParam : FVarId := ⟨`default⟩
private def arrayParam : FVarId := ⟨`array⟩
private def indexParam : FVarId := ⟨`index⟩
private def index2Param : FVarId := ⟨`index2⟩
private def proofParam : FVarId := ⟨`proof⟩
private def proof2Param : FVarId := ⟨`proof2⟩
private def capacityParam : FVarId := ⟨`capacity⟩
private def valueParam : FVarId := ⟨`value⟩
private def listParam : FVarId := ⟨`list⟩
private def tailParam : FVarId := ⟨`tail⟩

private def addressLocal : FVarId := ⟨`address⟩
private def inputAddressLocal : FVarId := ⟨`inputAddress⟩
private def sizeLocal : FVarId := ⟨`size⟩
private def capacityLocal : FVarId := ⟨`capacityValue⟩
private def newCapacityLocal : FVarId := ⟨`newCapacity⟩
private def refCountLocal : FVarId := ⟨`refCount⟩
private def exclusiveLocal : FVarId := ⟨`exclusive⟩
private def reuseLocal : FVarId := ⟨`reuse⟩
private def indexLocal : FVarId := ⟨`indexValue⟩
private def index2Local : FVarId := ⟨`index2Value⟩
private def indexHighLocal : FVarId := ⟨`indexHigh⟩
private def countLocal : FVarId := ⟨`count⟩
private def sourceCursorLocal : FVarId := ⟨`sourceCursor⟩
private def targetCursorLocal : FVarId := ⟨`targetCursor⟩
private def allocationBytesLocal : FVarId := ⟨`allocationBytes⟩
private def elementLocal : FVarId := ⟨`element⟩
private def element2Local : FVarId := ⟨`element2⟩
private def listLocal : FVarId := ⟨`listValue⟩
private def tailLocal : FVarId := ⟨`tailValue⟩
private def rawLocal : FVarId := ⟨`raw⟩
private def savedScratchLocal : FVarId := ⟨`savedScratch⟩
private def objectResultLocal : FVarId := ⟨`objectResult⟩
private def taggedResultLocal : FVarId := ⟨`taggedResult⟩
private def tobjectResultLocal : FVarId := ⟨`tobjectResult⟩
@[no_expose] def inlineSetErasedLocal : FVarId := ⟨`_fir_inline_Array_set_erased⟩
@[no_expose] def inlineSetArrayLocal : FVarId := ⟨`_fir_inline_Array_set_array⟩
@[no_expose] def inlineSetIndexParamLocal : FVarId :=
  ⟨`_fir_inline_Array_set_index_param⟩
@[no_expose] def inlineSetValueLocal : FVarId := ⟨`_fir_inline_Array_set_value⟩
@[no_expose] def inlineSetIndexLocal : FVarId := ⟨`_fir_inline_Array_set_index⟩
@[no_expose] def inlineSetCursorLocal : FVarId := ⟨`_fir_inline_Array_set_cursor⟩
@[no_expose] def inlineSetElementLocal : FVarId := ⟨`_fir_inline_Array_set_element⟩
@[no_expose] def inlineSetResultLocal : FVarId := ⟨`_fir_inline_Array_set_result⟩
@[no_expose] def inlineSetBangErasedLocal : FVarId := ⟨`_fir_inline_Array_setBang_erased⟩
@[no_expose] def inlineSetBangArrayLocal : FVarId := ⟨`_fir_inline_Array_setBang_array⟩
@[no_expose] def inlineSetBangIndexParamLocal : FVarId :=
  ⟨`_fir_inline_Array_setBang_index_param⟩
@[no_expose] def inlineSetBangValueLocal : FVarId := ⟨`_fir_inline_Array_setBang_value⟩
@[no_expose] def inlineSetBangIndexLocal : FVarId := ⟨`_fir_inline_Array_setBang_index⟩
@[no_expose] def inlineSetBangCursorLocal : FVarId := ⟨`_fir_inline_Array_setBang_cursor⟩
@[no_expose] def inlineSetBangElementLocal : FVarId := ⟨`_fir_inline_Array_setBang_element⟩
@[no_expose] def inlineSetBangEligibleLocal : FVarId := ⟨`_fir_inline_Array_setBang_eligible⟩
@[no_expose] def inlineSetBangResultLocal : FVarId := ⟨`_fir_inline_Array_setBang_result⟩

private def copyLoopLabel : FVarId := ⟨`copyLoop⟩
private def retainedCopyLoopLabel : FVarId := ⟨`retainedCopyLoop⟩
private def zeroTailLoopLabel : FVarId := ⟨`arrayZeroTailLoop⟩
private def listCountLoopLabel : FVarId := ⟨`arrayListCountLoop⟩
private def listFillLoopLabel : FVarId := ⟨`arrayListFillLoop⟩
private def arrayListCursorLoopLabel : FVarId := ⟨`arrayListCursorLoop⟩
private def arrayToListLoopLabel : FVarId := ⟨`arrayToListLoop⟩

private def equalsConst (kind : AbiKind) (value : UInt32) : List Instruction :=
  [.i32Const kind value, .i32Eq]

private def trapUnless (condition : List Instruction) : List Instruction :=
  condition ++ [.ifElse [] [.unreachable]]

private def trapWhenTrue (condition : List Instruction) : List Instruction :=
  condition ++ [.ifElse [.unreachable] []]

private def oomWhenTrue (condition : List Instruction) : List Instruction :=
  condition ++ [.ifElse [.call (.declaration ResidentAllocator.oomTrapName)] []]

private def load32 (object : FVarId) (offset : Nat) : List Instruction :=
  [.localGet object, .i32Load .uint32 (u32 offset)]

/--
Publish one four-byte FIR object lane (`objectSlotBytes = 4`).
-/
@[no_expose] def storeObjectWord (address value : FVarId) (offset : Nat := 0) :
    List Instruction := [
  .localGet address,
  .localGet value,
  .i32Store .tobject (u32 offset)]

inductive InputValidation where
  /-- Validate a raw/public Array address before inspecting its header. -/
  | checked
  /--
  Consume the resident Array invariant already carried by typed compiled
  execution. Index behavior is classified independently below.
  -/
  | trusted

inductive ProofIndexValidation where
  /-- Reconstruct and check an erased proof premise for a raw/public call. -/
  | checked
  /-- Consume the erased proof premise carried by well-typed compiled code. -/
  | trusted

structure CallValidation where
  input : InputValidation
  proofIndex : ProofIndexValidation

private def checkedCalls : CallValidation := {
  input := .checked
  proofIndex := .checked }

private def trustedCalls : CallValidation := {
  input := .trusted
  proofIndex := .trusted }

/-- Trap unless a heap word addresses an aligned live object with consistent
ownership metadata. -/
private def requireLiveObject (object : FVarId) : List Instruction :=
  trapUnless ([
    .localGet object,
    .i32Const .uint32 (u32 heapBase),
    .i32LtU] ++ equalsConst .uint32 0) ++
  trapUnless (
    [.localGet object,
      .i32Const .uint32 (u32 (target.heapAlignment - 1)),
      .i32And] ++ equalsConst .uint32 0) ++
  load32 object headerFlagsOffset ++ equalsConst .uint32 liveFlag ++
    [.ifElse
      (trapWhenTrue (load32 object headerRefCountOffset ++
        equalsConst .uint32 0))
      (trapUnless (load32 object headerFlagsOffset ++
          equalsConst .uint32 (persistentFlag + liveFlag)) ++
        trapWhenTrue (load32 object headerRefCountOffset))]

private def requireArray (array : FVarId) : List Instruction :=
  requireLiveObject array ++
  trapUnless (
    [.localGet array,
      .i32Load .uint32 (u32 headerKindOffset)] ++
      equalsConst .uint32 ObjectKind.opaque.code) ++
  trapUnless (
    [.localGet array,
      .i32Load .uint32 (u32 headerAux0Offset)] ++
      equalsConst .uint32 arrayMarker) ++
  trapWhenTrue (load32 array headerAux3Offset) ++
  trapWhenTrue (load32 array headerAux2Offset ++
    load32 array headerAux1Offset ++ [.i32LtU])

private def validateArrayInput (validation : InputValidation)
    (array : FVarId) : List Instruction :=
  match validation with
  | .checked => requireArray array
  | .trusted => []

/--
Validate the representation of a dynamic Nat index from a raw/public caller.
Heap Nats of any limb count and reference count are accepted. A one-limb heap
Nat must exceed the immediate range, so every accepted heap index is larger
than any resident Array size.
-/
private def validateDynamicIndexInput (validation : InputValidation)
    (index : FVarId) : List Instruction :=
  match validation with
  | .checked => [
      .localGet index,
      .i32Const .uint32 1,
      .i32And,
      .ifElse []
        (requireLiveObject index ++
          trapUnless (load32 index headerKindOffset ++
            equalsConst .uint32 ObjectKind.natural.code) ++
          trapWhenTrue (load32 index headerAux1Offset ++
            equalsConst .uint32 0) ++
          load32 index headerAux1Offset ++ equalsConst .uint32 1 ++ [
            .ifElse
              (load32 index (headerBytes + 4) ++ equalsConst .uint32 0 ++ [
                .ifElse
                  (trapUnless ([
                    .i32Const .uint32 (u32 maxImmediatePayload)] ++
                    load32 index headerBytes ++ [.i32LtU]))
                  []])
              []])]
  | .trusted => []

private def listConsAllocationBytes : Nat :=
  headerBytes + 2 * objectSlotBytes

/-- Validate the concrete two-object-field representation of `List.cons`. -/
private def requireListCons (list : FVarId) : List Instruction :=
  requireLiveObject list ++
  trapUnless (load32 list headerKindOffset ++
    equalsConst .uint32 ObjectKind.constructor.code) ++
  trapWhenTrue (load32 list headerAllocationBytesOffset ++ [
    .i32Const .uint32 (u32 listConsAllocationBytes),
    .i32LtU]) ++
  trapUnless (load32 list headerAux0Offset ++ equalsConst .uint32 1) ++
  trapUnless (load32 list headerAux1Offset ++ equalsConst .uint32 2) ++
  trapWhenTrue (load32 list headerAux2Offset) ++
  trapWhenTrue (load32 list headerAux3Offset)

private def loadSize (array : FVarId) : List Instruction := [
  .localGet array,
  .i32Load .uint32 (u32 headerAux1Offset),
  .localSet sizeLocal]

private def loadCapacity (array : FVarId) : List Instruction := [
  .localGet array,
  .i32Load .uint32 (u32 headerAux2Offset),
  .localSet capacityLocal]

private def decodeNaturalIndex (param destination : FVarId) : List Instruction := [
  .localGet param,
  .call (.declaration ResidentNumeric.validateNaturalName),
  .localGet param,
  .call (.declaration ResidentNumeric.naturalHighName),
  .i32Const .uint32 0,
  .i32Eq,
  .ifElse [] [.unreachable],
  .localGet param,
  .call (.declaration ResidentNumeric.naturalLowName),
  .localSet destination]

private def decodeIndex : List Instruction :=
  decodeNaturalIndex indexParam indexLocal

/-- Lean's proof-indexed Array primitives use `lean_unbox` directly. A valid
Array index is necessarily a canonical immediate Nat because the resident
wasm32 allocation bound is below the maximum immediate payload. -/
private def decodeTrustedNaturalIndex (param destination : FVarId) :
    List Instruction := [
  .localGet param,
  .i32Const .uint32 1,
  .i32ShrU,
  .localSet destination]

/--
Decode an index that carries no bounds proof. Like upstream `lean_array_get`,
only an immediate Nat can be in bounds: a heap Nat exceeds every resident
Array size. It decodes to the size, which fails the caller's bounds test
without reading a limb.
-/
private def decodeDynamicNaturalIndex (param destination : FVarId) :
    List Instruction := [
  .localGet param,
  .i32Const .uint32 1,
  .i32And,
  .ifElse
    (decodeTrustedNaturalIndex param destination)
    [.localGet sizeLocal, .localSet destination]]

private def decodeProofNaturalIndex (validation : ProofIndexValidation)
    (param destination : FVarId) : List Instruction :=
  match validation with
  | .checked =>
      decodeNaturalIndex param destination ++ trapUnless [
        .localGet destination,
        .localGet sizeLocal,
        .i32LtU]
  | .trusted => decodeTrustedNaturalIndex param destination

private def decodeProofUSizeIndex (validation : ProofIndexValidation)
    (param destination : FVarId) : List Instruction :=
  match validation with
  | .checked => [
      .localGet param,
      .i64ExtendI32U .uint64,
      .i32WrapI64 .uint32,
      .localSet destination,
      .localGet destination,
      .localGet sizeLocal,
      .i32LtU,
      .ifElse [] [.unreachable]]
  | .trusted => [
      .localGet param,
      .i64ExtendI32U .uint64,
      .i32WrapI64 .uint32,
      .localSet destination]

private def storeHeaderWord (offset : Nat) (value : List Instruction) :
    List Instruction :=
  [.localGet addressLocal] ++ value ++ [.i32Store .uint32 (u32 offset)]

private def initializeHeader (newSize newCapacity : List Instruction) :
    List Instruction :=
  storeHeaderWord headerKindOffset
      [.i32Const .uint32 ObjectKind.opaque.code] ++
  storeHeaderWord headerFlagsOffset
      [.i32Const .uint32 liveFlag] ++
  storeHeaderWord headerRefCountOffset [.i32Const .uint32 1] ++
  storeHeaderWord headerAllocationBytesOffset
      [.localGet allocationBytesLocal] ++
  storeHeaderWord headerAux0Offset [.i32Const .uint32 arrayMarker] ++
  storeHeaderWord headerAux1Offset newSize ++
  storeHeaderWord headerAux2Offset newCapacity ++
  storeHeaderWord headerAux3Offset [.i32Const .uint32 0] ++
  -- Zero spare capacity slots and trailing 8-byte alignment padding
  -- `[headerBytes + 4 * newSize .. allocationBytesLocal)` using the exact
  -- `allocationBytesLocal` passed to `ResidentAllocator.allocateName`:
  -- at most one 4-byte `i32.store 0` to reach 8-byte alignment, then
  -- 8-byte `i64.store 0` words.
  newSize ++ [
  .localSet countLocal,
  .localGet countLocal,
  .localGet countLocal,
  .i32Add,
  .localSet countLocal,
  .localGet countLocal,
  .localGet countLocal,
  .i32Add,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet countLocal] ++
  zeroTailWords32Body addressLocal countLocal allocationBytesLocal
    zeroTailLoopLabel

private def retypeAddressValue : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet addressLocal,
  .i32Store .uint32 0,
  .i32Const .uint32 0,
  .i32Load .object 0,
  .localSet objectResultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet objectResultLocal]

private def retypeAddress : List Instruction :=
  retypeAddressValue ++ [.ret]

private def retypeAddressTObject : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet addressLocal,
  .i32Store .uint32 0,
  .i32Const .uint32 0,
  .i32Load .tobject 0,
  .localSet tobjectResultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet tobjectResultLocal,
  .ret]

private def checkedInputAddress : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet arrayParam,
  .i32Store .object 0,
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet inputAddressLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0]

/-
Typed closed applications already carry the resident Array representation
invariant. Preserve the raw/public scratch retype, but let the trusted path use
the same typed extend/wrap bridge as the accepted direct Nat/USize result
paths. Binaryen erases the bridge to the physical i32 word, so exclusive Array
updates no longer touch scratch memory before testing uniqueness.
-/
private def trustedInputAddress : List Instruction := [
  .localGet arrayParam,
  .i64ExtendI32U .uint64,
  .i32WrapI64 .uint32,
  .localSet inputAddressLocal]

private def captureInputAddress (validation : InputValidation) :
    List Instruction :=
  match validation with
  | .checked => checkedInputAddress
  | .trusted => trustedInputAddress

private def retypeTagged : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet rawLocal,
  .i32Store .uint32 0,
  .i32Const .uint32 0,
  .i32Load .tagged 0,
  .localSet taggedResultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet taggedResultLocal,
  .ret]

private def allocationBytesBody : List Instruction := [
  .localGet capacityLocal,
  .localGet capacityLocal,
  .i32Add,
  .localSet allocationBytesLocal] ++
  oomWhenTrue [
    .localGet allocationBytesLocal,
    .localGet capacityLocal,
    .i32LtU] ++ [
  .localGet allocationBytesLocal,
  .localSet countLocal,
  .localGet countLocal,
  .localGet countLocal,
  .i32Add,
  .localSet allocationBytesLocal] ++
  oomWhenTrue [
    .localGet allocationBytesLocal,
    .localGet countLocal,
    .i32LtU] ++ [
  .localGet allocationBytesLocal,
  .localSet countLocal,
  .localGet allocationBytesLocal,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet allocationBytesLocal] ++
  oomWhenTrue [
    .localGet allocationBytesLocal,
    .localGet countLocal,
    .i32LtU] ++ [
  .localGet allocationBytesLocal,
  .i32Const .uint32 7,
  .i32And,
  .ifElse ([
    .localGet allocationBytesLocal,
    .localSet countLocal,
    .localGet allocationBytesLocal,
    .i32Const .uint32 4,
    .i32Add,
    .localSet allocationBytesLocal] ++
    oomWhenTrue [
      .localGet allocationBytesLocal,
      .localGet countLocal,
      .i32LtU]) []]

/-- Decode a requested Array length/capacity Nat. Malformed Nats trap unmarked;
valid Nats `≥ 2^32` (one-limb with nonzero high word or multi-limb) cannot fit
in Wasm32 linear memory and trap through `ResidentAllocator.oomTrapName`. -/
private def decodeAllocationCount (param destination : FVarId) :
    List Instruction := [
  .localGet param,
  .i32Const .uint32 1,
  .i32And,
  .ifElse
    (decodeTrustedNaturalIndex param destination)
    (requireLiveObject param ++
      trapUnless (load32 param headerKindOffset ++
        equalsConst .uint32 ObjectKind.natural.code) ++
      trapUnless (load32 param headerAux0Offset ++
        equalsConst .uint32 bigNaturalMarker) ++
      trapWhenTrue (load32 param headerAux3Offset) ++
      trapWhenTrue (load32 param headerAux1Offset ++
        equalsConst .uint32 0) ++
      load32 param headerAux1Offset ++ equalsConst .uint32 1 ++ [
      .ifElse
        (trapUnless (load32 param headerAllocationBytesOffset ++
            equalsConst .uint32 (u32 (headerBytes + naturalLimbBytes))) ++
          load32 param (headerBytes + 4) ++ equalsConst .uint32 0 ++ [
          .ifElse
            (trapUnless ([
              .i32Const .uint32 (u32 maxImmediatePayload)] ++
              load32 param headerBytes ++ [.i32LtU]) ++
              load32 param headerBytes ++ [.localSet destination])
            [.call (.declaration ResidentAllocator.oomTrapName)]])
        [.call (.declaration ResidentAllocator.oomTrapName)]])]

private def decodeCapacity : List Instruction :=
  decodeAllocationCount capacityParam capacityLocal

@[no_expose] def allocateEmptyFunction : Function := {
  name := allocateEmptyName
  params := #[(capacityParam, .uint32)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (capacityLocal, .uint32),
    (countLocal, .uint32), (allocationBytesLocal, .uint32),
    (savedScratchLocal, .uint32), (objectResultLocal, .object)]
  body := [
    .localGet capacityParam,
    .localSet capacityLocal] ++ allocationBytesBody ++ [
    .localGet allocationBytesLocal,
    .call (.declaration ResidentAllocator.allocateName),
    .localSet addressLocal] ++
    initializeHeader [.i32Const .uint32 0] [.localGet capacityLocal] ++
    retypeAddress }

/-- Allocate the ordinary resident representation of `List.cons`. The helper
consumes the owned head and tail references supplied by its caller. -/
@[no_expose] def allocateListConsFunction : Function := {
  name := allocateListConsName
  params := #[(valueParam, .tobject), (tailParam, .tobject)]
  results := #[.tobject]
  locals := #[(addressLocal, .uint32), (savedScratchLocal, .uint32),
    (tobjectResultLocal, .tobject)]
  body := [
    .i32Const .uint32 (u32 listConsAllocationBytes),
    .call (.declaration ResidentAllocator.allocateName),
    .localSet addressLocal] ++
    storeHeaderWord headerKindOffset
      [.i32Const .uint32 ObjectKind.constructor.code] ++
    storeHeaderWord headerFlagsOffset [.i32Const .uint32 liveFlag] ++
    storeHeaderWord headerRefCountOffset [.i32Const .uint32 1] ++
    storeHeaderWord headerAllocationBytesOffset
      [.i32Const .uint32 (u32 listConsAllocationBytes)] ++
    storeHeaderWord headerAux0Offset [.i32Const .uint32 1] ++
    storeHeaderWord headerAux1Offset [.i32Const .uint32 2] ++
    storeHeaderWord headerAux2Offset [.i32Const .uint32 0] ++
    storeHeaderWord headerAux3Offset [.i32Const .uint32 0] ++
    storeObjectWord addressLocal valueParam headerBytes ++
    storeObjectWord addressLocal tailParam
      (headerBytes + objectSlotBytes) ++
    retypeAddressTObject }

@[no_expose] def sizeFunctionFor (validation : InputValidation) : Function := {
  name := externalName `Array.size
  params := #[(erasedParam, .erased), (arrayParam, .object)]
  results := #[.tagged]
  locals := #[(sizeLocal, .uint32), (rawLocal, .uint32),
    (savedScratchLocal, .uint32), (taggedResultLocal, .tagged)]
  body := validateArrayInput validation arrayParam ++ loadSize arrayParam ++ [
    .localGet sizeLocal,
    .localGet sizeLocal,
    .i32Add,
    .i32Const .uint32 1,
    .i32Add,
    .localSet rawLocal] ++ retypeTagged }

@[no_expose] def sizeFunction : Function := sizeFunctionFor .checked

@[no_expose] def usizeFunctionFor (validation : InputValidation) : Function := {
  name := externalName `Array.usize
  params := #[(erasedParam, .erased), (arrayParam, .object)]
  results := #[.usize]
  locals := #[(sizeLocal, .uint32)]
  body := validateArrayInput validation arrayParam ++ loadSize arrayParam ++ [
    .localGet sizeLocal,
    .i64ExtendI32U .uint64,
    .i32WrapI64 .usize,
    .ret] }

@[no_expose] def usizeFunction : Function := usizeFunctionFor .checked

private def countInputList : List Instruction := [
  .localGet listParam,
  .localSet listLocal,
  .i32Const .uint32 0,
  .localSet countLocal,
  .loop listCountLoopLabel ([
    .localGet listLocal,
    .i32Const .uint32 1,
    .i32And,
    .ifElse
      (trapUnless ([.localGet listLocal] ++ equalsConst .tobject 1))
      (requireListCons listLocal ++ [
        .localGet countLocal,
        .i32Const .uint32 1,
        .i32Add,
        .localSet countLocal] ++
        oomWhenTrue ([.localGet countLocal] ++ equalsConst .uint32 0) ++ [
        .localGet listLocal,
        .i32Load .tobject
          (u32 (headerBytes + objectSlotBytes)),
        .localSet listLocal,
        .br listCountLoopLabel])]),
  .localGet countLocal,
  .localSet sizeLocal]

private def checkedSelectExclusive (object : FVarId) : List Instruction := [
  .i32Const .uint32 0,
  .localSet exclusiveLocal,
  .localGet object,
  .i32Load .uint32 (u32 headerFlagsOffset)] ++
  equalsConst .uint32 liveFlag ++ [
  .ifElse (
    [.localGet object,
      .i32Load .uint32 (u32 headerRefCountOffset)] ++
    equalsConst .uint32 1 ++ [
      .ifElse [
        .i32Const .uint32 1,
        .localSet exclusiveLocal] []]) []]

private def retainElement : List Instruction := [
  .localGet elementLocal,
  .call (.declaration ResidentReferenceCount.incrementOnceName)]

/-- Fill a freshly allocated Array while consuming the input List one node at
a time. `exclusiveLocal` says whether we still own the rest of the List. Both
fields of an exclusive node are moved out before the node is freed, so their
counts do not change. The first shared node loses one reference, and the rest
is only borrowed from its other owners, so its elements are retained. -/
private def consumeListIntoArray : List Instruction := [
  .localGet listParam,
  .localSet listLocal,
  .localGet addressLocal,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet targetCursorLocal,
  .i32Const .uint32 0,
  .localSet countLocal,
  .i32Const .uint32 1,
  .localSet exclusiveLocal,
  .loop listFillLoopLabel [
    .localGet countLocal,
    .localGet sizeLocal,
    .i32LtU,
    .ifElse (requireListCons listLocal ++ [
      .localGet listLocal,
      .i32Load .tobject (u32 headerBytes),
      .localSet elementLocal,
      .localGet listLocal,
      .i32Load .tobject (u32 (headerBytes + objectSlotBytes)),
      .localSet tailLocal,
      .localGet exclusiveLocal,
      .ifElse (checkedSelectExclusive listLocal ++ [
        .localGet exclusiveLocal,
        .ifElse [
          .localGet listLocal,
          .i32Const .uint32 0,
          .i32Add,
          .i32Const .tobject 1,
          .i32Store .tobject (u32 headerBytes),
          .localGet listLocal,
          .i32Const .uint32 0,
          .i32Add,
          .i32Const .tobject 1,
          .i32Store .tobject (u32 (headerBytes + objectSlotBytes))]
          retainElement] ++
        ResidentRelease.checkedDecrementLocal listLocal)
        retainElement] ++
      storeObjectWord targetCursorLocal elementLocal ++ [
      .localGet targetCursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes),
      .i32Add,
      .localSet targetCursorLocal,
      .localGet tailLocal,
      .localSet listLocal,
      .localGet countLocal,
      .i32Const .uint32 1,
      .i32Add,
      .localSet countLocal,
      .br listFillLoopLabel]) []]] ++
  trapUnless ([.localGet listLocal] ++ equalsConst .tobject 1)

/-- Resident implementation of the upstream `Array.mk` extern. -/
@[no_expose] def mkFunction : Function := {
  name := externalName `Array.mk
  params := #[(erasedParam, .erased), (listParam, .tobject)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (capacityLocal, .uint32), (countLocal, .uint32),
    (targetCursorLocal, .uint32), (allocationBytesLocal, .uint32),
    (elementLocal, .tobject), (listLocal, .tobject),
    (tailLocal, .tobject), (savedScratchLocal, .uint32),
    (objectResultLocal, .object), (exclusiveLocal, .uint32)]
  body := countInputList ++ [
    .localGet sizeLocal,
    .localSet capacityLocal] ++ allocationBytesBody ++ [
    .localGet allocationBytesLocal,
    .call (.declaration ResidentAllocator.allocateName),
    .localSet addressLocal] ++
    initializeHeader [.localGet sizeLocal] [.localGet capacityLocal] ++
    consumeListIntoArray ++ retypeAddress }

private def advanceToArrayEnd : List Instruction := [
  .localGet arrayParam,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet sourceCursorLocal,
  .i32Const .uint32 0,
  .localSet countLocal,
  .loop arrayListCursorLoopLabel [
    .localGet countLocal,
    .localGet sizeLocal,
    .i32LtU,
    .ifElse [
      .localGet sourceCursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes),
      .i32Add,
      .localSet sourceCursorLocal,
      .localGet countLocal,
      .i32Const .uint32 1,
      .i32Add,
      .localSet countLocal,
      .br arrayListCursorLoopLabel] []]]

/-- Build the List from the back. The elements of an exclusive Array move to
the List, and the others are retained. -/
private def buildListFromArray : List Instruction := [
  .i32Const .tobject 1,
  .localSet listLocal,
  .localGet sizeLocal,
  .localSet countLocal,
  .loop arrayToListLoopLabel [
    .i32Const .uint32 0,
    .localGet countLocal,
    .i32LtU,
    .ifElse [
      .localGet countLocal,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet countLocal,
      .localGet sourceCursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes),
      .i32Sub,
      .localSet sourceCursorLocal,
      .localGet sourceCursorLocal,
      .i32Load .tobject 0,
      .localSet elementLocal,
      .localGet exclusiveLocal,
      .ifElse [] retainElement,
      .localGet elementLocal,
      .localGet listLocal,
      .call (.declaration allocateListConsName),
      .localSet listLocal,
      .br arrayToListLoopLabel] []]]

/-- Resident implementation of the upstream `Array.toList` extern. -/
private def toListFunctionFor (validation : InputValidation) : Function := {
  name := externalName `Array.toList
  params := #[(erasedParam, .erased), (arrayParam, .object)]
  results := #[.tobject]
  locals := #[(sizeLocal, .uint32), (countLocal, .uint32),
    (sourceCursorLocal, .uint32), (elementLocal, .tobject),
    (listLocal, .tobject), (exclusiveLocal, .uint32)]
  body := validateArrayInput validation arrayParam ++ loadSize arrayParam ++
    checkedSelectExclusive arrayParam ++
    advanceToArrayEnd ++ buildListFromArray ++ [
    -- The elements have moved, so the decrement must free only the Array.
    .localGet exclusiveLocal,
    .ifElse [
      .localGet arrayParam,
      .i32Const .uint32 0,
      .i32Add,
      .i32Const .uint32 0,
      .i32Store .uint32 (u32 headerAux1Offset)] [],
    .localGet arrayParam,
    .i32Const .uint32 1,
    .call (.declaration ResidentRelease.decrementOnceName),
    .localGet listLocal,
    .ret] }

private def elementAddressFor (array index cursor : FVarId) :
    List Instruction :=
  /- `objectSlotBytes` is the fixed W6 object-lane width (4 bytes). Compute
  `array + headerBytes + index * 4` in constant time with two doublings;
  the symbolic instruction layer does not otherwise need an `i32.mul`. -/
  [.localGet index,
    .localSet cursor] ++
  (List.range 2).flatMap (fun _ => [
    .localGet cursor,
    .localGet cursor,
    .i32Add,
    .localSet cursor]) ++
  [.localGet array,
    .i32Const .uint32 (u32 headerBytes),
    .i32Add,
    .localGet cursor,
    .i32Add,
    .localSet cursor]

#guard objectSlotBytes == 4

private partial def containsLoop : Instruction → Bool
  | .loop _ _ => true
  | .block _ body => body.any containsLoop
  | .ifElse thenBody elseBody =>
      thenBody.any containsLoop || elseBody.any containsLoop
  | _ => false

#guard !(elementAddressFor arrayParam indexParam sourceCursorLocal).any containsLoop

private def elementAddress : List Instruction :=
  elementAddressFor arrayParam indexLocal sourceCursorLocal

/-- Call the function that reports an index out of bounds, if there is one.
Without it the operation is silent, which only modules with no report range
may link. -/
private def reportBounds (report? : Option Name) : List Instruction :=
  match report? with
  | some report => [.call (.declaration report)]
  | none => []

/-- The failed `a[i]!`, in the order of Lean's `lean_array_get`. A borrowed
result is a loan of the default, so only the owned variant takes a share. -/
private def getBangOutOfBounds (owned : Bool) (report? : Option Name) : List Instruction :=
  (if owned then [
    .localGet defaultParam,
    .call (.declaration ResidentReferenceCount.incrementOnceName)]
  else []) ++
  reportBounds report? ++ [
  .localGet defaultParam,
  .ret]

private def getBangBody (validation : InputValidation) (owned : Bool)
    (report? : Option Name) : List Instruction :=
  validateArrayInput validation arrayParam ++
    validateDynamicIndexInput validation indexParam ++
    loadSize arrayParam ++
    decodeDynamicNaturalIndex indexParam indexLocal ++ [
    .localGet indexLocal,
    .localGet sizeLocal,
    .i32LtU,
    .ifElse
      (elementAddress ++ [
        .localGet sourceCursorLocal,
        .i32Load .tobject 0,
        .localSet elementLocal] ++
        (if owned then [
          .localGet elementLocal,
          .call (.declaration ResidentReferenceCount.incrementOnceName)]
        else []) ++ [
        .localGet elementLocal,
        .ret])
      (getBangOutOfBounds owned report?)]

private def proofGetBody (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) (owned : Bool) :
    List Instruction :=
  validateArrayInput inputValidation arrayParam ++
    (match proofIndexValidation with
    | .checked => loadSize arrayParam
    | .trusted => []) ++
    decodeProofNaturalIndex proofIndexValidation indexParam indexLocal ++
    elementAddress ++ [
      .localGet sourceCursorLocal,
      .i32Load .tobject 0,
      .localSet elementLocal] ++
    (if owned then [
      .localGet elementLocal,
      .call (.declaration ResidentReferenceCount.incrementOnceName)]
    else []) ++ [
      .localGet elementLocal,
      .ret]

@[no_expose] def getBangFunction (validation : InputValidation)
    (declaration : Name) (owned : Bool) (report? : Option Name := none) :
    Function := {
  name := externalName declaration
  params := #[(erasedParam, .erased), (defaultParam, .tobject),
    (arrayParam, .object), (indexParam, .tobject)]
  results := #[.tobject]
  locals := #[(sizeLocal, .uint32), (indexLocal, .uint32),
    (countLocal, .uint32), (sourceCursorLocal, .uint32),
    (elementLocal, .tobject)]
  body := getBangBody validation owned report? }

@[no_expose] def getBangBorrowedFunction : Function :=
  getBangFunction .checked `Array.get!InternalBorrowed false

@[no_expose] def getBangOwnedFunction : Function :=
  getBangFunction .checked `Array.get!Internal true

@[no_expose] def getBorrowedFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `Array.getInternalBorrowed
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .tobject), (proofParam, .erased)]
  results := #[.tobject]
  locals := #[(sizeLocal, .uint32), (indexLocal, .uint32),
    (countLocal, .uint32), (sourceCursorLocal, .uint32),
    (elementLocal, .tobject)]
  body := proofGetBody inputValidation proofIndexValidation false }

@[no_expose] def getBorrowedFunction : Function :=
  getBorrowedFunctionFor .checked .checked

@[no_expose] def getFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `Array.getInternal
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .tobject), (proofParam, .erased)]
  results := #[.tobject]
  locals := #[(sizeLocal, .uint32), (indexLocal, .uint32),
    (countLocal, .uint32), (sourceCursorLocal, .uint32),
    (elementLocal, .tobject)]
  body := proofGetBody inputValidation proofIndexValidation true }

@[no_expose] def getFunction : Function := getFunctionFor .checked .checked

@[no_expose] def ugetBorrowedFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `Array.ugetBorrowed
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .usize), (proofParam, .erased)]
  results := #[.tobject]
  locals := #[(sizeLocal, .uint32), (indexLocal, .uint32),
    (countLocal, .uint32), (sourceCursorLocal, .uint32)]
  body := validateArrayInput inputValidation arrayParam ++
    (match proofIndexValidation with
    | .checked => loadSize arrayParam
    | .trusted => []) ++
    decodeProofUSizeIndex proofIndexValidation indexParam indexLocal ++
    elementAddress ++ [
    .localGet sourceCursorLocal,
    .i32Load .tobject 0,
    .ret] }

@[no_expose] def ugetBorrowedFunction : Function :=
  ugetBorrowedFunctionFor .checked .checked

@[no_expose] def ugetFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `Array.uget
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .usize), (proofParam, .erased)]
  results := #[.tobject]
  locals := #[(sizeLocal, .uint32), (indexLocal, .uint32),
    (countLocal, .uint32), (sourceCursorLocal, .uint32),
    (elementLocal, .tobject)]
  body := validateArrayInput inputValidation arrayParam ++
    (match proofIndexValidation with
    | .checked => loadSize arrayParam
    | .trusted => []) ++
    decodeProofUSizeIndex proofIndexValidation indexParam indexLocal ++
    elementAddress ++ [
    .localGet sourceCursorLocal,
    .i32Load .tobject 0,
    .localSet elementLocal,
    .localGet elementLocal,
    .call (.declaration ResidentReferenceCount.incrementOnceName),
    .localGet elementLocal,
    .ret] }

@[no_expose] def ugetFunction : Function := ugetFunctionFor .checked .checked

private def validatorDelta (checked trusted : Function)
    (validation : List Instruction := requireArray arrayParam) : Bool :=
  checked.body.take validation.length == validation &&
    checked.body.drop validation.length == trusted.body

private def getBangValidation : List Instruction :=
  requireArray arrayParam ++ validateDynamicIndexInput .checked indexParam

#guard validatorDelta (sizeFunctionFor .checked) (sizeFunctionFor .trusted)
#guard validatorDelta (usizeFunctionFor .checked) (usizeFunctionFor .trusted)
#guard validatorDelta
  (getBangFunction .checked `Array.get!InternalBorrowed false)
  (getBangFunction .trusted `Array.get!InternalBorrowed false)
  getBangValidation
#guard validatorDelta
  (getBangFunction .checked `Array.get!Internal true)
  (getBangFunction .trusted `Array.get!Internal true)
  getBangValidation
#guard validatorDelta (toListFunctionFor .checked) (toListFunctionFor .trusted)

private def emptyWrapper (declaration : Name) : Function := {
  name := externalName declaration
  params := #[(erasedParam, .erased), (capacityParam, .tobject)]
  results := #[.object]
  locals := #[(capacityLocal, .uint32)]
  body := decodeCapacity ++ [
    .localGet capacityLocal,
    .call (.declaration allocateEmptyName),
    .ret] }

@[no_expose] def emptyWithCapacityFunction : Function :=
  emptyWrapper `Array.emptyWithCapacity

@[no_expose] def mkEmptyFunction : Function := emptyWrapper `Array.mkEmpty

private def copyElementsBody (retain : Bool)
    (loopLabel : FVarId := copyLoopLabel) : List Instruction := [
  .localGet arrayParam,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet sourceCursorLocal,
  .localGet addressLocal,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet targetCursorLocal,
  .i32Const .uint32 0,
  .localSet countLocal,
  .loop loopLabel [
    .localGet countLocal,
    .localGet sizeLocal,
    .i32LtU,
    .ifElse ([
      .localGet sourceCursorLocal,
      .i32Load .tobject 0,
      .localSet elementLocal] ++
      (if retain then [
        .localGet elementLocal,
        .call (.declaration ResidentReferenceCount.incrementOnceName)]
      else []) ++ storeObjectWord targetCursorLocal elementLocal ++ [
      .localGet sourceCursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes),
      .i32Add,
      .localSet sourceCursorLocal,
      .localGet targetCursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes),
      .i32Add,
      .localSet targetCursorLocal,
      .localGet countLocal,
      .i32Const .uint32 1,
      .i32Add,
      .localSet countLocal,
      .br loopLabel]) []]]

/- `lean_is_exclusive` classifies a valid runtime object by its reference
count. The trusted resident Array invariant already excludes malformed flag /
reference-count combinations, so its hot mutation path can do the same single
header load. Raw/public helpers retain the explicit flag check. -/
private def trustedSelectExclusive : List Instruction := [
  .localGet arrayParam,
  .i32Load .uint32 (u32 headerRefCountOffset)] ++
  equalsConst .uint32 1 ++ [
  .localSet exclusiveLocal]

private def selectExclusive (validation : InputValidation) : List Instruction :=
  match validation with
  | .checked => checkedSelectExclusive arrayParam
  | .trusted => trustedSelectExclusive

/--
Retire an exclusive Array whose element ownership has moved to a replacement
allocation.  This is header-only retirement: the payload must not be released
recursively, but the complete dead allocation remains eligible for resident
exact-size reuse.
-/
@[no_expose] def retireTransferredArray : List Instruction := [
  .localGet inputAddressLocal,
  .i32Const .uint32 ObjectKind.freed.code,
  .i32Store .uint32 (u32 headerKindOffset),
  .localGet inputAddressLocal,
  .i32Const .uint32 0,
  .i32Store .uint32 (u32 headerFlagsOffset),
  .localGet inputAddressLocal,
  .i32Const .uint32 0,
  .i32Store .uint32 (u32 headerRefCountOffset),
  .localGet inputAddressLocal,
  .i32Const .uint32 0,
  .i32Store .uint32 (u32 headerAux0Offset),
  .localGet inputAddressLocal,
  .i32Const .uint32 0,
  .i32Store .uint32 (u32 headerAux1Offset),
  .localGet inputAddressLocal,
  .i32Const .uint32 0,
  .i32Store .uint32 (u32 headerAux2Offset),
  .localGet inputAddressLocal,
  .i32Const .uint32 0,
  .i32Store .uint32 (u32 headerAux3Offset),
  .localGet inputAddressLocal,
  .call (.declaration ResidentAllocator.recycleName)]

private def consumeSharedArray : List Instruction := [
  .localGet arrayParam,
  .i32Load .uint32 (u32 headerFlagsOffset),
  .i32Const .uint32 persistentFlag,
  .i32And] ++ equalsConst .uint32 persistentFlag ++ [
  .ifElse [] ([
    .localGet inputAddressLocal,
    .i32Load .uint32 (u32 headerRefCountOffset),
    .localSet refCountLocal] ++
    trapUnless [
      .i32Const .uint32 1,
      .localGet refCountLocal,
      .i32LtU] ++ [
    .i32Const .uint32 stickyRefCountThresholdU32,
    .localGet refCountLocal,
    .i32LtU,
    .ifElse [] [
      .localGet inputAddressLocal,
      .localGet refCountLocal,
      .i32Const .uint32 1,
      .i32Sub,
      .i32Store .uint32 (u32 headerRefCountOffset)]])]

private def growCapacityBody : List Instruction := [
  .localGet capacityLocal,
  .i32Const .uint32 1,
  .i32Add,
  .localSet countLocal] ++
  oomWhenTrue [
    .localGet countLocal,
    .localGet capacityLocal,
    .i32LtU] ++ [
  .localGet countLocal,
  .localGet countLocal,
  .i32Add,
  .localSet newCapacityLocal] ++
  oomWhenTrue [
    .localGet newCapacityLocal,
    .localGet countLocal,
    .i32LtU]

private def sharedPushCapacityBody : List Instruction := [
  .localGet sizeLocal,
  .i32Const .uint32 1,
  .i32Add,
  .localSet countLocal] ++
  oomWhenTrue [
    .localGet countLocal,
    .localGet sizeLocal,
    .i32LtU] ++ [
  .localGet countLocal,
  .localGet countLocal,
  .i32Add,
  .localSet newCapacityLocal] ++
  oomWhenTrue [
    .localGet newCapacityLocal,
    .localGet countLocal,
    .i32LtU]

private def selectReusablePush : List Instruction := [
  .i32Const .uint32 0,
  .localSet reuseLocal,
  .localGet exclusiveLocal,
  .ifElse [
    .localGet sizeLocal,
    .localGet capacityLocal,
    .i32LtU,
    .ifElse [
      .i32Const .uint32 1,
      .localSet reuseLocal] []] []]

private def pushInPlaceValue : List Instruction := [
  .localGet sizeLocal,
  .localSet indexLocal] ++ elementAddress ++
  storeObjectWord sourceCursorLocal valueParam ++ [
  .localGet inputAddressLocal,
  .localGet sizeLocal,
  .i32Const .uint32 1,
  .i32Add,
  .i32Store .uint32 (u32 headerAux1Offset),
  .localGet arrayParam,
  .localSet objectResultLocal]

private def pushAllocatedValue : List Instruction := [
  .localGet exclusiveLocal,
  .ifElse growCapacityBody sharedPushCapacityBody,
  .localGet newCapacityLocal,
  .localSet capacityLocal] ++ allocationBytesBody ++ [
  .localGet allocationBytesLocal,
  .call (.declaration ResidentAllocator.allocateName),
  .localSet addressLocal] ++
  initializeHeader
    [.localGet sizeLocal, .i32Const .uint32 1, .i32Add]
    [.localGet capacityLocal] ++ [
  .localGet exclusiveLocal,
  .ifElse
    (copyElementsBody false ++ retireTransferredArray)
    (copyElementsBody true retainedCopyLoopLabel ++ consumeSharedArray)] ++
  storeObjectWord targetCursorLocal valueParam ++
  retypeAddressValue ++ [.localSet objectResultLocal]

@[no_expose] def pushFunctionFor (validation : InputValidation) : Function := {
  name := externalName `Array.push
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (valueParam, .tobject)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (inputAddressLocal, .uint32),
    (capacityLocal, .uint32), (newCapacityLocal, .uint32),
    (exclusiveLocal, .uint32), (reuseLocal, .uint32),
    (refCountLocal, .uint32),
    (indexLocal, .uint32), (countLocal, .uint32),
    (sourceCursorLocal, .uint32),
    (targetCursorLocal, .uint32), (allocationBytesLocal, .uint32),
    (savedScratchLocal, .uint32), (objectResultLocal, .object),
    (elementLocal, .tobject)]
  body := validateArrayInput validation arrayParam ++
    captureInputAddress validation ++
    loadSize arrayParam ++
    loadCapacity arrayParam ++ selectExclusive validation ++
    selectReusablePush ++ [
    .localGet reuseLocal,
    .ifElse pushInPlaceValue pushAllocatedValue,
    .localGet objectResultLocal,
    .ret] }

/-- Reference-counted implementation of upstream `Array.pop`. -/
@[no_expose] def popFunctionFor (validation : InputValidation) : Function := {
  name := externalName `Array.pop
  params := #[(erasedParam, .erased), (arrayParam, .object)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (inputAddressLocal, .uint32),
    (capacityLocal, .uint32), (exclusiveLocal, .uint32),
    (refCountLocal, .uint32), (indexLocal, .uint32),
    (countLocal, .uint32), (sourceCursorLocal, .uint32),
    (targetCursorLocal, .uint32), (allocationBytesLocal, .uint32),
    (savedScratchLocal, .uint32), (objectResultLocal, .object),
    (elementLocal, .tobject)]
  body := validateArrayInput validation arrayParam ++
    captureInputAddress validation ++
    loadSize arrayParam ++
    selectExclusive validation ++ [
    .localGet exclusiveLocal,
    .ifElse ([.localGet sizeLocal] ++ equalsConst .uint32 0 ++ [
      .ifElse [.localGet arrayParam, .ret] [],
      .localGet sizeLocal,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet sizeLocal,
      .localGet sizeLocal,
      .localSet indexLocal] ++ elementAddress ++ [
      .localGet sourceCursorLocal,
      .i32Load .tobject 0,
      .localSet elementLocal,
      .localGet inputAddressLocal,
      .localGet sizeLocal,
      .i32Store .uint32 (u32 headerAux1Offset)] ++
      ResidentRelease.checkedDecrementLocal elementLocal ++ [
      .localGet arrayParam,
      .ret]) [],
    .localGet sizeLocal] ++ equalsConst .uint32 0 ++ [
    .ifElse [] [
      .localGet sizeLocal,
      .i32Const .uint32 1,
      .i32Sub,
      .localSet sizeLocal],
    .localGet sizeLocal,
    .localSet capacityLocal] ++ allocationBytesBody ++ [
    .localGet allocationBytesLocal,
    .call (.declaration ResidentAllocator.allocateName),
    .localSet addressLocal] ++
    initializeHeader [.localGet sizeLocal] [.localGet capacityLocal] ++
    copyElementsBody true ++ consumeSharedArray ++ retypeAddress }

private def copyUpdatedElementsBody : List Instruction := [
  .localGet arrayParam,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet sourceCursorLocal,
  .localGet addressLocal,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet targetCursorLocal,
  .i32Const .uint32 0,
  .localSet countLocal,
  .loop copyLoopLabel [
    .localGet countLocal,
    .localGet sizeLocal,
    .i32LtU,
    .ifElse [
      .localGet sourceCursorLocal,
      .i32Load .tobject 0,
      .localSet elementLocal,
      .localGet countLocal,
      .localGet indexLocal,
      .i32Eq,
      .ifElse
        (storeObjectWord targetCursorLocal valueParam)
        ([
        .localGet elementLocal,
        .call (.declaration ResidentReferenceCount.incrementOnceName)] ++
        storeObjectWord targetCursorLocal elementLocal),
      .localGet sourceCursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes),
      .i32Add,
      .localSet sourceCursorLocal,
      .localGet targetCursorLocal,
      .i32Const .uint32 (u32 objectSlotBytes),
      .i32Add,
      .localSet targetCursorLocal,
      .localGet countLocal,
      .i32Const .uint32 1,
      .i32Add,
      .localSet countLocal,
      .br copyLoopLabel] []]]

private def replaceExclusiveElementBody : List Instruction :=
  elementAddress ++ [
    .localGet sourceCursorLocal,
    .i32Load .tobject 0,
    .localSet elementLocal] ++
    ResidentRelease.checkedDecrementLocal elementLocal ++
    storeObjectWord sourceCursorLocal valueParam ++ [
    .localGet arrayParam,
    .ret]

-- Match upstream `lean_array_uset`: release the displaced owner before the
-- consumed replacement becomes reachable from the Array.
#guard replaceExclusiveElementBody ==
  elementAddress ++ [
    .localGet sourceCursorLocal,
    .i32Load .tobject 0,
    .localSet elementLocal] ++
    ResidentRelease.checkedDecrementLocal elementLocal ++
    storeObjectWord sourceCursorLocal valueParam ++ [
    .localGet arrayParam,
    .ret]

private def replaceSharedArrayBody : List Instruction := [
  .localGet sizeLocal,
  .localSet capacityLocal] ++
  allocationBytesBody ++ [
    .localGet allocationBytesLocal,
    .call (.declaration ResidentAllocator.allocateName),
    .localSet addressLocal] ++
    initializeHeader [.localGet sizeLocal] [.localGet capacityLocal] ++
    copyUpdatedElementsBody ++ consumeSharedArray ++ retypeAddress

private def checkedReplaceAtDecodedIndexBody : List Instruction :=
  loadCapacity arrayParam ++ selectExclusive .checked ++ [
    .localGet exclusiveLocal,
    .ifElse replaceExclusiveElementBody []] ++ replaceSharedArrayBody

private def trustedReplaceAtDecodedIndexPrefix : List Instruction := [
  .localGet arrayParam,
  .i32Load .uint32 (u32 headerRefCountOffset),
  .i32Const .uint32 1,
  .i32Eq,
  .ifElse replaceExclusiveElementBody []]

private def trustedReplaceAtDecodedIndexBody : List Instruction :=
  trustedReplaceAtDecodedIndexPrefix ++ loadCapacity arrayParam ++
    replaceSharedArrayBody

private def replaceAtDecodedIndexBody (validation : InputValidation) :
    List Instruction :=
  match validation with
  | .checked => checkedReplaceAtDecodedIndexBody
  | .trusted => trustedReplaceAtDecodedIndexBody

#guard replaceAtDecodedIndexBody .checked == checkedReplaceAtDecodedIndexBody
#guard (replaceAtDecodedIndexBody .trusted).take
    trustedReplaceAtDecodedIndexPrefix.length ==
      trustedReplaceAtDecodedIndexPrefix
#guard (replaceAtDecodedIndexBody .trusted).drop
    trustedReplaceAtDecodedIndexPrefix.length ==
      loadCapacity arrayParam ++ replaceSharedArrayBody

private def setLocals : Array (FVarId × AbiKind) := #[(addressLocal, .uint32),
  (sizeLocal, .uint32), (inputAddressLocal, .uint32),
  (capacityLocal, .uint32), (exclusiveLocal, .uint32),
  (refCountLocal, .uint32), (indexLocal, .uint32),
  (countLocal, .uint32), (sourceCursorLocal, .uint32),
  (targetCursorLocal, .uint32), (allocationBytesLocal, .uint32),
  (savedScratchLocal, .uint32), (objectResultLocal, .object),
  (elementLocal, .tobject)]

private def usetFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `Array.uset
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .usize), (valueParam, .tobject), (proofParam, .erased)]
  results := #[.object]
  locals := setLocals
  body := validateArrayInput inputValidation arrayParam ++
    captureInputAddress inputValidation ++
    loadSize arrayParam ++
    decodeProofUSizeIndex proofIndexValidation indexParam indexLocal ++
    replaceAtDecodedIndexBody inputValidation }

private def setFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `Array.set
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .tobject), (valueParam, .tobject), (proofParam, .erased)]
  results := #[.object]
  locals := setLocals
  body := validateArrayInput inputValidation arrayParam ++
    captureInputAddress inputValidation ++
    loadSize arrayParam ++
    decodeProofNaturalIndex proofIndexValidation indexParam indexLocal ++
    replaceAtDecodedIndexBody inputValidation }

@[no_expose] def trustedSetCallSiteRewrite : ResidentCallSite.Rewrite := {
  target := .declaration `Array.set
  signature := {
    params := #[.erased, .object, .tobject, .tobject, .erased]
    results := #[.object] }
  locals := #[(inlineSetErasedLocal, .erased),
    (inlineSetArrayLocal, .object), (inlineSetIndexParamLocal, .tobject),
    (inlineSetValueLocal, .tobject), (inlineSetIndexLocal, .uint32),
    (inlineSetCursorLocal, .uint32), (inlineSetElementLocal, .tobject),
    (inlineSetResultLocal, .object)]
  body := [
    .localSet inlineSetErasedLocal,
    .localSet inlineSetValueLocal,
    .localSet inlineSetIndexParamLocal,
    .localSet inlineSetArrayLocal,
    .localSet inlineSetErasedLocal,
    .localGet inlineSetArrayLocal,
    .i32Load .uint32 (u32 headerRefCountOffset),
    .i32Const .uint32 1,
    .i32Eq,
    .ifElse
      (decodeTrustedNaturalIndex inlineSetIndexParamLocal inlineSetIndexLocal ++
        elementAddressFor inlineSetArrayLocal inlineSetIndexLocal
          inlineSetCursorLocal ++ [
        .localGet inlineSetCursorLocal,
        .i32Load .tobject 0,
        .localSet inlineSetElementLocal] ++
        ResidentRelease.checkedDecrementLocal inlineSetElementLocal ++
        storeObjectWord inlineSetCursorLocal inlineSetValueLocal ++ [
        .localGet inlineSetArrayLocal,
        .localSet inlineSetResultLocal])
      [.localGet inlineSetErasedLocal,
        .localGet inlineSetArrayLocal,
        .localGet inlineSetIndexParamLocal,
        .localGet inlineSetValueLocal,
        .localGet inlineSetErasedLocal,
        .call (.declaration (externalName `Array.set)),
        .localSet inlineSetResultLocal],
    .localGet inlineSetResultLocal] }

/- `Array.set!` also permits an out-of-bounds index. The fast path is taken
only for an exclusive array and an in-bounds immediate Nat; all other cases
retain the complete resident helper, including its value-release behavior. -/
@[no_expose] def trustedSetBangCallSiteRewrite : ResidentCallSite.Rewrite := {
  target := .declaration `Array.set!
  signature := {
    params := #[.erased, .object, .tobject, .tobject]
    results := #[.object] }
  locals := #[(inlineSetBangErasedLocal, .erased),
    (inlineSetBangArrayLocal, .object),
    (inlineSetBangIndexParamLocal, .tobject),
    (inlineSetBangValueLocal, .tobject),
    (inlineSetBangIndexLocal, .uint32),
    (inlineSetBangCursorLocal, .uint32),
    (inlineSetBangElementLocal, .tobject),
    (inlineSetBangEligibleLocal, .uint32),
    (inlineSetBangResultLocal, .object)]
  body := [
    .localSet inlineSetBangValueLocal,
    .localSet inlineSetBangIndexParamLocal,
    .localSet inlineSetBangArrayLocal,
    .localSet inlineSetBangErasedLocal,
    .i32Const .uint32 0,
    .localSet inlineSetBangEligibleLocal,
    .localGet inlineSetBangArrayLocal,
    .i32Load .uint32 (u32 headerRefCountOffset),
    .i32Const .uint32 1,
    .i32Eq,
    .ifElse [
      .localGet inlineSetBangIndexParamLocal,
      .i32Const .uint32 1,
      .i32And,
      .ifElse
        (decodeTrustedNaturalIndex inlineSetBangIndexParamLocal
          inlineSetBangIndexLocal ++ [
          .localGet inlineSetBangIndexLocal,
          .localGet inlineSetBangArrayLocal,
          .i32Load .uint32 (u32 headerAux1Offset),
          .i32LtU,
          .ifElse [
            .i32Const .uint32 1,
            .localSet inlineSetBangEligibleLocal] []]) []] [],
    .localGet inlineSetBangEligibleLocal,
    .ifElse
      (elementAddressFor inlineSetBangArrayLocal inlineSetBangIndexLocal
          inlineSetBangCursorLocal ++ [
        .localGet inlineSetBangCursorLocal,
        .i32Load .tobject 0,
        .localSet inlineSetBangElementLocal] ++
        ResidentRelease.checkedDecrementLocal inlineSetBangElementLocal ++
        storeObjectWord inlineSetBangCursorLocal inlineSetBangValueLocal ++ [
        .localGet inlineSetBangArrayLocal,
        .localSet inlineSetBangResultLocal])
      [.localGet inlineSetBangErasedLocal,
        .localGet inlineSetBangArrayLocal,
        .localGet inlineSetBangIndexParamLocal,
        .localGet inlineSetBangValueLocal,
        .call (.declaration (externalName `Array.set!)),
        .localSet inlineSetBangResultLocal],
    .localGet inlineSetBangResultLocal] }

/-- Typed final-LCNF callers mirror upstream's inline exclusive update. Shared
and persistent arrays, and the unchecked `set!` index cases, retain the
complete copy-on-write helper. -/
@[no_expose] def trustedCallSiteRewrites : Array ResidentCallSite.Rewrite := #[
  trustedSetCallSiteRewrite, trustedSetBangCallSiteRewrite]

theorem trustedCallSiteRewrites_nonempty : 0 < trustedCallSiteRewrites.size := by decide

private partial def callSiteContains (needle : Instruction) :
    Instruction → Bool
  | .block _ body | .loop _ body => body.any (callSiteContains needle)
  | .ifElse thenBody elseBody =>
      thenBody.any (callSiteContains needle) ||
        elseBody.any (callSiteContains needle)
  | instruction => instruction == needle

private def flattenInstructions : List Instruction → List Instruction
  | [] => []
  | .block _ body :: rest | .loop _ body :: rest =>
      flattenInstructions body ++ flattenInstructions rest
  | .ifElse t e :: rest =>
      flattenInstructions t ++ flattenInstructions e ++ flattenInstructions rest
  | i :: rest => i :: flattenInstructions rest

private def decBeforeObjectStore (body : List Instruction) : Bool :=
  let flat := flattenInstructions body
  let firstDec := flat.findIdx? fun
    | .call (.declaration n) => n == ResidentRelease.decrementOnceName
    | _ => false
  let firstStore := flat.findIdx? fun
    | .i32Store .tobject 0 => true
    | _ => false
  match firstDec, firstStore with
  | some d, some s => d < s
  | _, _ => false

#guard trustedSetCallSiteRewrite.locals.size == 8
#guard trustedCallSiteRewrites.all (fun r => decBeforeObjectStore r.body)
#guard trustedSetCallSiteRewrite.body.any
  (callSiteContains (.i32Load .uint32 (u32 headerRefCountOffset)))
#guard trustedSetCallSiteRewrite.body.any
  (callSiteContains (.call (.declaration (externalName `Array.set))))
#guard trustedSetBangCallSiteRewrite.body.any
  (callSiteContains (.call (.declaration (externalName `Array.set!))))
#guard trustedSetBangCallSiteRewrite.body.any
  (callSiteContains (.i32Load .uint32 (u32 headerAux1Offset)))

/-- The failed `a.set! i v`, in the order of Lean's `lean_array_set_panic`. -/
private def setBangOutOfBounds (report? : Option Name) : List Instruction :=
  ResidentRelease.checkedDecrementLocal valueParam ++ reportBounds report? ++ [
  .localGet arrayParam,
  .ret]

private def checkSetBangBounds (report? : Option Name) : List Instruction := [
  .localGet indexLocal,
  .localGet sizeLocal,
  .i32LtU,
  .ifElse [] (setBangOutOfBounds report?)]

/-- Upstream `lean_array_set` checks the scalar tag before unboxing a `Nat`.
Heap naturals and scalar indices beyond the array are out of bounds. -/
private def decodeSetBangIndex (report? : Option Name) : List Instruction := [
  .localGet indexParam,
  .i32Const .uint32 1,
  .i32And,
  .ifElse
    (decodeTrustedNaturalIndex indexParam indexLocal ++
      checkSetBangBounds report?)
    (setBangOutOfBounds report?)]

private def setBangFunctionFor (validation : InputValidation)
    (report? : Option Name := none) : Function := {
  name := externalName `Array.set!
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .tobject), (valueParam, .tobject)]
  results := #[.object]
  locals := setLocals.push (indexHighLocal, .uint32)
  body := validateArrayInput validation arrayParam ++
    captureInputAddress validation ++
    loadSize arrayParam ++
    validateDynamicIndexInput validation indexParam ++
    decodeSetBangIndex report? ++
    replaceAtDecodedIndexBody validation }

/-!
## Proof-visible trusted replacement helpers

These closed aliases expose the three production trusted replacement helpers
without making the validation modes or their constructors public.  The
resident linker continues to construct exactly the same function values; the
aliases and equations below are only a stable source-shape boundary for W6.
-/

/-- Proof-visible value of the production trusted `Array.uset` helper. -/
@[no_expose] def trustedUsetFunction : Function :=
  usetFunctionFor .trusted .trusted

@[simp] theorem trustedUsetFunction_name :
    trustedUsetFunction.name = externalName `Array.uset := by rfl

@[simp] theorem trustedUsetFunction_signature :
    trustedUsetFunction.signature = {
      params := #[.erased, .object, .usize, .tobject, .erased]
      results := #[.object] } := by
  simp [trustedUsetFunction, Function.signature, usetFunctionFor]

/-- Proof-visible value of the production trusted `Array.set` helper. -/
@[no_expose] def trustedSetFunction : Function :=
  setFunctionFor .trusted .trusted

@[simp] theorem trustedSetFunction_name :
    trustedSetFunction.name = externalName `Array.set := by rfl

@[simp] theorem trustedSetFunction_signature :
    trustedSetFunction.signature = {
      params := #[.erased, .object, .tobject, .tobject, .erased]
      results := #[.object] } := by
  simp [trustedSetFunction, Function.signature, setFunctionFor]

/-- Proof-visible value of the trusted `Array.set!` helper that modules without
a report range link. It never reports a failed bounds check. -/
@[no_expose] def trustedSetBangFunction : Function :=
  setBangFunctionFor .trusted

@[simp] theorem trustedSetBangFunction_name :
    trustedSetBangFunction.name = externalName `Array.set! := by rfl

@[simp] theorem trustedSetBangFunction_signature :
    trustedSetBangFunction.signature = {
      params := #[.erased, .object, .tobject, .tobject]
      results := #[.object] } := by
  simp [trustedSetBangFunction, Function.signature, setBangFunctionFor]

/-- Proof-visible value of the trusted `Array.set!` helper that modules with a
report range link: the same body, calling `report` on a failed bounds check. -/
@[no_expose] def trustedReportingSetBangFunction (report : Name) : Function :=
  setBangFunctionFor .trusted (some report)

@[no_expose] def swapDecodedElementsFunction : Function := {
  name := swapElementsName
  params := #[(arrayParam, .uint32), (indexParam, .uint32),
    (index2Param, .uint32)]
  results := #[]
  locals := #[(countLocal, .uint32), (sourceCursorLocal, .uint32),
    (targetCursorLocal, .uint32), (elementLocal, .tobject),
    (element2Local, .tobject)]
  body :=
  elementAddressFor arrayParam indexParam sourceCursorLocal ++
  elementAddressFor arrayParam index2Param targetCursorLocal ++ [
    .localGet sourceCursorLocal,
    .i32Load .tobject 0,
    .localSet elementLocal,
    .localGet targetCursorLocal,
    .i32Load .tobject 0,
    .localSet element2Local] ++
    storeObjectWord sourceCursorLocal element2Local ++
    storeObjectWord targetCursorLocal elementLocal ++ [
    .ret] }

private def callSwapDecodedElements (array : FVarId) : List Instruction := [
  .localGet array,
  .localGet indexLocal,
  .localGet index2Local,
  .call (.declaration swapElementsName)]

@[no_expose] def swapFunctionFor (inputValidation : InputValidation)
    (proofIndexValidation : ProofIndexValidation) : Function := {
  name := externalName `Array.swap
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .tobject), (index2Param, .tobject),
    (proofParam, .erased), (proof2Param, .erased)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (inputAddressLocal, .uint32), (capacityLocal, .uint32),
    (exclusiveLocal, .uint32), (refCountLocal, .uint32),
    (indexLocal, .uint32), (index2Local, .uint32),
    (countLocal, .uint32), (sourceCursorLocal, .uint32),
    (targetCursorLocal, .uint32), (allocationBytesLocal, .uint32),
    (savedScratchLocal, .uint32), (objectResultLocal, .object),
    (elementLocal, .tobject), (element2Local, .tobject)]
  body := validateArrayInput inputValidation arrayParam ++
    captureInputAddress inputValidation ++
    loadSize arrayParam ++
    decodeProofNaturalIndex proofIndexValidation indexParam indexLocal ++
    decodeProofNaturalIndex proofIndexValidation index2Param index2Local ++
    selectExclusive inputValidation ++ [
    .localGet exclusiveLocal,
    .ifElse (callSwapDecodedElements inputAddressLocal ++ [
      .localGet arrayParam,
      .ret]) [],
    .localGet sizeLocal,
    .localSet capacityLocal] ++ allocationBytesBody ++ [
    .localGet allocationBytesLocal,
    .call (.declaration ResidentAllocator.allocateName),
    .localSet addressLocal] ++
    initializeHeader [.localGet sizeLocal] [.localGet capacityLocal] ++
    copyElementsBody true ++ consumeSharedArray ++
    callSwapDecodedElements addressLocal ++ retypeAddress }

private def inputAddressPrefixDelta (checked trusted : Function) : Bool :=
  let validation := requireArray arrayParam
  checked.body.take validation.length == validation &&
    (checked.body.drop validation.length).take checkedInputAddress.length ==
        checkedInputAddress &&
    trusted.body.take trustedInputAddress.length == trustedInputAddress

#guard inputAddressPrefixDelta (pushFunctionFor .checked) (pushFunctionFor .trusted)
#guard inputAddressPrefixDelta (popFunctionFor .checked) (popFunctionFor .trusted)
#guard inputAddressPrefixDelta (setBangFunctionFor .checked)
  (setBangFunctionFor .trusted)

private def callsProofIndexDecoder : Instruction → Bool
  | .call (.declaration declaration) =>
      declaration == ResidentNumeric.validateNaturalName ||
        declaration == ResidentNumeric.naturalLowName ||
        declaration == ResidentNumeric.naturalHighName
  | _ => false

private def containsSequence (needle haystack : List Instruction) : Bool :=
  match haystack with
  | [] => needle.isEmpty
  | _ :: tail =>
      haystack.take needle.length == needle || containsSequence needle tail

termination_by haystack.length

#guard !containsSequence (selectExclusive .trusted)
  (replaceAtDecodedIndexBody .trusted)

private def naturalBoundsCheck (index : FVarId) : List Instruction := [
  .localGet index,
  .localGet sizeLocal,
  .i32LtU,
  .ifElse [] [.unreachable]]

private def usizeBoundsCheck : List Instruction := [
  .localGet indexLocal,
  .localGet sizeLocal,
  .i32LtU,
  .ifElse [] [.unreachable]]

private def trustedProofIndexedFunctions : Array Function := #[
  getBorrowedFunctionFor .trusted .trusted,
  getFunctionFor .trusted .trusted,
  ugetBorrowedFunctionFor .trusted .trusted,
  ugetFunctionFor .trusted .trusted,
  usetFunctionFor .trusted .trusted,
  setFunctionFor .trusted .trusted,
  swapFunctionFor .trusted .trusted]

private def trustedMutationFunctions : Array Function := #[
  pushFunctionFor .trusted,
  popFunctionFor .trusted,
  usetFunctionFor .trusted .trusted,
  setFunctionFor .trusted .trusted,
  setBangFunctionFor .trusted,
  swapFunctionFor .trusted .trusted]

#guard captureInputAddress .checked == checkedInputAddress
#guard captureInputAddress .trusted == trustedInputAddress
#guard selectExclusive .checked == checkedSelectExclusive arrayParam
#guard selectExclusive .trusted == trustedSelectExclusive
#guard trustedMutationFunctions.all fun function =>
  !containsSequence checkedInputAddress function.body &&
    !containsSequence (checkedSelectExclusive arrayParam) function.body

#guard trustedProofIndexedFunctions.all fun function =>
  !function.body.any callsProofIndexDecoder &&
    !containsSequence (naturalBoundsCheck indexLocal) function.body &&
    !containsSequence (naturalBoundsCheck index2Local) function.body &&
    !containsSequence usizeBoundsCheck function.body

#guard (getBorrowedFunctionFor .trusted .trusted).body.take 4 ==
  decodeTrustedNaturalIndex indexParam indexLocal
#guard (getFunctionFor .trusted .trusted).body.take 4 ==
  decodeTrustedNaturalIndex indexParam indexLocal
#guard (ugetBorrowedFunctionFor .trusted .trusted).body.take 4 ==
  decodeProofUSizeIndex .trusted indexParam indexLocal
#guard (ugetFunctionFor .trusted .trusted).body.take 4 ==
  decodeProofUSizeIndex .trusted indexParam indexLocal

/- Dynamic operations never enter the one-limb decoder, which traps on
multi-limb and shared heap Nats. -/
#guard #[getBangBorrowedFunction, getBangOwnedFunction,
    getBangFunction .trusted `Array.get!InternalBorrowed false,
    getBangFunction .trusted `Array.get!Internal true].all fun function =>
  !function.body.any callsProofIndexDecoder &&
    containsSequence (decodeDynamicNaturalIndex indexParam indexLocal)
      function.body

#guard #[setBangFunctionFor .checked, setBangFunctionFor .trusted].all fun function =>
  !function.body.any callsProofIndexDecoder &&
    containsSequence (decodeSetBangIndex none) function.body
#guard containsSequence (validateDynamicIndexInput .checked indexParam)
  (setBangFunctionFor .checked).body

private def fillElementsBody : List Instruction := [
  .localGet addressLocal,
  .i32Const .uint32 (u32 headerBytes),
  .i32Add,
  .localSet targetCursorLocal,
  .i32Const .uint32 0,
  .localSet countLocal,
  .loop copyLoopLabel ([
    .localGet countLocal,
    .localGet sizeLocal,
    .i32LtU,
    .ifElse (
      ([.localGet countLocal] ++ equalsConst .uint32 0 ++ [
        .ifElse [] [
          .localGet valueParam,
          .call (.declaration ResidentReferenceCount.incrementOnceName)]] ++
        storeObjectWord targetCursorLocal valueParam ++ [
        .localGet targetCursorLocal,
        .i32Const .uint32 (u32 objectSlotBytes),
        .i32Add,
        .localSet targetCursorLocal,
        .localGet countLocal,
        .i32Const .uint32 1,
        .i32Add,
        .localSet countLocal,
        .br copyLoopLabel])) []])]

@[no_expose] def replicateFunction : Function := {
  name := externalName `Array.replicate
  params := #[(erasedParam, .erased), (indexParam, .tobject),
    (valueParam, .tobject)]
  results := #[.object]
  locals := #[(addressLocal, .uint32), (sizeLocal, .uint32),
    (capacityLocal, .uint32), (indexLocal, .uint32),
    (countLocal, .uint32),
    (targetCursorLocal, .uint32), (allocationBytesLocal, .uint32),
    (savedScratchLocal, .uint32), (objectResultLocal, .object)]
  body := decodeAllocationCount indexParam indexLocal ++ [
    .localGet indexLocal,
    .localSet sizeLocal,
    .localGet indexLocal,
    .localSet capacityLocal] ++
    ResidentRelease.checkedDecrementLocal indexParam ++
    allocationBytesBody ++ [
    .localGet allocationBytesLocal,
    .call (.declaration ResidentAllocator.allocateName),
    .localSet addressLocal] ++
    initializeHeader [.localGet sizeLocal] [.localGet capacityLocal] ++
    fillElementsBody ++ [
    .localGet sizeLocal] ++ equalsConst .uint32 0 ++ [
    .ifElse (ResidentRelease.checkedDecrementLocal valueParam) []] ++
    retypeAddress }

@[no_expose] def functionsFor (validation : CallValidation) : Array Function := #[
  allocateEmptyFunction,
  allocateListConsFunction,
  swapDecodedElementsFunction,
  sizeFunctionFor validation.input,
  usizeFunctionFor validation.input,
  getBangFunction validation.input `Array.get!InternalBorrowed false,
  emptyWithCapacityFunction,
  mkEmptyFunction,
  getBorrowedFunctionFor validation.input validation.proofIndex,
  getFunctionFor validation.input validation.proofIndex,
  ugetBorrowedFunctionFor validation.input validation.proofIndex,
  ugetFunctionFor validation.input validation.proofIndex,
  pushFunctionFor validation.input,
  popFunctionFor validation.input,
  getBangFunction validation.input `Array.get!Internal true,
  usetFunctionFor validation.input validation.proofIndex,
  setFunctionFor validation.input validation.proofIndex,
  setBangFunctionFor validation.input,
  swapFunctionFor validation.input validation.proofIndex,
  replicateFunction,
  mkFunction,
  toListFunctionFor validation.input]

/--
The operations that report a failed bounds check, in both validation modes.
Without an argument these are the silent bodies that the linker installs. With
the name of a report function they are the same bodies calling it on failure,
in the same order.
-/
@[no_expose] def boundsFunctions (report? : Option Name := none) : Array Function :=
  #[.checked, .trusted].flatMap fun validation => #[
    getBangFunction validation `Array.get!InternalBorrowed false report?,
    getBangFunction validation `Array.get!Internal true report?,
    setBangFunctionFor validation report?]

#guard boundsFunctions.all fun function =>
  (functionsFor checkedCalls ++ functionsFor trustedCalls).contains function

/-- Checked helper bodies used by the standalone/public resident Array surface. -/
@[no_expose] def functions : Array Function := functionsFor checkedCalls

private def rewriteInstruction (declarations : Array Name) : Instruction → Instruction :=
  Instruction.mapCalls (fun n => if declarations.contains n then externalName n else n) (fun _ => none)

def expectedSignature? (declaration : Name) : Option Signature :=
  if declaration == `Array.size then
    some { params := #[.erased, .object], results := #[.tagged] }
  else if declaration == `Array.usize then
    some { params := #[.erased, .object], results := #[.usize] }
  else if declaration == `Array.get!InternalBorrowed ||
      declaration == `Array.get!Internal then
    some {
      params := #[.erased, .tobject, .object, .tobject]
      results := #[.tobject] }
  else if declaration == `Array.emptyWithCapacity ||
      declaration == `Array.mkEmpty then
    some { params := #[.erased, .tobject], results := #[.object] }
  else if declaration == `Array.getInternalBorrowed then
    some {
      params := #[.erased, .object, .tobject, .erased]
      results := #[.tobject] }
  else if declaration == `Array.getInternal then
    some {
      params := #[.erased, .object, .tobject, .erased]
      results := #[.tobject] }
  else if declaration == `Array.ugetBorrowed then
    some {
      params := #[.erased, .object, .usize, .erased]
      results := #[.tobject] }
  else if declaration == `Array.uget then
    some {
      params := #[.erased, .object, .usize, .erased]
      results := #[.tobject] }
  else if declaration == `Array.uset then
    some {
      params := #[.erased, .object, .usize, .tobject, .erased]
      results := #[.object] }
  else if declaration == `Array.set then
    some {
      params := #[.erased, .object, .tobject, .tobject, .erased]
      results := #[.object] }
  else if declaration == `Array.set! then
    some {
      params := #[.erased, .object, .tobject, .tobject]
      results := #[.object] }
  else if declaration == `Array.swap then
    some {
      params := #[.erased, .object, .tobject, .tobject, .erased, .erased]
      results := #[.object] }
  else if declaration == `Array.replicate then
    some {
      params := #[.erased, .tobject, .tobject]
      results := #[.object] }
  else if declaration == `Array.mk then
    some { params := #[.erased, .tobject], results := #[.object] }
  else if declaration == `Array.toList then
    some { params := #[.erased, .object], results := #[.tobject] }
  else if declaration == `Array.push then
    some { params := #[.erased, .object, .tobject], results := #[.object] }
  else if declaration == `Array.pop then
    some { params := #[.erased, .object], results := #[.object] }
  else none

@[no_expose] def internalizeSelected (module : Module) (declarations : Array Name)
    (callValidation : CallValidation) (validate : Bool) :
    Except LinkError Module := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  unless module.functions.any (·.name == ResidentAllocator.allocateName) &&
      module.functions.any (·.name == ResidentAllocator.recycleName) &&
      module.functions.any (·.name == ResidentAllocator.oomTrapName) do
    throw .missingAllocator
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  for name in #[ResidentNumeric.validateNaturalName,
      ResidentNumeric.naturalLowName, ResidentNumeric.naturalHighName] do
    unless module.functions.any (·.name == name) do
      throw (.missingNumericHelper name)
  for name in #[ResidentReferenceCount.incrementOnceName,
      ResidentRelease.decrementOnceName] do
    unless module.functions.any (·.name == name) do
      throw (.missingOwnershipHelper name)
  let needsEmptyAllocator := declarations.contains `Array.emptyWithCapacity ||
    declarations.contains `Array.mkEmpty || declarations.contains `Array.mk
  let needsListConsAllocator := declarations.contains `Array.toList
  let needsSwap := declarations.contains `Array.swap
  let selectedHelperNames := declarations.map externalName
  let selectedHelperNames := if needsEmptyAllocator then
    #[allocateEmptyName] ++ selectedHelperNames
  else selectedHelperNames
  let selectedHelperNames := if needsListConsAllocator then
    #[allocateListConsName] ++ selectedHelperNames
  else selectedHelperNames
  let selectedHelperNames := if needsSwap then
    selectedHelperNames.push swapElementsName
  else selectedHelperNames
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
    unless imports[0]!.signature == signature do
      throw (.incompatibleExternal declaration)
  let callerRewrites := match callValidation.input,
      callValidation.proofIndex with
    | .trusted, .trusted => trustedCallSiteRewrites.filter fun rewrite =>
        match rewrite.target with
        | .declaration declaration => declarations.contains declaration
        | .runtime _ => false
    | _, _ => #[]
  let callerRewritten ←
    ResidentCallSite.rewriteModuleFunctions callerRewrites module
      |>.mapError LinkError.callSite
  let linkedFunctions := callerRewritten.map fun function =>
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

/-- Internalize the complete historical array frontier, rejecting omissions. -/
@[no_expose] def internalize (module : Module) (validate : Bool := true) : Except LinkError Module :=
  internalizeSelected module externalDeclarations checkedCalls validate

/--
Internalize the strict Array frontier for calls originating in typed final
LCNF. This mirrors Lean's native runtime: the operation trusts the Array
representation invariant, while retaining bounds, ownership, uniqueness, and
copy-on-write behavior. Raw/public callers use `internalize` instead.
-/
@[no_expose] def internalizeTrusted (module : Module) (validate : Bool := true) :
    Except LinkError Module :=
  internalizeSelected module externalDeclarations trustedCalls validate

/--
Internalize exactly the array operations imported by a source closure.  This
keeps narrowly linked resident packages independent of unrelated array APIs
while preserving the same fail-closed signature checks as `internalize`.
-/
@[no_expose] def internalizeAvailable (module : Module) (validate : Bool := true) : Except LinkError Module :=
  let declarations := availableExternalDeclarations.filter fun declaration =>
    module.imports.any (·.declaration? == some declaration)
  internalizeSelected module declarations checkedCalls validate

/--
Internalize exactly the Array operations imported by a typed closed
application, consuming the resident Array invariant rather than repeating the
raw-address validator at every compiled call.
-/
@[no_expose] def internalizeAvailableTrusted (module : Module) (validate : Bool := true) :
    Except LinkError Module :=
  let declarations := availableExternalDeclarations.filter fun declaration =>
    module.imports.any (·.declaration? == some declaration)
  internalizeSelected module declarations trustedCalls validate

private def exampleDeclarations : Array Name :=
  #[`Array.emptyWithCapacity, `Array.push, `Array.ugetBorrowed, `Array.uget,
    `Array.get!InternalBorrowed, `Array.get!Internal,
    `Array.uset, `Array.replicate, `Array.pop,
    `Array.getInternalBorrowed, `Array.getInternal, `Array.set,
    `Array.set!, `Array.swap, `Array.mk, `Array.toList]

private def exampleReleaseOperation : RuntimeOp := .dec 1 true none

def exampleReleaseName : Name := `resident_array_release

private def exampleReleaseFunction : Function := {
  name := exampleReleaseName
  params := #[(arrayParam, .tobject)]
  results := #[]
  locals := #[]
  body := [
    .localGet arrayParam,
    .call (.runtime exampleReleaseOperation),
    .ret] }

def setCallerName : Name := `fir_example_Array_setCaller
def setBangCallerName : Name := `fir_example_Array_setBangCaller

private def setCallerFunction : Function := {
  name := setCallerName
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .tobject), (valueParam, .tobject), (proofParam, .erased)]
  results := #[.object]
  locals := #[]
  body := [
    .localGet erasedParam,
    .localGet arrayParam,
    .localGet indexParam,
    .localGet valueParam,
    .localGet proofParam,
    .call (.declaration `Array.set),
    .ret] }

private def setBangCallerFunction : Function := {
  name := setBangCallerName
  params := #[(erasedParam, .erased), (arrayParam, .object),
    (indexParam, .tobject), (valueParam, .tobject)]
  results := #[.object]
  locals := #[]
  body := [
    .localGet erasedParam,
    .localGet arrayParam,
    .localGet indexParam,
    .localGet valueParam,
    .call (.declaration `Array.set!),
    .ret] }

private def exampleExternalTypes (declaration : Name) : ExternalTypes :=
  let erased := LCNF.ImpureType.erased
  let object := LCNF.ImpureType.object
  let tobject := LCNF.ImpureType.tobject
  let usize := LCNF.ImpureType.usize
  if declaration == `Array.emptyWithCapacity then
    { params := #[erased, tobject], result := object }
  else if declaration == `Array.push then
    { params := #[erased, object, tobject], result := object }
  else if declaration == `Array.ugetBorrowed || declaration == `Array.uget then
    { params := #[erased, object, usize, erased], result := tobject }
  else if declaration == `Array.uset then
    { params := #[erased, object, usize, tobject, erased], result := object }
  else if declaration == `Array.get!InternalBorrowed ||
      declaration == `Array.get!Internal then
    { params := #[erased, tobject, object, tobject], result := tobject }
  else if declaration == `Array.getInternalBorrowed ||
      declaration == `Array.getInternal then
    { params := #[erased, object, tobject, erased], result := tobject }
  else if declaration == `Array.set then
    { params := #[erased, object, tobject, tobject, erased], result := object }
  else if declaration == `Array.set! then
    { params := #[erased, object, tobject, tobject], result := object }
  else if declaration == `Array.swap then
    { params := #[erased, object, tobject, tobject, erased, erased],
      result := object }
  else if declaration == `Array.pop then
    { params := #[erased, object], result := object }
  else if declaration == `Array.mk then
    { params := #[erased, tobject], result := object }
  else if declaration == `Array.toList then
    { params := #[erased, object], result := tobject }
  else
    { params := #[erased, tobject, tobject], result := object }

private def exampleExternalImport (declaration : Name) : Import := {
  key := .external declaration
  moduleName := "lean.extern"
  itemName := declaration.toString
  signature := (expectedSignature? declaration).get!
  externalTypes? := some (exampleExternalTypes declaration) }

/-- Common closed generation-only probe input for the resident Array surface. -/
private def residentExampleInput : Except String Module := do
  let allocated ← ResidentAllocator.install ResidentNumeric.exampleModule
    |>.mapError fun error => s!"array allocator: {repr error}"
  let withRelease : Module := {
    allocated with
    imports := #[Fir.Wasm.runtimeImport 0 exampleReleaseOperation] ++ allocated.imports
    functions := allocated.functions.push exampleReleaseFunction
    exports := Fir.Wasm.addUnique allocated.exports exampleReleaseName
    runtimeOperations := allocated.runtimeOperations.push exampleReleaseOperation }
  let references ← ResidentReferenceCount.internalizeIncrements withRelease
    |>.mapError fun error => s!"array reference counts: {repr error}"
  let releases ← ResidentRelease.internalizeReleases references
    |>.mapError fun error => s!"array releases: {repr error}"
  let numeric ← ResidentNumeric.internalize releases
    |>.mapError fun error => s!"array numeric: {repr error}"
  let module : Module := {
    numeric with
    imports := numeric.imports ++ exampleDeclarations.map exampleExternalImport
    functions := numeric.functions.push setCallerFunction
      |>.push setBangCallerFunction
    exports := Fir.Wasm.addUnique
      (Fir.Wasm.addUnique numeric.exports setCallerName) setBangCallerName }
  pure module

/-- Closed checked/public probe for the resident Array surface. -/
@[no_expose] def residentExampleModule : Except String Module := do
  let module ← residentExampleInput
  internalizeSelected module exampleDeclarations checkedCalls true
    |>.mapError fun error => s!"array: {repr error}"

/-- Closed typed-application probe for the upstream-trusted Array surface. -/
@[no_expose] def residentTrustedExampleModule : Except String Module := do
  let module ← residentExampleInput
  internalizeSelected module exampleDeclarations trustedCalls true
    |>.mapError fun error => s!"trusted array: {repr error}"

@[no_expose] def manifest : Json :=
  Json.mkObj [
    ("entries", Json.arr <| exampleDeclarations.map fun declaration =>
      Json.mkObj [
        ("sourceEntry", declaration.toString),
        ("entry", externalName declaration |>.toString)]),
    ("releaseEntry", exampleReleaseName.toString),
    ("imports", Json.arr #[]),
    ("status", "generation-ready; W6 array contract proofs pending")]

#guard match residentExampleModule with
  | .ok module =>
      module.imports.isEmpty &&
      module.runtimeOperations.isEmpty &&
      exampleDeclarations.all fun declaration =>
        module.exports.contains (externalName declaration) &&
      module.memory == some ResidentRuntime.residentMemory &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false

#guard match residentTrustedExampleModule with
  | .ok module =>
      module.imports.isEmpty &&
      module.runtimeOperations.isEmpty &&
      exampleDeclarations.all fun declaration =>
        module.exports.contains (externalName declaration) &&
      module.memory == some ResidentRuntime.residentMemory &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false

#guard match residentTrustedExampleModule with
  | .ok module =>
      match module.functions.find? (·.name == setCallerName) with
      | some caller => caller.locals.size == 8 &&
          caller.body != setCallerFunction.body
      | none => false
  | .error _ => false

#guard match residentTrustedExampleModule with
  | .ok module =>
      match module.functions.find? (·.name == setBangCallerName) with
      | some caller => caller.locals.size == 9 &&
          caller.body != setBangCallerFunction.body &&
          caller.body.any
            (callSiteContains (.call
              (.declaration (externalName `Array.set!))))
      | none => false
  | .error _ => false

#guard match residentExampleModule with
  | .ok module =>
      match module.functions.find? (·.name == setBangCallerName) with
      | some caller => caller.locals.isEmpty &&
          caller.body.any
            (callSiteContains (.call
              (.declaration (externalName `Array.set!))))
      | none => false
  | .error _ => false

/-- Shared-copy capacity chosen by `replaceSharedArrayBody`, `popFunctionFor`,
and `swapFunctionFor` for a copy resulting in `newSize` elements. -/
def sharedCopyCapacity (newSize : Nat) : Nat := newSize

/-- Shared-copy capacity chosen by `sharedPushCapacityBody` when pushing onto a
shared array of `size` elements (resulting in `size + 1` elements). -/
@[no_expose] def sharedPushCapacity (size : Nat) : Nat := 2 * (size + 1)

#guard !sharedPushCapacityBody.any (callSiteContains (.localGet capacityLocal))
#guard replaceSharedArrayBody.take 2 ==
  [.localGet sizeLocal, .localSet capacityLocal]
#guard #[popFunctionFor .checked, popFunctionFor .trusted,
    swapFunctionFor .checked .checked, swapFunctionFor .trusted .trusted].all
  fun function =>
    !containsSequence (loadCapacity arrayParam) function.body &&
      containsSequence
        ([.localGet sizeLocal, .localSet capacityLocal] ++ allocationBytesBody)
        function.body
#guard sharedCopyCapacity 1 == 1 && sharedCopyCapacity 1 ≤ 2
#guard sharedCopyCapacity 0 == 0
#guard sharedPushCapacity 1 == 4 && sharedPushCapacity 1 ≤ 2 * (1 + 1)
#guard sharedPushCapacity 10 == 22 && sharedPushCapacity 10 ≤ 2 * (10 + 1)
#guard #[allocationBytesBody, growCapacityBody, sharedPushCapacityBody,
    emptyWithCapacityFunction.body, mkEmptyFunction.body,
    replicateFunction.body, mkFunction.body].all fun body =>
  body.any (callSiteContains (.call (.declaration ResidentAllocator.oomTrapName)))
#guard !(requireArray arrayParam).any
  (callSiteContains (.call (.declaration ResidentAllocator.oomTrapName)))
#guard !(decodeProofNaturalIndex .checked indexParam indexLocal).any
  (callSiteContains (.call (.declaration ResidentAllocator.oomTrapName)))
-- Regression (`FIR-BUG-wasm-none-list-consume-retain-before-release`):
-- `Array.mk` never retains a tail, and `Array.toList` retains only the elements
-- of a shared Array.
#guard !containsSequence [.localGet tailLocal,
    .call (.declaration ResidentReferenceCount.incrementOnceName)]
  (flattenInstructions mkFunction.body)
#guard buildListFromArray.any fun
  | .loop _ body => body.any fun
    | .ifElse step _ => step.contains (.ifElse [] retainElement)
    | _ => false
  | _ => false
-- Regression (`FIR-BUG-wasm-none-require-list-cons-exact-allocation-trap`):
-- `requireListCons` must accept reused blocks with `allocationBytes ≥ 40`
-- (trapping only when `allocationBytes < 40`, never requiring `== 40`).
#guard containsSequence
  (load32 listLocal headerAllocationBytesOffset ++ [
    .i32Const .uint32 (u32 listConsAllocationBytes),
    .i32LtU])
  (requireListCons listLocal)
#guard !containsSequence
  (load32 listLocal headerAllocationBytesOffset ++
    equalsConst .uint32 (u32 listConsAllocationBytes))
  (requireListCons listLocal)
#guard #[allocateEmptyFunction, mkFunction, pushFunctionFor .trusted,
    popFunctionFor .trusted, usetFunctionFor .trusted .trusted,
    setFunctionFor .trusted .trusted, swapFunctionFor .trusted .trusted,
    replicateFunction].all fun fn =>
  fn.body.any fun
    | .loop label _ => label == zeroTailLoopLabel
    | .ifElse t e =>
        t.any (fun | .loop label _ => label == zeroTailLoopLabel | _ => false) ||
          e.any (fun | .loop label _ => label == zeroTailLoopLabel | _ => false)
    | _ => false

end Fir.Wasm.Emit.ResidentArray
