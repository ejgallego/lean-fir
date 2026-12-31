module

public import Fir.Wasm.Emit.ExternalRuntime
public import Fir.Wasm.Emit.ResidentNumeric
meta import Fir.Wasm.Emit.ExternalRuntime
meta import Fir.Wasm.Emit.ResidentNumeric
import all Fir.LeanIR.FloatPrimitives

@[expose] public section

namespace Fir.Wasm.Emit.ResidentFloat

open Fir.Wasm
open Fir.Wasm.Concrete
open Lean Fir.LeanIR.FloatPrimitives

/-!
# Wasm-resident Float frontier

This generation helper internalizes the standard floating operations whose
Lean semantics map exactly to the core Wasm scalar surface. It deliberately
assigns Lean extern semantics here, after the shared symbolic Wasm instruction
layer has landed independently. The exact scalar dependencies of
source-compiled decimal construction live here; `ResidentFloatSource` captures
Lean's own construction algorithm. Transcendental operations remain at the
checked external-runtime frontier.

The same module owns heap-only, bit-exact boxing for `Float32` and `Float`.
Their header markers follow the concrete executable-host inventory, while the
W6 refinement theorem remains a separate pipeline checkpoint.
-/

inductive LinkError where
  | invalidInput (error : SymbolicError)
  | missingAllocator
  | missingNumericHelper (name : Name)
  | missingOperation (name : Name)
  | reservedDeclaration (name : Name)
  | missingExternal (name : Name)
  | incompatibleExternal (name : Name)
  | incompatibleMemory
  | projectionOffsetOverflow (value : Nat)
  | invalidOutput (error : SymbolicError)
  deriving Inhabited, Repr

private def u32 (value : Nat) : UInt32 := UInt32.ofNat value

private def objectParam : FVarId := ⟨`object⟩
private def valueParam : FVarId := ⟨`value⟩
private def leftParam : FVarId := ⟨`left⟩
private def rightParam : FVarId := ⟨`right⟩
private def addressLocal : FVarId := ⟨`address⟩
private def raw32Local : FVarId := ⟨`raw32⟩
private def raw64Local : FVarId := ⟨`raw64⟩
private def lowLocal : FVarId := ⟨`low⟩
private def highLocal : FVarId := ⟨`high⟩
private def floatLocal : FVarId := ⟨`floatValue⟩
private def savedScratchLocal : FVarId := ⟨`savedScratch⟩
private def objectResultLocal : FVarId := ⟨`objectResult⟩
private def uint8ResultLocal : FVarId := ⟨`uint8Result⟩

/-- `boxed.aux0` markers shared with the concrete executable-host inventory. -/
def float32BoxMarker : UInt32 := 6
def floatBoxMarker : UInt32 := 7

def float32BoxName : Name := `fir_float32_box
def float32UnboxName : Name := `fir_float32_unbox
def boxName : Name := `fir_float_box
def unboxName : Name := `fir_float_unbox

def scalarProjectionName (width byteOffset : Nat) : Name :=
  ResidentRuntime.scalarReadName "f64" width byteOffset

/-- The extra conversion allocates a Nat and belongs to the integer table. -/
def externalDeclarations : Array Name :=
  Fir.LeanIR.FloatPrimitives.names.push `UInt64.toNat

def externalName (declaration : Name) : Name :=
  Name.mkSimple s!"fir_ext_{declaration.toString.replace "." "_"}"

def externalHelperNames : Array Name := externalDeclarations.map externalName

private def equalsConst (kind : AbiKind) (value : UInt32) : List Instruction :=
  [.i32Const kind value, .i32Eq]

private def requireHeapAddress (object : FVarId) : List Instruction :=
  [.localGet object,
    .i32Const .uint32 (u32 heapBase),
    .i32LtU,
    .ifElse [.unreachable] [],
    .localGet object,
    .i32Const .uint32 (u32 (target.heapAlignment - 1)),
    .i32And] ++
  equalsConst .uint32 0 ++
  [.ifElse [] [.unreachable]]

private def requireHeader (object : FVarId) (kind marker : UInt32) : List Instruction :=
  requireHeapAddress object ++
  [.localGet object,
    .i32Load .uint32 (u32 headerFlagsOffset),
    .i32Const .uint32 liveFlag,
    .i32And] ++
  equalsConst .uint32 liveFlag ++
  [.ifElse [] [.unreachable],
    .localGet object,
    .i32Load .uint32 (u32 headerKindOffset)] ++
  equalsConst .uint32 kind ++
  [.ifElse [] [.unreachable]] ++
  (if marker == 0 then [] else
    [.localGet object,
      .i32Load .uint32 (u32 headerAux0Offset)] ++
    equalsConst .uint32 marker ++
    [.ifElse [] [.unreachable]])

private def requireHeaderWord (object : FVarId) (offset : Nat)
    (value : UInt32) : List Instruction :=
  [.localGet object,
    .i32Load .uint32 (u32 offset)] ++
  equalsConst .uint32 value ++
  [.ifElse [] [.unreachable]]

private def requireFloatingBoxHeader (object : FVarId) (marker : UInt32)
    (payloadBytes : Nat) : List Instruction :=
  let allocationBytes := align8 (headerBytes + boxedPayloadBytes)
  requireHeader object ObjectKind.boxed.code marker ++
    requireHeaderWord object headerAllocationBytesOffset (u32 allocationBytes) ++
    requireHeaderWord object headerAux1Offset (u32 payloadBytes) ++
    requireHeaderWord object headerAux2Offset 0 ++
    requireHeaderWord object headerAux3Offset 0 ++
    if payloadBytes == 4 then
      requireHeaderWord object (headerBytes + 4) 0
    else
      []

private def store32 (kind : AbiKind) (value : List Instruction)
    (offset : Nat) : List Instruction :=
  [.localGet addressLocal] ++ value ++ [.i32Store kind (u32 offset)]

private def zeroAllocation (allocationBytes : Nat) : List Instruction :=
  (List.range (allocationBytes / 4)).flatMap fun index =>
    store32 .uint32 [.i32Const .uint32 0] (4 * index)

private def retypeAddress (result : AbiKind) : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet addressLocal,
  .i32Store .uint32 0,
  .i32Const .uint32 0,
  .i32Load result 0,
  .localSet objectResultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet objectResultLocal,
  .ret]

private def retypeUInt8 : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet raw32Local,
  .i32Store .uint32 0,
  .i32Const .uint32 0,
  .i32Load8U .uint8 0,
  .localSet uint8ResultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet uint8ResultLocal,
  .ret]

private def retypeNatural : List Instruction := [
  .i32Const .uint32 0,
  .i32Load .uint32 0,
  .localSet savedScratchLocal,
  .i32Const .uint32 0,
  .localGet raw32Local,
  .i32Store .uint32 0,
  .i32Const .uint32 0,
  .i32Load .tobject 0,
  .localSet objectResultLocal,
  .i32Const .uint32 0,
  .localGet savedScratchLocal,
  .i32Store .uint32 0,
  .localGet objectResultLocal,
  .ret]

@[no_expose] def boxFunction : Function :=
  let allocationBytes := align8 (headerBytes + boxedPayloadBytes)
  {
    name := boxName
    params := #[(valueParam, .float)]
    results := #[.object]
    locals := #[(addressLocal, .uint32), (savedScratchLocal, .uint32),
      (objectResultLocal, .object)]
    body :=
      [.i32Const .uint32 (u32 allocationBytes),
        .call (.declaration ResidentAllocator.allocateName),
        .localSet addressLocal] ++
      zeroAllocation allocationBytes ++
      store32 .uint32 [.i32Const .uint32 ObjectKind.boxed.code]
        headerKindOffset ++
      store32 .uint32 [.i32Const .uint32 liveFlag]
        headerFlagsOffset ++
      store32 .uint32 [.i32Const .uint32 1]
        headerRefCountOffset ++
      store32 .uint32 [.i32Const .uint32 (u32 allocationBytes)]
        headerAllocationBytesOffset ++
      store32 .uint32 [.i32Const .uint32 floatBoxMarker]
        headerAux0Offset ++
      store32 .uint32 [.i32Const .uint32 8]
        headerAux1Offset ++
      [.localGet addressLocal,
        .localGet valueParam,
        .i64ReinterpretF64 .uint64,
        .i64Store .uint64 (u32 headerBytes)] ++
      retypeAddress .object }

/-- Upstream `lean_box_float32`: allocate one ordinary owned object and store
the exact binary32 payload bits in the low half of its semantic slot. -/
@[no_expose] def float32BoxFunction : Function :=
  let allocationBytes := align8 (headerBytes + boxedPayloadBytes)
  {
    name := float32BoxName
    params := #[(valueParam, .float32)]
    results := #[.object]
    locals := #[(addressLocal, .uint32), (savedScratchLocal, .uint32),
      (objectResultLocal, .object)]
    body :=
      [.i32Const .uint32 (u32 allocationBytes),
        .call (.declaration ResidentAllocator.allocateName),
        .localSet addressLocal] ++
      zeroAllocation allocationBytes ++
      store32 .uint32 [.i32Const .uint32 ObjectKind.boxed.code]
        headerKindOffset ++
      store32 .uint32 [.i32Const .uint32 liveFlag]
        headerFlagsOffset ++
      store32 .uint32 [.i32Const .uint32 1]
        headerRefCountOffset ++
      store32 .uint32 [.i32Const .uint32 (u32 allocationBytes)]
        headerAllocationBytesOffset ++
      store32 .uint32 [.i32Const .uint32 float32BoxMarker]
        headerAux0Offset ++
      store32 .uint32 [.i32Const .uint32 4]
        headerAux1Offset ++
      [.localGet addressLocal,
        .localGet valueParam,
        .i32ReinterpretF32 .uint32,
        .i32Store .uint32 (u32 headerBytes)] ++
      retypeAddress .object }

@[no_expose] def unboxFunction : Function := {
  name := unboxName
  params := #[(objectParam, .tobject)]
  results := #[.float]
  locals := #[]
  body := requireFloatingBoxHeader objectParam floatBoxMarker 8 ++ [
    .localGet objectParam,
    .i64Load .uint64 (u32 headerBytes),
    .f64ReinterpretI64 .float,
    .ret] }

/-- Upstream `lean_unbox_float32`: accept only the canonical Float32 heap
layout and recover its exact binary32 payload bits. -/
@[no_expose] def float32UnboxFunction : Function := {
  name := float32UnboxName
  params := #[(objectParam, .tobject)]
  results := #[.float32]
  locals := #[]
  body := requireFloatingBoxHeader objectParam float32BoxMarker 4 ++ [
    .localGet objectParam,
    .i32Load .uint32 (u32 headerBytes),
    .f32ReinterpretI32 .float32,
    .ret] }

@[no_expose] def scalarProjectionFunction (width byteOffset : Nat) : Except LinkError Function := do
  let offset := ConstructorField.scalarOffset width byteOffset
  unless offset < UInt32.size do
    throw (.projectionOffsetOverflow offset)
  return {
    name := scalarProjectionName width byteOffset
    params := #[(objectParam, .tobject)]
    results := #[.float]
    locals := #[]
    body := requireHeader objectParam ObjectKind.constructor.code 0 ++ [
      .localGet objectParam,
      .i64Load .uint64 (u32 offset),
      .f64ReinterpretI64 .float,
      .ret] }

private def runtimeName? : RuntimeOp → Option Name
  | .box .float32 .object => some float32BoxName
  | .unbox .float32 => some float32UnboxName
  | .box .float .object => some boxName
  | .unbox .float => some unboxName
  | .scalarProj width byteOffset .float =>
      some (scalarProjectionName width byteOffset)
  | _ => none

private def runtimeFunction (operation : RuntimeOp) : Except LinkError Function :=
  match operation with
  | .box .float32 .object => pure float32BoxFunction
  | .unbox .float32 => pure float32UnboxFunction
  | .box .float .object => pure boxFunction
  | .unbox .float => pure unboxFunction
  | .scalarProj width byteOffset .float => scalarProjectionFunction width byteOffset
  | _ => throw (.missingOperation `unsupportedFloatRuntimeOperation)

private def rewriteRuntimeInstruction (operation : RuntimeOp)
    (name : Name) : Instruction → Instruction :=
  Instruction.mapCalls id fun op => if op == operation then some name else none

private def rewriteRuntimeFunction (operation : RuntimeOp) (name : Name)
    (function : Function) : Function :=
  { function with body := function.body.map (rewriteRuntimeInstruction operation name) }

private def internalizeRuntimeOne (module : Module) (operation : RuntimeOp) :
    Except LinkError Module := do
  let some name := runtimeName? operation |
    throw (.missingOperation `unsupportedFloatRuntimeOperation)
  if module.imports.any (·.declaration? == some name) ||
      module.functions.any (·.name == name) || module.exports.contains name then
    throw (.reservedDeclaration name)
  let helper ← runtimeFunction operation
  let functions := (module.functions.map
    (rewriteRuntimeFunction operation name)).push helper
  let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
  let externalImports := module.imports.filter (·.operation?.isNone)
  return {
    module with
    functions
    runtimeOperations
    imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
    exports := Fir.Wasm.addUnique module.exports name }

private def internalizeRuntime (module : Module) : Except LinkError Module := do
  let operations := module.runtimeOperations.filter (runtimeName? · |>.isSome)
  operations.foldlM (init := module) internalizeRuntimeOne

/-- Wasm arithmetic may choose a NaN payload or sign. Compare the result
with itself and replace only NaNs, before any consumer can inspect the bits.
The first parameter is dead and can hold the result. -/
def numericReturn (slot : FVarId) : List Instruction :=
  [.localSet slot, .localGet slot, .localGet slot, .f64Eq,
   .ifElse [] [.f64Const 0x7ff8000000000000, .localSet slot],
   .localGet slot, .ret]

private def binaryFloatFunction (declaration : Name) (instruction : Instruction) : Function := {
  name := externalName declaration
  params := #[(leftParam, .float), (rightParam, .float)]
  results := #[.float]
  locals := #[]
  body := [.localGet leftParam, .localGet rightParam, instruction] ++ numericReturn leftParam }

private def unaryFloatFunction (declaration : Name) (instruction : Instruction) : Function := {
  name := externalName declaration
  params := #[(valueParam, .float)]
  results := #[.float]
  locals := #[]
  body := [.localGet valueParam, instruction] ++
    match instruction with
    | .f64Abs | .f64Neg => [.ret]  -- raw sign operations preserve the payload
    | _ => numericReturn valueParam }

private def decisionFloatFunction (declaration : Name) (instruction : Instruction) : Function := {
  name := externalName declaration
  params := #[(leftParam, .float), (rightParam, .float)]
  results := #[.uint8]
  locals := #[(raw32Local, .uint32), (savedScratchLocal, .uint32),
    (uint8ResultLocal, .uint8)]
  body := [
    .localGet leftParam,
    .localGet rightParam,
    instruction,
    .localSet raw32Local] ++ retypeUInt8 }

@[no_expose] def uint64ToFloatFunction : Function := {
  name := externalName `UInt64.toFloat
  params := #[(valueParam, .uint64)]
  results := #[.float]
  locals := #[]
  body := [.localGet valueParam, .f64ConvertI64U, .ret] }

private def bitsToFloatFunction (declaration : Name) : Function := {
  name := externalName declaration
  params := #[(valueParam, .uint64)]
  results := #[.float]
  locals := #[]
  body := [.localGet valueParam, .f64ReinterpretI64 .float, .ret] }

@[no_expose] def ofModelFunction : Function := bitsToFloatFunction `Float.ofModel
@[no_expose] def ofBitsFunction : Function := bitsToFloatFunction `Float.ofBits
@[no_expose] def addFunction : Function := binaryFloatFunction `Float.add .f64Add
@[no_expose] def subFunction : Function := binaryFloatFunction `Float.sub .f64Sub
@[no_expose] def divFunction : Function := binaryFloatFunction `Float.div .f64Div
@[no_expose] def mulFunction : Function := binaryFloatFunction `Float.mul .f64Mul
@[no_expose] def negFunction : Function := unaryFloatFunction `Float.neg .f64Neg
@[no_expose] def beqFunction : Function := decisionFloatFunction `Float.beq .f64Eq
@[no_expose] def decLtFunction : Function := decisionFloatFunction `Float.decLt .f64Lt
@[no_expose] def decLeFunction : Function := decisionFloatFunction `Float.decLe .f64Le
@[no_expose] def absFunction : Function := unaryFloatFunction `Float.abs .f64Abs
@[no_expose] def sqrtFunction : Function := unaryFloatFunction `Float.sqrt .f64Sqrt
@[no_expose] def floorFunction : Function := unaryFloatFunction `Float.floor .f64Floor

@[no_expose] def roundFunction : Function := {
  name := externalName `Float.round
  params := #[(valueParam, .float)]
  results := #[.float]
  locals := #[(floatLocal, .float)]
  body := [
    .localGet valueParam,
    .f64Trunc,
    .localSet floatLocal,
    .localGet valueParam,
    .localGet floatLocal,
    .f64Sub,
    .f64Abs,
    .f64Const 0x3fe0000000000000,
    .f64Ge,
    .ifElse
      [.localGet floatLocal,
        .f64Const 0x3ff0000000000000,
        .localGet valueParam,
        .f64Copysign,
        .f64Add,
        .localSet floatLocal]
      [],
    .localGet floatLocal] ++ numericReturn valueParam }

@[no_expose] def toUInt64Function : Function := {
  name := externalName `Float.toUInt64
  params := #[(valueParam, .float)]
  results := #[.uint64]
  locals := #[]
  body := [.localGet valueParam, .i64TruncSatF64U .uint64, .ret] }

@[no_expose] def uint64ToNatFunction : Function := {
  name := externalName `UInt64.toNat
  params := #[(valueParam, .uint64)]
  results := #[.tobject]
  locals := #[(lowLocal, .uint32), (highLocal, .uint32),
    (raw32Local, .uint32), (savedScratchLocal, .uint32),
    (objectResultLocal, .tobject)]
  body := [
    .localGet valueParam,
    .i32WrapI64 .uint32,
    .localSet lowLocal,
    .localGet valueParam,
    .i64Const .uint64 32,
    .i64ShrU,
    .i32WrapI64 .uint32,
    .localSet highLocal,
    .localGet lowLocal,
    .localGet highLocal,
    .call (.declaration ResidentNumeric.makeNaturalName),
    .localSet raw32Local] ++ retypeNatural }

/-- Exhaustive lowering. A new source operation needs a helper here. -/
def helper : Op → Function
  | .fromUInt64 => uint64ToFloatFunction
  | .ofModel => ofModelFunction
  | .ofBits => ofBitsFunction
  | .add => addFunction
  | .sub => subFunction
  | .mul => mulFunction
  | .div => divFunction
  | .neg => negFunction
  | .beq => beqFunction
  | .decLt => decLtFunction
  | .decLe => decLeFunction
  | .abs => absFunction
  | .sqrt => sqrtFunction
  | .floor => floorFunction
  | .round => roundFunction
  | .toUInt64 => toUInt64Function

/-- Preserve historical function indices. Declaration order has mul before
div, while function order has div before mul. -/
private def emissionOrder : Op → Op
  | .div => .mul
  | .mul => .div
  | op => op

@[no_expose] def externalFunctions : Array Function :=
  (Fir.LeanIR.FloatPrimitives.all.map (helper ∘ emissionOrder)).toArray.push uint64ToNatFunction

theorem helper_mem (op : Op) : helper op ∈ externalFunctions := by
  have inv : emissionOrder (emissionOrder op) = op := by cases op <;> rfl
  have mem : emissionOrder op ∈ Fir.LeanIR.FloatPrimitives.all := by cases op <;> decide
  exact Array.mem_push.mpr (.inl (List.mem_toArray.mpr
    (List.mem_map.mpr ⟨_, mem, congrArg helper inv⟩)))

private def rewriteExternalInstruction (declarations : Array Name) :
    Instruction → Instruction :=
  Instruction.mapCalls (fun n => if declarations.contains n then externalName n else n) (fun _ => none)

def floatSignature : Meaning → Signature
  | .fromWord _ => ⟨#[.uint64], #[.float]⟩
  | .toWord _ => ⟨#[.float], #[.uint64]⟩
  | .unary _ => ⟨#[.float], #[.float]⟩
  | .binary _ => ⟨#[.float, .float], #[.float]⟩
  | .decision _ => ⟨#[.float, .float], #[.uint8]⟩

def expectedSignature? (declaration : Name) : Option Signature :=
  if declaration == `UInt64.toNat then some uint64ToNatFunction.signature
  else (Fir.LeanIR.FloatPrimitives.find? declaration).map fun op => floatSignature op.entry.meaning

/-- Check the actual helper against the type of the source function. -/
theorem helper_spec (op : Op) :
    (helper op).name = externalName op.entry.name ∧
    expectedSignature? op.entry.name = some (helper op).signature := by
  unfold expectedSignature?
  rw [find_entry]
  have mapped (ps : Array (FVarId × AbiKind)) : ps.map (·.snd) = (ps.toList.map (·.snd)).toArray := by
    rw [← Array.toList_map, Array.toArray_toList]
  simp only [Function.signature, mapped]
  have notToNat : (op.entry.name == `UInt64.toNat) = false := by
    cases op <;> simp [Op.entry]
  rw [notToNat]
  cases op <;> exact ⟨rfl, rfl⟩

/-- Internalize the exact declaration-and-signature-checked Float frontier. -/
@[no_expose] def internalize (module : Module) (validate : Bool := true) : Except LinkError Module := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  unless module.functions.any (·.name == ResidentAllocator.allocateName) do
    throw .missingAllocator
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  for name in #[ResidentNumeric.makeNaturalName, ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName] do
    unless module.functions.any (·.name == name) do
      throw (.missingNumericHelper name)
  for declaration in externalDeclarations do
    let imports := module.imports.filter (·.declaration? == some declaration)
    unless imports.size == 1 do
      throw (.missingExternal declaration)
    let some signature := expectedSignature? declaration |
      throw (.incompatibleExternal declaration)
    unless imports[0]!.signature == signature do
      throw (.incompatibleExternal declaration)
  let module ← internalizeRuntime module
  for name in externalHelperNames do
    if module.imports.any (·.declaration? == some name) ||
        module.functions.any (·.name == name) || module.exports.contains name then
      throw (.reservedDeclaration name)
  let functions := module.functions.map fun function =>
    { function with
      body := function.body.map (rewriteExternalInstruction externalDeclarations) }
  let functions := functions ++ externalFunctions
  let imports := module.imports.filter fun import_ =>
    match import_.declaration? with
    | some declaration => !externalDeclarations.contains declaration
    | none => true
  let result : Module := {
    module with
    functions
    imports
    exports := externalHelperNames.foldl Fir.Wasm.addUnique module.exports
    runtimeOperations := Fir.Wasm.collectRuntimeOps functions }
  if validate then
    match Fir.Wasm.validateModule result with
    | .ok () => return result
    | .error error => throw (.invalidOutput error)
  else return result

/-- Internalize the supported Float/runtime operations present in a source
closure while retaining the strict historical `internalize` inventory above. -/
@[no_expose] def internalizeAvailable (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  let present := externalDeclarations.filter fun declaration =>
    module.imports.any (·.declaration? == some declaration)
  let runtimePresent := module.runtimeOperations.any fun operation =>
    (runtimeName? operation).isSome
  if present.isEmpty && !runtimePresent then return module
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  if module.runtimeOperations.contains (.box .float .object) then
    unless module.functions.any (·.name == ResidentAllocator.allocateName) do
      throw .missingAllocator
  if present.contains `UInt64.toNat then
    unless module.functions.any (·.name == ResidentNumeric.makeNaturalName) do
      throw (.missingNumericHelper ResidentNumeric.makeNaturalName)
  for declaration in present do
    let imports := module.imports.filter (·.declaration? == some declaration)
    unless imports.size == 1 do
      throw (.incompatibleExternal declaration)
    let some signature := expectedSignature? declaration |
      throw (.incompatibleExternal declaration)
    unless imports[0]!.signature == signature do
      throw (.incompatibleExternal declaration)
  let module ← internalizeRuntime module
  let selectedHelperNames := present.map externalName
  for name in selectedHelperNames do
    if module.imports.any (·.declaration? == some name) ||
        module.functions.any (·.name == name) || module.exports.contains name then
      throw (.reservedDeclaration name)
  let functions := module.functions.map fun function =>
    { function with body := function.body.map (rewriteExternalInstruction present) }
  let functions := functions ++ externalFunctions.filter fun function =>
    selectedHelperNames.contains function.name
  let imports := module.imports.filter fun import_ =>
    match import_.declaration? with
    | some declaration => !present.contains declaration
    | none => true
  let result : Module := {
    module with
    functions
    imports
    exports := selectedHelperNames.foldl Fir.Wasm.addUnique module.exports
    runtimeOperations := Fir.Wasm.collectRuntimeOps functions }
  if validate then
    match Fir.Wasm.validateModule result with
    | .ok () => return result
    | .error error => throw (.invalidOutput error)
  else return result

private def impureType : AbiKind → Expr
  | .uint8 => Compiler.LCNF.ImpureType.uint8
  | .uint16 => Compiler.LCNF.ImpureType.uint16
  | .uint32 => Compiler.LCNF.ImpureType.uint32
  | .uint64 => Compiler.LCNF.ImpureType.uint64
  | .usize => Compiler.LCNF.ImpureType.usize
  | .float32 => Compiler.LCNF.ImpureType.float32
  | .float => Compiler.LCNF.ImpureType.float
  | .tagged => Compiler.LCNF.ImpureType.tagged
  | .tobject => Compiler.LCNF.ImpureType.tobject
  | .object => Compiler.LCNF.ImpureType.object
  | .erased => Compiler.LCNF.ImpureType.erased
  | .reuseToken => Compiler.LCNF.ImpureType.tobject

private def externalTypes (signature : Signature) : ExternalTypes := {
  params := signature.params.map impureType
  result := impureType signature.results[0]! }

private def externalImport (declaration : Name) : Import :=
  let signature := (expectedSignature? declaration).get!
  {
    key := .external declaration
    moduleName := "lean.extern"
    itemName := declaration.toString
    signature
    externalTypes? := some (externalTypes signature) }

private def bitUnaryProbeName (declaration : Name) : Name :=
  Name.mkSimple s!"resident_{declaration.toString.replace "." "_"}_bits"

private def bitUnaryProbe (declaration : Name) : Function := {
  name := bitUnaryProbeName declaration
  params := #[(valueParam, .uint64)]
  results := #[.uint64]
  locals := #[]
  body := [
    .localGet valueParam,
    .f64ReinterpretI64 .float,
    .call (.declaration declaration),
    .i64ReinterpretF64 .uint64,
    .ret] }

private def bitUnaryProbes : Array Function := #[
  bitUnaryProbe `Float.neg,
  bitUnaryProbe `Float.abs,
  bitUnaryProbe `Float.floor,
  bitUnaryProbe `Float.round]

private def float32BoxBitsRoundtripName : Name :=
  `resident_float32_box_bits_roundtrip

private def floatBoxBitsRoundtripName : Name :=
  `resident_float_box_bits_roundtrip

private def boxProbeOperations : Array RuntimeOp := #[
  .box .float32 .object,
  .unbox .float32,
  .box .float .object,
  .unbox .float]

private def float32BoxBitsRoundtrip : Function := {
  name := float32BoxBitsRoundtripName
  params := #[(valueParam, .uint32)]
  results := #[.uint32]
  locals := #[]
  body := [
    .localGet valueParam,
    .f32ReinterpretI32 .float32,
    .call (.runtime boxProbeOperations[0]!),
    .call (.runtime boxProbeOperations[1]!),
    .i32ReinterpretF32 .uint32,
    .ret] }

private def floatBoxBitsRoundtrip : Function := {
  name := floatBoxBitsRoundtripName
  params := #[(valueParam, .uint64)]
  results := #[.uint64]
  locals := #[]
  body := [
    .localGet valueParam,
    .f64ReinterpretI64 .float,
    .call (.runtime boxProbeOperations[2]!),
    .call (.runtime boxProbeOperations[3]!),
    .i64ReinterpretF64 .uint64,
    .ret] }

private def boxBitProbes : Array Function := #[
  float32BoxBitsRoundtrip,
  floatBoxBitsRoundtrip]

/-- Complete executable Float helper inventory used by the artifact gate. -/
@[no_expose] def residentExampleModule : Except String Module := do
  let numeric ← ResidentNumeric.residentExampleModule
  let boxImports := boxProbeOperations.mapIdx fun index operation =>
    Fir.Wasm.runtimeImport (numeric.runtimeOperations.size + index) operation
  let module : Module := {
    numeric with
    imports := numeric.imports ++ boxImports ++
      externalDeclarations.map externalImport
    functions := numeric.functions ++ bitUnaryProbes ++ boxBitProbes
    exports := numeric.exports ++ bitUnaryProbes.map (·.name) ++
      boxBitProbes.map (·.name)
    runtimeOperations := numeric.runtimeOperations ++ boxProbeOperations }
  internalize module |>.mapError fun error => s!"float: {repr error}"

/-- Available linking must add only the helper requested by the source closure. -/
@[no_expose] def selectedExampleModule : Except String Module := do
  let module : Module := {
    ResidentAllocator.allocatorModule with
    imports := #[externalImport `Float.add] }
  internalizeAvailable module |>.mapError fun error => s!"selected float: {repr error}"

@[no_expose] def manifest : Json :=
  Json.mkObj [
    ("entries", Json.arr <| externalDeclarations.map fun declaration =>
      Json.mkObj [
        ("sourceEntry", declaration.toString),
        ("entry", externalName declaration |>.toString)]),
    ("boxEntries", Json.arr #[
      Json.mkObj [
        ("scalar", "float32"),
        ("box", float32BoxName.toString),
        ("unbox", float32UnboxName.toString),
        ("bitRoundtrip", float32BoxBitsRoundtripName.toString),
        ("marker", float32BoxMarker.toNat)],
      Json.mkObj [
        ("scalar", "float"),
        ("box", boxName.toString),
        ("unbox", unboxName.toString),
        ("bitRoundtrip", floatBoxBitsRoundtripName.toString),
        ("marker", floatBoxMarker.toNat)]]),
    ("imports", Json.arr #[]),
    ("scalarStrategy", "direct-core-wasm"),
    ("roundStrategy", "half-away-from-zero-floor-ceil"),
    ("externalMathFrontier", Json.arr <|
      ExternalRuntime.compiledDeclarations.map fun declaration =>
        toJson declaration.toString),
    ("status", "generation-ready; W6 Float helper contract proofs pending")]

private partial def instructionContains (target : Instruction) : Instruction → Bool
  | instruction@(.block _ body) | instruction@(.loop _ body) =>
      instruction == target || body.any (instructionContains target)
  | instruction@(.ifElse thenBody elseBody) =>
      instruction == target || thenBody.any (instructionContains target) ||
        elseBody.any (instructionContains target)
  | instruction => instruction == target

#guard uint64ToFloatFunction.body.any (instructionContains .f64ConvertI64U)
#guard ofModelFunction.body.any
  (instructionContains (.f64ReinterpretI64 .float))
#guard ofBitsFunction.body.any
  (instructionContains (.f64ReinterpretI64 .float))
#guard ExternalRuntime.coreScalarDeclarations.all externalDeclarations.contains
#guard addFunction.body.any (instructionContains .f64Add)
#guard negFunction.body.any (instructionContains .f64Neg)
#guard beqFunction.body.any (instructionContains .f64Eq)
#guard absFunction.body.any (instructionContains .f64Abs)
#guard sqrtFunction.body.any (instructionContains .f64Sqrt)
#guard floorFunction.body.any (instructionContains .f64Floor)
#guard toUInt64Function.body.any (instructionContains (.i64TruncSatF64U .uint64))
#guard roundFunction.body.any (instructionContains .f64Trunc)
#guard roundFunction.body.any (instructionContains .f64Copysign)
#guard !roundFunction.body.any (instructionContains .f64Nearest)

#guard match selectedExampleModule with
  | .ok module =>
      module.imports.isEmpty && module.runtimeOperations.isEmpty &&
      module.exports.contains (externalName `Float.add) &&
      !module.exports.contains (externalName `Float.sub) &&
      module.functions.any (·.name == externalName `Float.add) &&
      !module.functions.any (·.name == externalName `Float.sub) &&
      (Fir.Wasm.validateModule module).isOk && (Fir.Wasm.Emit.encode module).isOk
  | .error _ => false

#guard match residentExampleModule with
  | .ok module =>
      module.imports.isEmpty && module.runtimeOperations.isEmpty &&
      (externalDeclarations.all fun declaration =>
        module.exports.contains (externalName declaration)) &&
      module.exports.contains float32BoxName &&
      module.exports.contains float32UnboxName &&
      module.exports.contains boxName &&
      module.exports.contains unboxName &&
      boxBitProbes.all fun function => module.exports.contains function.name &&
      module.memory == some ResidentRuntime.residentMemory &&
      (Fir.Wasm.validateModule module).isOk && (Fir.Wasm.Emit.encode module).isOk
  | .error _ => false

end Fir.Wasm.Emit.ResidentFloat
