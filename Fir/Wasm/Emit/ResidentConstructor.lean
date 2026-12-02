import Fir.Wasm.Emit.ResidentAllocator

namespace Fir.Wasm.Emit.ResidentConstructor

open Fir.Wasm
open Fir.Wasm.Concrete
open Lean

private def addressLocal : FVarId := ⟨`address⟩

inductive LinkError where
  | invalidInput (error : SymbolicError)
  | missingAllocator
  | reservedDeclaration (name : Name)
  | unsupportedOperation
  | unsupportedImmediateTag (tag : Nat)
  | metadataOverflow (label : String) (value : Nat)
  | incompatibleMemory
  | invalidOutput (error : SymbolicError)
  deriving Inhabited, Repr

private def u32 (value : Nat) : UInt32 := UInt32.ofNat value

def isConstructor : RuntimeOp → Bool
  | .allocCtor .. => true
  | _ => false

def constructorName (ordinal : Nat) : Name :=
  Name.mkSimple s!"fir_alloc_ctor_{ordinal}"

private def fieldId (index : Nat) : FVarId :=
  ⟨Name.mkSimple s!"field_{index}"⟩

private def checkedWord (label : String) (value : Nat) :
    Except LinkError UInt32 :=
  if value < UInt32.size then
    pure (u32 value)
  else
    throw (.metadataOverflow label value)

private def store32 (kind : AbiKind) (value : List Instruction)
    (offset : UInt32) : List Instruction :=
  [.localGet addressLocal] ++ value ++ [.i32Store kind offset]

private def zeroUnwrittenBytes (layout : ConstructorLayout) :
    List Instruction :=
  let objectSlotHighWords :=
    (List.range layout.objectFields).flatMap fun index =>
      store32 .uint32 [.i32Const .uint32 0]
        (u32 (layout.objectFieldsOffset +
          target.semanticSlotBytes * index + 4))
  let zeroSuffixWords :=
    (layout.allocationBytes - layout.usizeFieldsOffset) / 4
  objectSlotHighWords ++ (List.range zeroSuffixWords).flatMap fun index =>
    store32 .uint32 [.i32Const .uint32 0]
      (u32 (layout.usizeFieldsOffset + 4 * index))

private def headerStores (info : Lean.Compiler.LCNF.CtorInfo)
    (allocationBytes : UInt32) : List Instruction :=
  store32 .uint32 [.i32Const .uint32 ObjectKind.constructor.code]
      (u32 headerKindOffset) ++
    store32 .uint32 [.i32Const .uint32 liveFlag]
      (u32 headerFlagsOffset) ++
    store32 .uint32 [.i32Const .uint32 1]
      (u32 headerRefCountOffset) ++
    store32 .uint32 [.i32Const .uint32 allocationBytes]
      (u32 headerAllocationBytesOffset) ++
    store32 .uint32 [.i32Const .uint32 (u32 info.cidx)]
      (u32 headerAux0Offset) ++
    store32 .uint32 [.i32Const .uint32 (u32 info.size)]
      (u32 headerAux1Offset) ++
    store32 .uint32 [.i32Const .uint32 (u32 info.usize)]
      (u32 headerAux2Offset) ++
    store32 .uint32 [.i32Const .uint32 (u32 info.ssize)]
      (u32 headerAux3Offset)

private def fieldStores (fields : Array AbiKind) : List Instruction :=
  fields.toList.zipIdx.flatMap fun (kind, index) =>
    store32 kind [.localGet (fieldId index)]
      (u32 (headerBytes + target.semanticSlotBytes * index))

/--
Return one already-valid raw wasm32 address through the statically declared
constructor result lane. The extend/wrap pair is the established typed bridge
between distinct semantic ABI kinds with the same physical i32 representation;
Binaryen erases it without borrowing linear-memory scratch.
-/
private def typedAddressResult (result : AbiKind) : List Instruction := [
  .localGet addressLocal,
  .i64ExtendI32U .uint64,
  .i32WrapI64 result,
  .ret]

def constructorFunction (ordinal : Nat) (operation : RuntimeOp) :
    Except LinkError Function := do
  let .allocCtor info fields result := operation |
    throw .unsupportedOperation
  unless operation.abiWellFormed do
    throw .unsupportedOperation
  let name := constructorName ordinal
  let params := fields.mapIdx fun index kind => (fieldId index, kind)
  if info.size = 0 && info.usize = 0 && info.ssize = 0 then
    unless info.cidx ≤ maxImmediatePayload do
      throw (.unsupportedImmediateTag info.cidx)
    let encoded ← checkedWord "immediate constructor tag" (info.cidx * 2 + 1)
    return {
      name
      params
      results := #[result]
      locals := #[]
      body := [.i32Const result encoded, .ret] }
  let layout := ConstructorLayout.ofInfo info
  let allocationBytes ← checkedWord "constructor allocation bytes" layout.allocationBytes
  let _ ← checkedWord "constructor tag" info.cidx
  let _ ← checkedWord "constructor object-field count" info.size
  let _ ← checkedWord "constructor usize-field count" info.usize
  let _ ← checkedWord "constructor scalar byte count" info.ssize
  return {
    name
    params
    results := #[result]
    locals := #[(addressLocal, .uint32)]
    body :=
      [.i32Const .uint32 allocationBytes,
        .call (.declaration ResidentAllocator.allocateName),
        .localSet addressLocal] ++
      zeroUnwrittenBytes layout ++
      headerStores info allocationBytes ++
      fieldStores fields ++
      typedAddressResult result }

private structure Binding where
  operation : RuntimeOp
  name : Name
  function : Function

private def rewriteInstruction
    (names : Std.HashMap RuntimeOp Name) : Instruction → Instruction
  | .call (.runtime candidate) =>
      match names.get? candidate with
      | some name => .call (.declaration name)
      | none => .call (.runtime candidate)
  | .block label body =>
      .block label (body.map (rewriteInstruction names))
  | .loop label body =>
      .loop label (body.map (rewriteInstruction names))
  | .ifElse thenBody elseBody =>
      .ifElse
        (thenBody.map (rewriteInstruction names))
        (elseBody.map (rewriteInstruction names))
  | instruction => instruction
termination_by instruction => sizeOf instruction

private def rewriteFunction (names : Std.HashMap RuntimeOp Name)
    (function : Function) : Function :=
  { function with body := function.body.map (rewriteInstruction names) }

private def installBinding (functions : Array Function) (binding : Binding) :
    Except LinkError (Array Function) := do
  if functions.any (·.name == binding.name) then
    throw (.reservedDeclaration binding.name)
  return functions.push binding.function

/--
Internalize every constructor-allocation runtime operation after the resident
allocator has been installed. Each metadata-distinct compiler import gets one
helper; calls are rewritten to direct Wasm declarations and the runtime import
prefix is rebuilt from the remaining operations.
-/
def internalizeConstructors (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  unless module.functions.any (·.name == ResidentAllocator.allocateName) do
    throw .missingAllocator
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  let operations := module.runtimeOperations.filter isConstructor
  let bindings ← operations.toList.zipIdx.toArray.mapM fun (operation, ordinal) => do
    let name := constructorName ordinal
    if module.imports.any (·.declaration? == some name) ||
        module.functions.any (·.name == name) || module.exports.contains name then
      throw (.reservedDeclaration name)
    let function ← constructorFunction ordinal operation
    return { operation, name, function : Binding }
  let names := bindings.foldl
    (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun names binding => names.insert binding.operation binding.name
  let functions := module.functions.map (rewriteFunction names)
  let functions ← bindings.foldlM (init := functions) installBinding
  let runtimeOperations := Fir.Wasm.updateRuntimeOps module.runtimeOperations operations
    (bindings.map (·.function))
  let externalImports := module.imports.filter (·.operation?.isNone)
  let result : Module := {
    module with
    imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
    functions
    exports := bindings.foldl
      (fun exports binding => Fir.Wasm.addUnique exports binding.name)
      module.exports
    runtimeOperations }
  if validate then
    match Fir.Wasm.validateModule result with
    | .ok () => return result
    | .error error => throw (.invalidOutput error)
  else return result

def exampleEmptyInfo : Lean.Compiler.LCNF.CtorInfo := {
  name := `ResidentConstructor.nil
  cidx := 0
  size := 0
  «usize» := 0
  ssize := 0 }

def examplePairInfo : Lean.Compiler.LCNF.CtorInfo := {
  name := `ResidentConstructor.pair
  cidx := 7
  size := 2
  «usize» := 1
  ssize := 3 }

def exampleOperations : Array RuntimeOp := #[
  .allocCtor exampleEmptyInfo #[] .tagged,
  .allocCtor examplePairInfo #[.tobject, .tobject] .object]

def exampleEmptyCaller : Function := {
  name := `resident_ctor_empty
  params := #[]
  results := #[.tagged]
  locals := #[]
  body := [.call (.runtime exampleOperations[0]!), .ret] }

def examplePairCaller : Function := {
  name := `resident_ctor_pair
  params := #[(fieldId 0, .tobject), (fieldId 1, .tobject)]
  results := #[.object]
  locals := #[]
  body := [
    .localGet (fieldId 0),
    .localGet (fieldId 1),
    .call (.runtime exampleOperations[1]!),
    .ret] }

def exampleModule : Module := {
  imports := exampleOperations.mapIdx Fir.Wasm.runtimeImport
  functions := #[exampleEmptyCaller, examplePairCaller]
  exports := #[exampleEmptyCaller.name, examplePairCaller.name]
  initializers := #[]
  runtimeOperations := exampleOperations }

def residentExampleModule : Except String Module := do
  let allocated ← ResidentAllocator.install exampleModule
    |>.mapError fun error => s!"allocator: {repr error}"
  internalizeConstructors allocated
    |>.mapError fun error => s!"constructors: {repr error}"

def manifest (operations : Array RuntimeOp) : Json :=
  Json.mkObj [
    ("entries", Json.arr <| operations.mapIdx fun ordinal _operation =>
      Json.mkObj [
        ("entry", constructorName ordinal |>.toString)]),
    ("scratchAddress", 0),
    ("scratchPolicy", "untouched"),
    ("resultRetype", "typed-extend-wrap"),
    ("status", "generation-only; W6 constructor contract proofs pending")]

#guard match constructorFunction 1 exampleOperations[1]! with
  | .ok function =>
      function.locals == #[(addressLocal, .uint32)] &&
      (function.body.reverse.take 4).reverse == typedAddressResult .object &&
      !function.body.any fun instruction =>
        match instruction with
        | .i32Load .. | .i32Load8S .. | .i32Load8U ..
        | .i32Load16S .. | .i32Load16U .. => true
        | _ => false
  | .error _ => false

#guard match residentExampleModule with
  | .ok module =>
      module.imports.isEmpty &&
      module.runtimeOperations.isEmpty &&
      module.functions.size ==
        2 + ResidentAllocator.installedFunctionNames.size +
          exampleOperations.size &&
      module.exports.contains exampleEmptyCaller.name &&
      module.exports.contains examplePairCaller.name &&
      module.memory == some ResidentRuntime.residentMemory &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false

end Fir.Wasm.Emit.ResidentConstructor
