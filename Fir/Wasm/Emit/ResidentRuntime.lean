import Fir.Wasm.ConstructorField
import Fir.Wasm.Concrete.RuntimeLayout
import Fir.Wasm.Emit.Binary
import Fir.Wasm.Emit.ResidentCallSite

namespace Fir.Wasm.Emit.ResidentRuntime

open Fir.Wasm
open Fir.Wasm.Concrete
open Lean

/--
Reserved declaration/export name for the first Wasm-resident runtime helper.
Later import-internalization rewrites `.runtime .getTag` calls to this exact
declaration instead of retaining the semantic-host import.
-/
def getTagName : Name := `fir_getTag

def isSharedName : Name := `fir_isShared

/-- Private allocator bridge used only after a semantic owner has finished
transferring or releasing every payload lane. ResidentRuntime owns the name so
early closure helpers can refer to it without creating an allocator import
cycle. -/
def releasedBlockRecyclerName : Name := `fir_heap_recycle

def objectParam : FVarId := ⟨`object⟩

def resultLocal : FVarId := ⟨`result⟩

def sharedLocal : FVarId := ⟨`shared⟩

def closureRefCountLocal : FVarId := ⟨`closureRefCount⟩

private def inlineGetTagObjectLocal : FVarId :=
  ⟨`_fir_inline_getTag_object⟩

private def inlineGetTagResultLocal : FVarId :=
  ⟨`_fir_inline_getTag_result⟩

private def offset (value : Nat) : UInt32 := UInt32.ofNat value

private def equalsConst (kind : AbiKind) (value : UInt32) : List Instruction :=
  [.i32Const kind value, .i32Eq]

private def loadFlags : List Instruction :=
  [.localGet objectParam, .i32Load .uint32 (offset headerFlagsOffset)]

private def requireFlag (flag : UInt32) (success : List Instruction) : List Instruction :=
  loadFlags ++
    [.i32Const .uint32 flag, .i32And] ++
    equalsConst .uint32 flag ++
    [.ifElse success [.unreachable]]

private def promotedTagBody : List Instruction :=
  requireFlag persistentFlag <|
    [.localGet objectParam, .i32Load .uint32 (offset headerAux0Offset)] ++
    equalsConst .uint32 promotedTagMarker ++
    [.ifElse
      [.localGet objectParam,
        .i64Load .uint64 (offset headerBytes),
        .localSet resultLocal]
      [.unreachable]]

private def heapKindBody : List Instruction :=
  [.localGet objectParam,
    .i32Load .uint32 (offset headerKindOffset)] ++
  equalsConst .uint32 ObjectKind.constructor.code ++
  [.ifElse
    [.localGet objectParam,
      .i32Load .uint32 (offset headerAux0Offset),
      .i64ExtendI32U .uint64,
      .localSet resultLocal]
    ([.localGet objectParam,
      .i32Load .uint32 (offset headerKindOffset)] ++
      equalsConst .uint32 ObjectKind.natural.code ++
      [.ifElse promotedTagBody [.unreachable]])]

private def alignedHeapBody : List Instruction :=
  requireFlag liveFlag heapKindBody

private def checkedHeapBody (body : List Instruction) : List Instruction :=
  [.localGet objectParam] ++
    equalsConst .tobject 0 ++
    [.ifElse
      [.unreachable]
      ([.localGet objectParam,
        .i32Const .uint32 (UInt32.ofNat (target.heapAlignment - 1)),
        .i32And] ++
        equalsConst .uint32 0 ++
        [.ifElse body [.unreachable]])]

private def immediateBody : List Instruction :=
  [.localGet objectParam,
    .i32Const .uint32 1,
    .i32ShrU,
    .i64ExtendI32U .uint64,
    .localSet resultLocal]

/--
Executable valid-input portion of W6 `readTag`:

* odd words decode as immediate tags;
* live constructor headers return `aux0`;
* live persistent natural headers carrying the promoted-tag marker return their
  exact 64-bit payload.

The full theorem relating this helper to the W6 `getTag` contract is
intentionally owned by the proof lane. This generation definition traps on
the checked invalid cases it recognizes and relies on the W6 refinement
precondition for the remaining header-allocation invariants.
-/
def getTagFunction : Function := {
  name := getTagName
  params := #[(objectParam, .tobject)]
  results := #[.uint64]
  locals := #[(resultLocal, .uint64)]
  body :=
    [.localGet objectParam,
      .i32Const .uint32 1,
      .i32And,
      .ifElse immediateBody (checkedHeapBody alignedHeapBody),
      .localGet resultLocal,
      .ret] }

def getObjTagNatDeclaration : Name := `getObjTagNat

def getObjTagNatSignature : Signature :=
  { params := #[.erased, .tobject], results := #[.tagged] }

private def heapKindLocal : FVarId := ⟨`heapKind⟩

private def constructorTagLocal : FVarId := ⟨`constructorTag⟩

private def returnBoxedTag (tag : UInt32) : List Instruction :=
  [.i32Const .tagged (tag * 2 + 1), .ret]

private def getObjTagNatHeapBody : List Instruction :=
  requireFlag liveFlag <| [
    .localGet objectParam,
    .i32Load .uint32 (offset headerKindOffset),
    .localSet heapKindLocal,
    .localGet heapKindLocal] ++
  equalsConst .uint32 ObjectKind.constructor.code ++ [
    .ifElse [
      .localGet objectParam,
      .i32Load .uint32 (offset headerAux0Offset),
      .localSet constructorTagLocal,
      -- LeanMaxCtorTag in the RC1 runtime header.
      .i32Const .uint32 243,
      .localGet constructorTagLocal,
      .i32LtU,
      .ifElse [.unreachable] [],
      .localGet constructorTagLocal,
      .i32Const .uint32 1,
      .i32Shl,
      .i32Const .uint32 1,
      .i32Or,
      .i64ExtendI32U .uint64,
      .i32WrapI64 .tagged,
      .ret] []] ++
  -- Translate FIR's layout discriminators to Lean's native heap tags.
  ([(.boxed, 0), (.closure, 245), (.byteArray, 248), (.string, 249),
    (.natural, 250), (.integer, 250)] : List (ObjectKind × UInt32)).flatMap
    (fun (kind, tag) =>
      [.localGet heapKindLocal] ++ equalsConst .uint32 kind.code ++
        [.ifElse (returnBoxedTag tag) []]) ++
  [.localGet heapKindLocal] ++ equalsConst .uint32 ObjectKind.opaque.code ++ [
    .ifElse
      ([.localGet objectParam, .i32Load .uint32 (offset headerAux0Offset)] ++
        equalsConst .uint32 residentArrayMarker ++ [.ifElse (returnBoxedTag 246) []])
      [],
    .unreachable]

/--
Lean RC1's borrowed `lean_obj_tag_nat` has an erased type argument and returns
a tagged Nat. On wasm32 an immediate survives unbox/rebox unchanged. A heap
object supplies its runtime tag, which is independent of the wide semantic
tags (including promoted tags) handled by `getTagFunction`.
-/
private def getObjTagNatFunction : Function := {
  name := getObjTagNatDeclaration
  params := #[(⟨`erased⟩, .erased), (objectParam, .tobject)]
  results := getObjTagNatSignature.results
  locals := #[(heapKindLocal, .uint32), (constructorTagLocal, .uint32)]
  body := [
    .localGet objectParam,
    .i32Const .uint32 1,
    .i32And,
    .ifElse [
      .localGet objectParam,
      .i64ExtendI32U .uint64,
      .i32WrapI64 .tagged,
      .ret] []] ++ checkedHeapBody getObjTagNatHeapBody ++ [.unreachable] }

private def getTagCallSiteBody : List Instruction := [
  .localSet inlineGetTagObjectLocal,
  .localGet inlineGetTagObjectLocal,
  .i32Const .uint32 1,
  .i32And,
  .ifElse
    [.localGet inlineGetTagObjectLocal,
      .i32Const .uint32 1,
      .i32ShrU,
      .i64ExtendI32U .uint64,
      .localSet inlineGetTagResultLocal]
    [.localGet inlineGetTagObjectLocal,
      .i32Load .uint32 (offset headerKindOffset),
      .i32Const .uint32 ObjectKind.constructor.code,
      .i32Eq,
      .ifElse
        [.localGet inlineGetTagObjectLocal,
          .i32Load .uint32 (offset headerAux0Offset),
          .i64ExtendI32U .uint64,
          .localSet inlineGetTagResultLocal]
        [.localGet inlineGetTagObjectLocal,
          .call (.runtime .getTag),
          .localSet inlineGetTagResultLocal]],
  .localGet inlineGetTagResultLocal]

/--
Lean's `lean_obj_tag` is a static-inline scalar/heap split. Typed final-LCNF
case sites have the corresponding W6 representation premise, so reproduce the
same immediate and ordinary-constructor mainline in the caller while retaining
the complete checked resident helper for promoted tags and uncommon inputs.
-/
private def getTagCallSiteRewrite : ResidentCallSite.Rewrite := {
  target := .runtime .getTag
  signature := { params := #[.tobject], results := #[.uint64] }
  locals := #[(inlineGetTagObjectLocal, .tobject),
    (inlineGetTagResultLocal, .uint64)]
  body := getTagCallSiteBody }

/-- Typed call-site rules required when the resident `.getTag` step is linked. -/
def callSiteRewrites : Array ResidentCallSite.Rewrite :=
  #[getTagCallSiteRewrite]

private def instructionCallsGetTag : Instruction → Bool
  | .call (.runtime .getTag) => true
  | .block _ body | .loop _ body => body.any instructionCallsGetTag
  | .ifElse thenBody elseBody =>
      thenBody.any instructionCallsGetTag || elseBody.any instructionCallsGetTag
  | _ => false

#guard callSiteRewrites.size == 1
#guard getTagCallSiteRewrite.target == .runtime .getTag
#guard getTagCallSiteRewrite.signature ==
  { params := #[.tobject], results := #[.uint64] : Signature }
#guard getTagCallSiteRewrite.locals ==
  #[(inlineGetTagObjectLocal, .tobject), (inlineGetTagResultLocal, .uint64)]
#guard getTagCallSiteRewrite.body.any instructionCallsGetTag

def residentMemory : MemoryDecl := {
  pagesMin := 1
  exportName := some "memory" }

private def setShared (value : UInt32) : List Instruction :=
  [.i32Const .uint8 value, .localSet sharedLocal]

private def refCountSharingBody : List Instruction :=
  [.localGet objectParam,
    .i32Load .uint32 (offset headerRefCountOffset)] ++
  equalsConst .uint32 1 ++
  [.ifElse (setShared 0) (setShared 1)]

private def sharingHeaderBody : List Instruction :=
  loadFlags ++
    [.i32Const .uint32 persistentFlag, .i32And] ++
    equalsConst .uint32 persistentFlag ++
    [.ifElse (setShared 1) refCountSharingBody]

private def isSharedAlignedHeapBody : List Instruction :=
  requireFlag liveFlag sharingHeaderBody

private def isSharedHeapBody : List Instruction :=
  [.localGet objectParam] ++
    equalsConst .tobject 0 ++
    [.ifElse
      [.unreachable]
      ([.localGet objectParam,
        .i32Const .uint32 (UInt32.ofNat (target.heapAlignment - 1)),
        .i32And] ++
        equalsConst .uint32 0 ++
        [.ifElse isSharedAlignedHeapBody [.unreachable]])]

/--
Executable valid-input portion of W6 `readIsShared`. Tagged immediates and
persistent objects return one; a live ordinary heap object returns zero
exactly when its reference count is one.

As with `getTagFunction`, the proof that this helper implements the W6
contract on related states remains a separate proof-lane theorem.
-/
def isSharedFunction : Function := {
  name := isSharedName
  params := #[(objectParam, .tobject)]
  results := #[.uint8]
  locals := #[(sharedLocal, .uint8)]
  body :=
    [.localGet objectParam,
      .i32Const .uint32 1,
      .i32And,
      .ifElse (setShared 1) isSharedHeapBody,
      .localGet sharedLocal,
      .ret] }

def getTagModule : Module := {
  imports := #[]
  functions := #[getTagFunction]
  exports := #[getTagName]
  initializers := #[]
  runtimeOperations := #[]
  memory := some residentMemory }

def isSharedModule : Module := {
  imports := #[]
  functions := #[isSharedFunction]
  exports := #[isSharedName]
  initializers := #[]
  runtimeOperations := #[]
  memory := some residentMemory }

inductive LinkError where
  | invalidInput (error : SymbolicError)
  | missingOperation (name : Name)
  | incompatibleExternal (name : Name)
  | reservedDeclaration (name : Name)
  | unsupportedProjection (width offset : Nat) (result : AbiKind)
  | unsupportedClosureProjection (index : Nat) (result : AbiKind)
  | unsupportedClosureMatch
  | missingClosureTarget (function : Name)
  | missingClosureApplicationGlobals
  | closureMetadataOverflow (value : Nat)
  | projectionOffsetOverflow (value : Nat)
  | callSite (error : ResidentCallSite.Error)
  | incompatibleMemory
  | invalidOutput (error : SymbolicError)
  deriving Inhabited, Repr

private def objectProjectionSuffix? : AbiKind → Option String
  | .object => some "object"
  | .tagged => some "tagged"
  | .tobject => some "tobject"
  | .erased => some "erased"
  | _ => none

private def scalarProjectionSuffix? : AbiKind → Option String
  | .uint8 => some "u8"
  | .uint16 => some "u16"
  | .uint32 => some "u32"
  | .uint64 => some "u64"
  | .usize => some "usize"
  | .float32 => some "f32"
  | .float => some "f64"
  | _ => none

/-- The runtime and float passes can both internalize a packed Float read. -/
def scalarReadName (suffix : String) (width byteOffset : Nat) : Name :=
  Name.mkSimple s!"fir_sproj_{suffix}_{width}_{byteOffset}"

/--
Reserved declaration/export name for one supported resident projection.
The full semantic descriptor is encoded in the name so two distinct runtime
imports can never alias one helper.
-/
def readProjectionName? (operation : RuntimeOp) : Option Name :=
  match operation.constructorAccess with
  | .read (.object index result) =>
      (objectProjectionSuffix? result).map fun suffix =>
        Name.mkSimple s!"fir_oproj_{index}_{suffix}"
  | .read (.usize index) =>
      some (Name.mkSimple s!"fir_uproj_{index}")
  | .read (.scalar width byteOffset result) =>
      (scalarProjectionSuffix? result).map fun suffix =>
        scalarReadName suffix width byteOffset
  | .write _ | .other => none

def supportsReadProjection (operation : RuntimeOp) : Bool :=
  (readProjectionName? operation).isSome

private def checkedProjectionOffset (value : Nat) : Except LinkError UInt32 :=
  if value < UInt32.size then
    pure (UInt32.ofNat value)
  else
    throw (.projectionOffsetOverflow value)

private def liveConstructorProjectionBody
    (load : List Instruction) : List Instruction :=
  requireFlag liveFlag <|
    [.localGet objectParam,
      .i32Load .uint32 (offset headerKindOffset)] ++
    equalsConst .uint32 ObjectKind.constructor.code ++
    [.ifElse load [.unreachable]]

private def projectionHeapBody (load : List Instruction) : List Instruction :=
  [.localGet objectParam] ++
    equalsConst .tobject 0 ++
    [.ifElse
      [.unreachable]
      ([.localGet objectParam,
        .i32Const .uint32 (UInt32.ofNat (target.heapAlignment - 1)),
        .i32And] ++
        equalsConst .uint32 0 ++
        [.ifElse (liveConstructorProjectionBody load) [.unreachable]])]

private def wordProjection (name : Name) (result : AbiKind) (fieldOffset : UInt32) : Function :=
  {
    name
    params := #[(objectParam, .tobject)]
    results := #[result]
    locals := #[(resultLocal, result)]
    body := projectionHeapBody
      [.localGet objectParam,
        .i32Load result fieldOffset,
        .localSet resultLocal] ++
      [.localGet resultLocal, .ret] }

private def objectProjectionFunction (index : Nat) (result : AbiKind) :
    Except LinkError Function := do
  let some name := readProjectionName? (.objectProj index result) |
    throw (.unsupportedProjection index 0 result)
  let fieldOffset ← checkedProjectionOffset (ConstructorField.slotOffset index)
  return wordProjection name result fieldOffset

private def usizeProjectionFunction (index : Nat) :
    Except LinkError Function := do
  let some name := readProjectionName? (.usizeProj index) |
    throw (.unsupportedProjection index 0 .usize)
  let fieldOffset ← checkedProjectionOffset (ConstructorField.slotOffset index)
  return wordProjection name .usize fieldOffset

private def scalarProjectionFunction (width byteOffset : Nat)
    (result : AbiKind) :
    Except LinkError Function := do
  let some name := readProjectionName? (.scalarProj width byteOffset result) |
    throw (.unsupportedProjection width byteOffset result)
  let fieldOffset ← checkedProjectionOffset (ConstructorField.scalarOffset width byteOffset)
  let load := match result with
    | .uint8 => [.i32Load8U .uint8 fieldOffset]
    | .uint16 => [.i32Load16U .uint16 fieldOffset]
    | .uint32 => [.i32Load .uint32 fieldOffset]
    | .uint64 => [.i64Load .uint64 fieldOffset]
    | .usize => [.i32Load .usize fieldOffset]
    | .float32 =>
        [.i32Load .uint32 fieldOffset, .f32ReinterpretI32 .float32]
    | .float => [.i64Load .uint64 fieldOffset, .f64ReinterpretI64 .float]
    | _ => []
  return {
    name
    params := #[(objectParam, .tobject)]
    results := #[result]
    locals := #[(resultLocal, result)]
    body := projectionHeapBody
      ([.localGet objectParam] ++ load ++ [.localSet resultLocal]) ++
      [.localGet resultLocal, .ret] }

private def readProjectionFunction (operation : RuntimeOp) :
    Except LinkError Function :=
  match operation.constructorAccess with
  | .read (.object index result) => objectProjectionFunction index result
  | .read (.usize index) => usizeProjectionFunction index
  | .read (.scalar width byteOffset result) =>
      scalarProjectionFunction width byteOffset result
  | .write _ | .other => throw (.unsupportedProjection 0 0 .erased)

private def rewriteRuntimeInstruction (operation : RuntimeOp)
    (name : Name) : Instruction → Instruction
  | .call (.runtime candidate) =>
      if candidate == operation then
        .call (.declaration name)
      else
        .call (.runtime candidate)
  | .block label body =>
      .block label (body.map (rewriteRuntimeInstruction operation name))
  | .loop label body =>
      .loop label (body.map (rewriteRuntimeInstruction operation name))
  | .ifElse thenBody elseBody =>
      .ifElse (thenBody.map (rewriteRuntimeInstruction operation name))
        (elseBody.map (rewriteRuntimeInstruction operation name))
  | instruction => instruction
termination_by instruction => sizeOf instruction

private def rewriteRuntimeFunction (operation : RuntimeOp) (name : Name)
    (function : Function) : Function :=
  { function with
    body := function.body.map (rewriteRuntimeInstruction operation name) }

/--
Internalize one semantic runtime import in an already validated symbolic
module. Runtime imports are rebuilt from the rewritten function bodies
because their presentation names contain ordinals; external declaration
imports retain their original stable names and order.
-/
private def validateInput (validate : Bool) (module : Module) : Except LinkError Unit :=
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => pure ()
    | .error error => throw (.invalidInput error)
  else pure ()

private def validateOutput (validate : Bool) (module : Module) : Except LinkError Module :=
  if validate then
    match Fir.Wasm.validateModule module with
    | .ok () => return module
    | .error error => throw (.invalidOutput error)
  else return module

/-- Replace the optional RC1 declaration import with a local definition. -/
def internalizeGetObjTagNat (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  validateInput validate module
  let imports := module.imports.filter (·.declaration? == some getObjTagNatDeclaration)
  if imports.isEmpty then return module
  unless imports.size == 1 && imports[0]!.signature == getObjTagNatSignature do
    throw (.incompatibleExternal getObjTagNatDeclaration)
  if module.functions.any (·.name == getObjTagNatDeclaration) then
    throw (.reservedDeclaration getObjTagNatDeclaration)
  let memory := module.memory.getD residentMemory
  unless memory == residentMemory do
    throw .incompatibleMemory
  -- Keep the declaration identity so calls and closure targets resolve locally.
  validateOutput validate {
    module with
    imports := module.imports.filter (·.declaration? != some getObjTagNatDeclaration)
    functions := module.functions.push getObjTagNatFunction
    memory := some memory }

private def internalizeOperationUnchecked (operation : RuntimeOp) (name : Name)
    (function : Function) (module : Module) : Except LinkError Module := do
  unless module.runtimeOperations.contains operation do
    throw (.missingOperation name)
  if module.imports.any (·.declaration? == some name) then
    throw (.reservedDeclaration name)
  let memory ←
    match module.memory with
    | none => pure residentMemory
    | some memory =>
        unless memory == residentMemory do
          throw .incompatibleMemory
        pure memory
  let functions := module.functions.map (rewriteRuntimeFunction operation name)
  let functions ←
    match functions.find? (·.name == name) with
    | none => pure (functions.push function)
    | some existing =>
        unless existing == function do
          throw (.reservedDeclaration name)
        pure functions
  let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
  let externalImports := module.imports.filter (·.operation?.isNone)
  let imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
  let result : Module := {
    module with
    imports
    functions
    exports := Fir.Wasm.addUnique module.exports name
    runtimeOperations
    memory := some memory }
  return result

private structure RuntimeBinding where
  operation : RuntimeOp
  name : Name
  function : Function

private def rewriteRuntimeInstructionBatch
    (names : Std.HashMap RuntimeOp Name) : Instruction → Instruction
  | .call (.runtime operation) =>
      match names.get? operation with
      | some name => .call (.declaration name)
      | none => .call (.runtime operation)
  | .block label body =>
      .block label (body.map (rewriteRuntimeInstructionBatch names))
  | .loop label body =>
      .loop label (body.map (rewriteRuntimeInstructionBatch names))
  | .ifElse thenBody elseBody =>
      .ifElse
        (thenBody.map (rewriteRuntimeInstructionBatch names))
        (elseBody.map (rewriteRuntimeInstructionBatch names))
  | instruction => instruction
termination_by instruction => sizeOf instruction

/--
Internalize one complete helper family with a single whole-module rewrite.
Several compiler operations may intentionally share one physical helper; the
binding check accepts that only when their generated functions are identical.
-/
private def internalizeOperationsUnchecked (bindings : Array RuntimeBinding)
    (module : Module) : Except LinkError Module := do
  if bindings.isEmpty then
    return module
  let availableOperations := module.runtimeOperations.foldl
    (init := Std.HashSet.emptyWithCapacity module.runtimeOperations.size)
    fun operations operation => operations.insert operation
  let importedDeclarations := module.imports.foldl
    (init := Std.HashSet.emptyWithCapacity module.imports.size)
    fun declarations import_ =>
      match import_.declaration? with
      | some name => declarations.insert name
      | none => declarations
  for binding in bindings do
    unless availableOperations.contains binding.operation do
      throw (.missingOperation binding.name)
    if importedDeclarations.contains binding.name then
      throw (.reservedDeclaration binding.name)
  let memory ← match module.memory with
    | none => pure residentMemory
    | some memory =>
        unless memory == residentMemory do
          throw .incompatibleMemory
        pure memory
  let names := bindings.foldl
    (init := Std.HashMap.emptyWithCapacity bindings.size)
    fun names binding => names.insert binding.operation binding.name
  let mut functions := module.functions.map fun function =>
    { function with
      body := function.body.map (rewriteRuntimeInstructionBatch names) }
  let mut functionsByName := functions.foldl
    (init := Std.HashMap.emptyWithCapacity (functions.size + bindings.size))
    fun byName function => byName.insert function.name function
  let mut addedFunctions := #[]
  for binding in bindings do
    match functionsByName.get? binding.name with
    | none =>
        functions := functions.push binding.function
        addedFunctions := addedFunctions.push binding.function
        functionsByName := functionsByName.insert binding.name binding.function
    | some existing =>
        unless existing == binding.function do
          throw (.reservedDeclaration binding.name)
  let runtimeOperations := Fir.Wasm.updateRuntimeOps module.runtimeOperations
    (bindings.map (·.operation)) addedFunctions
  let externalImports := module.imports.filter (·.operation?.isNone)
  let mut exports := module.exports
  let mut exportedNames := exports.foldl
    (init := Std.HashSet.emptyWithCapacity (exports.size + bindings.size))
    fun names name => names.insert name
  for binding in bindings do
    unless exportedNames.contains binding.name do
      exports := exports.push binding.name
      exportedNames := exportedNames.insert binding.name
  return {
    module with
    imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports
    functions
    exports
    runtimeOperations
    memory := some memory }

private def internalizeOperation (operation : RuntimeOp) (name : Name)
    (function : Function) (module : Module) (validate : Bool) : Except LinkError Module := do
  validateInput validate module
  validateOutput validate (← internalizeOperationUnchecked operation name function module)

/--
Apply reviewed caller-local rewrites inside the same validated transaction that
installs their resident helper and memory.

The untouched source module is the input-validation boundary. A rewrite may
legitimately introduce memory instructions while the selected resident helper
is also responsible for adding module-owned memory, so the rewritten
intermediate is deliberately not validated in isolation. The completed module
remains the output-validation boundary.
-/
private def internalizeOperationWithCallSiteRewrites
    (rewrites : Array ResidentCallSite.Rewrite) (operation : RuntimeOp)
    (name : Name) (function : Function) (module : Module) (validate : Bool) :
    Except LinkError Module := do
  validateInput validate module
  let functions ←
    ResidentCallSite.rewriteModuleFunctions rewrites module
      |>.mapError LinkError.callSite
  let rewritten : Module := {
    module with
    functions
    runtimeOperations := Fir.Wasm.collectRuntimeOps functions }
  validateOutput validate
    (← internalizeOperationUnchecked operation name function rewritten)

def internalizeGetTag (module : Module) (validate : Bool := true) : Except LinkError Module :=
  internalizeOperationWithCallSiteRewrites callSiteRewrites .getTag getTagName
    getTagFunction module validate

def internalizeIsShared (module : Module) (validate : Bool := true) : Except LinkError Module :=
  internalizeOperation .isShared isSharedName isSharedFunction module validate

private def getTagCallSiteProbeName : Name :=
  `fir_example_getTagCallSite

private def getTagCallSiteProbeFunction : Function := {
  name := getTagCallSiteProbeName
  params := #[(objectParam, .tobject)]
  results := #[.uint64]
  locals := #[]
  body := [
    .localGet objectParam,
    .call (.runtime .getTag),
    .ret] }

/--
Regression for `FIR-BUG-wasm-none-callsite-memory-installation-order`: the
valid source module owns no memory, while the reviewed `getTag` caller rewrite
introduces header loads whose resident transaction must install memory.
-/
private def getTagCallSiteProbeModule : Module := {
  imports := #[Fir.Wasm.runtimeImport 0 .getTag]
  functions := #[getTagCallSiteProbeFunction]
  exports := #[getTagCallSiteProbeName]
  initializers := #[]
  runtimeOperations := #[.getTag]
  memory := none }

#guard getTagCallSiteProbeModule.memory.isNone
#guard Fir.Wasm.validateModule getTagCallSiteProbeModule |>.isOk

#guard match internalizeGetTag getTagCallSiteProbeModule with
  | .ok module =>
      module.imports.isEmpty &&
      !module.runtimeOperations.contains .getTag &&
      module.functions.size == 2 &&
      module.exports.contains getTagName &&
      (module.memory == some residentMemory) &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false

#guard match internalizeGetTag {
    getTagCallSiteProbeModule with
    dataSegments := #[{ offset := 0, bytes := #[0] }] } with
  | .error (.invalidInput (.dataSegmentWithoutMemory 0)) => true
  | _ => false

/--
Internalize every supported object and packed scalar projection through the
typed resident load selected by its ABI result.

The helpers trap on recognized non-heap, misaligned, dead, and non-constructor
inputs. Their generation relies on the W6 related-state precondition for
descriptor bounds and packed-coordinate validity; proving that implication is
separate proof-lane work.
-/
def internalizeReadProjections (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  validateInput validate module
  let operations := module.runtimeOperations.filter supportsReadProjection
  let bindings ← operations.mapM fun operation => do
    let some name := readProjectionName? operation |
      throw (.unsupportedProjection 0 0 .erased)
    let function ← readProjectionFunction operation
    return { operation, name, function : RuntimeBinding }
  let result ← internalizeOperationsUnchecked bindings module
  validateOutput validate result

/-- The exact projection coordinates exercised by compiler-produced `prettyM`. -/
def prettyFormatSourceReadProjections : Array RuntimeOp := #[
  .objectProj 0 .object,
  .objectProj 0 .tobject,
  .objectProj 1 .tobject,
  .objectProj 2 .tobject,
  .scalarProj 0 0 .uint8,
  .scalarProj 1 0 .uint8,
  .scalarProj 1 1 .uint8,
  .scalarProj 2 0 .uint8]

/-- Projection coordinates exercised by the reviewed prettyM and Level-1 closures. -/
def prettyFormatReadProjections : Array RuntimeOp :=
  prettyFormatSourceReadProjections.push (.scalarProj 1 0 .uint64)

/--
Import-free module exposing the reviewed read-projection family independently
of compiler linking.
-/
def prettyFormatReadProjectionModule : Except LinkError Module := do
  let functions ← prettyFormatReadProjections.mapM readProjectionFunction
  return {
    imports := #[]
    functions
    exports := functions.map (·.name)
    initializers := #[]
    runtimeOperations := #[]
    memory := some residentMemory }

private def closureProjectionSuffix? : AbiKind → Option String
  | .object => some "object"
  | .tagged => some "tagged"
  | .tobject => some "tobject"
  | .uint8 => some "uint8"
  | .uint16 => some "uint16"
  | .uint32 => some "uint32"
  | .uint64 => some "uint64"
  | .usize => some "usize"
  | .float32 => some "float32"
  | .float => some "float"
  | _ => none

/--
Private single-threaded state connecting one successful closure matcher to its
immediately following generated capture-projection prefix. The closure address
prevents projections from borrowing an unrelated parent; the remaining count
keeps an exclusive parent allocation alive until its final non-erased capture
has been transferred.
-/
private structure ClosureApplicationGlobals where
  object : Nat
  remaining : Nat

private def closureApplicationGlobalDecls : Array GlobalDecl := #[
  { kind := .tobject, init := .i32 0 },
  { kind := .uint32, init := .i32 0 }]

private def isClosureApplicationOperation : RuntimeOp → Bool
  | .closureProj .. | .closureMatches .. => true
  | _ => false

private def installClosureApplicationGlobals (module : Module) :
    Module × ClosureApplicationGlobals :=
  let base := module.cacheGlobalCount + module.globals.size
  ({ module with globals := module.globals ++ closureApplicationGlobalDecls },
    { object := base, remaining := base + 1 })

private def existingClosureApplicationGlobals (module : Module) :
    Except LinkError ClosureApplicationGlobals := do
  if module.globals.size < closureApplicationGlobalDecls.size then
    throw .missingClosureApplicationGlobals
  let base := module.globals.size - closureApplicationGlobalDecls.size
  unless module.globals.extract base module.globals.size ==
      closureApplicationGlobalDecls do
    throw .missingClosureApplicationGlobals
  let physicalBase := module.cacheGlobalCount + base
  return { object := physicalBase, remaining := physicalBase + 1 }

def closureProjectionCoordinate? : RuntimeOp → Option (Nat × AbiKind)
  | .closureProj _ _ _ index result =>
      if (closureProjectionSuffix? result).isSome then
        some (index, result)
      else
        none
  | _ => none

/--
Resident closure-capture helpers are shared by descriptors with the same
physical slot and result kind. Function/arity/fixed metadata is guaranteed by
the compiler call site and the W6 related-state precondition; the later
correctness theorem recovers those semantic checks.
-/
def closureProjectionName? (operation : RuntimeOp) : Option Name := do
  let (index, result) ← closureProjectionCoordinate? operation
  let suffix ← closureProjectionSuffix? result
  return Name.mkSimple s!"fir_cproj_{index}_{suffix}"

def supportsClosureProjection (operation : RuntimeOp) : Bool :=
  (closureProjectionName? operation).isSome

private def liveClosureBody
    (load : List Instruction) : List Instruction :=
  requireFlag liveFlag <|
    [.localGet objectParam,
      .i32Load .uint32 (offset headerKindOffset)] ++
    equalsConst .uint32 ObjectKind.closure.code ++
    [.ifElse load [.unreachable]]

private def closureHeapBody
    (load : List Instruction) : List Instruction :=
  [.localGet objectParam] ++
    equalsConst .tobject 0 ++
    [.ifElse
      [.unreachable]
      ([.localGet objectParam,
        .i32Const .uint32 (UInt32.ofNat (target.heapAlignment - 1)),
        .i32And] ++
        equalsConst .uint32 0 ++
        [.ifElse (liveClosureBody load) [.unreachable]])]

private def requireActiveClosureApplication
    (globals : ClosureApplicationGlobals) : List Instruction :=
  [.globalGet globals.object .tobject,
    .localGet objectParam,
    .i32Eq,
    .ifElse [] [.unreachable],
    .globalGet globals.remaining .uint32] ++
  equalsConst .uint32 0 ++
  [.ifElse [.unreachable] []]

private def clearClosureApplication
    (globals : ClosureApplicationGlobals) : List Instruction :=
  [.i32Const .tobject 0,
    .globalSet globals.object .tobject,
    .i32Const .uint32 0,
    .globalSet globals.remaining .uint32]

/-- Mark only the closure header dead, preserving its retained allocation and
every capture lane. The application has transferred those lanes to the callee,
so recursively releasing them here would consume the same ownership twice. -/
def canonicalClosureApplicationRelease (recycle : Bool := false) :
    List Instruction := [
  .localGet objectParam,
  .i32Const .uint32 0,
  .i32Add,
  .i32Const .uint32 ObjectKind.freed.code,
  .i32Store .uint32 (offset headerKindOffset),
  .localGet objectParam,
  .i32Const .uint32 0,
  .i32Add,
  .i32Const .uint32 0,
  .i32Store .uint32 (offset headerFlagsOffset),
  .localGet objectParam,
  .i32Const .uint32 0,
  .i32Add,
  .i32Const .uint32 0,
  .i32Store .uint32 (offset headerRefCountOffset),
  .localGet objectParam,
  .i32Const .uint32 0,
  .i32Add,
  .i32Const .uint32 0,
  .i32Store .uint32 (offset headerAux0Offset),
  .localGet objectParam,
  .i32Const .uint32 0,
  .i32Add,
  .i32Const .uint32 0,
  .i32Store .uint32 (offset headerAux1Offset),
  .localGet objectParam,
  .i32Const .uint32 0,
  .i32Add,
  .i32Const .uint32 0,
  .i32Store .uint32 (offset headerAux2Offset),
  .localGet objectParam,
  .i32Const .uint32 0,
  .i32Add,
  .i32Const .uint32 0,
  .i32Store .uint32 (offset headerAux3Offset)] ++
  if recycle then [
    .localGet objectParam,
    .i64ExtendI32U .uint64,
    .i32WrapI64 .uint32,
    .call (.declaration releasedBlockRecyclerName)]
  else []

private def finishClosureProjection
    (globals : ClosureApplicationGlobals) (recycle : Bool := false) :
    List Instruction :=
  [.globalGet globals.remaining .uint32,
    .i32Const .uint32 1,
    .i32Sub,
    .globalSet globals.remaining .uint32,
    .globalGet globals.remaining .uint32] ++
  equalsConst .uint32 0 ++
  [.ifElse
    (loadFlags ++
      [.i32Const .uint32 persistentFlag, .i32And] ++
      equalsConst .uint32 persistentFlag ++
      [.ifElse
        []
        ([.localGet objectParam,
          .i32Load .uint32 (offset headerRefCountOffset)] ++
          equalsConst .uint32 0 ++
          [.ifElse (canonicalClosureApplicationRelease recycle) []])] ++
      clearClosureApplication globals)
    []]

private def closureProjectionFunction (globals : ClosureApplicationGlobals)
    (applicationOwnership : Bool) (index : Nat) (result : AbiKind)
    (recycle : Bool := false) :
    Except LinkError Function := do
  let probe : RuntimeOp :=
    .closureProj `resident (index + 2) (index + 1) index result
  let some name := closureProjectionName? probe |
    throw (.unsupportedClosureProjection index result)
  let fieldOffset ← checkedProjectionOffset <|
    headerBytes + captureSlotBytes * index
  let applicationPrefix :=
    if applicationOwnership then requireActiveClosureApplication globals else []
  let applicationSuffix :=
    if applicationOwnership then finishClosureProjection globals recycle else []
  return {
    name
    params := #[(objectParam, .tobject)]
    results := #[result]
    locals := #[(resultLocal, result)]
    body := applicationPrefix ++ closureHeapBody
      (([.localGet objectParam] ++
        match result.valueType with
        | .i32 => [.i32Load result fieldOffset]
        | .i64 => [.i64Load result fieldOffset]
        | .f32 => [.i32Load .uint32 fieldOffset, .f32ReinterpretI32 .float32]
        | .f64 => [.i64Load .uint64 fieldOffset, .f64ReinterpretI64 .float]) ++
      [.localSet resultLocal]) ++ applicationSuffix ++
      [.localGet resultLocal, .ret] }

def internalizeClosureProjections (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  validateInput validate module
  let hasApplicationOperations :=
    module.runtimeOperations.any isClosureApplicationOperation
  let (module, globals) :=
    if hasApplicationOperations then installClosureApplicationGlobals module
    else (module, { object := 0, remaining := 1 })
  let recycle := module.functions.any
    (·.name == releasedBlockRecyclerName)
  let operations := module.runtimeOperations.filter supportsClosureProjection
  let bindings ← operations.mapM fun operation => do
    let some name := closureProjectionName? operation |
      throw (.unsupportedClosureProjection 0 .erased)
    let some (index, kind) := closureProjectionCoordinate? operation |
      throw (.unsupportedClosureProjection 0 .erased)
    let function ← closureProjectionFunction globals true index kind recycle
    return { operation, name, function : RuntimeBinding }
  let result ← internalizeOperationsUnchecked bindings module
  validateOutput validate result

/-- Physical closure-capture reads reachable from compiler-produced `prettyM`. -/
def prettyFormatSourceClosureProjectionCoordinates : Array (Nat × AbiKind) := #[
  (0, .object),
  (0, .tobject),
  (0, .uint8),
  (1, .object),
  (1, .tobject),
  (1, .uint8),
  (1, .uint32),
  (2, .object),
  (2, .tobject),
  (3, .object),
  (3, .tobject),
  (4, .object)]

/--
Physical closure-capture reads reachable from the reviewed prettyM and
Level-1 entries. The standalone module below isolates layout and typed-load
behavior; linked source artifacts additionally enable the matcher/projection
ownership protocol.
-/
def prettyFormatClosureProjectionCoordinates : Array (Nat × AbiKind) :=
  #[(0, .object),
    (0, .tagged),
    (0, .tobject),
    (0, .uint8),
    (1, .object),
    (1, .tobject),
    (1, .uint8),
    (1, .uint32),
    (2, .object),
    (2, .tobject),
    (3, .object),
    (3, .tobject),
    (4, .object),
    (5, .float32),
    (6, .float),
    (7, .uint16),
    (8, .uint64),
    (9, .usize)]

def prettyFormatClosureProjectionModule : Except LinkError Module := do
  let globals : ClosureApplicationGlobals := { object := 0, remaining := 1 }
  let functions ← prettyFormatClosureProjectionCoordinates.mapM fun coordinate =>
    closureProjectionFunction globals false coordinate.1 coordinate.2
  return {
    imports := #[]
    functions
    exports := functions.map (·.name)
    initializers := #[]
    runtimeOperations := #[]
    memory := some residentMemory }

def closureMatchCoordinate? (dispatch : Array Name) : RuntimeOp →
    Option (Nat × Nat × Nat)
  | .closureMatches function arity fixed =>
      (dispatch.findIdx? (· == function)).map fun targetId =>
        (targetId, arity, fixed)
  | _ => none

def closureMatchName? (dispatch : Array Name) (operation : RuntimeOp) : Option Name :=
  (closureMatchCoordinate? dispatch operation).map fun coordinate =>
    Name.mkSimple s!"fir_cmatch_{coordinate.1}_{coordinate.2.1}_{coordinate.2.2}"

def isClosureMatch : RuntimeOp → Bool
  | .closureMatches .. => true
  | _ => false

private def checkedClosureWord (value : Nat) : Except LinkError UInt32 :=
  if value < UInt32.size then
    pure (UInt32.ofNat value)
  else
    throw (.closureMetadataOverflow value)

private def projectedCaptureCount (descriptor : Array AbiKind) : Nat :=
  descriptor.foldl (init := 0) fun count kind =>
    if kind == .erased then count else count + 1

private def retainClosureCapture (index : Nat) : List Instruction :=
  let fieldOffset := offset <| headerBytes + captureSlotBytes * index
  [.localGet objectParam,
    .i32Load .tobject fieldOffset] ++
  equalsConst .tobject 0 ++
  [.ifElse
    []
    [.localGet objectParam,
      .i32Load .tobject fieldOffset,
      .call (.runtime (.inc 1 true))]]

/-- Match the owned words read by `readClosureOwnedReferences`. An erased
slot still has a physical word. The per-slot sequence guards the zero sentinel
and the projection count continues to exclude erased arguments. -/
private def retainClosureCaptures (descriptor : Array AbiKind) :
    List Instruction :=
  descriptor.toList.zipIdx.flatMap fun (kind, index) =>
    if kind.isObjectField then retainClosureCapture index else []

private def beginClosureApplication
    (globals : ClosureApplicationGlobals) (descriptor : Array AbiKind)
    (recycle : Bool := false) :
    Except LinkError (List Instruction) := do
  let projectionCount ← checkedClosureWord (projectedCaptureCount descriptor)
  let clearIfComplete :=
    if projectionCount == 0 then clearClosureApplication globals else []
  let exclusiveBody :=
    if projectionCount == 0 then
      canonicalClosureApplicationRelease recycle ++ clearClosureApplication globals
    else
      [.localGet objectParam,
        .i32Const .uint32 0,
        .i32Add,
        .i32Const .uint32 0,
        .i32Store .uint32 (offset headerRefCountOffset)]
  let sharedBody :=
    [.i32Const .uint32 stickyRefCountThresholdU32,
      .localGet closureRefCountLocal,
      .i32LtU,
      .ifElse
        []
        [.localGet objectParam,
          .i32Const .uint32 0,
          .i32Add,
          .localGet closureRefCountLocal,
          .i32Const .uint32 1,
          .i32Sub,
          .i32Store .uint32 (offset headerRefCountOffset)]] ++
    retainClosureCaptures descriptor ++ clearIfComplete
  let ordinaryBody :=
    [.localGet objectParam,
      .i32Load .uint32 (offset headerRefCountOffset),
      .localSet closureRefCountLocal,
      .localGet closureRefCountLocal] ++
    equalsConst .uint32 0 ++
    [.ifElse
      [.unreachable]
      ([.localGet closureRefCountLocal] ++
        equalsConst .uint32 1 ++
        [.ifElse exclusiveBody sharedBody])]
  return (
    [.globalGet globals.object .tobject] ++
    equalsConst .tobject 0 ++
    [.ifElse [] [.unreachable],
      .localGet objectParam,
      .globalSet globals.object .tobject,
      .i32Const .uint32 projectionCount,
      .globalSet globals.remaining .uint32] ++
    loadFlags ++
    [.i32Const .uint32 persistentFlag, .i32And] ++
    equalsConst .uint32 persistentFlag ++
    [.ifElse clearIfComplete ordinaryBody])

private def closureDescriptorApplicationBody
    (descriptors : Array (Array AbiKind))
    (globals : ClosureApplicationGlobals) (index : Nat)
    (recycle : Bool := false) :
    Except LinkError (List Instruction) := do
  if h : index < descriptors.size then
    let descriptor := descriptors[index]
    let descriptorId ← checkedClosureWord index
    let fixed ← checkedClosureWord descriptor.size
    let body ← beginClosureApplication globals descriptor recycle
    let rest ← closureDescriptorApplicationBody descriptors globals
      (index + 1) recycle
    return (
      [.localGet objectParam,
        .i32Load .uint32 (offset headerAux3Offset)] ++
      equalsConst .uint32 descriptorId ++
      [.ifElse
        ([.localGet objectParam,
          .i32Load .uint32 (offset headerAux2Offset)] ++
          equalsConst .uint32 fixed ++
          [.ifElse body [.unreachable]])
        rest])
  else
    return [.unreachable]

private def takeClosureApplicationName : Name := `fir_take_closure_application

private def takeClosureApplicationFunction
    (descriptors : Array (Array AbiKind))
    (globals : ClosureApplicationGlobals) (recycle : Bool := false) :
    Except LinkError Function := do
  let descriptorBody ← closureDescriptorApplicationBody descriptors globals 0 recycle
  return {
    name := takeClosureApplicationName
    params := #[(objectParam, .tobject)]
    results := #[]
    locals := #[(closureRefCountLocal, .uint32)]
    body := closureHeapBody descriptorBody ++ [.ret] }

private def closureMatchFunction (dispatch : Array Name)
    (applicationOwnership : Bool) (operation : RuntimeOp) :
    Except LinkError Function := do
  let some (targetId, arity, fixed) := closureMatchCoordinate? dispatch operation |
    match operation.closureTarget? with
    | some function => throw (.missingClosureTarget function)
    | none => throw .unsupportedClosureMatch
  let some name := closureMatchName? dispatch operation |
    throw .unsupportedClosureMatch
  let targetId ← checkedClosureWord targetId
  let arity ← checkedClosureWord arity
  let fixed ← checkedClosureWord fixed
  let compareMetadata :=
    [.localGet objectParam,
      .i32Load .uint32 (offset headerAux0Offset)] ++
    equalsConst .uint32 targetId ++
    [.localGet objectParam,
      .i32Load .uint32 (offset headerAux1Offset)] ++
    equalsConst .uint32 arity ++
    [.i32And,
      .localGet objectParam,
      .i32Load .uint32 (offset headerAux2Offset)] ++
    equalsConst .uint32 fixed ++
    [.i32And,
      .localSet resultLocal]
  let applicationBody :=
    if applicationOwnership then
      [.localGet resultLocal,
        .ifElse
          [.localGet objectParam,
            .call (.declaration takeClosureApplicationName)]
          []]
    else
      []
  return {
    name
    params := #[(objectParam, .tobject)]
    results := #[.uint32]
    locals := #[(resultLocal, .uint32)]
    body := closureHeapBody compareMetadata ++ applicationBody ++
      [.localGet resultLocal, .ret] }

/--
Internalize exact closure identity tests against the stable module dispatch
table. Each helper checks target ID, total arity, and fixed-capture count in
linear memory; recognized non-closure inputs trap.

The W6 related-state precondition remains responsible for target-table and
capture-descriptor validity. The separate proof theorem must establish that
these physical header comparisons implement semantic `closureMatches`.
-/
def internalizeClosureMatches (module : Module) (validate : Bool := true) :
    Except LinkError Module := do
  validateInput validate module
  let operations := module.runtimeOperations.filter isClosureMatch
  if operations.isEmpty then
    return module
  let globals ← existingClosureApplicationGlobals module
  let recycle := module.functions.any
    (·.name == releasedBlockRecyclerName)
  if module.imports.any (·.declaration? == some takeClosureApplicationName) ||
      module.functions.any (·.name == takeClosureApplicationName) ||
      module.exports.contains takeClosureApplicationName then
    throw (.reservedDeclaration takeClosureApplicationName)
  let applicationFunction ←
    takeClosureApplicationFunction module.closureDescriptors globals recycle
  -- The take helper precedes the match bindings and can itself call the
  -- checked increment. Include those calls in the input to the binding pass,
  -- which derives the import slots from the resulting operation list.
  let module := { module with
    functions := module.functions.push applicationFunction
    runtimeOperations := collectRuntimeOpsFrom module.runtimeOperations #[applicationFunction] }
  let bindings ← operations.mapM fun operation => do
    let some name := closureMatchName? module.closureDispatch operation |
      match operation.closureTarget? with
      | some function => throw (.missingClosureTarget function)
      | none => throw .unsupportedClosureMatch
    let function ← closureMatchFunction module.closureDispatch true operation
    return { operation, name, function : RuntimeBinding }
  let result ← internalizeOperationsUnchecked bindings module
  validateOutput validate result

def closureMatchExampleDispatch : Array Name := #[`callee, `other]

def closureMatchExampleOperations : Array RuntimeOp := #[
  .closureMatches `callee 2 1,
  .closureMatches `other 2 1,
  .closureMatches `callee 3 1,
  .closureMatches `callee 2 0]

/-- Standalone physical-discriminator fixture. Linked source artifacts enable
application ownership after a successful discriminator and test that protocol
through their complete execution smoke. -/
def closureMatchExampleModule : Except LinkError Module := do
  let functions ← closureMatchExampleOperations.mapM
    (closureMatchFunction closureMatchExampleDispatch false)
  return {
    imports := #[]
    functions
    exports := functions.map (·.name)
    initializers := #[]
    runtimeOperations := #[]
    closureDispatch := closureMatchExampleDispatch
    memory := some residentMemory }

def getTagManifest : Json :=
  Json.mkObj [
    ("entry", getTagName.toString),
    ("params", Json.arr #["tobject"]),
    ("result", "uint64"),
    ("memory", "memory"),
    ("imports", Json.arr #[]),
    ("status", "generation-only; W6 contract proof pending")]

def isSharedManifest : Json :=
  Json.mkObj [
    ("entry", isSharedName.toString),
    ("params", Json.arr #["tobject"]),
    ("result", "uint8"),
    ("memory", "memory"),
    ("imports", Json.arr #[]),
    ("status", "generation-only; W6 contract proof pending")]

private def readProjectionEntryJson (operation : RuntimeOp) : Json :=
  match operation with
  | .objectProj index result =>
      Json.mkObj [
        ("entry", (readProjectionName? operation).getD .anonymous |>.toString),
        ("kind", "objectProj"),
        ("index", index),
        ("result", (objectProjectionSuffix? result).getD "unsupported")]
  | .scalarProj width byteOffset result =>
      Json.mkObj [
        ("entry", (readProjectionName? operation).getD .anonymous |>.toString),
        ("kind", "scalarProj"),
        ("width", width),
        ("offset", byteOffset),
        ("result", (scalarProjectionSuffix? result).getD "unsupported" |>
          fun suffix => match suffix with
            | "u8" => "uint8"
            | "u16" => "uint16"
            | "u32" => "uint32"
            | "u64" => "uint64"
            | "f32" => "float32"
            | "f64" => "float"
            | other => other)]
  | _ => Json.mkObj [("kind", "unsupported")]

def prettyFormatReadProjectionManifest : Json :=
  Json.mkObj [
    ("entries", Json.arr <| prettyFormatReadProjections.map readProjectionEntryJson),
    ("memory", "memory"),
    ("imports", Json.arr #[]),
    ("status", "generation-only; W6 contract proofs pending")]

private def closureProjectionEntryJson (coordinate : Nat × AbiKind) : Json :=
  let operation : RuntimeOp :=
    .closureProj `resident (coordinate.1 + 2) (coordinate.1 + 1)
      coordinate.1 coordinate.2
  Json.mkObj [
    ("entry", (closureProjectionName? operation).getD .anonymous |>.toString),
    ("index", coordinate.1),
    ("result", (closureProjectionSuffix? coordinate.2).getD "unsupported")]

def prettyFormatClosureProjectionManifest : Json :=
  Json.mkObj [
    ("entries", Json.arr <|
      prettyFormatClosureProjectionCoordinates.map closureProjectionEntryJson),
    ("memory", "memory"),
    ("imports", Json.arr #[]),
    ("status", "generation-only; W6 contract proofs pending")]

private def closureMatchEntryJson (dispatch : Array Name)
    (operation : RuntimeOp) : Json :=
  match operation with
  | .closureMatches function arity fixed =>
      Json.mkObj [
        ("entry", (closureMatchName? dispatch operation).getD .anonymous |>.toString),
        ("function", function.toString),
        ("targetId", (dispatch.findIdx? (· == function)).getD 0),
        ("arity", arity),
        ("fixed", fixed)]
  | _ => Json.mkObj [("kind", "unsupported")]

def closureMatchExampleManifest : Json :=
  Json.mkObj [
    ("entries", Json.arr <| closureMatchExampleOperations.map
      (closureMatchEntryJson closureMatchExampleDispatch)),
    ("closureDispatch", Json.arr <| closureMatchExampleDispatch.map fun name =>
      (name.toString : Json)),
    ("memory", "memory"),
    ("imports", Json.arr #[]),
    ("status", "generation-only; W6 contract proofs pending")]

#guard getTagModule.imports.isEmpty
#guard getTagModule.memory.any fun memory =>
  memory.pagesMin == 1 && memory.exportName == some "memory"
#guard Fir.Wasm.validateModule getTagModule |>.isOk
#guard Fir.Wasm.Emit.encode getTagModule |>.isOk
#guard isSharedModule.imports.isEmpty
#guard isSharedModule.memory.any fun memory =>
  memory.pagesMin == 1 && memory.exportName == some "memory"
#guard Fir.Wasm.validateModule isSharedModule |>.isOk
#guard Fir.Wasm.Emit.encode isSharedModule |>.isOk
#guard match prettyFormatReadProjectionModule with
  | .ok module =>
      module.imports.isEmpty &&
      module.functions.size == prettyFormatReadProjections.size &&
      module.exports.size == prettyFormatReadProjections.size &&
      (module.memory.any fun memory =>
        memory.pagesMin == 1 && memory.exportName == some "memory") &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false
#guard match prettyFormatClosureProjectionModule with
  | .ok module =>
      module.imports.isEmpty &&
      module.functions.size == prettyFormatClosureProjectionCoordinates.size &&
      module.exports.size == prettyFormatClosureProjectionCoordinates.size &&
      (module.memory.any fun memory =>
        memory.pagesMin == 1 && memory.exportName == some "memory") &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false
#guard match closureMatchExampleModule with
  | .ok module =>
      module.imports.isEmpty &&
      module.functions.size == closureMatchExampleOperations.size &&
      module.exports.size == closureMatchExampleOperations.size &&
      module.closureDispatch == closureMatchExampleDispatch &&
      (module.memory.any fun memory =>
        memory.pagesMin == 1 && memory.exportName == some "memory") &&
      (Fir.Wasm.validateModule module |>.isOk) &&
      (Fir.Wasm.Emit.encode module |>.isOk)
  | .error _ => false

end Fir.Wasm.Emit.ResidentRuntime
