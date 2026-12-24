import Fir.Wasm.Emit.ResidentLinker

namespace Fir.Wasm.Emit.ResidentPanicReport

open Fir.Wasm
open Fir.Wasm.Concrete
open Lean

/-!
# Panic report range

An optional range of exported memory in which a module with no imports records
panic messages for its host. The range starts with two little-endian 32-bit
words, both initially zero: the number of committed payload bytes and an
overflow flag. The payload is a sequence of records in append order, each a
little-endian 32-bit byte count followed by that many message bytes.

The first message that does not fit sets the overflow flag. That message and
every later one are skipped until reset, so the payload is always a complete
prefix of the messages reported since the last reset.

Enabling reports takes three steps around the ordinary linker, which stays
unaware of them:

* `installFunctions` adds append and reset to the module before linking. It
  also replaces a `panicCore` import by a function that reports and returns
  the default, so the linker's trapping fallback has nothing left to install;
* `installBounds` replaces the linked silent array operations by the same
  bodies with a report call in the out-of-bounds arm;
* `reserveRange` runs last. It sizes the initial memory and makes the end of
  the range a permanent lower bound on the heap frontier. The linker itself
  requires one-page `ResidentRuntime.residentMemory`, hence the memory cannot
  be enlarged earlier.

`link` performs the whole sequence. All steps are driven by one `Descriptor`.
Its JSON form configures the host reader,
`integration/talos/artifact/panic-report-reader.mjs`.
-/

/-- Version of the header, record format and overflow rule described above. -/
def version : String := "fir.panic-report/v1"

def memoryExport : String := "memory"
def appendName : Name := `fir_panic_report_append
def appendBoundsName : Name := `fir_panic_report_append_bounds
def resetName : Name := `fir_panic_report_reset

def usedOffset : Nat := 0
def overflowOffset : Nat := 4
def reportHeaderBytes : Nat := 8
def recordHeaderBytes : Nat := 4

structure Config where
  /-- Low memory reserved by linked providers, for example 65,536 bytes for the
  C math provider in `integration/wasm-runtime`. -/
  reservedPrefix : Nat := 0
  /-- Payload bytes, including four for each record's byte count. Rounded up to
  the heap alignment. -/
  capacity : Nat
  deriving Repr

/-- An aligned byte range `[start, start + byteLength)`, header included. -/
structure Descriptor where
  start : Nat
  byteLength : Nat
  deriving BEq, Repr

def Descriptor.finish (descriptor : Descriptor) : Nat :=
  descriptor.start + descriptor.byteLength

def Descriptor.capacity (descriptor : Descriptor) : Nat :=
  descriptor.byteLength - reportHeaderBytes

def Descriptor.toJson (descriptor : Descriptor) : Json := Json.mkObj [
  ("version", version),
  ("memoryExport", memoryExport),
  ("start", descriptor.start),
  ("byteLength", descriptor.byteLength),
  ("resetExport", resetName.toString)]

inductive Error where
  | invalidInput (error : SymbolicError)
  | rangeTooLarge (finish : Nat)
  | reservedDeclaration (name : Name)
  | incompatibleMemory
  | dataSegmentOverlap (index : Nat)
  | missingFunctions
  | unrecognizedAllocator
  | pendingCacheSets
  | incompatiblePanic
  | trappingPanic
  | silentBounds (name : Name)
  | linker (error : Source.CompileError)
  | invalidOutput (error : SymbolicError)
  deriving Repr

private def u32 (value : Nat) : UInt32 := UInt32.ofNat value

private def alignUp (value : Nat) : Nat :=
  (value + target.heapAlignment - 1) / target.heapAlignment * target.heapAlignment

private def pageBytes : Nat := 65536

private def segmentEnd (segment : DataSegment) : Nat :=
  segment.offset.toNat + segment.bytes.size

/--
Place the range after the provider prefix, every static data segment and the
allocator's free-list table, which ends at `heapBase`. The arithmetic is exact;
the only possible failure is a range that wasm32 addresses cannot represent.
-/
def place (config : Config) (dataSegments : Array DataSegment) :
    Except Error Descriptor := do
  let low := dataSegments.foldl (fun low segment => max low (segmentEnd segment))
    (max heapBase config.reservedPrefix)
  let descriptor : Descriptor := {
    start := alignUp low
    byteLength := alignUp (reportHeaderBytes + config.capacity) }
  unless descriptor.finish < UInt32.size do
    throw (.rangeTooLarge descriptor.finish)
  return descriptor

private def messageParam : FVarId := ⟨`message⟩
private def usedLocal : FVarId := ⟨`used⟩
private def remainingLocal : FVarId := ⟨`remaining⟩
private def lengthLocal : FVarId := ⟨`length⟩
private def recordLocal : FVarId := ⟨`record⟩
private def indexLocal : FVarId := ⟨`index⟩
private def copyLoop : FVarId := ⟨`copyLoop⟩

private def requireField (offset : Nat) (expected : UInt32) : List Instruction := [
  .localGet messageParam,
  .i32Load .uint32 (u32 offset),
  .i32Const .uint32 expected,
  .i32Ne,
  .ifElse [.unreachable] []]

private def appendLocals : Array (FVarId × AbiKind) := #[
  (usedLocal, .uint32), (remainingLocal, .uint32), (recordLocal, .uint32)]

/--
Write one record of `length` bytes and return, or set the overflow flag and
return. `copy` stores the bytes at `recordLocal + recordHeaderBytes`. Room is
checked by subtraction before any write, and the used count is stored last, so
a trap at any point leaves the records committed earlier readable.
-/
private def appendRecord (descriptor : Descriptor) (length : Instruction)
    (copy : List Instruction) : List Instruction := [
    header,
    .i32Load .uint32 (u32 overflowOffset),
    .ifElse [.ret] [],
    header,
    .i32Load .uint32 (u32 usedOffset),
    .localSet usedLocal,
    .i32Const .uint32 (u32 descriptor.capacity),
    .localGet usedLocal,
    .i32Sub,
    .localSet remainingLocal] ++
  overflowWhen [
    .localGet remainingLocal,
    .i32Const .uint32 (u32 recordHeaderBytes),
    .i32LtU] ++
  overflowWhen [
    .localGet remainingLocal,
    .i32Const .uint32 (u32 recordHeaderBytes),
    .i32Sub,
    length,
    .i32LtU] ++ [
    .localGet usedLocal,
    .i32Const .uint32 (u32 (descriptor.start + reportHeaderBytes)),
    .i32Add,
    .localSet recordLocal] ++ copy ++ [
    .localGet recordLocal,
    length,
    .i32Store .uint32 0,
    header,
    .localGet usedLocal,
    .i32Const .uint32 (u32 recordHeaderBytes),
    .i32Add,
    length,
    .i32Add,
    .i32Store .uint32 (u32 usedOffset),
    .ret]
where
  header : Instruction := .i32Const .uint32 (u32 descriptor.start)
  overflowWhen (condition : List Instruction) : List Instruction :=
    condition ++ [.ifElse [
      header,
      .i32Const .uint32 1,
      .i32Store .uint32 (u32 overflowOffset),
      .ret] []]

/--
Record the bytes of one live String object. The caller keeps ownership and
releases the message afterwards. The String layout has no final NUL; interior
zero bytes are copied.
-/
def appendFunction (descriptor : Descriptor) : Function := {
  name := appendName
  params := #[(messageParam, .object)]
  results := #[]
  locals := appendLocals ++ #[(lengthLocal, .uint32), (indexLocal, .uint32)]
  body :=
    requireField headerKindOffset ObjectKind.string.code ++
    requireField headerAux0Offset stringUtf8Marker ++ [
      .localGet messageParam,
      .i32Load .uint32 (u32 headerAux1Offset),
      .localSet lengthLocal] ++
    appendRecord descriptor (.localGet lengthLocal) [
      .i32Const .uint32 0,
      .localSet indexLocal,
      .loop copyLoop [
        .localGet indexLocal,
        .localGet lengthLocal,
        .i32LtU,
        .ifElse [
          .localGet recordLocal,
          .localGet indexLocal,
          .i32Add,
          .localGet messageParam,
          .localGet indexLocal,
          .i32Add,
          .i32Load8U .uint32 (u32 headerBytes),
          .i32Store8 .uint32 (u32 recordHeaderBytes),
          .localGet indexLocal,
          .i32Const .uint32 1,
          .i32Add,
          .localSet indexLocal,
          .br copyLoop] []]] }

/-- What Lean's runtime reports when `a[i]!` or `a.set! i v` is out of bounds. -/
def boundsMessage : String := "Error: index out of bounds"

/-- Store constant bytes after a record's byte count, eight at a time. -/
private def storeConstant (offset : Nat) : List UInt8 → List Instruction
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      let word := [b7, b6, b5, b4, b3, b2, b1, b0].foldl
        (fun (word : UInt64) byte => word <<< 8 ||| byte.toUInt64) 0
      [.localGet recordLocal, .i64Const .uint64 word,
        .i64Store .uint64 (u32 offset)] ++ storeConstant (offset + 8) rest
  | byte :: rest =>
      [.localGet recordLocal, .i32Const .uint32 byte.toUInt32,
        .i32Store8 .uint32 (u32 offset)] ++ storeConstant (offset + 1) rest
  | [] => []

/-- Record `boundsMessage` without a String object. -/
def appendBoundsFunction (descriptor : Descriptor) : Function :=
  let bytes := boundsMessage.toUTF8.toList
  { name := appendBoundsName
    params := #[]
    results := #[]
    locals := appendLocals
    body := appendRecord descriptor (.i32Const .uint32 (u32 bytes.length))
      (storeConstant recordHeaderBytes bytes) }

/-- Discard every record and clear the overflow flag. -/
def resetFunction (descriptor : Descriptor) : Function := {
  name := resetName
  params := #[]
  results := #[]
  locals := #[]
  body := [
    .i32Const .uint32 (u32 descriptor.start),
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 usedOffset),
    .i32Const .uint32 (u32 descriptor.start),
    .i32Const .uint32 0,
    .i32Store .uint32 (u32 overflowOffset),
    .ret] }

private def panicDefaultParam : FVarId := ⟨`panicDefault⟩
private def panicMessageParam : FVarId := ⟨`panicMessage⟩

/--
The reporting `panicCore ◾ default msg`, in the order of Lean's
`lean_panic_fn_borrowed`: retain the borrowed default, record the message,
release it, return the default. Retaining first keeps the default live even if
it is the message object. The ordinary linker closes the two reference-count
operations. The function keeps the source name, so calls need no rewriting.
-/
def panicFunction : Function := {
  name := `panicCore
  params := #[
    (⟨`panicErased⟩, .erased),
    (panicDefaultParam, .tobject),
    (panicMessageParam, .object)]
  results := #[.tobject]
  locals := #[]
  body := [
    .localGet panicDefaultParam,
    .call (.runtime (.inc 1 true)),
    .localGet panicMessageParam,
    .call (.declaration appendName),
    .localGet panicMessageParam,
    .call (.runtime (.dec 1 false none)),
    .localGet panicDefaultParam,
    .ret] }

/-- Replace a `panicCore` import, if there is one, by the reporting function. -/
private def installPanic (module : Module) : Except Error Module := do
  let some import_ := module.imports.find? (·.declaration? == some panicFunction.name)
    | return module
  unless import_.signature == {
      params := panicFunction.params.map (·.2), results := panicFunction.results } do
    throw .incompatiblePanic
  let functions := module.functions.push panicFunction
  let runtimeOperations := Fir.Wasm.collectRuntimeOps functions
  let externalImports := module.imports.filter fun import_ =>
    import_.operation?.isNone && import_.declaration? != some panicFunction.name
  return {
    module with
    functions
    runtimeOperations
    imports := runtimeOperations.mapIdx Fir.Wasm.runtimeImport ++ externalImports }

private def validateInput (module : Module) : Except Error Unit :=
  (Fir.Wasm.validateModule module).mapError .invalidInput

private def validateOutput (module : Module) : Except Error Module :=
  (Fir.Wasm.validateModule module).mapError .invalidOutput |>.map fun _ => module

private theorem throw_eq_error {α : Type} (error : Error) :
    (throw error : Except Error α) = .error error := rfl

/--
Choose the range, add the append and reset functions and make `panicCore`
report. Only reset becomes an export; a linker policy with explicit public
exports must list `resetName`.
-/
def installFunctions (config : Config) (module : Module) :
    Except Error (Module × Descriptor) := do
  validateInput module
  unless module.memory.all (· == ResidentRuntime.residentMemory) do
    throw .incompatibleMemory
  for name in [appendName, appendBoundsName, resetName] do
    if module.imports.any (·.declaration? == some name) ||
        module.functions.any (·.name == name) then
      throw (.reservedDeclaration name)
  let descriptor ← place config module.dataSegments
  let module ← installPanic module
  let result ← validateOutput {
    module with
    functions := module.functions ++
      #[appendFunction descriptor, resetFunction descriptor]
    exports := module.exports.push resetName
    memory := some ResidentRuntime.residentMemory }
  return (result, descriptor)

/--
Make the linked array operations report a failed bounds check. Their bodies
come from the same definition as the silent ones and differ only by the call.
The function that records the message is added last, so every other function
keeps its index.
-/
def installBounds (descriptor : Descriptor) (module : Module) : Module :=
  let forms := ResidentArray.boundsFunctions.zip
    (ResidentArray.boundsFunctions (some appendBoundsName))
  let functions := module.functions.map fun function =>
    match forms.find? (·.1 == function) with
    | some (_, reporting) => reporting
    | none => function
  if functions == module.functions then module
  else { module with functions := functions.push (appendBoundsFunction descriptor) }

/-- Installing panic-report bounds does not change function imports. -/
theorem installBounds_preservesImports (descriptor : Descriptor) (module : Module) :
    (installBounds descriptor module).imports = module.imports := by
  unfold installBounds
  dsimp only [installBounds]
  split <;> rfl

/-- The allocator globals that bound the heap from below. -/
private structure AllocatorGlobals where
  frontier : Nat
  persistentFloor : Option Nat

/--
Recognize the linked allocator by its exact function bodies. Pruning may have
removed any function other than allocation; an unknown rewind is an error,
because its lower bound would be unknown too.
-/
private def allocatorGlobals? (module : Module) : Option AllocatorGlobals := do
  let body? (name : Name) := module.functions.find? (·.name == name) |>.map (·.body)
  let indices := (List.range module.globals.size).map (module.cacheGlobalKinds.size + ·)
  let allocate ← body? ResidentAllocator.allocateName
  let frontier ← indices.find? fun index =>
    (ResidentAllocator.allocateFunction index).body == allocate
  let sameBody (function : Function) := (body? function.name).all (· == function.body)
  guard <| sameBody (ResidentAllocator.frontierFunction frontier)
  guard <| sameBody (ResidentAllocator.setFrontierFunction frontier)
  if sameBody (ResidentAllocator.rewindFunction frontier) then
    return { frontier, persistentFloor := none }
  let floor ← indices.find? fun index =>
    sameBody (ResidentAllocator.cacheAwareRewindFunction frontier index)
  return { frontier, persistentFloor := some floor }

private def heapStartGlobal : GlobalDecl :=
  { kind := .uint32, init := .i32 (u32 heapBase) }

/-- The plain rewind, trapping on any address below the end of the range. -/
private def boundedRewind (descriptor : Descriptor) (function : Function) : Function :=
  match function.params[0]? with
  | some (address, _) => {
      function with
      body := [
        .localGet address,
        .i32Const .uint32 (u32 descriptor.finish),
        .i32LtU,
        .ifElse [.unreachable] []] ++ function.body }
  | none => function

/--
Reserve the range in a fully linked module. The frontier starts at the end of
the range, before any initializer or host allocation can run. Allocation and
`fir_heap_set_frontier` never lower it. Plain rewind rejects a lower address.
Cache-aware rewind clamps to its persistent-floor global, which starts at the
same address and only grows. The cache step must already have run, since it
replaces the rewind function. A module that still contains the trapping
`panicCore` or a silent array operation is rejected.
-/
def reserveRange (descriptor : Descriptor) (module : Module) :
    Except Error Module := do
  validateInput module
  if module.runtimeOperations.any (fun operation => operation matches .cacheSet ..) then
    throw .pendingCacheSets
  unless module.memory == some ResidentRuntime.residentMemory do
    throw .incompatibleMemory
  for (segment, index) in module.dataSegments.toList.zipIdx do
    unless segmentEnd segment ≤ descriptor.start do
      throw (.dataSegmentOverlap index)
  let expected := #[appendFunction descriptor, appendBoundsFunction descriptor,
    resetFunction descriptor]
  unless module.exports.contains resetName && expected.all fun function =>
      module.functions.all fun candidate =>
        candidate.name != function.name || candidate == function do
    throw .missingFunctions
  if ResidentFallback.helperNames.any fun name =>
      module.functions.any (·.name == name) then
    throw .trappingPanic
  let reporting := ResidentArray.boundsFunctions (some appendBoundsName)
  for function in module.functions do
    if reporting.any (·.name == function.name) && !reporting.contains function then
      throw (.silentBounds function.name)
  let some globals := allocatorGlobals? module | throw .unrecognizedAllocator
  let mut declarations := module.globals
  for index in [globals.frontier] ++ globals.persistentFloor.toList do
    let position := index - module.cacheGlobalKinds.size
    unless declarations[position]? == some heapStartGlobal do
      throw .unrecognizedAllocator
    declarations := declarations.set! position
      { heapStartGlobal with init := .i32 (u32 descriptor.finish) }
  let pagesMin := (descriptor.finish + pageBytes - 1) / pageBytes
  validateOutput {
    module with
    functions := module.functions.map fun function =>
      if function.name == ResidentAllocator.rewindName &&
          globals.persistentFloor.isNone then
        boundedRewind descriptor function
      else function
    globals := declarations
    memory := some { ResidentRuntime.residentMemory with pagesMin := u32 pagesMin } }

private theorem validateOutput_preservesImports (module final : Module)
    (success : validateOutput module = .ok final) : final.imports = module.imports := by
  cases valid : Fir.Wasm.validateModule module with
  | error error => simp [validateOutput, valid, Except.map, Except.mapError] at success
  | ok _ =>
    simp [validateOutput, valid, Except.map, Except.mapError] at success
    cases success
    rfl

/-- Reserving the resident range changes functions, globals and memory only. -/
theorem reserveRange_preservesImports
    (descriptor : Descriptor) (module final : Module)
    (success : reserveRange descriptor module = .ok final) :
    final.imports = module.imports := by
  unfold reserveRange at success
  simp only [Bind.bind, Except.bind] at success
  repeat' first
    | split at success
    | simp_all [Bind.bind, Except.bind, throw_eq_error]
  all_goals
    simpa using validateOutput_preservesImports _ final success

/-- The final `installBounds` and `reserveRange` stages preserve the import
vector of the already linked module. -/
theorem finalize_preservesImports
    (descriptor : Descriptor) (linked final : Module)
    (success : reserveRange descriptor (installBounds descriptor linked) = .ok final) :
    final.imports = linked.imports := by
  rw [reserveRange_preservesImports descriptor _ final success]
  exact installBounds_preservesImports descriptor linked

/--
Link a module with reports enabled. Omitting this function and calling
`ResidentLinker.linkModule` directly gives the module without reports, where a
panic traps. A policy must use `.fallbacksAvailable`: the strict `.fallbacks`
step requires the `panicCore` import that this function has replaced.
-/
def link (config : Config) (policy : ResidentLinker.Policy) (module : Module) :
    Except Error (Module × Descriptor) := do
  let (module, descriptor) ← installFunctions config module
  let policy := { policy with publicExports := policy.publicExports.map (·.push resetName) }
  let module ← (ResidentLinker.linkModule policy module).mapError .linker
  let module := installBounds descriptor module
  return (← reserveRange descriptor module, descriptor)

/-- The report-linking wrapper preserves imports after its symbolic linker
has produced the final module. Panic installation and helper linking happen
before this boundary; `installBounds` and `reserveRange` preserve its imports. -/
theorem link_preservesLinkedImports
    (config : Config) (policy : ResidentLinker.Policy) (source prepared linked final : Module)
    (descriptor : Descriptor)
    (installed : installFunctions config source = .ok (prepared, descriptor))
    (linkedSuccess : ResidentLinker.linkModule
      { policy with publicExports := policy.publicExports.map (·.push resetName) }
      prepared = .ok linked)
    (success : link config policy source = .ok (final, descriptor)) :
    final.imports = linked.imports := by
  have reserveSuccess : reserveRange descriptor (installBounds descriptor linked) = .ok final := by
    unfold link at success
    simp only [Bind.bind, Except.bind] at success
    rw [installed] at success
    simp only [linkedSuccess, Except.mapError] at success
    change (reserveRange descriptor (installBounds descriptor linked)).map
      (fun result => (result, descriptor)) = .ok (final, descriptor) at success
    cases range : reserveRange descriptor (installBounds descriptor linked) with
    | error error =>
      simp [range, Except.map] at success
    | ok result =>
      have mappedEq : Except.ok (ε := Error) (result, descriptor) =
          Except.ok (ε := Error) (final, descriptor) := by
        simpa [range, Except.map] using success
      have pairEq : (result, descriptor) = (final, descriptor) := by
        exact Except.ok.inj mappedEq
      have resultEq : result = final := congrArg Prod.fst pairEq
      subst final
      rfl
  exact finalize_preservesImports descriptor linked final reserveSuccess

private def segment (offset size : Nat) : DataSegment :=
  { offset := u32 offset, bytes := Array.replicate size 0 }

private def placed (config : Config) (segments : Array DataSegment := #[]) :
    Option (Nat × Nat) :=
  match place config segments with
  | .ok descriptor => some (descriptor.start, descriptor.finish)
  | .error _ => none

#guard storeConstant 4 "012345678".toUTF8.toList == [
  .localGet recordLocal, .i64Const .uint64 0x3736353433323130, .i64Store .uint64 4,
  .localGet recordLocal, .i32Const .uint32 0x38, .i32Store8 .uint32 12]
#guard ResidentRuntime.residentMemory.exportName == some memoryExport
#guard ResidentAllocator.freeListBucketCount * 4 == heapBase
#guard placed { capacity := 0 } == some (1024, 1032)
#guard placed { capacity := 61 } == some (1024, 1096)
#guard placed { reservedPrefix := 65536, capacity := 8 } == some (65536, 65552)
#guard placed { reservedPrefix := 2001, capacity := 0 } == some (2008, 2016)
#guard placed { reservedPrefix := 2001, capacity := 0 } #[segment 3000 5, segment 0 4] ==
  some (3008, 3016)
#guard placed { capacity := 2 ^ 32 - 1024 - 16 } == some (1024, 2 ^ 32 - 8)
#guard placed { capacity := 2 ^ 32 - 1024 - 8 } == none
#guard placed { reservedPrefix := 2 ^ 32, capacity := 0 } == none

private def example? (config : Config) (module : Module) :
    Except Error (Module × Descriptor) := do
  let (module, descriptor) ← installFunctions config module
  return (← reserveRange descriptor module, descriptor)

private def allocatorModule : Module := ResidentAllocator.allocatorModule

#guard match example? { reservedPrefix := 65536, capacity := 65536 } allocatorModule with
  | .ok (module, descriptor) =>
      descriptor == { start := 65536, byteLength := 65544 } &&
      module.memory == some { ResidentRuntime.residentMemory with pagesMin := 3 } &&
      module.globals == #[{ kind := .uint32, init := .i32 131080 }] &&
      module.exports == allocatorModule.exports.push resetName &&
      (Fir.Wasm.Emit.encode module).isOk
  | .error _ => false

#guard example? { capacity := 8 } { allocatorModule with functions := #[], exports := #[] }
  matches .error .unrecognizedAllocator
#guard example? { capacity := 8 } {
    allocatorModule with
    globals := #[{ kind := .uint32, init := .i32 2048 }] }
  matches .error .unrecognizedAllocator
#guard (do
    let (module, _) ← installFunctions { capacity := 8 } allocatorModule
    installFunctions { capacity := 8 } module) matches .error (.reservedDeclaration _)
#guard (do
    let (module, descriptor) ← installFunctions { capacity := 8 } allocatorModule
    reserveRange descriptor { module with dataSegments := #[segment 1020 5] })
  matches .error (.dataSegmentOverlap 0)
#guard (do
    let (module, _) ← installFunctions { capacity := 8 } allocatorModule
    reserveRange { start := 1024, byteLength := 24 } module)
  matches .error .missingFunctions

private def panicModule : Module := {
  ResidentFallback.exampleModule with
  functions := #[{
    panicFunction with
    name := `caller
    body := panicFunction.params.toList.map (.localGet ·.1) ++
      [.call (.declaration `panicCore), .ret] }]
  exports := #[`caller] }

private def panicPolicy : ResidentLinker.Policy := {
  steps := #[.allocator, .increments, .releases, .fallbacksAvailable]
  publicExports := some #[`caller, ResidentAllocator.allocateName] }

#guard match link { capacity := 8 } panicPolicy panicModule with
  | .ok (module, _) =>
      module.imports.isEmpty && module.exports == #[`caller, ResidentAllocator.allocateName, resetName] &&
      (module.functions.filter fun function =>
        function.name == `panicCore || function.name == `fir_ext_panicCore).map (·.name) ==
          #[`panicCore] &&
      (Fir.Wasm.Emit.encode module).isOk
  | .error _ => false
#guard (do
    let module ← (ResidentLinker.linkModule panicPolicy panicModule).mapError Error.linker
    link { capacity := 8 } { steps := #[] } module)
  matches .error .trappingPanic
#guard link { capacity := 8 } panicPolicy {
    panicModule with
    functions := #[]
    exports := #[]
    imports := panicModule.imports.map fun import_ =>
      { import_ with
        signature := { params := #[.object], results := #[.object] }
        externalTypes? := some {
          params := #[Lean.Compiler.LCNF.ImpureType.object]
          result := Lean.Compiler.LCNF.ImpureType.object } } }
  matches .error .incompatiblePanic

/- Both forms of each array operation are replaced in place, and none can stay
silent in a module with a report range. -/
#guard #[ResidentArray.residentExampleModule, ResidentArray.residentTrustedExampleModule].all
  fun example_ => Option.isSome (α := Unit) do
    let (silent, descriptor) ← installFunctions { capacity := 8 } (← example_.toOption)
      |>.toOption
    let reporting := installBounds descriptor silent
    let changed := (silent.functions.zip reporting.functions).filter fun (old, new) => old != new
    guard <| reserveRange descriptor silent matches .error (.silentBounds _)
    guard (reserveRange descriptor reporting).isOk
    guard <| reporting.functions.pop.map (·.name) == silent.functions.map (·.name)
    guard <| reporting.functions.back? == some (appendBoundsFunction descriptor)
    guard <| changed.map (·.1.name) == #[
      `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal,
      `fir_ext_Array_set!]
    guard <| installBounds descriptor reporting == reporting

end Fir.Wasm.Emit.ResidentPanicReport
