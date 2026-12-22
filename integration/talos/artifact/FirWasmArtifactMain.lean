import Fir.Wasm.Emit.Examples
import Fir.Wasm.Emit.Manifest
import Fir.Wasm.Emit.ResidentAllocator
import Fir.Wasm.Emit.ResidentArray
import Fir.Wasm.Emit.ResidentCache
import Fir.Wasm.Emit.ResidentByteArray
import Fir.Wasm.Emit.ResidentClosureAllocation
import Fir.Wasm.Emit.ResidentConstructor
import Fir.Wasm.Emit.ResidentFallback
import Fir.Wasm.Emit.ResidentFixedWidth
import Fir.Wasm.Emit.ResidentFloat
import Fir.Wasm.Emit.ResidentLibm
import Fir.Wasm.Emit.ResidentLinker
import Fir.Wasm.Emit.ResidentLiteral
import Fir.Wasm.Emit.ResidentMutation
import Fir.Wasm.Emit.ResidentBigNumeric
import Fir.Wasm.Emit.ResidentNatArithmetic
import Fir.Wasm.Emit.ResidentNumeric
import Fir.Wasm.Emit.ResidentPanicReport
import Fir.Wasm.Emit.ResidentPlatform
import Fir.Wasm.Emit.ResidentReferenceCount
import Fir.Wasm.Emit.ResidentRelease
import Fir.Wasm.Emit.ResidentRuntime
import Fir.Wasm.Emit.ResidentScalarBox
import Fir.Wasm.Emit.ResidentString

open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Emit.Examples
open Fir.LeanIR.Impure
open Lean

def fixtures : List CorpusFixture := initialFixtures

def findFixture? (name : String) : Option CorpusFixture :=
  fixtures.find? (·.name == name)

def manifestJson (fixture : CorpusFixture) (module : Fir.Wasm.Module) : Except String Json := do
  Fir.Wasm.Emit.Manifest.artifactJson fixture.name `main `main module fixture.args

def prepareFixture (fixture : CorpusFixture) : Except String (ByteArray × String) := do
  let module ←
    match lowerSupported fixture.program with
    | .ok module => pure module
    | .error error => throw s!"lowering failed for {fixture.name}: {repr error}"
  let bytes ←
    match encode module with
    | .ok bytes => pure bytes
    | .error error => throw s!"encoding failed for {fixture.name}: {repr error}"
  return (bytes, (← manifestJson fixture module).compress)

def emitFixture (fixture : CorpusFixture) (path : System.FilePath) : IO Unit := do
  let (bytes, manifest) ← IO.ofExcept (prepareFixture fixture)
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath manifest
  IO.println s!"{fixture.name}: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentGetTag (path : System.FilePath) : IO Unit := do
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode
    Fir.Wasm.Emit.ResidentRuntime.getTagModule).mapError fun error =>
      s!"resident getTag encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentRuntime.getTagManifest.compress
  IO.println s!"resident-get-tag: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentObjectCase (path : System.FilePath) : IO Unit := do
  let lowered ← IO.ofExcept <|
    (lowerSupported promotedObjectTagCaseProgram).mapError fun error =>
      s!"resident object-case lowering failed: {repr error}"
  let linked ← IO.ofExcept <|
    (Fir.Wasm.Emit.ResidentRuntime.internalizeGetTag lowered).mapError fun error =>
      s!"resident object-case linking failed: {repr error}"
  unless linked.imports.isEmpty do
    throw <| IO.userError
      s!"resident object-case retained {linked.imports.size} import(s)"
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode linked).mapError fun error =>
    s!"resident object-case encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  IO.println s!"resident-object-case: wrote {bytes.size} bytes to {path}"

def emitResidentGlobal (path : System.FilePath) : IO Unit := do
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode
    Fir.Wasm.Emit.Examples.residentGlobalSurfaceModule).mapError fun error =>
      s!"resident global encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  IO.println s!"resident-global: wrote {bytes.size} bytes to {path}"

def emitResidentMemorySurface (path : System.FilePath) : IO Unit := do
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode
    Fir.Wasm.Emit.Examples.residentMemorySurfaceModule).mapError fun error =>
      s!"resident memory-surface encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  IO.println s!"resident-memory-surface: wrote {bytes.size} bytes to {path}"

def emitResidentAllocator (path : System.FilePath) : IO Unit := do
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode
    Fir.Wasm.Emit.ResidentAllocator.allocatorModule).mapError fun error =>
      s!"resident allocator encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentAllocator.manifest.compress
  IO.println s!"resident-allocator: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentArrays (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentArray.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident array encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentArray.manifest.compress
  IO.println s!"resident-arrays: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentTrustedArrays (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentArray.residentTrustedExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"trusted resident array encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentArray.manifest.compress
  IO.println
    s!"resident-arrays-trusted: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentByteArrays (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentByteArray.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident ByteArray encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentByteArray.manifest.compress
  IO.println
    s!"resident-byte-arrays: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentFixedWidth (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentFixedWidth.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident fixed-width encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentFixedWidth.manifest.compress
  IO.println
    s!"resident-fixed-width: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentFloat (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentFloat.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident Float encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentFloat.manifest.compress
  IO.println
    s!"resident-float: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentLibmFrontier (path : System.FilePath) : IO Unit := do
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode
    Fir.Wasm.Emit.ResidentLibm.frontierModule).mapError fun error =>
      s!"resident libm-frontier encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentLibm.manifest.compress
  IO.println
    s!"resident-libm-frontier: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentConstructors (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentConstructor.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident constructor encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentConstructor.manifest
      Fir.Wasm.Emit.ResidentConstructor.exampleOperations |>.compress
  IO.println
    s!"resident-constructors: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentClosureAllocation (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentClosureAllocation.residentExampleModule
  -- Fixture-only linkage exercises real last-reference retirement/reuse without
  -- adding a release dependency to the production closure allocation emitter.
  let releaseCaller := Fir.Wasm.Emit.ResidentRelease.exampleCheckedCaller
  let functions := module.functions.push releaseCaller
  let operations := Fir.Wasm.collectRuntimeOps functions
  let module ← IO.ofExcept <| (Fir.Wasm.Emit.ResidentRelease.internalizeReleases {
    module with
    functions
    imports := operations.mapIdx Fir.Wasm.runtimeImport
    runtimeOperations := operations
    exports := module.exports.push releaseCaller.name }).mapError fun error =>
      s!"closure fixture release linkage failed: {repr error}"
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident closure-allocation encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentClosureAllocation.manifest.compress
  IO.println
    s!"resident-closure-allocation: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentScalarBox (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentScalarBox.residentExampleModule.mapError fun error =>
      s!"resident scalar-box linking failed: {repr error}"
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident scalar-box encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentScalarBox.manifest.compress
  IO.println
    s!"resident-scalar-box: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentLiterals (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentLiteral.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident literal encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentLiteral.manifest.compress
  IO.println
    s!"resident-literals: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentSetters (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentMutation.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident setter encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentMutation.manifest.compress
  IO.println
    s!"resident-setters: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentTagSetter (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentMutation.residentTagExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident tag-setter encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentMutation.tagManifest.compress
  IO.println
    s!"resident-tag-setter: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentIncrements (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentReferenceCount.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident increment encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentReferenceCount.manifest.compress
  IO.println
    s!"resident-increments: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentReleases (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentRelease.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident release encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentRelease.manifest.compress
  IO.println
    s!"resident-releases: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentRecyclingReleases (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentRelease.residentRecyclingExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident recycling release encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  IO.println s!"resident-recycling-releases: wrote {bytes.size} bytes to {path}"

def emitResidentCache (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentCache.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident cache encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentCache.manifest.compress
  IO.println
    s!"resident-cache: wrote {bytes.size} bytes to {path} and {manifestPath}"

/-! ## Panic report range

Test-only modules that export the internal append functions, which production
modules never do. Each takes the production route, with the
report functions installed before the ordinary linker and the range reserved
after it.
-/

private def reportThenTrap : Function := {
  name := `test_report_then_trap
  params := #[(⟨`message⟩, .object)]
  results := #[]
  locals := #[]
  body := [
    .localGet ⟨`message⟩,
    .call (.declaration ResidentPanicReport.appendName),
    .unreachable] }

private def reportingModule (config : ResidentPanicReport.Config)
    (steps : Array ResidentLinker.Step) (allocatorExports : Array Name)
    (source : Fir.Wasm.Module) : Except String (Fir.Wasm.Module × ResidentPanicReport.Descriptor) := do
  let (module, descriptor) ← ResidentPanicReport.installFunctions config source
    |>.mapError fun error => s!"panic report functions: {repr error}"
  let module := {
    module with
    functions := module.functions ++
      #[ResidentPanicReport.appendBoundsFunction descriptor, reportThenTrap]
    exports := module.exports ++ #[ResidentPanicReport.appendName,
      ResidentPanicReport.appendBoundsName, reportThenTrap.name] }
  let module ← ResidentLinker.linkModule {
      steps
      publicExports := some (module.exports ++ allocatorExports)
      allowedExternalImports := some ResidentLibm.declarations
      requireZeroImports := source.imports.all (·.operation?.isSome) } module
    |>.mapError fun error => s!"link: {repr error}"
  let module ← ResidentPanicReport.reserveRange descriptor module
    |>.mapError fun error => s!"panic report range: {repr error}"
  return (module, descriptor)

private def emptySource : Fir.Wasm.Module := {
  imports := #[], functions := #[], exports := #[], initializers := #[]
  runtimeOperations := #[] }

private def panicReportModule (variant : String) :
    Except String (Fir.Wasm.Module × ResidentPanicReport.Descriptor) :=
  let plain (config : ResidentPanicReport.Config) (source : Fir.Wasm.Module) :=
    reportingModule config #[.allocator] ResidentAllocator.helperNames source
  match variant with
  | "plain" => plain { capacity := 64 } emptySource
  | "empty" => plain { capacity := 0 } emptySource
  | "libm" => plain { reservedPrefix := 65536, capacity := 64 } ResidentLibm.frontierModule
  | "cache" =>
      reportingModule { reservedPrefix := 65536, capacity := 64 }
        #[.allocator, .constructors, .cacheSets] ResidentAllocator.helperNames
        ResidentCache.exampleModule
  | _ => throw s!"unknown panic report variant {variant}"

def emitResidentPanicReport (variant : String) (path : System.FilePath) : IO Unit := do
  let (module, descriptor) ← IO.ofExcept <| panicReportModule variant
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident panic report encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    (Json.mkObj [("panicReport", descriptor.toJson)]).compress
  IO.println
    s!"resident-panic-report-{variant}: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentNumeric (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentNumeric.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident numeric encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentNumeric.manifest.compress
  IO.println
    s!"resident-numeric: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentBigNumeric (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentBigNumeric.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident arbitrary-precision numeric encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentBigNumeric.manifest.compress
  IO.println
    s!"resident-big-numeric: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentNatArithmetic (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentNatArithmetic.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident Nat arithmetic encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentNatArithmetic.manifest.compress
  IO.println
    s!"resident-nat-arithmetic: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentPlatform (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentPlatform.residentExampleModule.mapError fun error =>
      s!"resident platform linking failed: {repr error}"
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident platform encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentPlatform.manifest.compress
  IO.println
    s!"resident-platform: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentString (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentString.residentExampleModule
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident String encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentString.manifest.compress
  IO.println
    s!"resident-string: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentFallbacks (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentFallback.residentExampleModule.mapError fun error =>
      s!"resident fallback linking failed: {repr error}"
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident fallback encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath <|
    Fir.Wasm.Emit.ResidentFallback.manifest.compress
  IO.println
    s!"resident-fallbacks: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentIsShared (path : System.FilePath) : IO Unit := do
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode
    Fir.Wasm.Emit.ResidentRuntime.isSharedModule).mapError fun error =>
      s!"resident isShared encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentRuntime.isSharedManifest.compress
  IO.println s!"resident-is-shared: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentReadProjections (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentRuntime.prettyFormatReadProjectionModule.mapError fun error =>
      s!"resident read-projection linking failed: {repr error}"
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident read-projection encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentRuntime.prettyFormatReadProjectionManifest.compress
  IO.println s!"resident-read-projections: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentClosureProjections (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentRuntime.prettyFormatClosureProjectionModule.mapError fun error =>
      s!"resident closure-projection linking failed: {repr error}"
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident closure-projection encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentRuntime.prettyFormatClosureProjectionManifest.compress
  IO.println s!"resident-closure-projections: wrote {bytes.size} bytes to {path} and {manifestPath}"

def emitResidentClosureMatches (path : System.FilePath) : IO Unit := do
  let module ← IO.ofExcept <|
    Fir.Wasm.Emit.ResidentRuntime.closureMatchExampleModule.mapError fun error =>
      s!"resident closure-match linking failed: {repr error}"
  let bytes ← IO.ofExcept <| (Fir.Wasm.Emit.encode module).mapError fun error =>
    s!"resident closure-match encoding failed: {repr error}"
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  IO.FS.writeBinFile path bytes
  let manifestPath : System.FilePath := path.toString ++ ".json"
  IO.FS.writeFile manifestPath
    Fir.Wasm.Emit.ResidentRuntime.closureMatchExampleManifest.compress
  IO.println s!"resident-closure-matches: wrote {bytes.size} bytes to {path} and {manifestPath}"

def usage : String :=
  let names := String.intercalate "|" (fixtures.map (·.name))
  s!"usage: fir-wasm-artifact <{names}> <output.wasm>\n" ++
    "       fir-wasm-artifact resident-get-tag <output.wasm>\n" ++
    "       fir-wasm-artifact resident-object-case <output.wasm>\n" ++
    "       fir-wasm-artifact resident-global <output.wasm>\n" ++
    "       fir-wasm-artifact resident-memory-surface <output.wasm>\n" ++
    "       fir-wasm-artifact resident-allocator <output.wasm>\n" ++
    "       fir-wasm-artifact resident-arrays <output.wasm>\n" ++
    "       fir-wasm-artifact resident-arrays-trusted <output.wasm>\n" ++
    "       fir-wasm-artifact resident-byte-arrays <output.wasm>\n" ++
    "       fir-wasm-artifact resident-fixed-width <output.wasm>\n" ++
    "       fir-wasm-artifact resident-float <output.wasm>\n" ++
    "       fir-wasm-artifact resident-libm-frontier <output.wasm>\n" ++
    "       fir-wasm-artifact resident-constructors <output.wasm>\n" ++
    "       fir-wasm-artifact resident-closure-allocation <output.wasm>\n" ++
    "       fir-wasm-artifact resident-scalar-box <output.wasm>\n" ++
    "       fir-wasm-artifact resident-literals <output.wasm>\n" ++
    "       fir-wasm-artifact resident-setters <output.wasm>\n" ++
    "       fir-wasm-artifact resident-tag-setter <output.wasm>\n" ++
    "       fir-wasm-artifact resident-increments <output.wasm>\n" ++
    "       fir-wasm-artifact resident-releases <output.wasm>\n" ++
    "       fir-wasm-artifact resident-cache <output.wasm>\n" ++
    "       fir-wasm-artifact resident-panic-report-<plain|empty|cache|libm> <output.wasm>\n" ++
    "       fir-wasm-artifact resident-numeric <output.wasm>\n" ++
    "       fir-wasm-artifact resident-big-numeric <output.wasm>\n" ++
    "       fir-wasm-artifact resident-nat-arithmetic <output.wasm>\n" ++
    "       fir-wasm-artifact resident-platform <output.wasm>\n" ++
    "       fir-wasm-artifact resident-string <output.wasm>\n" ++
    "       fir-wasm-artifact resident-fallbacks <output.wasm>\n" ++
    "       fir-wasm-artifact resident-is-shared <output.wasm>\n" ++
    "       fir-wasm-artifact resident-read-projections <output.wasm>\n" ++
    "       fir-wasm-artifact resident-closure-projections <output.wasm>\n" ++
    "       fir-wasm-artifact resident-closure-matches <output.wasm>\n" ++
    "       fir-wasm-artifact all <output-directory>"

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["all", outputDirectory] =>
        let outputDirectory : System.FilePath := outputDirectory
        for fixture in fixtures do
          emitFixture fixture (outputDirectory / s!"{fixture.name}.wasm")
        return 0
    | ["resident-get-tag", output] =>
        emitResidentGetTag output
        return 0
    | ["resident-object-case", output] =>
        emitResidentObjectCase output
        return 0
    | ["resident-global", output] =>
        emitResidentGlobal output
        return 0
    | ["resident-memory-surface", output] =>
        emitResidentMemorySurface output
        return 0
    | ["resident-allocator", output] =>
        emitResidentAllocator output
        return 0
    | ["resident-arrays", output] =>
        emitResidentArrays output
        return 0
    | ["resident-arrays-trusted", output] =>
        emitResidentTrustedArrays output
        return 0
    | ["resident-byte-arrays", output] =>
        emitResidentByteArrays output
        return 0
    | ["resident-fixed-width", output] =>
        emitResidentFixedWidth output
        return 0
    | ["resident-float", output] =>
        emitResidentFloat output
        return 0
    | ["resident-libm-frontier", output] =>
        emitResidentLibmFrontier output
        return 0
    | ["resident-constructors", output] =>
        emitResidentConstructors output
        return 0
    | ["resident-closure-allocation", output] =>
        emitResidentClosureAllocation output
        return 0
    | ["resident-scalar-box", output] =>
        emitResidentScalarBox output
        return 0
    | ["resident-literals", output] =>
        emitResidentLiterals output
        return 0
    | ["resident-setters", output] =>
        emitResidentSetters output
        return 0
    | ["resident-tag-setter", output] =>
        emitResidentTagSetter output
        return 0
    | ["resident-increments", output] =>
        emitResidentIncrements output
        return 0
    | ["resident-releases", output] =>
        emitResidentReleases output
        return 0
    | ["resident-recycling-releases", output] =>
        emitResidentRecyclingReleases output
        return 0
    | ["resident-cache", output] =>
        emitResidentCache output
        return 0
    | ["resident-panic-report-plain", output] =>
        emitResidentPanicReport "plain" output
        return 0
    | ["resident-panic-report-empty", output] =>
        emitResidentPanicReport "empty" output
        return 0
    | ["resident-panic-report-cache", output] =>
        emitResidentPanicReport "cache" output
        return 0
    | ["resident-panic-report-libm", output] =>
        emitResidentPanicReport "libm" output
        return 0
    | ["resident-numeric", output] =>
        emitResidentNumeric output
        return 0
    | ["resident-big-numeric", output] =>
        emitResidentBigNumeric output
        return 0
    | ["resident-nat-arithmetic", output] =>
        emitResidentNatArithmetic output
        return 0
    | ["resident-platform", output] =>
        emitResidentPlatform output
        return 0
    | ["resident-string", output] =>
        emitResidentString output
        return 0
    | ["resident-fallbacks", output] =>
        emitResidentFallbacks output
        return 0
    | ["resident-is-shared", output] =>
        emitResidentIsShared output
        return 0
    | ["resident-read-projections", output] =>
        emitResidentReadProjections output
        return 0
    | ["resident-closure-projections", output] =>
        emitResidentClosureProjections output
        return 0
    | ["resident-closure-matches", output] =>
        emitResidentClosureMatches output
        return 0
    | [name, output] =>
        let some fixture := findFixture? name | throw (IO.userError s!"unknown fixture: {name}")
        emitFixture fixture output
        return 0
    | _ =>
        IO.eprintln usage
        return 2
  catch error =>
    IO.eprintln error.toString
    return 1
