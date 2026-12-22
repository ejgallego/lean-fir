import Fir.Wasm.Emit.ResidentPanicReport
import Fir.Wasm.Emit.SourcePanicFixture
import Lean.Elab.Command

/-!
Compile `SourcePanicFixture` twice from one capture: with a report range, and
with the ordinary linker alone. `FIR_PANIC_SOURCE_DIR` names the output
directory.
-/

open Lean Lean.Elab.Command
open Fir.Wasm.Emit

private def entries : Array Name := #[
  ``SourcePanicFixture.core,
  ``SourcePanicFixture.immediate,
  ``SourcePanicFixture.heap,
  ``SourcePanicFixture.update,
  ``SourcePanicFixture.several,
  ``SourcePanicFixture.repeated]

/-- A trap that has nothing to do with the panic before it. -/
private def panicThenTrap : Fir.Wasm.Function := {
  name := `test_panic_then_trap
  params := #[(⟨`fallback⟩, .tobject), (⟨`message⟩, .object)]
  results := #[]
  locals := #[]
  body := [
    .i32Const .erased 0,
    .localGet ⟨`fallback⟩,
    .localGet ⟨`message⟩,
    .call (.declaration `panicCore),
    .unreachable] }

run_cmd do
  let some directory ← IO.getEnv "FIR_PANIC_SOURCE_DIR" |
    throwError "set FIR_PANIC_SOURCE_DIR to an output directory"
  let source ← liftCoreM <| Source.compileEntriesFinalCapturedInternalized entries
    ResidentLinker.closedApplicationRetainedExternalNames
  let captured ← match ← liftCoreM <|
      Source.compileModuleArtifactWithExports source entries .ok with
    | .ok artifact => pure artifact
    | .error error => throwError "panic source lowering failed: {repr error}"
  unless captured.module.imports.any (·.declaration? == some `panicCore) do
    throwError "the captured source no longer calls panicCore"
  let module := {
    captured.module with
    functions := captured.module.functions.push panicThenTrap
    exports := captured.module.exports.push panicThenTrap.name }
  let policy := ResidentLinker.closedApplicationAvailablePolicy module module.exports
  let write (name : String) (linked : Fir.Wasm.Module) : CommandElabM Unit := do
    let bytes ← match Fir.Wasm.Emit.encode linked with
      | .ok bytes => pure bytes
      | .error error => throwError "{name} encoding failed: {repr error}"
    IO.FS.writeBinFile (System.FilePath.mk directory / s!"{name}.wasm") bytes
  match ResidentLinker.linkModule policy module with
  | .ok linked => write "panic-source-trapping" linked
  | .error error => throwError "ordinary link failed: {repr error}"
  match ResidentPanicReport.link { capacity := 1024 } policy module with
  | .error error => throwError "reporting link failed: {repr error}"
  | .ok (linked, descriptor) =>
      let names := linked.functions.map (·.name)
      unless names.contains `panicCore &&
          !names.any ResidentFallback.helperNames.contains do
        throwError "expected exactly the reporting panicCore, found {names}"
      write "panic-source-reporting" linked
      IO.FS.writeFile (System.FilePath.mk directory / "panic-source-reporting.wasm.json")
        (Json.mkObj [("panicReport", descriptor.toJson)]).compress
