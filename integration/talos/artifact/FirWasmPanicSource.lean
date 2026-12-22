import Fir.Wasm.Emit.ResidentPanicReport
import Fir.Wasm.Emit.SourcePanicFixture
import Lean.Elab.Command

/-!
Compile `SourcePanicFixture` from one capture: with a report range, with the
ordinary linker alone, and with a report range and the checked array
operations. A second capture has the functions that call the host, linked with
a report range. `FIR_PANIC_SOURCE_DIR` names the output directory.
-/

open Lean Lean.Elab.Command
open Fir.Wasm.Emit

private def entries : Array Name := #[
  ``SourcePanicFixture.core,
  ``SourcePanicFixture.immediate,
  ``SourcePanicFixture.heap,
  ``SourcePanicFixture.update,
  ``SourcePanicFixture.several,
  ``SourcePanicFixture.repeated,
  ``SourcePanicFixture.arrayGet,
  ``SourcePanicFixture.arrayRead,
  ``SourcePanicFixture.arraySum,
  ``SourcePanicFixture.arraySet,
  ``SourcePanicFixture.arrayFill,
  ``SourcePanicFixture.arrayMixed]

private def hostEntries : Array Name := #[
  ``SourcePanicFixture.hostAlternate, ``SourcePanicFixture.hostBursts]

/-- The array operations whose reports this source must exercise. -/
private def arrayOperations : Array Name := #[
  `Array.get!Internal, `Array.get!InternalBorrowed, `Array.set!]

private partial def comparesBounds : Fir.Wasm.Instruction → Bool
  | .i32LtU => true
  | .ifElse thenBody elseBody => (thenBody ++ elseBody).any comparesBounds
  | .block _ body | .loop _ body => body.any comparesBounds
  | _ => false

/-- Whether the compiled `arraySet` has the in-bounds update of `Array.set!`
inline, with the helper call as its other arm. -/
private def inlinesSet (module : Fir.Wasm.Module) : Bool :=
  module.functions.any fun function =>
    function.name == ``SourcePanicFixture.arraySet && function.body.any comparesBounds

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

/-- Capture and lower `entries`, which must reach every reporting operation. -/
private def capture (entries hosts : Array Name) : CommandElabM Fir.Wasm.Module := do
  let source ← liftCoreM <| Source.compileEntriesFinalCapturedInternalized entries
    (ResidentLinker.closedApplicationRetainedExternalNames ++ hosts.map Name.toString)
  let captured ← match ← liftCoreM <|
      Source.compileModuleArtifactWithExports source entries .ok with
    | .ok artifact => pure artifact.module
    | .error error => throwError "panic source lowering failed: {repr error}"
  for operation in #[`panicCore] ++ arrayOperations ++ hosts do
    unless captured.imports.any (·.declaration? == some operation) do
      throwError "the captured source no longer calls {operation}"
  return captured

run_cmd do
  let some directory ← IO.getEnv "FIR_PANIC_SOURCE_DIR" |
    throwError "set FIR_PANIC_SOURCE_DIR to an output directory"
  let captured ← capture entries #[]
  let module := {
    captured with
    functions := captured.functions.push panicThenTrap
    exports := captured.exports.push panicThenTrap.name }
  let policy := ResidentLinker.closedApplicationAvailablePolicy module module.exports
  let write (name : String) (linked : Fir.Wasm.Module) : CommandElabM Unit := do
    let bytes ← match Fir.Wasm.Emit.encode linked with
      | .ok bytes => pure bytes
      | .error error => throwError "{name} encoding failed: {repr error}"
    IO.FS.writeBinFile (System.FilePath.mk directory / s!"{name}.wasm") bytes
  match ResidentLinker.linkModule policy module with
  | .ok linked => write "panic-source-trapping" linked
  | .error error => throwError "ordinary link failed: {repr error}"
  let checkedPolicy := {
    policy with
    steps := policy.steps.map fun step =>
      if step == .arraysTrustedAvailable then .arraysAvailable else step }
  let hosts := #[``SourcePanicFixture.hostStep]
  let hostModule ← capture hostEntries hosts
  let hostPolicy := {
    ResidentLinker.closedApplicationAvailablePolicy hostModule hostModule.exports with
    allowedExternalImports := some hosts
    requireZeroImports := false }
  for (name, module, policy, inlined) in #[
      ("panic-source-reporting", module, policy, true),
      ("panic-source-reporting-checked", module, checkedPolicy, false),
      ("panic-source-host", hostModule, hostPolicy, false)] do
    match ResidentPanicReport.link { capacity := 1024 } policy module with
    | .error error => throwError "{name} link failed: {repr error}"
    | .ok (linked, descriptor) =>
        let names := linked.functions.map (·.name)
        unless names.contains `panicCore &&
            !names.any ResidentFallback.helperNames.contains do
          throwError "expected exactly the reporting panicCore, found {names}"
        unless inlinesSet linked == inlined do
          throwError "{name}: expected inlined set!: {inlined}"
        write name linked
        IO.FS.writeFile (System.FilePath.mk directory / s!"{name}.wasm.json")
          (Json.mkObj [("panicReport", descriptor.toJson)]).compress
