import Fir.Wasm.Emit.ResidentPanicReport
import Fir.Wasm.Emit.SourcePanicFixture
import Lean.Elab.Command

/-!
Compile `SourcePanicFixture` from one capture: with a report range, with the
ordinary linker alone, and with a report range and the checked array
operations. `FIR_PANIC_SOURCE_DIR` names the output directory.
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
  for operation in arrayOperations do
    unless captured.module.imports.any (·.declaration? == some operation) do
      throwError "the captured source no longer calls {operation}"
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
  let checkedPolicy := {
    policy with
    steps := policy.steps.map fun step =>
      if step == .arraysTrustedAvailable then .arraysAvailable else step }
  for (name, policy, inlined) in #[("panic-source-reporting", policy, true),
      ("panic-source-reporting-checked", checkedPolicy, false)] do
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
