import Fir.Compiler.Contract
import Fir.Wasm.Emit.Source
import Lean.Elab.Command

/-! Reproduction of `FIR-BUG-wasm-none-start-time-constants.md`. Lean evaluates `table` when the
program starts. The binary evaluates it at its first use. Run `start-time-constant.mjs` afterwards. -/

def table : Nat := panicCore "bad table"
def f (x : UInt32) : Nat := if x == 0 then table else 7

open Lean Fir.Compiler.Contract Fir.Wasm.Emit Lean.Elab.Command in
run_cmd do
  let art ← liftCoreM <| Source.compileEntriesFinalCapturedInternalized #[``f]
    ResidentLinker.closedApplicationRetainedExternalNames
  let .ok binary := compileBinaryArtifact art.program #[``f] | throwError "the binary does not compile"
  let module := BinaryNames.prepare binary.source
  let policy := ResidentLinker.closedApplicationAvailablePolicy module #[Fir.Wasm.Symbol.binaryName ``f]
  let .ok (_, reports) := ResidentPanicReport.link { capacity := floorReportBytes } policy module
    | throwError "the report range is missing"
  IO.FS.createDirAll ".deps/start-time-constant"
  IO.FS.writeBinFile ".deps/start-time-constant/f.wasm" binary.bytes
  IO.FS.writeFile ".deps/start-time-constant/reports.json" reports.toJson.compress
