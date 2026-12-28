import FirTalos.Binary.LinkerFloat
import Fir.Compiler.FloatProbes
import FirTalos.Binary.BinaryModel

/-!
Run every private scalar float wrapper through admission, the source machine,
compilation, decoding and the Talos interpreter. These are differential tests,
independent of the universal helper execution proofs in LinkerFloat.
-/

set_option autoImplicit false

namespace FirTalos.Binary.FloatReplay
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete FirTalos.HostedSteps
open FirTalos.Binary.BinaryModel FirTalos.Binary.WasmBinaryDecoder

/-- No registered source call can miss the independent Talos specification,
even on arguments outside the differential corpus. This proves definedness,
leaving numerical agreement as a separate obligation. -/
theorem floatSpec_total (op : FloatPrimitives.Op) (x y : UInt64) :
    (LinkerFloat.floatSpec op.entry.name
      ((floatCall x y op.entry.meaning).args.toList.map
        fun v => FirTalos.Concrete.physicalOfLane (lane v).toLaneValue)).isSome = true := by
  unfold LinkerFloat.floatSpec
  rw [FloatPrimitives.find_entry]
  cases op <;> rfl

def check (op : FloatPrimitives.Op) : CoreM Unit := do
  let src ← FloatProbes.wrapper op
  let name := op.entry.name
  let .ok art := typedBinaryBackend.compile src.program #[`caller]
    | throwError "{name}: compilation failed"
  let some (idx, _) := typedBinaryBackend.lookupExport art `caller
    | throwError "{name}: missing caller"
  let .ok m := decodeWasmModule art.bytes | throwError "{name}: decode failed"
  unless m.imports.isEmpty && m.funcs.all (fun fn => FirTalos.ExecSteps.fits 0 fn.body) do
    throwError "{name}: unexpected import or instruction"
  let start := 2 * wasmPageBytes
  unless linkedReportFinish art.linked ≤ start do throwError "{name}: report exceeds memory"
  let mem : MemoryState := { memory := Array.replicate start 0, heapCursor := start }
  for (args, _) in FloatProbes.trials op do
    let some result := FloatProbes.sourceResult src args
      | throwError "{name} {repr args}: source failed"
    let init : TargetInit := { args := args.map lane, hostAddrs := [], world := 0, state := { mem } }
    let host := LinkerFloat.floatLaneSpec name (init.args.toList.map (·.toLaneValue))
    unless host.map ConcreteValue.ofLaneValue == some (lane result) do
      throwError "{name} {repr args}: host {repr host}, source {repr result}"
    let store := binaryInitialStore m (binarySlots art) init
    let .Success [v] s := Wasm.run 256 m idx store (binaryEntryArgs init) {}
      | throwError "{name} {repr args}: binary failed"
    let .ok (#[], false) := readPanicReports s.mem (reportDescriptor m)
      | throwError "{name} {repr args}: unexpected report"
    unless returnedLane v == some (lane result) do
      throwError "{name} {repr args}: binary {repr v}, source {repr result}"

run_cmd Elab.Command.liftCoreM do
  for op in FloatPrimitives.all do check op

end FirTalos.Binary.FloatReplay
