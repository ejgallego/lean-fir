import Fir.Compiler.FloatMeaning
import FirTalos.Binary.BinaryModel
import Fir.Compiler.ContractProbes
import Fir.Compiler.PrimitiveHost

/-!
Positive regression for the private Float.add refusal. The failing replay and
its conditional refutation are preserved at ffc37578c. This `program-instance`
is a `retain-control` diagnostic.
-/

open Lean Fir.LeanIR Fir.Compiler.Contract Fir.Compiler.ContractProbes Fir.Compiler.Primitives
open Lean.Compiler.LCNF.ImpureType (float)

namespace FloatProbe

def source : Spec.Module :=
  Spec.Module.ofProgram (externCall `Float.add [float, float] float)
    (fun _ => {publicIO := false})

def request : Spec.Request .bits32 :=
  { name := `Float.add
    params := source.program.decls[1]!.params
    result := .scalar .float
    args := #[.scalar (.float 0x3ff0000000000000), .scalar (.float 0x4000000000000000)]
    publicIO := false
    attr := ⟨[]⟩
    resultMode := .owned }

#guard !residentExtern source.program.decls[1]!
#guard request.typed #[]
/-- The same request now succeeds on every heap without changing it. -/
theorem one_plus_two (h : Spec.Heap .bits32) (world : Nat) :
    scalarPrimitives.meaning request h world =
      .ok (.scalar (.float 0x4008000000000000)) h world := by
  have ok := float_reply .add 0x3ff0000000000000 0x4000000000000000 request h world rfl
    (by simp [request, floatCall, FloatPrimitives.Op.entry]) rfl rfl
  have val : (floatCall 0x3ff0000000000000 0x4000000000000000
      FloatPrimitives.Op.add.entry.meaning).result = .float 0x4008000000000000 := by
    exact congrArg Spec.ScalarValue.float (show
      (Float.Model.add (.ofBits 0x3ff0000000000000) (.ofBits 0x4000000000000000)).toBits =
        0x4008000000000000 by decide +kernel)
  rw [val] at ok
  exact ok

open Fir.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Binary.BinaryModel FirTalos.Binary
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode

def input : SourceInput := ⟨request.args, [], {}⟩

def outcome := Spec.atTime source (Spec.stickyRcPolicy .bits32) scalarPrimitives.meaning
      (Spec.start source `zero input.args input.rt) 7

#guard (Spec.checkTier1Ownership .bits32 source `zero).isOk
#guard match outcome with
  | .inl (.terminates tr 0 (.scalar (.float 0x4008000000000000))) =>
    (Spec.publicTrace source tr).isEmpty
  | _ => false

def start := 2 * wasmPageBytes

def init : TargetInit where
  args := #[.float64 0x3ff0000000000000, .float64 0x4000000000000000]
  hostAddrs := []
  world := 0
  state := { mem := {memory := Array.replicate start 0, heapCursor := start} }

def returned (m : Wasm.Module) (slots : List Name) (idx fuel : Nat) : Bool :=
  match Wasm.run fuel m idx (binaryInitialStore m slots init) (binaryEntryArgs init) {} with
  | .Success [.f64 u] s =>
    match readPanicReports s.mem (reportDescriptor m) with
    | .ok (_, false) => u == 0x4008000000000000
    | _ => false
  | _ => false

def test (fuel : Nat) : Bool :=
  match typedBinaryBackend.compile source.program #[`zero] with
  | .ok art =>
    match typedBinaryBackend.lookupExport art `zero, decodeWasmModule art.bytes with
    | some (idx, _), .ok m =>
      decide (linkedReportFinish art.linked ≤ start) &&
      m.imports.isEmpty && m.funcs.all (fun fn => FirTalos.ExecSteps.fits 0 fn.body) &&
      returned m (binarySlots art) idx fuel
    | _, _ => false
  | _ => false

#guard test 128
#print axioms one_plus_two

end FloatProbe

/-- Emit the same artifact for the independent engine check. -/
def main : IO Unit := do
  let .ok art := FirTalos.Binary.BinaryModel.typedBinaryBackend.compile FloatProbe.source.program #[`zero]
    | throw (IO.userError "Float.add compilation failed")
  IO.FS.writeBinFile ".deps/FloatAddRefusal.wasm" art.bytes
