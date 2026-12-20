import Fir.Validation.LCNF
import FirBlueprint.Targets.ResidentArrayWasmBytesBinary

/-! Source-to-byte execution witnesses for dynamically allocated resident arrays. -/

namespace FirBlueprint.Targets.ResidentArrayWasmBytes

open Fir.Wasm.Concrete
/-- The two initialized payload slots and the live Array header. -/
def ArrayImage (final : Wasm.Store Unit) (address capacity left right : UInt32) : Prop :=
  let word (offset : Nat) := final.mem.read32 (address + UInt32.ofNat offset)
  word headerKindOffset = ObjectKind.opaque.code ∧
  word headerFlagsOffset = liveFlag ∧
  word headerRefCountOffset = 1 ∧
  word headerAllocationBytesOffset = UInt32.ofNat (residentArrayAllocationBytes capacity.toNat) ∧
  word headerAux0Offset = Fir.Wasm.Emit.ResidentArray.arrayMarker ∧
  word headerAux1Offset = 2 ∧ word headerAux2Offset = capacity ∧ word headerAux3Offset = 0 ∧
  final.mem.read64 (address + UInt32.ofNat headerBytes) = left.toUInt64 ∧
  final.mem.read64 (address + UInt32.ofNat (headerBytes + target.semanticSlotBytes)) = right.toUInt64

private instance (final : Wasm.Store Unit) (address capacity left right : UInt32) :
    Decidable (ArrayImage final address capacity left right) := by
  unfold ArrayImage
  infer_instance

private def successful (expected address capacity frontier : UInt32) :
    Wasm.Result Unit → Bool
  | .Success values final => decide (values = [.i32 expected] ∧
      ArrayImage final address capacity 15 19 ∧
      final.globals.globals[0]? = some (.i32 frontier))
  | _ => false

private def Check (entry : Nat) (args : List Wasm.Value)
    (expected address capacity frontier : UInt32) : Prop :=
  successful expected address capacity frontier
    (Wasm.run 64 decoded entry (decoded.initialStore (α := Unit)) args .empty) = true

private theorem terminates {entry : Nat} {args : List Wasm.Value}
    {expected address capacity frontier : UInt32}
    (check : Check entry args expected address capacity frontier) :
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded entry
      decoded.initialStore args (fun final values =>
        values = [.i32 expected] ∧ ArrayImage final address capacity 15 19 ∧
          final.globals.globals[0]? = some (.i32 frontier)) := by
  unfold Check at check
  generalize equation : Wasm.run 64 decoded entry (decoded.initialStore (α := Unit)) args .empty = result at check
  cases result <;> simp only [successful, Bool.false_eq_true, decide_eq_true_eq] at check
  exact .of_run 64 _ _ equation check

attribute [local cbv_eval] Wasm.execOne.eq_def

set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option cbv.maxSteps 4000000
set_option maxHeartbeats 6000000

/-- The fixture runs both allocation paths and all three indexed-read outcomes. -/
inductive Scenario where
  | sizeWithRoom
  | sizeAfterGrowth
  | readFirst
  | readSecondAfterGrowth
  | readFallback

def Scenario.entry : Scenario → Lean.Name
  | .sizeWithRoom | .sizeAfterGrowth => sizeEntry
  | _ => readEntry

def Scenario.grows : Scenario → Bool
  | .sizeAfterGrowth | .readSecondAfterGrowth => true
  | _ => false

def Scenario.operands (scenario : Scenario) : Array UInt64 :=
  let inputs := #[if scenario.grows then 0 else 4, 7, 9]
  match scenario with
  | .readFirst => inputs ++ #[0, 99]
  | .readSecondAfterGrowth => inputs ++ #[1, 99]
  | .readFallback => inputs ++ #[2, 99]
  | _ => inputs

def Scenario.result : Scenario → UInt64
  | .sizeWithRoom | .sizeAfterGrowth => 2
  | .readFirst => 7
  | .readSecondAfterGrowth => 9
  | .readFallback => 99

def Scenario.capacity (scenario : Scenario) : UInt32 :=
  if scenario.grows then 2 else 4

def Scenario.address (scenario : Scenario) : UInt32 :=
  if scenario.grows then 1056 else 1024

def Scenario.frontier (scenario : Scenario) : UInt32 :=
  scenario.address + UInt32.ofNat (residentArrayAllocationBytes scenario.capacity.toNat)

private def word (n : UInt64) : UInt32 := 2 * n.toUInt32 + 1

/-- Talos takes arguments in stack order. Each source operand is an immediate Nat. -/
def Scenario.arguments (scenario : Scenario) : List Wasm.Value :=
  scenario.operands.toList.reverse.map (fun n => .i32 (word n))

private def Scenario.index : Scenario → Nat
  | .sizeWithRoom | .sizeAfterGrowth => 0
  | _ => 1

private theorem scenarioCheck (scenario : Scenario) :
    Check scenario.index scenario.arguments (word scenario.result)
      scenario.address scenario.capacity scenario.frontier := by
  cases scenario <;> as_aux_lemma => cbv

open Fir.LeanIR.Impure
open private validationExternals from Fir.Validation.LCNF

private def natValue (n : UInt64) : Value := .object (.tagged n)

private def Scenario.initial (scenario : Scenario) : MachineState :=
  initialState program scenario.entry (scenario.operands.map natValue)

/-- The source interpreter returns the specified Nat and leaves the matching
live Array cell after the two pushes. -/
def Scenario.SourceReturns (scenario : Scenario) : Prop :=
  ∃ observation, ExecEvaluates validationExternals scenario.initial observation ∧
    observation.outcome = .returned (natValue scenario.result) ∧
    findCell? observation.heap (if scenario.grows then 1 else 0) =
      some (semanticArrayCell #[natValue 7, natValue 9] scenario.capacity.toNat)

private def Scenario.observation (scenario : Scenario) : Observation :=
  match run 32 validationExternals scenario.initial with
  | .done observation => observation
  | .outOfFuel _ => default

private theorem sourceReturns (scenario : Scenario) : scenario.SourceReturns := by
  refine ⟨scenario.observation, run_done_sound _ _ 32 _ ?_, ?_, ?_⟩ <;>
    cases scenario <;> cbv

/-- The matching source and decoded Wasm executions, including the final
array layout and the allocator frontier in linear-memory execution. -/
theorem residentArrayWasmBytesPreservation (scenario : Scenario) :
    scenario.SourceReturns ∧
    ∃ entry, decoded.findExport scenario.entry.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded entry
        decoded.initialStore scenario.arguments (fun final values =>
          values = [.i32 (word scenario.result)] ∧
          ArrayImage final scenario.address scenario.capacity (word 7) (word 9) ∧
          final.globals.globals[0]? = some (.i32 scenario.frontier)) := by
  refine ⟨sourceReturns scenario, scenario.index, ?_, terminates (scenarioCheck scenario)⟩
  cases scenario <;> first | exact exported.1 | exact exported.2

/-- One closed production binary supports both dynamic Array entries. -/
theorem residentArrayProductionBinary :
    Fir.Wasm.lowerSupported program = .ok symbolic ∧
    Fir.Wasm.Emit.ResidentLinker.linkModule policy symbolic = .ok linked ∧
    Fir.Wasm.validateModule linked = .ok () ∧
    Fir.Wasm.Emit.encodeValidated linked = .ok bytes ∧
    bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧
    WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded ∧ decoded.imports = [] :=
  ⟨lowered, linkedByProduction, valid, encoded, wasmHeader, decodedFromProduction, zeroImports⟩

end FirBlueprint.Targets.ResidentArrayWasmBytes
