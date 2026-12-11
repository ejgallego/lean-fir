import FirBlueprint.Targets.ResidentFloatWasmBytesBinary

/-! Source interpretation and decoded execution of the resident Float binary. -/

namespace FirBlueprint.Targets.ResidentFloatWasmBytes

open Fir.LeanIR.Impure
open Fir.Wasm.Concrete
open private toString_eval from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

attribute [local cbv_eval] toString_eval

private def floatValue (bits : UInt64) : Value := .scalar (.float64Bits bits)

/-- Float external calls in the source interpreter use Lean's logical binary64
operations. Boxing and unboxing use the interpreter's ordinary heap semantics. -/
def floatExternals : ExternalImpl where
  call request runtime := do
    let [Value.scalar (.float64Bits lhs), Value.scalar (.float64Bits rhs)] := request.args.toList |
      throw (.externalFailure request.name "expected two binary64 arguments")
    let operation ←
      if request.name == `Float.add then pure Float.add
      else if request.name == `Float.mul then pure Float.mul
      else throw (.externalFailure request.name "unsupported Float declaration")
    let result := operation (Float.ofBits lhs) (Float.ofBits rhs)
    return {
      value := floatValue result.toBits
      heap := runtime.heap
      nextLocation := runtime.nextLocation
      world := runtime.world }

/-- Inputs that test exact arithmetic, rounding, subnormals, and raw box payloads. -/
inductive Scenario where
  | addFinite
  | addHalfUlp
  | mulFinite
  | mulSubnormal
  | mulNegativeZero
  | boxNaNPayload
  | boxUInt64

def Scenario.entry : Scenario → Lean.Name
  | .addFinite | .addHalfUlp => addEntry
  | .mulFinite | .mulSubnormal | .mulNegativeZero => mulEntry
  | .boxNaNPayload => floatEntry
  | .boxUInt64 => uint64Entry

def Scenario.operands : Scenario → List UInt64
  | .addFinite => [0x3ff8000000000000, 0x4002000000000000]
  | .addHalfUlp => [0x3ff0000000000000, 0x3ca0000000000000]
  | .mulFinite => [0xbff8000000000000, 0x4002000000000000]
  | .mulSubnormal => [0x0010000000000000, 0x3fe0000000000000]
  | .mulNegativeZero => [0x8000000000000000, 0x4000000000000000]
  | .boxNaNPayload => [0x7ff8123456789abc]
  | .boxUInt64 => [0xfedcba9876543210]

def Scenario.result : Scenario → UInt64
  | .addFinite => 0x400e000000000000
  | .addHalfUlp => 0x3ff0000000000000
  | .mulFinite => 0xc00b000000000000
  | .mulSubnormal => 0x0008000000000000
  | .mulNegativeZero => 0x8000000000000000
  | .boxNaNPayload => 0x7ff8123456789abc
  | .boxUInt64 => 0xfedcba9876543210

def Scenario.kind : Scenario → BoxedScalarKind
  | .boxUInt64 => .uint64
  | _ => .float

private def Scenario.sourceValue (scenario : Scenario) (bits : UInt64) : Value :=
  match scenario with
  | .boxUInt64 => .scalar (.uint64 bits)
  | _ => floatValue bits

private def Scenario.initial (scenario : Scenario) : MachineState :=
  initialState program scenario.entry (scenario.operands.map scenario.sourceValue).toArray

/-- The source returns the observed raw bits and leaves one live box with the
same payload at the first semantic heap location. -/
def Scenario.SourceReturns (scenario : Scenario) : Prop :=
  let value := scenario.sourceValue scenario.result
  ∃ observation, ExecEvaluates floatExternals scenario.initial observation ∧
    observation.outcome = .returned value ∧
    observation.heap = [(0, { object := .boxed scenario.kind.semanticType value })]

private def Scenario.observation (scenario : Scenario) : Observation :=
  match run 16 floatExternals scenario.initial with
  | .done observation => observation
  | .outOfFuel _ => default

set_option maxRecDepth 8192
set_option pp.maxSteps 350
set_option cbv.maxSteps 8000000
set_option maxHeartbeats 6000000

private theorem sourceReturns (scenario : Scenario) : scenario.SourceReturns := by
  refine ⟨scenario.observation, run_done_sound _ _ 16 _ ?_, ?_, ?_⟩ <;>
    cases scenario <;> as_aux_lemma => cbv

private def Scenario.index : Scenario → Nat
  | .addFinite | .addHalfUlp => 0
  | .mulFinite | .mulSubnormal | .mulNegativeZero => 1
  | .boxNaNPayload => 2
  | .boxUInt64 => 3

def Scenario.wasmValue (scenario : Scenario) (bits : UInt64) : Wasm.Value :=
  match scenario with
  | .boxUInt64 => .i64 bits
  | _ => .f64 bits

/-- Talos consumes physical arguments in stack order. -/
def Scenario.arguments (scenario : Scenario) : List Wasm.Value :=
  scenario.operands.reverse.map scenario.wasmValue

/-- The complete live box header, exact payload, and allocator frontier after one invocation. -/
def BoxImage (final : Wasm.Store Unit) (kind : BoxedScalarKind) (bits : UInt64) : Prop :=
  let address := UInt32.ofNat heapBase
  let size := align8 (headerBytes + target.semanticSlotBytes)
  let word (offset : Nat) := final.mem.read32 (address + UInt32.ofNat offset)
  word headerKindOffset = ObjectKind.boxed.code ∧
  word headerFlagsOffset = liveFlag ∧
  word headerRefCountOffset = 1 ∧
  word headerAllocationBytesOffset = UInt32.ofNat size ∧
  word headerAux0Offset = kind.code ∧
  word headerAux1Offset = UInt32.ofNat kind.payloadBytes ∧
  word headerAux2Offset = 0 ∧ word headerAux3Offset = 0 ∧
  final.mem.read64 (address + UInt32.ofNat headerBytes) = bits ∧
  final.globals.globals[0]? = some (.i32 (UInt32.ofNat (heapBase + size)))

private def Scenario.post (scenario : Scenario) (final : Wasm.Store Unit)
    (values : List Wasm.Value) : Prop :=
  values = [scenario.wasmValue scenario.result] ∧ BoxImage final scenario.kind scenario.result

private instance (scenario : Scenario) (final : Wasm.Store Unit) (values : List Wasm.Value) :
    Decidable (scenario.post final values) := by
  unfold Scenario.post BoxImage
  infer_instance

private def Scenario.check (scenario : Scenario) : Wasm.Result Unit → Bool
  | .Success values final => decide (scenario.post final values)
  | _ => false

attribute [local cbv_eval] Wasm.execOne.eq_def

private def Scenario.Checked (s : Scenario) : Prop :=
  s.check (Wasm.run 16 decoded s.index decoded.initialStore s.arguments .empty) = true

private theorem addFiniteChecked : Scenario.addFinite.Checked := by cbv

private theorem addHalfUlpChecked : Scenario.addHalfUlp.Checked := by cbv

private theorem mulFiniteChecked : Scenario.mulFinite.Checked := by cbv

private theorem mulSubnormalChecked : Scenario.mulSubnormal.Checked := by cbv

private theorem mulNegativeZeroChecked : Scenario.mulNegativeZero.Checked := by cbv

private theorem boxNaNPayloadChecked : Scenario.boxNaNPayload.Checked := by cbv

private theorem boxUInt64Checked : Scenario.boxUInt64.Checked := by cbv

private theorem executed (scenario : Scenario) : scenario.Checked := by
  cases scenario
  · exact addFiniteChecked
  · exact addHalfUlpChecked
  · exact mulFiniteChecked
  · exact mulSubnormalChecked
  · exact mulNegativeZeroChecked
  · exact boxNaNPayloadChecked
  · exact boxUInt64Checked

private theorem checkedResult (scenario : Scenario) (result : Wasm.Result Unit)
    (checked : scenario.check result = true) :
    ∃ values final, result = .Success values final ∧ scenario.post final values := by
  cases result <;> simp only [Scenario.check, Bool.false_eq_true, decide_eq_true_eq] at checked
  exact ⟨_, _, rfl, checked⟩

private theorem addExport : decoded.findExport addEntry.toString = some 0 := by cbv
private theorem mulExport : decoded.findExport mulEntry.toString = some 1 := by cbv
private theorem floatExport : decoded.findExport floatEntry.toString = some 2 := by cbv
private theorem uint64Export : decoded.findExport uint64Entry.toString = some 3 := by cbv

private def Scenario.Exported (scenario : Scenario) : Prop :=
  decoded.findExport scenario.entry.toString = some scenario.index

private theorem exported (scenario : Scenario) : scenario.Exported := by
  cases scenario
  · exact addExport
  · exact addExport
  · exact mulExport
  · exact mulExport
  · exact mulExport
  · exact floatExport
  · exact uint64Export

/-- The selected export succeeds from the decoded module's initial store with
an empty host environment, returning the expected bits and box. -/
def Scenario.TargetReturns (scenario : Scenario) : Prop :=
  ∃ entry values final, decoded.findExport scenario.entry.toString = some entry ∧
    Wasm.run 16 decoded entry (decoded.initialStore (α := Unit)) scenario.arguments
      Wasm.HostEnv.empty = .Success values final ∧
    values = [scenario.wasmValue scenario.result] ∧ BoxImage final scenario.kind scenario.result

/-- On each scenario the interpreter and decoded binary agree on the result bits
and the payload and layout of the box left behind in linear memory. -/
theorem residentFloatWasmBytesPreservation (scenario : Scenario) :
    scenario.SourceReturns ∧ scenario.TargetReturns := by
  have checked := executed scenario
  unfold Scenario.Checked at checked
  obtain ⟨values, final, execution, post⟩ := checkedResult scenario
    (Wasm.run 16 decoded scenario.index (decoded.initialStore (α := Unit))
      scenario.arguments .empty) checked
  exact ⟨sourceReturns scenario, scenario.index, values, final, exported scenario, execution, post⟩

end FirBlueprint.Targets.ResidentFloatWasmBytes
