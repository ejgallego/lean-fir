import Fir.Validation.LCNF
import FirBlueprint.Targets.ResidentByteArrayWasmBytesBinary

/-! Source-to-byte witnesses for the checked resident ByteArray helpers. -/

namespace FirBlueprint.Targets.ResidentByteArrayWasmBytes

open Fir LeanIR.Impure Fir.Wasm.Concrete

open private externalNat externalUInt8 externalByteArrayCell externalByteArray byteArraySizeExternal
  from Fir.Validation.LCNF

private def respond (runtime : RuntimeState) (value : Value) : ExternalResponse :=
  { value, heap := runtime.heap, nextLocation := runtime.nextLocation, world := runtime.world }

/-- The interpreter's ByteArray primitives for this fixture. The source heap
carries the logical byte contents. The resident allocation capacity and
frontier are checked separately in the Wasm store. -/
def byteArrayExternals : ExternalImpl where
  call request runtime := do
    if request.name == ``ByteArray.emptyWithCapacity then
      let [capacity] := request.args.toList | throw (.arityMismatch 1 request.args.size)
      let capacity ← externalNat request runtime capacity
      let (runtime, reference) := alloc runtime (.byteArray (ByteArray.emptyWithCapacity capacity).data)
      return respond runtime (.object reference)
    else if request.name == ``ByteArray.push then
      let [array, value] := request.args.toList | throw (.arityMismatch 2 request.args.size)
      let (location, cell, bytes) ← externalByteArrayCell request runtime array
      let byte ← externalUInt8 request value
      let pushed := (ByteArray.mk bytes).push byte
      if !cell.persistent && cell.rc == 1 then
        let runtime ← setCell runtime location { cell with object := .byteArray pushed.data }
        return respond runtime array
      let runtime ← if cell.persistent then pure runtime else decLocation runtime location
      let (runtime, reference) := alloc runtime (.byteArray pushed.data)
      return respond runtime (.object reference)
    else if request.name == ``ByteArray.size then byteArraySizeExternal request runtime
    else if request.name == ``ByteArray.uget then
      let [array, .usize index, .erased] := request.args.toList
        | throw (.externalFailure request.name "expected a byte array, USize index and erased proof")
      let bytes := ByteArray.mk (← externalByteArray request runtime array)
      -- Impure runtime USize values carry the Lean64 index as a UInt64.
      if h : index.toNat < bytes.size then
        return respond runtime (.scalar (.uint8 (bytes.get index.toNat h)))
      throw (.externalFailure request.name "ByteArray.uget index out of bounds")
    else throw (.externalFailure request.name "unsupported ByteArray primitive")

/-- The two push paths, with reads before and after a payload copy. -/
inductive Scenario where
  | sizeWithRoom
  | sizeAfterGrowth
  | readFirstAfterGrowth
  | readSecondWithRoom

def Scenario.entry : Scenario → Lean.Name
  | .sizeWithRoom | .sizeAfterGrowth => sizeEntry
  | .readFirstAfterGrowth | .readSecondWithRoom => readEntry

def Scenario.grows : Scenario → Bool
  | .sizeAfterGrowth | .readFirstAfterGrowth => true
  | .sizeWithRoom | .readSecondWithRoom => false

def Scenario.initialCapacity (scenario : Scenario) : UInt64 :=
  if scenario.grows then 1 else 8

def Scenario.index : Scenario → Option UInt64
  | .readFirstAfterGrowth => some 0
  | .readSecondWithRoom => some 1
  | .sizeWithRoom | .sizeAfterGrowth => none

def Scenario.address (scenario : Scenario) : UInt32 :=
  if scenario.grows then 1064 else 1024

def Scenario.capacity (scenario : Scenario) : UInt32 :=
  if scenario.grows then 4 else 8

def Scenario.frontier (scenario : Scenario) : UInt32 :=
  if scenario.grows then 1104 else 1064

def Scenario.payload : Scenario → ByteArray
  | .sizeWithRoom | .readFirstAfterGrowth => ⟨#[127, 255]⟩
  | .sizeAfterGrowth | .readSecondWithRoom => ⟨#[128, 231]⟩

/-- At each read the same in-bounds index also denotes the corresponding
`ByteArray.get!` result. The resident import used by the fixture is `uget`. -/
def Scenario.result (scenario : Scenario) : Value :=
  match scenario.index with
  | none => .object (.tagged scenario.payload.size.toUInt64)
  | some index => .scalar (.uint8 (scenario.payload.get! index.toNat))

private def Scenario.initial (scenario : Scenario) : MachineState :=
  let args := #[.object (.tagged scenario.initialCapacity),
    .scalar (.uint8 scenario.payload[0]!), .scalar (.uint8 scenario.payload[1]!)]
  initialState program scenario.entry (args ++ (scenario.index.toArray.map Value.usize))

/-- The source interpreter returns a tagged size or byte and leaves its
two-byte payload live. -/
def Scenario.SourceReturns (scenario : Scenario) : Prop :=
  ∃ observation, ExecEvaluates byteArrayExternals scenario.initial observation ∧
    observation.outcome = .returned scenario.result ∧
    findCell? observation.heap 0 = some
      { object := .byteArray scenario.payload.data, rc := 1, live := true, persistent := false }

/-- The packed payload, full live header, original object's release on
growth, and exact allocator frontier. -/
def Scenario.StoreMatches (scenario : Scenario) (final : Wasm.Store Unit) : Prop :=
  let address := scenario.address
  let word (offset : Nat) := final.mem.read32 (address + UInt32.ofNat offset)
  word headerKindOffset = ObjectKind.byteArray.code ∧
  word headerFlagsOffset = liveFlag ∧
  word headerRefCountOffset = 1 ∧
  word headerAllocationBytesOffset = 40 ∧
  word headerAux0Offset = Fir.Wasm.Emit.ResidentByteArray.byteArrayMarker ∧
  word headerAux1Offset = scenario.payload.size.toUInt32 ∧
  word headerAux2Offset = scenario.capacity ∧ word headerAux3Offset = 0 ∧
  final.mem.read8 (address + headerBytes.toUInt32) = scenario.payload[0]! ∧
  final.mem.read8 (address + headerBytes.toUInt32 + 1) = scenario.payload[1]! ∧
  (scenario.grows = true →
    final.mem.read32 (1024 + headerKindOffset.toUInt32) = ObjectKind.freed.code) ∧
  final.globals.globals[0]? = some (.i32 scenario.frontier)

private instance (scenario : Scenario) (final : Wasm.Store Unit) :
    Decidable (scenario.StoreMatches final) := by
  unfold Scenario.StoreMatches
  infer_instance

/-- Talos takes arguments in stack order. USize is an i64 and UInt8 is an i32. -/
def Scenario.arguments (scenario : Scenario) : List Wasm.Value :=
  (scenario.index.toList.map Wasm.Value.i64) ++
    [.i32 scenario.payload[1]!.toUInt32, .i32 scenario.payload[0]!.toUInt32,
      .i32 (2 * scenario.initialCapacity.toUInt32 + 1)]

def Scenario.wasmResult (scenario : Scenario) : UInt32 :=
  match scenario.index with
  | none => 2 * scenario.payload.size.toUInt32 + 1
  | some index => (scenario.payload.get! index.toNat).toUInt32

private def Scenario.entryIndex : Scenario → Nat
  | .sizeWithRoom | .sizeAfterGrowth => 0
  | .readFirstAfterGrowth | .readSecondWithRoom => 1

private def Scenario.successful (scenario : Scenario) : Wasm.Result Unit → Bool
  | .Success values final => decide (values = [.i32 scenario.wasmResult] ∧ scenario.StoreMatches final)
  | _ => false

private def Scenario.Check (scenario : Scenario) : Prop :=
  scenario.successful
    (Wasm.run 64 decoded scenario.entryIndex decoded.initialStore scenario.arguments .empty) = true

private theorem terminates (scenario : Scenario) (check : scenario.Check) :
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded scenario.entryIndex
      decoded.initialStore scenario.arguments (fun final values =>
        values = [.i32 scenario.wasmResult] ∧ scenario.StoreMatches final) := by
  unfold Scenario.Check at check
  generalize equation :
    Wasm.run 64 decoded scenario.entryIndex (decoded.initialStore (α := Unit))
      scenario.arguments .empty = result at check
  cases result <;> simp only [Scenario.successful, Bool.false_eq_true, decide_eq_true_eq] at check
  exact .of_run 64 _ _ equation check

attribute [local cbv_eval] Wasm.execOne.eq_def

set_option maxRecDepth 8192
set_option pp.maxSteps 200
set_option cbv.maxSteps 6000000
set_option maxHeartbeats 8000000

private theorem scenarioCheck (scenario : Scenario) : scenario.Check := by
  cases scenario <;> as_aux_lemma => cbv

private def Scenario.observation (scenario : Scenario) : Observation :=
  match run 32 byteArrayExternals scenario.initial with
  | .done observation => observation
  | .outOfFuel _ => default

private theorem sourceReturns (scenario : Scenario) : scenario.SourceReturns := by
  refine ⟨scenario.observation, run_done_sound _ _ 32 _ ?_, ?_, ?_⟩ <;>
    cases scenario <;> cbv

/-- The decoded zero-import binary and source interpreter agree on each
fixture invocation, including the final payload, growth, and frontier. -/
theorem residentByteArrayWasmBytesPreservation (scenario : Scenario) :
    scenario.SourceReturns ∧
    ∃ entry, decoded.findExport scenario.entry.toString = some entry ∧
      Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Unit) decoded entry
        decoded.initialStore scenario.arguments (fun final values =>
          values = [.i32 scenario.wasmResult] ∧ scenario.StoreMatches final) := by
  refine ⟨sourceReturns scenario, scenario.entryIndex, ?_, terminates scenario (scenarioCheck scenario)⟩
  cases scenario <;> first | exact exported.1 | exact exported.2

/-- The production encoder emits these exact bytes from the validated fixture image. -/
theorem residentByteArrayFixtureBinary :
    Fir.Wasm.validateModule fixtureImage = .ok () ∧
    Fir.Wasm.Emit.encodeValidated fixtureImage = .ok bytes ∧
    bytes.extract 0 8 = ByteArray.mk Fir.Wasm.Emit.header ∧
    WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded ∧
    decoded.imports = [] ∧ decoded.importedTables = [] ∧
      decoded.importedMemories = [] ∧ decoded.importedGlobals = [] :=
  ⟨valid, encoded, wasmHeader, decodedFromProduction, zeroImports⟩

end FirBlueprint.Targets.ResidentByteArrayWasmBytes
