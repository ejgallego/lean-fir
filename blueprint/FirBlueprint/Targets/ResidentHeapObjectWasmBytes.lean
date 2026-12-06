import FirBlueprint.Targets.ResidentHeapObjectWasmBytesLink
import FirBlueprint.Targets.ScalarFragmentUniversal

/-! The `UInt64` box/constructor path from source execution to decoded Wasm. -/

namespace FirBlueprint.Targets.ResidentHeapObjectWasmBytes

open Fir.LeanIR.Impure
open Fir.Wasm.Concrete
open FirTalos.Concrete
open ScalarFragment.Examples

private theorem execObservationUnique
    {externals : ExternalImpl} {initial : MachineState} {left right : Observation}
    (l : ExecEvaluates externals initial left) (r : ExecEvaluates externals initial right) :
    left = right := by
  obtain ⟨_, final, steps, done⟩ := l
  obtain ⟨count', last, steps', done'⟩ := r
  induction steps generalizing count' last with
  | refl =>
    cases steps' with
    | refl => exact ExecResult.done.inj (done.symm.trans done')
    | step head _ => rw [done] at head; contradiction
  | step head _ ih =>
    cases steps' with
    | refl => rw [done'] at head; contradiction
    | step head' tail' =>
      cases ExecResult.next.inj (head.symm.trans head')
      exact ih done _ _ tail' done'

theorem sourceReturns (x : UInt64) :
    ∃ observation,
      ExecEvaluates rejectExternals
        (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 x)]) observation ∧
      observation.outcome = .returned (.scalar (.uint64 x)) := by
  exact ⟨_, run_done_sound _ _ _ _
    (ScalarFragment.Examples.uint64BoxRoundTripSourceTrace x).run_eq, rfl⟩

/-- All static certificates for the closed binary, up to its named entry. -/
structure ClosedBinary (image : Fir.Wasm.Module) (adapted : FirTalos.AdaptedModule)
    (bytes : ByteArray) (decoded : Wasm.Module) (entry : Nat) : Prop where
  valid : Fir.Wasm.validateModule image = .ok ()
  adapt : FirTalos.adapt image = .ok adapted
  encode : Fir.Wasm.Emit.encodeValidated image = .ok bytes
  header : bytes.extract 0 8 = ByteArray.mk #[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]
  decode : WasmBinaryDecoder.decodeWasmModule bytes = .ok decoded
  noImports : decoded.imports = []
  memory : decoded.memory = adapted.wasmModule.memory
  exported : decoded.findExport roundTripEntry.toString = some entry

/-- The allocated and read-back objects accompany an exact i64 return. -/
def ReturnsWithHeap (image : Fir.Wasm.Module) (decoded : Wasm.Module)
    (entry : Nat) (x : UInt64) : Prop :=
  ∃ finalMemory finalStore,
    ResidentAllocatorRel finalMemory finalStore 0 ∧
    finalMemory.heapCursor = heapBase + boxScalarAllocationBytes + constructorAllocationBytes someInfo ∧
    RoundTripHeapImage x finalMemory ∧
    Wasm.TerminatesWith (Wasm.HostEnv.empty : Wasm.HostEnv Host) decoded entry
      (initialStore image decoded) [.i64 x]
      (fun final values => final = finalStore ∧ values = [.i64 x])

/-- The checked closed image preserves all returning source executions. -/
theorem uint64BoxCtorClosedWasmBytesPreservation :
    ∃ adapted bytes decoded entry,
      ClosedBinary linked adapted bytes decoded entry ∧
      ∀ (x : UInt64) {observation value},
        ExecEvaluates rejectExternals
          (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 x)]) observation →
        observation.outcome = .returned value →
        value = .scalar (.uint64 x) ∧ ReturnsWithHeap linked decoded entry x := by
  obtain ⟨bytes, decoded, encode, header, decode, noImports, memory, exported,
    ⟨installed⟩, initial, capacity⟩ := linkedBinary
  refine ⟨target, bytes, decoded, 0,
    ⟨linkedValid, adapted, encode, header, decode, noImports, memory, exported⟩, ?_⟩
  intro x observation value evaluates returned
  obtain ⟨expected, evaluates', returned'⟩ := sourceReturns x
  have eq := execObservationUnique evaluates evaluates'
  rw [eq, returned'] at returned
  exact ⟨(Outcome.returned.inj returned).symm,
    roundTripExecution installed (env := Wasm.HostEnv.empty) initial capacity x⟩

/-- Compose with the production linker once its exact output equation is
available. The tag and projection rewrites in the production linker are
opaque partial definitions in the kernel. -/
theorem uint64BoxCtorRoundTripWasmBytesPreservation_of_link
    (link : Fir.Wasm.Emit.ResidentLinker.linkModule
      (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy roundTripSymbolic #[roundTripEntry])
      roundTripSymbolic = .ok linked) :
    ∃ symbolic image adapted bytes decoded entry,
      Fir.Wasm.lowerSupported roundTripProgram = .ok symbolic ∧
      Fir.Wasm.Emit.ResidentLinker.linkModule
        (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy symbolic #[roundTripEntry])
        symbolic = .ok image ∧
      ClosedBinary image adapted bytes decoded entry ∧
      ∀ (x : UInt64) {observation value},
        ExecEvaluates rejectExternals
          (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 x)]) observation →
        observation.outcome = .returned value →
        value = .scalar (.uint64 x) ∧ ReturnsWithHeap image decoded entry x := by
  obtain ⟨adapted, bytes, decoded, entry, binary, preserves⟩ :=
    uint64BoxCtorClosedWasmBytesPreservation
  exact ⟨roundTripSymbolic, linked, adapted, bytes, decoded, entry,
    roundTripLowered, link, binary, preserves⟩

/-- A concrete full-width input exercises the closed binary and both objects. -/
theorem uint64BoxCtorClosedWasmBytes_word :
    ∃ adapted bytes decoded entry,
      ClosedBinary linked adapted bytes decoded entry ∧
      ReturnsWithHeap linked decoded entry 0xfedcba9876543210 := by
  obtain ⟨adapted, bytes, decoded, entry, binary, preserves⟩ :=
    uint64BoxCtorClosedWasmBytesPreservation
  obtain ⟨_, runs, returned⟩ := sourceReturns 0xfedcba9876543210
  exact ⟨adapted, bytes, decoded, entry, binary, (preserves _ runs returned).2⟩

theorem uint64BoxCtorRoundTripWasmBytes_word_of_link
    (link : Fir.Wasm.Emit.ResidentLinker.linkModule
      (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy roundTripSymbolic #[roundTripEntry])
      roundTripSymbolic = .ok linked) :
    ∃ symbolic image adapted bytes decoded entry,
      Fir.Wasm.lowerSupported roundTripProgram = .ok symbolic ∧
      Fir.Wasm.Emit.ResidentLinker.linkModule
        (Fir.Wasm.Emit.ResidentLinker.closedApplicationAvailablePolicy symbolic #[roundTripEntry])
        symbolic = .ok image ∧
      ClosedBinary image adapted bytes decoded entry ∧
      ReturnsWithHeap image decoded entry 0xfedcba9876543210 := by
  obtain ⟨adapted, bytes, decoded, entry, binary, returns⟩ := uint64BoxCtorClosedWasmBytes_word
  exact ⟨roundTripSymbolic, linked, adapted, bytes, decoded, entry, roundTripLowered, link, binary, returns⟩

end FirBlueprint.Targets.ResidentHeapObjectWasmBytes
