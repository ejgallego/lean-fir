import FirBlueprint.Targets.NameSpelling
import FirBlueprint.Targets.ResidentLinkFacts
import FirBlueprint.Targets.ResidentHeapObjectWasmBytesLink
import FirBlueprint.Targets.ScalarFragmentUniversal
import FirBlueprint.Targets.ScalarFragmentAcceptance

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

section ProductionLink

open Lean Fir.Wasm Fir.Wasm.Emit
open private validatePolicy availableCallSiteRewrites applyStepsPlanned checkPostconditions
  transform from Fir.Wasm.Emit.ResidentLinker
open private getTagCallSiteRewrite from Fir.Wasm.Emit.ResidentRuntime
open FirBlueprint.Targets.NameSpelling
open FirBlueprint.Targets.ResidentLinkFacts
open private entrySymbolic helperSymbolic projectionSymbolic ctorSymbolic from
  FirBlueprint.Targets.ResidentHeapObjectWasmBytesLink

attribute [local cbv_opaque] Std.HashMap.insert Std.HashMap.insertIfNew Std.HashMap.emptyWithCapacity
  Std.HashSet.insert Std.HashSet.emptyWithCapacity
attribute [local cbv_eval] toString_eval
  Std.HashMap.isEmpty_emptyWithCapacity Std.HashMap.isEmpty_insert
  Std.HashMap.getD_emptyWithCapacity Std.HashMap.getD_insert
  Std.HashMap.get?_emptyWithCapacity Std.HashMap.get?_insert
  Std.HashMap.getElem?_emptyWithCapacity Std.HashMap.getElem?_insert
  Std.HashMap.contains_emptyWithCapacity Std.HashMap.contains_insert
  Std.HashMap.getElem?_insertIfNew Std.HashMap.contains_insertIfNew
  Std.HashSet.contains_emptyWithCapacity Std.HashSet.contains_insert

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option cbv.maxSteps 2000000

/-- Focused closed-application resident-link policy selecting exactly the five
helper families required by `roundTripProgram` (`getTag`, projections,
allocator, constructors, and scalar boxes) with zero imports and dead-code
pruning to the exported entry and allocator surface. -/
def roundTripPolicy : ResidentLinker.Policy := {
  steps := #[.getTag, .readProjections, .allocator, .constructors, .scalarBoxesAvailable]
  validateEachStep := false
  requireResidentMemory := true
  requireZeroImports := true
  requireNoRuntimeOperations := true
  publicExports := some (#[roundTripEntry] ++ ResidentLinker.allocatorExports) }

private def rtUnpruned : Fir.Wasm.Module := {
  linked with
  functions := #[entrySymbolic, helperSymbolic, ResidentRuntime.getTagFunction, projectionSymbolic] ++
    ResidentAllocator.functions 0 ++
    #[ctorSymbolic, ResidentScalarBox.boxUInt64Function, ResidentScalarBox.unboxUInt64Function]
  exports := roundTripSymbolic.exports ++ #[ResidentRuntime.getTagName, projectionSymbolic.name] ++
    ResidentAllocator.helperNames ++
    #[ResidentConstructor.constructorName 0, ResidentScalarBox.boxUInt64Name,
      ResidentScalarBox.unboxUInt64Name] }

private theorem rtPolicyValid : validatePolicy roundTripPolicy = .ok () := by cbv

private theorem rtRewrites :
    availableCallSiteRewrites roundTripPolicy.steps roundTripSymbolic =
      #[getTagCallSiteRewrite] := by cbv

private theorem rtValidateRewrites :
    ResidentCallSite.validateRewrites #[getTagCallSiteRewrite] roundTripSymbolic =
      .ok () := by cbv

private theorem rtRefine :
    ({ roundTripSymbolic with
      functions := roundTripSymbolic.functions.map
        (ResidentCallSite.refineFunctionLocals #[getTagCallSiteRewrite]) } : Fir.Wasm.Module) =
      roundTripSymbolic := by cbv

private theorem rtNoReleases : roundTripPolicy.steps.contains .releases = false := by cbv

private theorem rtSteps :
    applyStepsPlanned roundTripPolicy.steps.toList #[] roundTripSymbolic = .ok rtUnpruned := by
  cbv

private def rtPublicNames : Array Name := #[roundTripEntry] ++ ResidentLinker.allocatorExports

private def rtVisitedNames : List Name :=
  (explore (callGraph rtUnpruned.functions) 100 rtPublicNames.toList []).getD []

private theorem rtReach :
    explore (callGraph rtUnpruned.functions) 100 rtPublicNames.toList [] = some rtVisitedNames := by
  cbv

private theorem rtPublished :
    ∀ n ∈ rtPublicNames, rtUnpruned.exports.contains n = true := by
  apply Array.all_eq_true'.mp
  cbv

private theorem rtRoots :
    ∀ n ∈ rtPublicNames, (callMap rtUnpruned.functions).contains n = true := by
  intro n hn
  have look := mapLookup rtUnpruned.functions n
  have ok : rtPublicNames.all (fun x => ((callGraph rtUnpruned.functions).lookup x).isSome) = true := by cbv
  have h := Array.all_eq_true'.mp ok n hn
  rw [← look, Option.isSome_map] at h
  simpa using h

private theorem rtPruned :
    ResidentDeadCode.pruneToExports rtUnpruned rtPublicNames false = .ok linked := by
  rw [pruneGraph rtUnpruned rtPublicNames rtVisitedNames rfl rfl rtPublished rtRoots
    (fun i v empty => explore_correct (callGraph rtUnpruned.functions) 100 rtPublicNames.toList []
      rtVisitedNames (callMap rtUnpruned.functions) i v empty
      (fun n _ => mapLookup rtUnpruned.functions n) rtReach)]
  have kept : rtUnpruned.functions.filter (fun f => rtVisitedNames.contains f.name) = linked.functions := by cbv
  have ops : Fir.Wasm.collectRuntimeOps linked.functions = #[] := by cbv
  rw [kept]
  change Except.ok (recollect linked) = Except.ok linked
  simp only [recollect, ops]
  rfl

private theorem rtPostconditions : checkPostconditions roundTripPolicy linked = .ok () := by
  simp only [checkPostconditions, linkedValid]
  cbv

/-- Production resident linking of `roundTripSymbolic` under `roundTripPolicy`
produces the exact zero-import closed heap-allocating module `linked`. -/
theorem roundTripLinked :
    ResidentLinker.linkModule roundTripPolicy roundTripSymbolic = .ok linked := by
  have valid : validateModule roundTripSymbolic = .ok () :=
    roundTripCompilerAcceptance.2.1
  have planned : roundTripPolicy.validateEachStep = false := rfl
  have pubExp : roundTripPolicy.publicExports = some rtPublicNames := rfl
  unfold ResidentLinker.linkModule
  simp only [rtPolicyValid, valid, rtRewrites, rtValidateRewrites, rtRefine, rtNoReleases,
    planned, pubExp, Bool.false_eq_true, ↓reduceIte, Except.mapError, Bind.bind,
    Except.bind, Pure.pure, Except.pure, rtSteps, transform, rtPruned, rtPostconditions]

/-- Unconditional end-to-end zero-import binary preservation for heap-allocating
`UInt64` boxing, `Option.some` constructor allocation, tag dispatch, field
projection, and unboxing from LCNF source through production lowering, resident
linking, encoding, and decoding under `Wasm.HostEnv.empty`. -/
theorem uint64BoxCtorRoundTripWasmBytesPreservation :
    ∃ symbolic image adapted bytes decoded entry,
      Fir.Wasm.lowerSupported roundTripProgram = .ok symbolic ∧
      Fir.Wasm.Emit.ResidentLinker.linkModule roundTripPolicy symbolic = .ok image ∧
      ClosedBinary image adapted bytes decoded entry ∧
      ∀ (x : UInt64) {observation value},
        ExecEvaluates rejectExternals
          (initialState roundTripProgram roundTripEntry #[.scalar (.uint64 x)]) observation →
        observation.outcome = .returned value →
        value = .scalar (.uint64 x) ∧ ReturnsWithHeap image decoded entry x := by
  obtain ⟨adapted, bytes, decoded, entry, binary, preserves⟩ :=
    uint64BoxCtorClosedWasmBytesPreservation
  exact ⟨roundTripSymbolic, linked, adapted, bytes, decoded, entry,
    roundTripLowered, roundTripLinked, binary, preserves⟩

/-- Unconditional concrete zero-import execution at `0xfedcba9876543210` across
production lowering, resident linking, binary encoding, and decoding. -/
theorem uint64BoxCtorRoundTripWasmBytes_word :
    ∃ symbolic image adapted bytes decoded entry,
      Fir.Wasm.lowerSupported roundTripProgram = .ok symbolic ∧
      Fir.Wasm.Emit.ResidentLinker.linkModule roundTripPolicy symbolic = .ok image ∧
      ClosedBinary image adapted bytes decoded entry ∧
      ReturnsWithHeap image decoded entry 0xfedcba9876543210 := by
  obtain ⟨adapted, bytes, decoded, entry, binary, returns⟩ := uint64BoxCtorClosedWasmBytes_word
  exact ⟨roundTripSymbolic, linked, adapted, bytes, decoded, entry,
    roundTripLowered, roundTripLinked, binary, returns⟩

end ProductionLink

end FirBlueprint.Targets.ResidentHeapObjectWasmBytes
