module

public import FirTalos.Binary.HostedInstanceRuns
public import FirTalos.Binary.LinkerClosureTables
public import FirTalos.Binary.HostedClosureMatches
import all FirTalos.Binary.HostedInstanceRuns
import all Fir.Wasm.Emit.ResidentRuntime

/-!
# Closure dispatch at the unrenamed hosted entry

The emitter selects the helper by dispatch index, arity and capture count.
Only the linked table contains renamed targets. The hosted state and the
successful host call keep the original names throughout.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness FirTalos.Resident.Reuse
open FirTalos.GenericTargetMachine Fir.Compiler.Primitives FirTalos.Linker
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledTransport FirTalos.Binary.CompiledDecode

open Fir.Wasm.Emit.ResidentRuntime (closureMatchFunction)
open private no_slots from FirTalos.Binary.HostedInstanceRuns

variable {program : ImpureProgram} {entries : Array Name} {entry : Name}
  {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
  {fn : Name} {arity fixed : Nat}

/-- Link-time renaming preserves the actual match function, including
its name, immediate target index and call to the ownership helper. -/
theorem compiled_match_emission
    (ok : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (op : RuntimeOp.closureMatches fn arity fixed ∈ art.source.runtimeOperations) :
    art.source.closureDispatch.toList.Nodup ∧
      closureMatchFunction art.linked.closureDispatch true
        (.closureMatches (BinaryNames.reference art.source fn) arity fixed) =
      closureMatchFunction art.source.closureDispatch true (.closureMatches fn arity fixed) := by
  let ρ := BinaryNames.reference art.source
  have mem : fn ∈ art.source.closureDispatch :=
    ((Renaming.lowered (compileBinaryArtifact_source ok)).declared op).1 _ rfl
  have names := (FirTalos.Binary.ClosureTables.compiled ok).2
  have unique : (art.source.closureDispatch.toList.map ρ).Nodup := by
    rw [← show art.linked.closureDispatch.toList = art.source.closureDispatch.toList.map ρ from names]
    exact ((Renaming.names_iff _).mp (Renaming.valid_shape d.valid).1).2.1
  have linked : art.linked.closureDispatch = art.source.closureDispatch.map ρ :=
    Array.toList_inj.mp (by simpa only [Array.toList_map] using names)
  have coord : closureMatchCoordinate? art.linked.closureDispatch
      (.closureMatches (ρ fn) arity fixed) =
      closureMatchCoordinate? art.source.closureDispatch (.closureMatches fn arity fixed) := by
    rw [linked]
    exact congrArg (Option.map fun i => (i, arity, fixed)) (Renaming.resolve_ren unique mem)
  refine ⟨List.Pairwise.of_map (S := (· ≠ ·)) ρ (fun _ _ => mt (congrArg ρ)) unique, ?_⟩
  unfold closureMatchFunction closureMatchName?
  simp only [show BinaryNames.reference art.source = ρ from rfl, coord]
  have hit : (art.source.closureDispatch.findIdx? (· == fn)).isSome = true := by
    rw [Array.findIdx?_isSome]
    simpa using Array.mem_iff_getElem.mp mem
  obtain ⟨idx, pos⟩ := Option.isSome_iff_exists.mp hit
  simp only [closureMatchCoordinate?, pos, Option.map_some]

/-- Both machines start with the same closure numbering. The hosted
machine is initialized from the compiled artifact and binary input.
In particular its globals need no additional precondition. -/
theorem compiled_closure_entry
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table} {a : Store Host}
    {observe : ConcreteExternalEvent → Option Observed}
    {externals : ConcreteExternalImpl}
    (ok : compileBinaryArtifact program entries = .ok art)
    (hosted : CompiledArtifact FirTalos.hostedBackend program entries entry)
    (empty : art.source.initializers = #[])
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (start : a = initializeInstance hosted.artifact (binaryHostedInit art rows blocks init) externals) :
    a.globals.globals = [] ∧ ∃ k, HeapStart art.linked k ∧
      HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) k
        init.world art.source.closureDispatch art.source.closureDescriptors
        (ReportImage (translated art.linked rows) observe)
        a (binaryInitialStore (translated art.linked rows) [] init) := by
  obtain ⟨link, same, _⟩ := EntryLink.compiled ok hosted empty
  subst a
  rw [initializeInstance_empty link.empty]
  have bare := no_slots link
  have g : (entryStore hosted.artifact (binaryHostedInit art rows blocks init)
      externals).globals.globals = [] := bare
  refine ⟨g, compiled_hostedStoreRel_start ok d related rfl rfl rfl ?_ ?_ rfl ?_ ?_ ?_⟩
  · change hosted.artifact.symbolic.closureDispatch = _
    rw [same]
  · change hosted.artifact.symbolic.closureDescriptors = _
    rw [same]
  · simp [g]
  · simp [g]
  · simp [g]

end FirTalos.Linking
