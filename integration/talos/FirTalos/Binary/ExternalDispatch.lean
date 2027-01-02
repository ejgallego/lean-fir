module

public import FirTalos.Binary.ExternalCore
public import FirTalos.Binary.ExternalOperations
public import FirTalos.Binary.ExternalLayout

/-!
# One mixed operation table for refinement and resource safety
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open Fir.Wasm.Emit.ResidentAllocator (setFrontierName)
open Headroom

/-- Every external row is covered by the chosen family. -/
theorem ExternalImports.supported {Ext : Name → Prop} {source : Fir.Wasm.Module}
    (imports : ExternalImports Ext source) {l : Nat} {i : Fir.Wasm.Import} {name : Name}
    (found : source.imports[l]? = some i) (key : i.key = .external name) :
    Ext name := by
  rcases imports i (Array.mem_of_getElem? found) with ⟨_, other, _⟩ | ⟨_, other, ext⟩
  · rw [key] at other
    cases other
  · rw [key] at other
    cases other
    exact ext

set_option maxHeartbeats 800000 in
/-- The same per-import operation handles the reporting store and the
bounded store. In particular there is no second room-specific external
implementation premise. -/
theorem ExtPlaced.operations
    {Ext : Name → Prop} {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} {hosted : HostedArtifact} {code : Linker.Code}
    {ρ : Nat → Nat} {rows : List Wasm.Function} {decoded : Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {tgt : TargetOracle}
    (placed : ExtPlaced Ext art hosted code ρ tgt)
    (compiled : compileBinaryArtifact program entries = .ok art)
    (imports : ExternalImports Ext art.source)
    (installed : ∀ j l srcImp op q,
      (Linker.table (prepare art.source) art.linked code ρ).code j l q →
      art.source.imports[l]? = some srcImp → srcImp.key = .runtime op →
      CoreOpSpec art ((Linker.table (prepare art.source) art.linked code ρ).shape j) op q)
    (same : hosted.symbolic = art.source)
    (tables : Renaming.Tables art.source (prepare art.source) (reference art.source))
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (d : Decoded art.linked art.bytes rows decoded) (init : TargetInit) :
    PinnedResidentOperations art hosted code ρ rows hosts tgt init ∧
    PinnedRoomOperations art hosted code ρ rows hosts tgt init := by
  have exports := Binary.CompilerExports.compileBinaryArtifact_success_has_linked_exports _ _ _ compiled
  have setter : setFrontierName ∈ art.linked.exports := by
    rw [exports.2.2.1]
    simp [Fir.Wasm.Emit.ResidentLinker.allocatorExports]
  have source : ExternalImports Ext hosted.symbolic := same.symm ▸ imports
  have runtime := fun j l srcImp op q hit (atRow : hosted.symbolic.imports[l]? = some srcImp) key =>
    installed j l srcImp op q hit (by rw [same] at atRow; exact atRow) key
  constructor
  · refine pinnedResidentOperations_of_core_external (Ext := Ext) d same tables resolved setter
      (compiled_ships compiled) source.supported runtime ?_
    intro g heap _ _ _ j l imp q name i hit orig adapted key ext
    exact placed.operation compiled d same resolved i hit orig adapted key ext heap scalarStore_resident
  · refine pinnedRoomOperations_of_core_external (Ext := Ext) d same tables resolved setter
      (compiled_ships compiled) source.supported runtime ?_
    intro g heap _ _ _ j l imp q name i hit orig adapted key ext
    exact placed.operation compiled d same resolved i hit orig adapted key ext heap scalarStore_room

end FirTalos.Linking
