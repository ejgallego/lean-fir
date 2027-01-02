module

public import FirTalos.Binary.ExternalWarmPinned
public import FirTalos.Binary.ExternalCombined

/-!
# Runtime helpers and private declarations on the warm routed table

The compiled binary provides the cache, marker and allocation placements.
The hosted table supplies the actual import indices. Its external handler
is fixed at entry and preserved on each successful operation, including
ones that adjust a persistent cache floor.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Compiler.Contract FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Linker (HeapStart)
open Headroom

open FirTalos.Binary.ExternalSlots FirTalos.HostedTrace
open Fir.Wasm.Emit.ResidentLinker (isTailCallStep)

variable {art : BinaryArtifact} {hosted : HostedArtifact} {before : Fir.Wasm.Module}
  {program : ImpureProgram} {entries : Array Name} {rows : List Wasm.Function} {decoded : Wasm.Module}
  {p s : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat} {g₀ : Nat}
  {dsc : Fir.Wasm.Emit.ResidentPanicReport.Descriptor} {hosts : FirTalos.Concrete.ResolvedHosts}
  {Ext : Name → Prop} {tgt : TargetOracle}

/-- A single table serves both a reporting run and the proof excluding
exhaustion. Neither operation requires a cold start. -/
theorem WarmImports.mixed (imports : WarmImports art hosted before)
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (placed : CoreCachePlaced entries art p s dsc c ρ g₀)
    (decl : ExtPlaced Ext { art with source := hosted.symbolic } hosted c ρ tgt)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (clean : Linker.GetTagCallersClean before)
    (ops : ∀ i ∈ art.source.imports,
      (∃ op, i.key = .runtime op ∧ ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) ∨
        ∃ n, i.key = .external n ∧ Ext n)
    (init : TargetInit) (slots : List Name) :
    PinnedInstanceOperationsAt before art hosted c ρ rows hosts tgt init slots ∧
      PinnedRoomOperationsWarmAt before art hosted c ρ rows hosts tgt init slots := by
  have classify : ∀ {k : Nat} {i : Fir.Wasm.Import}, hosted.symbolic.imports[k]? = some i →
      (∃ op, i.key = .runtime op ∧ ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) ∨
        ∃ n, i.key = .external n ∧ Ext n := by
    intro k i at_
    rw [imports.same] at at_
    exact ops i (Array.mem_of_getElem? at_)
  constructor
  · intro g heap reading writing allocating j l imp q hit imported
    obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at imported
    rcases classify srcAt with ⟨op, key, one⟩ | ⟨name, key, ext⟩
    · exact Operation.pin resolved srcAt imported
        (imports.reporting compiled d placed heap resolved clean hit imported srcAt key one
          reading writing allocating)
    · exact decl.operationAt compiled d imports.same imports.base resolved srcImp hit srcAt imported key
        ext heap (ScalarStore.sized scalarStore_resident)
  · intro g heap reading writing allocating j l imp q hit imported
    obtain ⟨srcImp, srcAt, _, _, _⟩ := import_of_adapted_at imported
    rcases classify srcAt with ⟨op, key, one⟩ | ⟨name, key, ext⟩
    · exact Operation.pin_bounded resolved srcAt imported
        (imports.bounded compiled d placed heap resolved clean hit imported srcAt key one
          reading writing allocating)
    · exact bounded_operation imported
        (decl.operationAt compiled d imports.same imports.base resolved srcImp hit srcAt imported key
          ext heap (ScalarStore.sized scalarStore_room))

end FirTalos.Linking
