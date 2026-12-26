import FirTalos.Binary.ExternalWarmTables
import FirTalos.Binary.ExternalWarmRows
import FirTalos.Binary.KindsKept

/-!
# Operations of the routed hosted module

At a chosen export of two compiled artifacts, the linker route and the
hosted route give the same import slots and closure targets. The start
of the hosted module already has exactly the cache globals of the source.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete
open Fir.Compiler.Contract FirTalos.Concrete FirTalos.HostedSteps FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Linker (HeapStart)
open Headroom

open FirTalos.Routed

variable {art : BinaryArtifact} {hosted : HostedArtifact} {before : Fir.Wasm.Module}
  {program : ImpureProgram} {entries : Array Name} {entry : Name} {sym : HostedExport}
  {p s : Fir.Wasm.Module} {c : Linker.Code} {ρ : Nat → Nat} {g₀ : Nat}
  {dsc : Fir.Wasm.Emit.ResidentPanicReport.Descriptor} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- Derive the import and closure-table facts at the actual routed module. -/
theorem WarmImports.compiled
    (compiled : compileBinaryArtifact program entries = .ok art)
    (h : FirTalos.hostedBackend.compile program entries = .ok hosted)
    (link : RoutedLink art entries entry hosted sym before) :
    WarmImports art hosted before := by
  obtain ⟨_, _, _, _, _, data, _⟩ := routed_rows compiled h
  obtain ⟨tables, agree⟩ := routed_tables compiled h
  exact ⟨congrArg (·.imports) data, congrArg (·.imports) link.base,
    congrArg (·.closureDispatch) data, congrArg (·.closureDescriptors) data, tables, agree,
    Nat.le_of_eq (warm_globals_length link.same link.bare)⟩

/-- All runtime imports of the compiled binary, on the same routed table
for both the reporting instance and the bounded instance. -/
theorem compiled_warm_operations
    (compiled : compileBinaryArtifact program entries = .ok art)
    (h : FirTalos.hostedBackend.compile program entries = .ok hosted)
    (link : RoutedLink art entries entry hosted sym before)
    (placed : CoreCachePlaced entries art p s dsc c ρ g₀)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (clean : Linker.GetTagCallersClean before)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    {rows : List Wasm.Function} {decoded : Wasm.Module} (d : Decoded art.linked art.bytes rows decoded)
    (tgt : TargetOracle) (init : TargetInit) :
    InstanceOperationsAt before art hosted c ρ rows hosts tgt init ∧
      RoomOperationsWarmAt before art hosted c ρ rows hosts init :=
  (WarmImports.compiled compiled h link).operations compiled d placed resolved clean ops tgt init

end FirTalos.Linking
