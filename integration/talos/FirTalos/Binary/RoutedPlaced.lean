module

public import FirTalos.Binary.CacheCore
public import FirTalos.Binary.RoutedRows
public import FirTalos.Binary.RoutedLayout

/-!
# The layout over the routed module, for the code of the linker

`compiled_core_caches` gives one code `c` and one placing `ρ` for a compiled binary. For that
same code and placing the layout of the linker holds over the routed module `R` of `RoutedLink`,
and the callers of the tag reader in `R` have their scratch locals apart. The imports can be
core operations and cache operations.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Routed

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open Fir.Compiler.Contract (BinaryArtifact compileBinaryArtifact)
open FirTalos.Linker (Code Layout GetTagCallersClean)
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {entry : Name} {art : BinaryArtifact}
  {hosted : FirTalos.HostedArtifact} {sym : FirTalos.HostedExport} {R p s : Fir.Wasm.Module}
  {dsc : ResidentPanicReport.Descriptor} {c : Code} {ρ : Nat → Nat} {g₀ : Nat}

/-- **The layout of the linker over the routed module**, for the code and the placing of
`compiled_core_caches`. -/
theorem RoutedLink.layout (compiled : compileBinaryArtifact program entries = .ok art)
    (link : RoutedLink art entries entry hosted sym R)
    (placed : CoreCachePlaced entries art p s dsc c ρ g₀)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op))
    (unchanged : ∀ f ∈ (BinaryNames.prepare art.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f) :
    Layout R art.linked c ρ :=
  FirTalos.Linker.routed_layout_ops compiled ops link.routed placed.install placed.front placed.shape
    placed.caches placed.falls unchanged

/-- **The callers of the tag reader in the routed module have their scratch locals apart.** -/
theorem RoutedLink.getTagCallersClean (compiled : compileBinaryArtifact program entries = .ok art)
    (link : RoutedLink art entries entry hosted sym R)
    (ops : ∀ i ∈ art.source.imports, ∃ op, i.key = .runtime op ∧
      ((NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op)) :
    GetTagCallersClean R :=
  FirTalos.Linker.getTagCallersClean_routed_ops compiled ops link.routed

/-- The checked decrements of the routed module are unchanged when those of the prepared module are. -/
theorem RoutedLink.unchanged (link : RoutedLink art entries entry hosted sym R)
    (unchanged : ∀ f ∈ (BinaryNames.prepare art.source).functions,
      ResidentRelease.specializeCheckedDecrementFunction f = f) :
    ∀ f ∈ R.functions, ResidentRelease.specializeCheckedDecrementFunction f = f :=
  (prepared_rows link.routed).unchanged unchanged

end FirTalos.Routed
