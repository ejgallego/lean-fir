module

public import FirTalos.Binary.ExternalDispatch
public import FirTalos.Binary.ExternalResolve

/-!
# A common linker placement for scalar imports and the runtime

A placement certificate refers to one code map and one renumbering.
Two independently existential linker results need not select the same
map. Runtime and external sites below use the very same table.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.BinaryNames (prepare reference)
open FirTalos.Binary.BinaryModel FirTalos.Binary.HelperStays
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.ExternalResolve
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites)

/-- Commitments of the linker front and the two runtime families, together
with the external implementation. These concern only placement and local
operations. No source simulation or whole-run behavior is assumed. -/
def MixedPlacement (Ext : Name → Prop) (entries : Array Name) (art : BinaryArtifact)
    (hosted : HostedArtifact) (tgt : TargetOracle) : Prop :=
  ∃ p d s, ∃ (c : Linker.Code) (ρ : Nat → Nat),
    ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (prepare art.source) = .ok (p, d) ∧
    Linker.Front (Linker.artifactFrontPolicy art entries) p s ∧
    (∀ f ∈ s.functions, Linker.Free f.name →
      c (.declaration f.name) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ art.linked.functions, g.name = f.name) →
        ∃ g ∈ art.linked.functions, Linker.Placed c ρ f g)) ∧
    (∀ f ∈ (prepare art.source).functions,
      let localFn := ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (Linker.artifactFrontPolicy art entries).steps p) f
      ResidentRelease.specializeCheckedDecrementFunction localFn = localFn) ∧
    Resolved NonAllocatingRecycledMaker NonAllocatingOps art.linked c ρ ∧
    Resolved (AllocatingMaker (prepare art.source)) AllocatingOps art.linked c ρ ∧
    ExtPlaced Ext art hosted c ρ tgt

/-- Derive layout, tag scratch disjointness and the runtime table for all
core rows, including allocating closures with renamed targets. -/
theorem MixedPlacement.resolve
    {Ext : Name → Prop} {entries : Array Name} {program : ImpureProgram}
    {art : BinaryArtifact} {hosted : HostedArtifact} {tgt : TargetOracle}
    (placed : MixedPlacement Ext entries art hosted tgt)
    (compiled : compileBinaryArtifact program entries = .ok art)
    (empty : art.source.initializers = #[])
    (imports : ExternalImports Ext art.source)
    (noPanic : ¬ Ext ResidentPanicReport.panicFunction.name)
    (fresh : ∀ name, Ext name → ∀ f ∈ art.source.functions, name ≠ reference art.source f.name) :
    ∃ c ρ, Linker.Layout (prepare art.source) art.linked c ρ ∧
      ExtPlaced Ext art hosted c ρ tgt ∧
      ∀ j l srcImp op q,
        (Linker.table (prepare art.source) art.linked c ρ).code j l q →
        art.source.imports[l]? = some srcImp → srcImp.key = .runtime op →
        CoreOpSpec art ((Linker.table (prepare art.source) art.linked c ρ).shape j) op q := by
  obtain ⟨p, d, s, c, ρ, install, front, shape, unchanged, non, alloc, external⟩ := placed
  have prepared := prepare_externalImports imports
  have stable : ∀ f ∈ (prepare art.source).functions, Linker.TailStable f :=
    fun _ mem => ExternalStability.prepared_stable (compileBinaryArtifact_source compiled)
      imports fresh mem
  have falls := externalImports_falls prepared (c := c)
    (fun _ h => h.elim (nonAllocatingRecycled_falls non) (allocating_falls alloc))
    external.falls
  have layout := layout_of_external_shape compiled empty prepared noPanic install front shape
    stable unchanged falls
  obtain ⟨init, sub⟩ := installed_of_externalImports prepared noPanic install
  obtain ⟨_, _, _, _, _, _, noInit, _⟩ := Binary.BinaryPureBridge.prepare_preserves_metadata art.source
  have clean := getTagCallersClean_of_install compiled install (init.trans (noInit empty)) sub
    stable unchanged
  refine ⟨c, ρ, layout, external, ?_⟩
  intro j l srcImp op q hit found key
  rcases imports srcImp (Array.mem_of_getElem? found) with ⟨_, eq, one⟩ | ⟨_, eq, _⟩
  · rw [key] at eq
    cases eq
    exact preparedRuntimeCoreSpec compiled non alloc one found key hit clean
  · rw [key] at eq
    cases eq

end FirTalos.Linking
