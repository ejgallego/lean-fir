module

public import FirTalos.Binary.CacheCore
public import FirTalos.Binary.ExternalPlacement

/-!
# From individual declaration rewrites to mixed binary placement

Combine the installing steps with the allocator and cache invariants. The global
renumbering and the placement of the runtime and cache families are outputs of
the proof. The scalar implementation supplies facts about its own helper.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open FirTalos.Binary.HelperStays
open FirTalos.Linking
open FirTalos.Linker (Code Free)
open Fir.Wasm.Emit.BinaryNames (prepare)
open Fir.Wasm.Emit.ResidentLinker (isTailCallStep availableCallSiteRewrites)

/-- These properties concern the emitted helper itself. Its location in the
linked module and the replacement of source calls are derived separately. -/
structure HelperFacts (F : Name → Function → Prop) (Ext : Name → Prop)
    (art : BinaryArtifact) (hosted : HostedArtifact) (tgt : TargetOracle) : Prop where
  free : ∀ n f, Ext n → F n f → Free f.name
  still : ∀ n f, Ext n → F n f → Still f.body
  operation : ∀ n f, Ext n → F n f → ∀ k,
    FirTalos.findImportTarget? (prepare art.source) (.declaration n) = some k →
      ScalarHelperOperation art hosted tgt n k f

/-- Checked-decrement specialization is applied after refining the locals
of the actual installed module. -/
def Unchanged (art : BinaryArtifact) (entries : Array Name) : Prop :=
  ∀ p d, ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (prepare art.source) = .ok (p, d) →
    ∀ f ∈ (prepare art.source).functions,
      let localFn := ResidentCallSite.refineFunctionLocals
        (availableCallSiteRewrites (Linker.artifactFrontPolicy art entries).steps p) f
      ResidentRelease.specializeCheckedDecrementFunction localFn = localFn

theorem DeclResolved.placed {F : Name → Function → Prop} {Ext : Name → Prop}
    {art : BinaryArtifact} {hosted : HostedArtifact} {tgt : TargetOracle}
    {c : Code} {ρ : Nat → Nat}
    (resolved : DeclResolved F Ext art.linked c ρ)
    (facts : HelperFacts F Ext art hosted tgt)
    (absent : ∀ n, Ext n → ∀ f ∈ art.linked.functions, f.name ≠ n) :
    ExtPlaced Ext art hosted c ρ tgt := by
  intro n ext k found
  rcases resolved n ext with same | ⟨f, made, call, moved⟩
  · exact .inl ⟨same, absent n ext⟩
  · exact .inr ⟨f, call, facts.still _ _ ext made, moved, facts.operation _ _ ext made k found⟩

/-- Both runtime families, the cache marker and floor, and all supplied
external helpers share a single code and global map. This placement is
independent of the number of initializers and of the specialization pass. -/
theorem mixed_cache_placement {F : Name → Function → Prop} {Ext : Name → Prop}
    {art : BinaryArtifact} {hosted : HostedArtifact} {tgt : TargetOracle}
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (facts : HelperFacts F Ext art hosted tgt)
    (absent : ∀ n, Ext n → ∀ f ∈ art.linked.functions, f.name ≠ n)
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n → Installs F n s) :
    ∃ p s d, ∃ (c : Code) (ρ : Nat → Nat) (g : Nat),
      CoreCachePlaced entries art p s d c ρ g ∧ ExtPlaced Ext art hosted c ρ tgt := by
  obtain ⟨p, s, d, c, ρ, g, placed, decl⟩ :=
    compiled_core_caches_with facts.free steps compiled
  exact ⟨p, s, d, c, ρ, g, placed, decl.placed facts absent⟩

theorem mixed_of_installs {F : Name → Function → Prop} {Ext : Name → Prop}
    {art : BinaryArtifact} {hosted : HostedArtifact} {tgt : TargetOracle}
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (facts : HelperFacts F Ext art hosted tgt)
    (absent : ∀ n, Ext n → ∀ f ∈ art.linked.functions, f.name ≠ n)
    (unchanged : Unchanged art entries)
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n → Installs F n s) :
    MixedPlacement Ext entries art hosted tgt := by
  obtain ⟨p, s, d, c, ρ, _, placed, ext⟩ :=
    mixed_cache_placement compiled facts absent steps
  exact ⟨p, d, s, c, ρ, placed.install, placed.front, placed.shape, unchanged p d placed.install,
    placed.non, placed.alloc, ext⟩

end FirTalos.Binary.ExternalSlots
