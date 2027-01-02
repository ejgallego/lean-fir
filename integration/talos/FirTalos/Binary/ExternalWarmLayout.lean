module

public import FirTalos.Binary.ExternalWarmFalls
public import FirTalos.Binary.ExternalWarmFront
public import FirTalos.Binary.ExternalWarmWords

/-!
# Routed layout with private scalar calls

After installing the panic helpers, routing selects the functions for
the entry and the lazy caches. A scalar call can change the locals during
refinement. Check the decrement premise on precisely those refined rows.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean (Name)
open Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open FirTalos.Linker FirTalos.Binary FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open Fir.Wasm.Emit.ResidentLinker (availableCallSiteRewrites)

variable {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
  {art : BinaryArtifact} {R : Fir.Wasm.Module} {Ext : Name → Prop}

/-- Checked decrements stay fixed on the selected post-refinement rows. -/
def WarmUnchanged (art : BinaryArtifact) (entries : Array Name) : Prop :=
  ∀ R, CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R →
  ∀ p d, ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (p, d) →
  ∀ Rp, RoutedOf (artifactFrontPolicy art entries) p Rp →
  ∀ f ∈ R.functions,
    let localFn := ResidentCallSite.refineFunctionLocals
      (availableCallSiteRewrites (artifactFrontPolicy art entries).steps Rp) f
    ResidentRelease.specializeCheckedDecrementFunction localFn = localFn

/-- The pass that leaves out decrements is off (`ResidentRelease.droppableKinds`), so this holds for every program. -/
theorem warmUnchanged (art : BinaryArtifact) (entries : Array Name) : WarmUnchanged art entries :=
  fun _ _ _ _ _ _ _ _ _ => ResidentRelease.specializeCheckedDecrementFunction_eq _

/-- Every function of the routed prepared module survives the front end up to
`Kept keep` when all source externals are hierarchical and disjoint from
prepared definitions. -/
theorem routed_kept
    (ok : compileBinaryArtifact program entries = .ok art)
    (external : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → Ext n)
    (hier : ∀ n ∈ Renaming.externals art.source, ¬ExternalNames.Flat n)
    (fresh : ∀ n, Ext n → ∀ f ∈ art.source.functions,
      n ≠ BinaryNames.reference art.source f.name)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (unchanged : WarmUnchanged art entries)
    {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (install : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare art.source) = .ok (p, d))
    (front : Front (artifactFrontPolicy art entries) p s) :
    ∀ f ∈ R.functions, ∃ g ∈ s.functions, Kept keep f g := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  obtain ⟨p', d', _, Rp, install', _, routedOf, sub, _⟩ := compiled_routed_hier ok hier routed
  cases Except.ok.inj (install.symm.trans install')
  have rows := Routed.prepared_rows routed
  obtain ⟨Rp', routedOf', through⟩ := front.routed_unchanged
  cases routedOf.unique routedOf'
  intro f mem
  exact through f (sub f mem)
    (rows.stable valid (fun _ h => ExternalStability.prepared_stable_for low external fresh h) f mem)
    (unchanged R routed p d install Rp routedOf f mem)

/-- General routed table layout and tag-caller cleanliness for modules with
hierarchical external imports. -/
theorem routed_table_layout {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {c : Linker.Code} {ρ : Nat → Nat} {g₀ : Nat}
    (ok : compileBinaryArtifact program entries = .ok art)
    (external : ∀ i ∈ art.source.imports, ∀ n, i.key = .external n → Ext n)
    (hier : ∀ n ∈ Renaming.externals art.source, ¬ExternalNames.Flat n)
    (fresh : ∀ n, Ext n → ∀ f ∈ art.source.functions,
      n ≠ BinaryNames.reference art.source f.name)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (unchanged : WarmUnchanged art entries)
    (placed : CoreCachePlaced entries art p s d c ρ g₀)
    (falls : ∀ f ∈ R.functions, ∀ t ∈ targets f.body, ∀ k,
      FirTalos.callIndex? R t = some k → k < R.imports.size → Falls (c t) ∧ c t ≠ []) :
    Linker.Layout R art.linked c ρ ∧ GetTagCallersClean R :=
  ⟨routed_layout_of_kept ok routed
      (routed_kept ok external hier fresh routed unchanged placed.install placed.front)
      placed.shape falls,
   getTagCallersClean_routed_of_kept ok routed fun install front =>
      routed_kept ok external hier fresh routed unchanged install front⟩

/-- The table from joint placement realizes the routed layout and separates
the scratch locals of every live tag caller. -/
theorem WarmImports.layout {p s : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {hosted : HostedArtifact} {c : Linker.Code} {ρ : Nat → Nat} {g₀ : Nat} {tgt : TargetOracle}
    (imports : WarmImports art hosted R)
    (ok : compileBinaryArtifact program entries = .ok art)
    (ops : WarmFamilies Ext art.source)
    (hier : ∀ n ∈ Renaming.externals art.source, ¬ExternalNames.Flat n)
    (fresh : ∀ n, Ext n → ∀ f ∈ art.source.functions,
      n ≠ BinaryNames.reference art.source f.name)
    (routed : CachedExport.route (BinaryNames.prepare art.source) (entries.map binaryName) = .ok R)
    (unchanged : WarmUnchanged art entries)
    (placed : CoreCachePlaced entries art p s d c ρ g₀)
    (decl : ExtPlaced Ext { art with source := hosted.symbolic } hosted c ρ tgt) :
    Linker.Layout R art.linked c ρ ∧ GetTagCallersClean R :=
  routed_table_layout ok (fun _ mem _ key => ops.external mem key) hier fresh routed unchanged
    placed (fun _ _ t _ => imports.falls ops placed decl t)

end FirTalos.Linking
