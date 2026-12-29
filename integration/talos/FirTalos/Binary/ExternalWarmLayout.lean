import FirTalos.Binary.ExternalWarmFalls
import FirTalos.Binary.ExternalWarmFront
import FirTalos.Binary.ExternalWarmWords

/-!
# Routed layout with private scalar calls

After installing the panic helpers, routing selects the functions for
the entry and the lazy caches. A scalar call can change the locals during
refinement. Check the decrement premise on precisely those refined rows.
-/

set_option autoImplicit false
namespace FirTalos.Linking

open Lean (Name)
open Fir.Compiler.Contract Fir.Wasm.Emit Fir.Wasm.Symbol
open FirTalos.Linker FirTalos.Binary FirTalos.Binary.HelperStays
open FirTalos.Binary.ExternalSlots FirTalos.Binary.ExternalWords
open private availableCallSiteRewrites from Fir.Wasm.Emit.ResidentLinker
open private compiled_plan getTag_first getTag_mem_of_target from FirTalos.Binary.GetTagPlacement
open private kept_disjoint from FirTalos.Binary.ExternalResolve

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

private theorem routed_kept
    (ok : compileBinaryArtifact program entries = .ok art)
    (ops : WarmFamilies Ext art.source)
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
    (rows.stable valid (fun _ h => ExternalStability.prepared_stable_for low
      (fun _ mem _ key => ops.external mem key) fresh h) f mem)
    (unchanged R routed p d install Rp routedOf f mem)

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
    Linker.Layout R art.linked c ρ ∧ GetTagCallersClean R := by
  obtain ⟨m, low, valid, _⟩ := Renaming.compiled_separate ok
  cases Except.ok.inj ((compileBinaryArtifact_source ok).symm.trans low)
  have rows := Routed.prepared_rows routed
  constructor
  · have through := routed_kept ok ops hier fresh routed unchanged placed.install placed.front
    have step (f : Fir.Wasm.Function) (mem : f ∈ R.functions) :
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ art.linked.functions, g.name = f.name) →
          ∃ g ∈ art.linked.functions, Placed c ρ f g) := by
      obtain ⟨g, atG, k⟩ := through f mem
      obtain ⟨stays, kept⟩ := placed.shape g atG (by rw [k.name]; exact rows.free f mem)
      rw [k.name] at stays kept
      refine ⟨stays, fun found => ?_⟩
      obtain ⟨h, atH, hPlaced⟩ := kept found
      exact ⟨h, atH, hPlaced.afterKeep k⟩
    exact ⟨fun f mem => (step f mem).2, fun f mem => (step f mem).1,
      rows.emitted fun _ mem => Stability.prepared_emitted low mem,
      fun _ _ t _ => imports.falls ops placed decl t,
      (CompilerImports.compileBinaryArtifact_success_has_closed_encoded_module _ _ _ ok).1⟩
  obtain ⟨p', d', s', out, install, front, plan⟩ := compiled_plan ok
  have through := routed_kept ok ops hier fresh routed unchanged install front
  obtain ⟨_, _, _, validS⟩ := front
  intro f mem calls
  have has : .getTag ∈ (BinaryNames.prepare art.source).runtimeOperations := by
    cases rows.kind f mem with
    | base m0 => exact getTag_mem_of_target valid m0 calls
    | load name slot kind e body =>
      rw [body] at calls
      simp [CachedExport.loadBody, targets, targetsOne] at calls
    | evaluator f0 m0 y _ eq =>
      rw [eq] at calls
      exact getTag_mem_of_target valid m0 calls
  obtain ⟨g, gMem, kept⟩ := through f mem
  have gHit : .runtime .getTag ∈ targets g.body := by
    rw [kept.body, subst_keep]
    exact calls
  obtain ⟨rest, first⟩ := getTag_first (art := art) entries has
  rw [first] at plan
  exact kept_disjoint kept (getTagCallersClean_of_plan validS plan g gMem gHit)

end FirTalos.Linking
