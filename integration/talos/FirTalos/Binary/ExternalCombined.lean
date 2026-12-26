import FirTalos.Binary.ExternalFinish
import FirTalos.Binary.ExternalPlacement

/-!
# From individual declaration rewrites to mixed binary placement

Combine the installing steps with the allocator invariant. The global
renumbering and the placement of both runtime families are outputs of
the proof. The scalar implementation supplies facts about its own helper.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Compiler.Contract
open FirTalos.Binary.HelperStays FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Linking
open FirTalos.Linker (Code Front Free Placed)
open Fir.Wasm.Emit.BinaryNames (prepare)
open private KnownRecycled.underReady Guarded KnownUnder.guarded alloc_disjoint
  from FirTalos.Binary.AllocOpsPlaced
open private applyStepsPlanned isTailCallStep availableCallSiteRewrites
  from Fir.Wasm.Emit.ResidentLinker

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

private theorem link_all_mixed {F : Name → Function → Prop} {Ext : Name → Prop}
    {source out : Fir.Wasm.Module} {policy : ResidentLinker.Policy}
    {config : ResidentPanicReport.Config} {d : ResidentPanicReport.Descriptor}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy)
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n → Installs F n s)
    (linked : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        DeclResolved F Ext out c ρ := by
  let G := (Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
    (Guarded (AllocatingMaker source) AllocatingOps)
  let D := fun op => NonAllocatingOps op ∨ AllocatingOps op
  have own : Caches G D := .none fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  have free : ∀ op p f, D op → G op p f → Free f.name := by
    rintro op p f _ (⟨non, made⟩ | ⟨_, made⟩)
    · exact nonAllocatingRecycled_free _ _ _ non made
    · exact (allocating_core made).free
  have all : ∀ s ∈ policy.steps.toList, s ≠ .cacheSets → isTailCallStep s = false →
      BatchStep (AllocReady source) G D F Ext s := fun s _ nc plain =>
    ⟨plain, (KnownUnder.guarded (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled source nc)).or
      (KnownUnder.guarded (allocating_known source s)), steps s nc plain⟩
  have plan := fun (p s x : Fir.Wasm.Module) install front run =>
    planned_joint (allocReady_invariant source) own s.functions.size policy.steps.toList all
      #[] (by simp) (m := s) (out := x)
      (allocReady_start (config := config) (source := source) (policy := policy) (d := d)
        (s := s) (p := p) order.before install front) run
  obtain ⟨p, s, install, front, c, ρ, shape, resolved, ext⟩ :=
    link_joint (policy := policy) plain free declFree plan linked
  refine ⟨p, s, install, front, c, ρ, shape,
    resolved.pick (fun _ => Or.inl) ?_, resolved.pick (fun _ => Or.inr) ?_, ext⟩
  · rintro op p f b (⟨_, made⟩ | ⟨a, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
  · rintro op p f a (⟨b, _⟩ | ⟨_, made⟩)
    · exact (alloc_disjoint a b).elim
    · exact made

theorem mixed_of_installs {F : Name → Function → Prop} {Ext : Name → Prop}
    {art : BinaryArtifact} {hosted : HostedArtifact} {tgt : TargetOracle}
    {program : Fir.LeanIR.ImpureProgram} {entries : Array Name}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (facts : HelperFacts F Ext art hosted tgt)
    (absent : ∀ n, Ext n → ∀ f ∈ art.linked.functions, f.name ≠ n)
    (unchanged : Unchanged art entries)
    (steps : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n → Installs F n s) :
    MixedPlacement Ext entries art hosted tgt := by
  obtain ⟨d, linked⟩ := Linker.compiled_link compiled
  obtain ⟨p, s, install, front, c, ρ, shape, non, alloc, ext⟩ :=
    link_all_mixed rfl (closed_before_allocator _ _) facts.free steps linked
  exact ⟨p, d, s, c, ρ, install, front, shape, unchanged p d install,
    non, alloc, ext.placed facts absent⟩

end FirTalos.Binary.ExternalSlots
