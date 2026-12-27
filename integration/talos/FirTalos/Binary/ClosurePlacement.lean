import FirTalos.Binary.ClosureMatchPlaced
import FirTalos.Binary.ClosureProjectionPlaced

set_option autoImplicit false

namespace FirTalos.Binary.HelperStays

open Lean (Name)
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit Fir.Wasm.Emit.ResidentRuntime
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Code Free Front Placed Falls Layout bind_ok regl reglOne slots)
open FirTalos.Binary.NonAllocatingCoreContract

open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint
  from FirTalos.Binary.AllocOpsPlaced

section UnifiedPlacement

/-- Both closure runtime operations covered by this module. -/
def ClosureOps (op : RuntimeOp) : Prop :=
  IsClosureProj op ∨ IsClosureMatch op

/-- Combined `Maker` for `.closureProj` and `.closureMatches`. -/
def ClosureMaker (source : Fir.Wasm.Module) : Maker :=
  ClosureProjs.or (ClosureMatches source.closureDispatch)

theorem closureOps_not_cacheSet : ∀ op, ClosureOps op → ResidentCache.isCacheSet op = false :=
  fun op h => h.elim (closureProj_not_cacheSet op) (closureMatch_not_cacheSet op)

theorem closureOps_knownUnder (source : Fir.Wasm.Module) (s : ResidentLinker.Step) :
    KnownUnder (AllocReady source) (ClosureMaker source) ClosureOps s :=
  (closureProj_known s).under.or (closureMatch_knownUnder source s)

theorem closureOps_free {source : Fir.Wasm.Module} :
    ∀ op p f, ClosureOps op → ClosureMaker source op p f → Free f.name := by
  rintro op p f _ (made | made)
  · obtain ⟨_, _, _, _, _, _, _, _, _, hFn, _⟩ := made
    exact (closureProjectionFunction_facts hFn).2.1
  · obtain ⟨_, _, _, _, hFn, _⟩ := made
    exact (closureMatchFunction_facts hFn).2.1

theorem closureOps_falls {source out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved (ClosureMaker source) ClosureOps out c ρ)
    {op : RuntimeOp} (hOp : ClosureOps op) :
    Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  rcases resolved op hOp with same | ⟨_, made | made, _⟩
  · rw [same]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]
  · rw [closureProj_calls made]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]
  · rw [closureMatch_calls made]; simp [Falls, FirTalos.Linker.flows, FirTalos.Linker.flowsOne]

theorem Resolved.closureProjs {source out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved (ClosureMaker source) ClosureOps out c ρ) :
    Resolved ClosureProjs IsClosureProj out c ρ := by
  refine resolved.pick (fun _ => Or.inl) ?_
  rintro op p f hProj (made | ⟨_, _, _, rfl, _⟩)
  · exact made
  · simp [IsClosureProj, ResidentRuntime.supportsClosureProjection,
      ResidentRuntime.closureProjectionName?, ResidentRuntime.closureProjectionCoordinate?] at hProj

theorem Resolved.closureMatches {source out : Fir.Wasm.Module} {c : Code} {ρ : Nat → Nat}
    (resolved : Resolved (ClosureMaker source) ClosureOps out c ρ) :
    Resolved (ClosureMatches source.closureDispatch) IsClosureMatch out c ρ := by
  refine resolved.pick (fun _ => Or.inr) ?_
  rintro op p f hMatch (⟨_, _, _, _, _, _, _, _, rfl, _⟩ | made)
  · simp [IsClosureMatch, ResidentRuntime.isClosureMatch] at hMatch
  · exact made

/-- Placement for `.closureProj` and `.closureMatches` under `AllocReady source`. -/
theorem link_closure_ops {config : ResidentPanicReport.Config} {source out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy)
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved ClosureProjs IsClosureProj out c ρ ∧
        Resolved (ClosureMatches source.closureDispatch) IsClosureMatch out c ρ ∧
        ∀ op, ClosureOps op → Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  have noCache : Caches (ClosureMaker source) ClosureOps :=
    .none closureOps_not_cacheSet
  have start := fun p s install front =>
    allocReady_start (config := config) (source := source) (policy := policy)
      (p := p) (s := s) (d := d) order.before install front
  obtain ⟨p, s, install, front, c, ρ, shape, resolved⟩ :=
    link_code_under (allocReady_invariant source) noCache closureOps_free (policy := policy)
      plain (fun s _ _ => closureOps_knownUnder source s) start ok
  exact ⟨p, s, install, front, c, ρ, shape,
    resolved.closureProjs, resolved.closureMatches, fun _ => closureOps_falls resolved⟩

private theorem closure_disjoint_nonAlloc {op : RuntimeOp}
    (a : ClosureOps op) (b : NonAllocatingOps op) : False := by
  rcases a with hProj | hMatch
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := isClosureProj_iff.mp hProj
    simp [NonAllocatingOps, ReadWriteDelete9Ops, IsGetTag, IsShared, IsObjectProj,
      IsScalarProj, IsUnbox, IsObjectSet, IsScalarSet, IsSetTag, IsDelete, IsIncrement,
      IsDecrement] at b
  · obtain ⟨_, _, _, rfl⟩ := isClosureMatch_iff.mp hMatch
    simp [NonAllocatingOps, ReadWriteDelete9Ops, IsGetTag, IsShared, IsObjectProj,
      IsScalarProj, IsUnbox, IsObjectSet, IsScalarSet, IsSetTag, IsDelete, IsIncrement,
      IsDecrement] at b

private theorem closure_disjoint_alloc {op : RuntimeOp}
    (a : ClosureOps op) (b : AllocatingOps op) : False := by
  rcases a with hProj | hMatch
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := isClosureProj_iff.mp hProj
    rcases b with (⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩) | ⟨_, _, _, _, _, e⟩ <;> cases e
  · obtain ⟨_, _, _, rfl⟩ := isClosureMatch_iff.mp hMatch
    rcases b with (⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩) | ⟨_, _, _, _, _, e⟩ <;> cases e

/-- The core operations and the two closure helpers share the same code map
and global renaming. -/
theorem link_all_core_with_closures {config : ResidentPanicReport.Config}
    {source out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy)
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        Resolved ClosureProjs IsClosureProj out c ρ ∧
        Resolved (ClosureMatches source.closureDispatch) IsClosureMatch out c ρ ∧
        ∀ op, NonAllocatingOps op ∨ AllocatingOps op ∨ ClosureOps op →
          Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  let G := (Guarded NonAllocatingRecycledMaker NonAllocatingOps).or
    ((Guarded (AllocatingMaker source) AllocatingOps).or
      (Guarded (ClosureMaker source) ClosureOps))
  let D := fun op => NonAllocatingOps op ∨ AllocatingOps op ∨ ClosureOps op
  have noCache : Caches G D := .none fun op h => by
    rcases h with h | h | h
    · exact nonAllocating_not_cacheSet op h
    · exact allocating_not_cache op h
    · exact closureOps_not_cacheSet op h
  have free : ∀ op p f, D op → G op p f → Free f.name := by
    rintro op p f _ (⟨non, made⟩ | ⟨_, made⟩ | ⟨cls, made⟩)
    · exact nonAllocatingRecycled_free _ _ _ non made
    · exact (allocating_core made).free
    · exact closureOps_free _ _ _ cls made
  have all : ∀ s, s ≠ .cacheSets → KnownUnder (AllocReady source) G D s := fun s nc =>
    (KnownUnder.guarded (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled source nc)).or
      ((KnownUnder.guarded (allocating_known source s)).or
        (KnownUnder.guarded (closureOps_knownUnder source s)))
  have start := fun p s install front =>
    allocReady_start (config := config) (source := source) (policy := policy)
      (p := p) (s := s) (d := d) order.before install front
  obtain ⟨p, s, install, front, c, ρ, shape, resolved⟩ :=
    link_code_under (allocReady_invariant source) noCache free (policy := policy)
      plain (fun s _ => all s) start ok
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine resolved.pick (fun _ => Or.inl) ?_
    rintro op p f b (⟨_, made⟩ | ⟨a, _⟩ | ⟨a, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
    · exact (closure_disjoint_nonAlloc a b).elim
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine resolved.pick (fun _ h => Or.inr (Or.inl h)) ?_
    rintro op p f a (⟨b, _⟩ | ⟨_, made⟩ | ⟨b, _⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
    · exact (closure_disjoint_alloc b a).elim
  have cls : Resolved (ClosureMaker source) ClosureOps out c ρ := by
    refine resolved.pick (fun _ h => Or.inr (Or.inr h)) ?_
    rintro op p f a (⟨b, _⟩ | ⟨b, _⟩ | ⟨_, made⟩)
    · exact (closure_disjoint_nonAlloc a b).elim
    · exact (closure_disjoint_alloc a b).elim
    · exact made
  refine ⟨p, s, install, front, c, ρ, shape, non, alloc, cls.closureProjs, cls.closureMatches, ?_⟩
  rintro op (h | h | h)
  · exact nonAllocatingRecycled_falls non h
  · exact allocating_falls alloc h
  · exact closureOps_falls cls h

end UnifiedPlacement

end FirTalos.Binary.HelperStays
