module

public import FirTalos.Binary.Outside.ProbeRun
import all FirTalos.Binary.AllocOpsPlaced
import all FirTalos.Binary.ExternalFinish
import all Fir.Wasm.Emit.ResidentPanicReport

/-!
# Fall-through after linking a compiled binary

Use the common placement of the core operations, caches and helper
table, retaining the control flow information from the planned steps.
Pruning and the choice of exported names leave this code map alone.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking.Joint.ProbeFlow

open Lean Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.NonAllocatingCoreContract
open FirTalos.Binary.HelperExports (Post)
open FirTalos.Linker (Front Free Placed)
open Fir.Wasm.Emit.ResidentLinker (applyStepsPlanned)
open private link_joint_post from FirTalos.Binary.ExternalFinish
open private Guarded KnownUnder.guarded KnownRecycled.underReady alloc_disjoint from FirTalos.Binary.AllocOpsPlaced
open FirTalos.Binary.LowerStorage (lowerWithTailCalls_empty_storage)

variable {Own : CallTarget → Prop} {make : Make} {source : FwModule}

private theorem linked (H : HelperInstalled Own make)
    (apart : ∀ op, Own (.runtime op) → ResidentCache.isCacheSet op = false)
    (tableFree : ∀ {t p fs}, Own t → make source t p fs → ∀ f ∈ fs, Free f.name)
    {config : ResidentPanicReport.Config} {out : FwModule}
    {d : ResidentPanicReport.Descriptor} {policy : ResidentLinker.Policy}
    (plain : policy.validateEachStep = false) (order : AllocatorOrder policy) (ahead : FrontierOrder policy)
    (quietly : QuietEnd policy.steps.toList) (allowed : ∀ s ∈ policy.steps.toList, Allowed s)
    (start : ∀ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      (s.initializers = source.initializers ∧ s.globals = #[]) ∧
        H.Names source policy.steps.toList s ∧ H.Real source policy.steps.toList s)
    (ok : ResidentPanicReport.link config policy source = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config source = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Linker.Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ ∧
        Resolved (AllocatingMaker source) AllocatingOps out c ρ ∧
        Resolved CacheSets IsCacheSet out c ρ ∧ MarkerResolved out c ∧ FloorLinked source out d c ρ ∧
        TablePlaced make source Own out c ρ ∧ (d.finish = 66568 → FloorStarts out c) ∧ Preserves c ∧
        ∀ op, NonAllocatingOps op ∨ AllocatingOps op → Linker.Falls (c (.runtime op)) ∧ c (.runtime op) ≠ [] := by
  let G := ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or (Guarded (AllocatingMaker source) AllocatingOps)).or
    (FloorSets source.cacheGlobalCount)
  let D := fun op => (NonAllocatingOps op ∨ AllocatingOps op) ∨ IsCacheSet op
  have notCache : ∀ op, NonAllocatingOps op ∨ AllocatingOps op → ResidentCache.isCacheSet op = false := fun op h =>
    h.elim (nonAllocating_not_cacheSet op) (allocating_not_cache op)
  have core : ∀ s, s ≠ .cacheSets → KnownUnder (AllocReady source)
      ((Guarded NonAllocatingRecycledMaker NonAllocatingOps).or (Guarded (AllocatingMaker source) AllocatingOps))
      (fun op => NonAllocatingOps op ∨ AllocatingOps op) s := fun s nc =>
    (KnownUnder.guarded (KnownRecycled.underReady nonAllocatingRecycled_knownRecycled source nc)).or
      (KnownUnder.guarded (allocating_known source s))
  have inv := (allocReady_invariant source).and (slotsReady_invariant source)
  let P := fun (s x : FwModule) (c : Linker.Code) => FrontierAt source [] x ∧ H.Real source [] x ∧
    MarkerStage s.closureDescriptors s.functions x.functions c ∧ TableStage make source Own x.functions c ∧
      Preserves c ∧ FloorAt x c
  have plans : ∀ p s x, ResidentPanicReport.installFunctions config source = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x →
      ∃ c, ExternalSlots.Joint G D (fun _ _ => False) (fun _ => False) s.functions.size s.functions x.functions c ∧
        P s x c := by
    intro p s x install front steps
    obtain ⟨rest, named, real⟩ := start p s install front
    obtain ⟨c, stage, mark, table, flow, floor⟩ := ProbeFlow.planned (G := G) (D := D) (source := source) H inv
      (fun {_} x ready => by
        rintro op (one | one) set k floor f floors index made
        · rw [notCache op one] at set; cases set
        · exact .inr (floorSets_own source x ready.2 op one set k floor f floors index made))
      (fun op set => .inr (by cases op <;> first | exact ⟨_, _, rfl⟩ | cases set)) apart
      s.functions.size policy.steps.toList
      (fun s _ other => ((core s other).weaken fun _ _ h => h.1).or (floorSets_known _ s other).under)
      #[] (by simp) (by simpa using allowed) (m := s) (out := x)
      ⟨allocReady_start order.before install front, rest.1, .inr ⟨rest.2, ahead.ahead⟩⟩ (by simpa using named)
      (by simpa using quietly) steps
    exact ⟨c, ⟨stage, fun _ h => h.elim⟩,
      planned_run (frontierAt_run source) _ _ #[] (by simp) _ _ ⟨rest.1, .inr ⟨rest.2, ahead.ahead⟩⟩ steps,
      planned_run (H.real source) _ _ #[] (by simp) _ _ (by simpa using real) steps, mark, table, flow, floor⟩
  obtain ⟨p, s, install, front, c, ρ, shape, all, _, x, ⟨at_, real, mark, table, flow, floorAt⟩, ends, marker⟩ :=
    link_joint_post (policy := policy) (P := P) plain
      (by
        rintro op p f _ ((⟨non, made⟩ | ⟨_, made⟩) | made)
        · exact nonAllocatingRecycled_free _ _ _ non made
        · exact (allocating_core made).free
        · exact cacheSets_free made.cacheSets)
      (fun _ _ h => h.elim) plans ok
  have non : Resolved NonAllocatingRecycledMaker NonAllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl (.inl h)) ?_
    rintro op p f b ((⟨_, made⟩ | ⟨a, _⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact made
    · exact (alloc_disjoint a b).elim
    · cases notCache _ (.inl b)
  have alloc : Resolved (AllocatingMaker source) AllocatingOps out c ρ := by
    refine all.pick (fun _ h => .inl (.inr h)) ?_
    rintro op p f a ((⟨b, _⟩ | ⟨_, made⟩) | ⟨_, _, _, _, rfl, _⟩)
    · exact (alloc_disjoint a b).elim
    · exact made
    · cases notCache _ (.inr a)
  have floor : Resolved (FloorSets source.cacheGlobalCount) IsCacheSet out c ρ := by
    refine all.pick (fun _ => .inr) ?_
    rintro _ p f ⟨_, _, rfl⟩ ((⟨b, _⟩ | ⟨a, _⟩) | made)
    · cases notCache _ (.inl b)
    · cases notCache _ (.inr a)
    · exact made
  refine ⟨p, s, install, front, c, ρ, shape, non, alloc,
    floor.pick (fun _ h => h) (fun _ _ _ _ made => made.cacheSets), marker mark, ⟨floor, x, at_, ends⟩, ?_,
    fun finish => floor_starts floorAt ends finish, flow,
    fun _ h => h.elim (nonAllocatingRecycled_falls non) (allocating_falls alloc)⟩
  intro t own
  refine (table t own).imp id fun ⟨fs, made, root, _⟩ => ⟨fs, made, fun u mem there => ?_⟩
  obtain ⟨g, inside, same⟩ := H.finish source t _ fs x own made real
    (fun f head v one => by rw [List.mem_singleton.mp one]; exact (root f head).here) u mem
  obtain ⟨h, memH, name⟩ := there
  have moved := ends_moved ends inside (by rw [same.name]; exact tableFree own made u mem) memH (name.trans same.name.symm)
  refine ⟨h, memH, ?_⟩
  subst moved
  exact ⟨same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩

/-- One code map for the helper table and all declaration blocks. -/
theorem compiled {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    (H : HelperInstalled Own make)
    (apart : ∀ op, Own (.runtime op) → ResidentCache.isCacheSet op = false)
    (tableFree : ∀ {source t p fs}, Own t → make source t p fs → ∀ f ∈ fs, Free f.name)
    (success : compileBinaryArtifact program entries = .ok art) :
    ∃ p s d, ∃ (c : Linker.Code) (ρ : Nat → Nat) (g : Nat), CoreCachePlaced entries art p s d c ρ g ∧
      TablePlaced make (BinaryNames.prepare art.source) Own art.linked c ρ ∧
      FloorStarts art.linked c ∧ Preserves c := by
  obtain ⟨d, link⟩ := FirTalos.Linker.compiled_link success
  obtain ⟨g, heap⟩ := FirTalos.Linker.compiled_heapStart success
  have storage := lowerWithTailCalls_empty_storage (Fir.Compiler.Contract.compileBinaryArtifact_source success)
  have meta_ := FirTalos.Binary.BinaryPureBridge.prepare_preserves_metadata art.source
  have empty : (BinaryNames.prepare art.source).globals = #[] := meta_.2.1.trans storage.2.1
  obtain ⟨data, range, _⟩ := FirTalos.Linker.link_reserved rfl link
  have finish : d.finish = 66568 := by
    rw [meta_.1.trans storage.1] at range
    have same : d = { start := 1024, byteLength := 65544 } := (Except.ok.inj range).symm
    rw [same]; rfl
  obtain ⟨p, s, install, front, c, ρ, shape, non, alloc, caches, marker, floor, table, starts, flow, falls⟩ :=
    linked H apart (fun own made => tableFree own made) rfl (closed_before_allocator _ _) (closed_frontier_ahead _ _)
      (closed_quietEnd _ _) (ProbeFlow.closed _ _)
      (fun p s first front => ⟨⟨(front_rest front).1.trans (install_rest first).1,
        (front_rest front).2.trans ((install_rest first).2.trans empty)⟩, H.start success first front⟩) link
  exact ⟨p, s, d, c, ρ, g, ⟨install, front, shape, non, alloc, caches, marker, floor, heap, falls⟩, table, starts finish, flow⟩

end FirTalos.Linking.Joint.ProbeFlow
