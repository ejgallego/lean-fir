module

public import FirTalos.Binary.ExternalStages

/-!
# Runtime and declaration helpers after pruning

Both families share the same renumbering of globals. A helper needs to
have the promised image only if a definition with its name survives.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open FirTalos.Linker (Code Free Front Placed bind_ok shape_moves linkModule_runs
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open Fir.Wasm.Emit.ResidentCache (markPersistentName)
open Fir.Wasm.Emit.ResidentLinker (isTailCallStep applyStepsPlanned)

def DeclResolved (F : Name → Function → Prop) (Ext : Name → Prop)
    (out : Fir.Wasm.Module) (c : Code) (ρ : Nat → Nat) : Prop :=
  ∀ n, Ext n → c (.declaration n) = [.call (.declaration n)] ∨
    ∃ f, F n f ∧ c (.declaration n) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Moved ρ f g)

/-- The declaration stage shares the global map chosen by the runtime.
Any invariant of the actual pre-pruning result can be retained, including
the proof that the cache marker ships with the closure descriptors. -/
private theorem link_joint_post {P : Fir.Wasm.Module → Fir.Wasm.Module → Code → Prop}
    {F : Name → Function → Prop} {Ext : Name → Prop}
    {G : Maker} {D : RuntimeOp → Prop}
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (plain : policy.validateEachStep = false)
    (runtimeFree : ∀ op p f, D op → G op p f → Free f.name)
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (plans : ∀ p s x, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x →
      ∃ c, Joint G D F Ext s.functions.size s.functions x.functions c ∧ P s x c)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved G D out c ρ ∧ DeclResolved F Ext out c ρ ∧
        ∃ x, P s x c ∧ Ends x out d ρ ∧
          (MarkerStage s.closureDescriptors s.functions x.functions c → MarkerResolved out c) := by
  have whole := FirTalos.Binary.ClosureTables.link plain ok
  unfold ResidentPanicReport.link at ok
  obtain ⟨⟨p, d'⟩, first, ok⟩ := bind_ok ok
  dsimp only at ok
  obtain ⟨l, linked, ok⟩ := bind_ok ok
  obtain ⟨r, last, ok⟩ := bind_ok ok
  cases ok
  have linked : ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p = .ok l := by
    revert linked
    cases ResidentLinker.linkModule { policy with
      publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p with
    | error => intro h; cases h
    | ok => intro h; cases h; rfl
  obtain ⟨s, x, front, steps, ending⟩ := linkModule_runs (by exact plain) linked
  obtain ⟨c, joint, post⟩ := plans p s x first front steps
  have tables : s.closureDescriptors = out.closureDescriptors := by
    have one := FirTalos.Binary.ClosureTables.plannedSteps _ _ #[] s x steps
    have two : FirTalos.Binary.ClosureTables.tables l = FirTalos.Binary.ClosureTables.tables x := by
      rcases ending with rfl | ⟨exports, pruned⟩
      · rfl
      · exact FirTalos.Binary.ClosureTables.prune pruned
    have three := FirTalos.Binary.ClosureTables.linkModule (by exact plain) linked
    have four := FirTalos.Binary.ClosureTables.installFunctions first
    exact congrArg Prod.snd ((one.symm.trans two.symm).trans ((three.trans four).trans whole.symm))
  obtain ⟨ρ, moves, places⟩ := FirTalos.Linker.last_places ending
  have shape := shape_moves joint.runtime.keeps moves
  have back : ∀ {n : Name}, Free n → (∃ g ∈ out.functions, g.name = n) →
      ∃ g ∈ l.functions, g.name = n := by
    intro n free ⟨g, memG, same⟩
    obtain ⟨h, memH, eq⟩ := reserveRange_names last memG
    rcases installBounds_names memH with bad | ⟨k, memK, eq'⟩
    · exact absurd ((same.symm.trans eq.symm).trans bad) free.2.1
    · exact ⟨k, memK, eq'.trans (eq.trans same)⟩
  have forth : ∀ {g : Function}, Free g.name → g ∈ l.functions → g ∈ out.functions :=
    fun free mem => reserveRange_keeps last (installBounds_keeps _ _ mem free) free.1
  have image : ∀ {f : Function}, Free f.name → Rooted x.functions f →
      (∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Moved ρ f g := by
    intro f free rooted there
    obtain ⟨g, mem, same⟩ := rooted.here
    obtain ⟨h, memH, eq⟩ := back free there
    have at_ := moves g mem ⟨h, memH, eq.trans same.name.symm⟩
    exact ⟨_, forth (by show Free g.name; rw [same.name]; exact free) at_,
      same.name, same.params, same.results, same.locals, by dsimp only; rw [same.body]⟩
  refine ⟨p, s, first, front, c, ρ, fun f mem free => ⟨(shape f mem free.1).1, fun there => ?_⟩,
    fun op inside => ?_, (fun n inside => ?_), x, post,
    ⟨l, last, FirTalos.Linker.linkModule_valid (by exact plain) linked, moves, places⟩,
    fun marked op object => ?_⟩
  · obtain ⟨g, at_, placed⟩ := (shape f mem free.1).2 (back free there)
    exact ⟨g, forth (placed.name ▸ free) at_, placed⟩
  · rcases joint.runtime.code op inside with same | ⟨f, made, rooted, calls⟩
    · exact .inl same
    · exact .inr ⟨f, made, calls, image (runtimeFree _ _ _ inside made) rooted⟩
  · rcases joint.decl n inside with same | ⟨f, made, rooted, call⟩
    · exact .inl same
    · exact .inr ⟨f, made, call, image (declFree _ _ inside made) rooted⟩
  · rcases marked.code op object with same | ⟨f, made, carried⟩
    · exact .inl same
    · refine .inr fun there => ?_
      obtain ⟨g, mem, ship⟩ := carried.here
      have name : g.name = markPersistentName := ship.name.trans (marker_name made)
      obtain ⟨h, memH, eq⟩ := back marker_free there
      have at_ := moves g mem ⟨h, memH, eq.trans name.symm⟩
      rw [ship.still (marker_still made) ρ] at at_
      exact ⟨f, g, by rw [← tables]; exact made, forth (by rw [name]; exact marker_free) at_, ship⟩

theorem link_joint {F : Name → Function → Prop} {Ext : Name → Prop}
    {G : Maker} {D : RuntimeOp → Prop}
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy}
    {m out : Fir.Wasm.Module} {d : ResidentPanicReport.Descriptor}
    (plain : policy.validateEachStep = false)
    (runtimeFree : ∀ op p f, D op → G op p f → Free f.name)
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (plans : ∀ p s x, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x →
      ∃ c, Joint G D F Ext s.functions.size s.functions x.functions c)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧
        Resolved G D out c ρ ∧ DeclResolved F Ext out c ρ := by
  obtain ⟨p, s, first, front, c, ρ, shape, resolved, ext, _⟩ :=
    link_joint_post (policy := policy) (P := fun _ _ _ => True) plain runtimeFree declFree
      (fun p s x install before steps => by
        obtain ⟨c, joint⟩ := plans p s x install before steps
        exact ⟨c, joint, trivial⟩) ok
  exact ⟨p, s, first, front, c, ρ, shape, resolved, ext⟩

/-- Cache marker, linker floor and external calls for the very same code.
The first invariant holds on the planning probes as well as the real
modules. The second is required only on actual modules. -/
theorem link_joint_run {F : Name → Function → Prop} {Ext : Name → Prop}
    (declFree : ∀ n f, Ext n → F n f → Free f.name)
    (external : ∀ s, s ≠ .cacheSets → isTailCallStep s = false → ∀ n, Ext n → Installs F n s)
    {I R : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
    (inv : PlanInvariant I) (run : RunInvariant R) {G : Maker} {D : RuntimeOp → Prop}
    (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (named : ∀ op p f, D op → G op p f → Free f.name)
    {config : ResidentPanicReport.Config} {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    {d : ResidentPanicReport.Descriptor} (planned : policy.validateEachStep = false)
    (known : ∀ s ∈ policy.steps, s ≠ .cacheSets → KnownUnder I G D s)
    (start : ∀ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      I policy.steps.toList s ∧ R policy.steps.toList s)
    (ok : ResidentPanicReport.link config policy m = .ok (out, d)) :
    ∃ p s, ResidentPanicReport.installFunctions config m = .ok (p, d) ∧
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s ∧
      ∃ (c : Code) (ρ : Nat → Nat), (∀ f ∈ s.functions, Free f.name →
        c (.declaration f.name) = [.call (.declaration f.name)] ∧
        ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Placed c ρ f g)) ∧ Resolved G D out c ρ ∧
        DeclResolved F Ext out c ρ ∧
        (∃ x, I [] x ∧ R [] x ∧ Ends x out d ρ) ∧ MarkerResolved out c := by
  let P := fun s x c => I [] x ∧ R [] x ∧
    MarkerStage (s : Fir.Wasm.Module).closureDescriptors s.functions x.functions c
  have plans : ∀ p s x, ResidentPanicReport.installFunctions config m = .ok (p, d) →
      Front { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } p s →
      applyStepsPlanned s.functions.size policy.steps.toList #[] s = .ok x →
      ∃ c, Joint G D F Ext s.functions.size s.functions x.functions c ∧ P s x c := by
    intro p s x install front steps
    obtain ⟨ready, actual⟩ := start p s install front
    obtain ⟨c, joint, mark⟩ := planned_joint_marked (F := F) (Ext := Ext) inv own
      s.functions.size policy.steps.toList
      (fun t mem nc light => ⟨light, known t (by simpa using mem) nc, external t nc light⟩)
      #[] (by simp) ready steps
    exact ⟨c, joint, planned_invariant inv _ _ #[] (by simp) _ _ ready steps,
      planned_run run _ _ #[] (by simp) _ _ actual steps, mark (by simp)⟩
  obtain ⟨p, s, first, front, c, ρ, shape, resolved, ext, x, ⟨held, actual, mark⟩, last, finish⟩ :=
    link_joint_post (policy := policy) (P := P) planned named declFree plans ok
  exact ⟨p, s, first, front, c, ρ, shape, resolved, ext, ⟨x, held, actual, last⟩, finish mark⟩

end FirTalos.Binary.ExternalSlots
