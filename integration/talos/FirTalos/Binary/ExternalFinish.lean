import FirTalos.Binary.ExternalStages

/-!
# Runtime and declaration helpers after pruning

Both families share the same renumbering of globals. A helper needs to
have the promised image only if a definition with its name survives.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open FirTalos.Linker (Code Free Front Placed bind_ok shape_moves linkModule_runs last_moves
  reserveRange_names reserveRange_keeps installBounds_names installBounds_keeps)
open private applyStepsPlanned from Fir.Wasm.Emit.ResidentLinker

def DeclResolved (F : Name → Function → Prop) (Ext : Name → Prop)
    (out : Fir.Wasm.Module) (c : Code) (ρ : Nat → Nat) : Prop :=
  ∀ n, Ext n → c (.declaration n) = [.call (.declaration n)] ∨
    ∃ f, F n f ∧ c (.declaration n) = [.call (.declaration f.name)] ∧
      ((∃ g ∈ out.functions, g.name = f.name) → ∃ g ∈ out.functions, Moved ρ f g)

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
  obtain ⟨c, joint⟩ := plans p s x first front steps
  obtain ⟨ρ, moves⟩ := last_moves ending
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
    fun op inside => ?_, fun n inside => ?_⟩
  · obtain ⟨g, at_, placed⟩ := (shape f mem free.1).2 (back free there)
    exact ⟨g, forth (placed.name ▸ free) at_, placed⟩
  · rcases joint.runtime.code op inside with same | ⟨f, made, rooted, calls⟩
    · exact .inl same
    · exact .inr ⟨f, made, calls, image (runtimeFree _ _ _ inside made) rooted⟩
  · rcases joint.decl n inside with same | ⟨f, made, rooted, call⟩
    · exact .inl same
    · exact .inr ⟨f, made, call, image (declFree _ _ inside made) rooted⟩

end FirTalos.Binary.ExternalSlots
