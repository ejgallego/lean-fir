module

public import FirTalos.Binary.ExternalSlots

/-!
# Declaration calls through persistent rewrite plans

Track the probe block until a step installs a helper. The helper and calls
to it then survive by the ordinary helper preservation theorem. Transfer
that evidence through the precise plan used for the runtime operations.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open FirTalos.Linker (Code keep andThen substOne planCode PlanResult planTargets probeModule bind_ok)
open Fir.Wasm.Emit.ResidentLinker (applySteps isTailCallStep rewriteProbeName rewriteProbeLabel
  RewritePlan)

variable {F : Name → Function → Prop} {Ext : Name → Prop}

/-- After one rewrite, subsequent ordinary steps preserve the installed
helper and the probe slot that calls it. -/
private theorem helper_slots {n : Name} {a b : Array Function}
    (helper : isHelper n = true) (track : Track (fun _ => False) a b) : Slots n n a b := by
  intro i f at_
  obtain ⟨g, there, link⟩ := track i f at_
  refine ⟨g, there, fun cells => ⟨(link.cells cells).cells, ?_⟩⟩
  intro j l block
  exact (link.cells cells).stays j l _ block (by rw [Calls, CallsOne, Calls]; exact ⟨helper, trivial⟩)

private theorem steps_slots {n : Name} (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, isTailCallStep s = false ∧ Installs F n s)
    {m out : Fir.Wasm.Module} (ok : applySteps false steps m = .ok out) :
    Slots n n m.functions out.functions ∨
      ∃ f, F n f ∧ Rooted out.functions f ∧ Calls (fun _ => False) f.body ∧
        Slots n f.name m.functions out.functions := by
  induction steps generalizing m with
  | nil =>
    rw [applySteps] at ok
    cases ok
    exact .inl (.refl _ _)
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨a, first, rest⟩ := bind_ok ok
    have more := fun t mem => all t (List.mem_cons_of_mem s mem)
    rcases (all s (by simp)).2 m a first with same | ⟨f, made, root, leaf, slots⟩
    · rcases ih more rest with names | ⟨f, made, root, leaf, slots⟩
      · exact .inl (same.trans names)
      · exact .inr ⟨f, made, root, leaf, same.trans slots⟩
    · have track := steps_track (W := fun _ => False) xs
        (fun t mem => ⟨(more t mem).1, fun _ h => h.elim⟩) a out rest
      exact .inr ⟨f, made, root.next track.stay track.names, leaf,
        slots.trans (helper_slots root.helper track)⟩

/-- The code on the external part of a shared code map. In the replaced
case there is a particular implementation in the resulting module. -/
def DeclStage (F : Name → Function → Prop) (Ext : Name → Prop)
    (a : Array Function) (c : Code) : Prop :=
  ∀ n, Ext n →
    c (.declaration n) = [.call (.declaration n)] ∨
    ∃ f, F n f ∧ Rooted a f ∧ c (.declaration n) = [.call (.declaration f.name)]

theorem DeclStage.unchanged {a : Array Function} {c : Code}
    (same : ∀ n, c (.declaration n) = [.call (.declaration n)]) :
    DeclStage F Ext a c := fun n _ => .inl (same n)

theorem DeclStage.trans {a b : Array Function} {c d : Code}
    {G : Maker} {D : RuntimeOp → Prop} {k : Nat}
    (one : DeclStage F Ext a c) (two : DeclStage F Ext b d)
    (next : Stage G D k a b d) : DeclStage F Ext b (andThen c d) := by
  intro n ext
  rcases one n ext with same | ⟨f, made, root, call⟩
  · rw [andThen, same, FirTalos.Linker.subst_single, substOne]
    exact two n ext
  · refine .inr ⟨f, made, next.roots _ root, ?_⟩
    obtain ⟨g, mem, eq⟩ := root.here
    rw [andThen, call, FirTalos.Linker.subst_single, substOne, ← eq.name, next.calls g mem]

theorem decl_plan {xs : Array ResidentLinker.Step} {m out p : Fir.Wasm.Module}
    {plan : RewritePlan} (r : PlanResult xs m out p plan)
    (all : ∀ s ∈ xs, isTailCallStep s = false ∧ ∀ n, Ext n → Installs F n s) :
    DeclStage F Ext out.functions (planCode plan) := by
  intro n ext
  rcases r.code (.declaration n) with same | ⟨i, _, target, block⟩
  · exact .inl same
  have slots := steps_slots (F := F) (n := n) xs.toList
    (fun s mem => let h := all s (by simpa using mem); ⟨h.1, h.2 n ext⟩) r.steps
  have get : ∀ t, Slots n t (probeModule m).functions p.functions →
      planCode plan (.declaration n) = [.call (.declaration t)] := by
    intro t rows
    let probe : Function := { name := rewriteProbeName, params := #[], results := #[], locals := #[]
                              body := (planTargets m).toList.zipIdx.map fun (t, i) =>
                                Instruction.block (rewriteProbeLabel i) [.call t] }
    have at_ : (probeModule m).functions[m.functions.size]? = some probe := by
      simp only [probeModule]
      rw [Array.getElem?_push, ite_eq_left (by simp)]
    have cells : Cells probe := ⟨by show rewriteProbeName ≠ _; decide_names, fun i mem => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem; exact ⟨_, _, rfl⟩⟩
    have here : probe.body[i]? = some (.block (rewriteProbeLabel i) [.call (.declaration n)]) := by
      show (List.map _ _)[i]? = _
      rw [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, target]
      simp
    obtain ⟨g, there, put⟩ := rows _ _ at_
    obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [getElem!_pos p.functions _ lt, eq, (put cells).2 i _ here] at block
    exact (Instruction.block.inj (Option.some.inj block)).2.symm
  rcases slots with same | ⟨f, made, root, leaf, slots⟩
  · exact .inl (get _ same)
  · refine .inr ⟨f, made, ⟨?_, root.settled, ?_, root.helper, root.real⟩, get _ slots⟩
    · exact plan_new r (fs := [f])
        (fun k mem => by rw [List.mem_singleton.mp mem]; exact root.here)
        (fun k mem => by rw [List.mem_singleton.mp mem]; exact ⟨root.real, root.helper⟩)
        f (by simp)
    · exact leaf.imp (fun _ h => h.elim) _

end FirTalos.Binary.ExternalSlots
