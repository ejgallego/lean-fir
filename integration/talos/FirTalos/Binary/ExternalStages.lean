module

public import FirTalos.Binary.ExternalPlan

/-!
# One code map for runtime and external calls

In a batch the certificate for both parts comes from the same PlanResult.
Tail conversion keeps the code, and cache publication keeps every
declaration call. The stages compose even if the policy contains several
batches or more than one cache step.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open FirTalos.Linker (Code keep andThen planCode PlanResult persistentPlan bind_ok)
open Fir.Wasm.Emit.ResidentLinker (applyStep applyPersistentPlan applyStepsPlanned isTailCallStep
  requiresMaterializedBodies RewritePlan helperTailCalls)

variable {F : Name → Function → Prop} {Ext : Name → Prop}
  {G : Maker} {D : RuntimeOp → Prop} {I : List ResidentLinker.Step → Fir.Wasm.Module → Prop}
  {k : Nat}

structure Joint (G : Maker) (D : RuntimeOp → Prop) (F : Name → Function → Prop)
    (Ext : Name → Prop) (k : Nat) (a b : Array Function) (c : Code) : Prop where
  runtime : Stage G D k a b c
  decl : DeclStage F Ext b c

theorem Joint.trans {a b z : Array Function} {c d : Code}
    (x : Joint G D F Ext k a b c) (y : Joint G D F Ext k b z d) :
    Joint G D F Ext k a z (andThen c d) :=
  ⟨x.runtime.trans y.runtime, x.decl.trans y.decl y.runtime⟩

/-- One non-tail, non-materializing step in a batch. -/
def BatchStep (I : List ResidentLinker.Step → Fir.Wasm.Module → Prop)
    (G : Maker) (D : RuntimeOp → Prop) (F : Name → Function → Prop)
    (Ext : Name → Prop) (s : ResidentLinker.Step) : Prop :=
  isTailCallStep s = false ∧ KnownUnder I G D s ∧ ∀ n, Ext n → Installs F n s

theorem planned_joint_marked (inv : PlanInvariant I)
    (own : ∀ {ss} m, I (.cacheSets :: ss) m → CachesAt G D m)
    (k : Nat) (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, s ≠ .cacheSets → isTailCallStep s = false → BatchStep I G D F Ext s)
    (pending : Array ResidentLinker.Step)
    (known : ∀ s ∈ pending, BatchStep I G D F Ext s)
    {m out : Fir.Wasm.Module} (ready : I (pending.toList ++ steps) m)
    (ok : applyStepsPlanned k steps pending m = .ok out) :
    ∃ c, Joint G D F Ext k m.functions out.functions c ∧
      ((∀ s ∈ pending, s ≠ .cacheSets) →
        MarkerStage m.closureDescriptors m.functions out.functions c) := by
  have batch : ∀ {rest : List ResidentLinker.Step} {xs : Array ResidentLinker.Step}
      {a b : Fir.Wasm.Module}, (∀ s ∈ xs, BatchStep I G D F Ext s) →
      I (xs.toList ++ rest) a → applyPersistentPlan xs a = .ok b →
      ∃ c, Joint G D F Ext k a.functions b.functions c ∧
        ((∀ s ∈ xs, s ≠ .cacheSets) →
          MarkerStage a.closureDescriptors a.functions b.functions c) := by
    intro rest xs a b known ready ok
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact ⟨keep, ⟨.refl _ _, .unchanged (fun _ => rfl)⟩, fun _ => .refl _ _⟩
    · refine ⟨planCode plan, ⟨?_, decl_plan r (fun s mem => let h := known s mem; ⟨h.1, h.2.2⟩)⟩, ?_⟩
      · exact plan_stage_of inv rest (fun s mem => let h := known s mem; ⟨h.1, h.2.1 h.1⟩) ready r k
      · intro other
        exact plan_marked (fun s mem => ⟨(known s mem).1, other s mem⟩) r a.closureDescriptors
  induction steps generalizing pending m out with
  | nil =>
    rw [applyStepsPlanned] at ok
    exact batch known ready ok
  | cons s xs ih =>
    have rest := ih fun t mem => all t (List.mem_cons_of_mem s mem)
    have left := fun a first => inv.plan (xs := pending) (out := a)
      (fun t mem => (known t mem).1) ready first
    have table := fun a (first : applyPersistentPlan pending m = .ok a) =>
      congrArg Prod.snd (FirTalos.Binary.ClosureTables.persistent pending m a first)
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one, mark⟩ := batch known ready first
      obtain ⟨d, two, more⟩ := rest #[] (by simp) (inv.tails k (by assumption) (left a first)) run
      have more := more (by simp)
      rw [show (helperTailCalls k a).closureDescriptors = m.closureDescriptors from table a first] at more
      exact ⟨_, (one.trans ⟨tails_stage k a, .unchanged (fun _ => rfl)⟩).trans two,
        fun other => ((mark other).trans (tails_marked k a m.closureDescriptors)).trans more⟩
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      obtain ⟨c, one, mark⟩ := batch known ready first
      have cache : s = .cacheSets := by
        cases s <;> first | rfl |
          (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) |
          (simp only [isTailCallStep, not_true_eq_false] at plain)
      subst cache
      obtain ⟨d, two, decl, put⟩ := cache_stage_marked (own a (left a first)) second k
      obtain ⟨e, three, last⟩ := rest #[] (by simp) (inv.step rfl (left a first) second) run
      have last := last (by simp)
      rw [show a.closureDescriptors = m.closureDescriptors from table a first] at put
      rw [show b.closureDescriptors = m.closureDescriptors from
        (congrArg Prod.snd (FirTalos.Binary.ClosureTables.step _ a b second)).trans (table a first)] at last
      exact ⟨_, (one.trans ⟨two, .unchanged decl⟩).trans three,
        fun other => ((mark other).trans put).trans last⟩
    · rename_i light
      obtain ⟨c, stage, mark⟩ := rest (pending.push s) (fun t mem => by
        rcases Array.mem_push.mp mem with mem | rfl
        · exact known t mem
        · exact all t (by simp) (by rintro rfl; exact light rfl) (by simpa using plain))
        (by simpa using ready) ok
      refine ⟨c, stage, fun other => mark fun t mem => ?_⟩
      rcases Array.mem_push.mp mem with mem | rfl
      · exact other t mem
      · rintro rfl; exact light rfl

/-- The unmarked projection of `planned_joint_marked`, for consumers that only need the code map. -/
theorem planned_joint (inv : PlanInvariant I)
    (own : Caches G D)
    (k : Nat) (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, s ≠ .cacheSets → isTailCallStep s = false → BatchStep I G D F Ext s)
    (pending : Array ResidentLinker.Step)
    (known : ∀ s ∈ pending, BatchStep I G D F Ext s)
    {m out : Fir.Wasm.Module} (ready : I (pending.toList ++ steps) m)
    (ok : applyStepsPlanned k steps pending m = .ok out) :
    ∃ c, Joint G D F Ext k m.functions out.functions c := by
  obtain ⟨c, joint, _⟩ := planned_joint_marked inv (fun {_} m _ => own.at m)
    k steps all pending known ready ok
  exact ⟨c, joint⟩

end FirTalos.Binary.ExternalSlots
