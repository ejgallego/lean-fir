import FirTalos.Binary.ExternalPlan

/-!
# One code map for runtime and external calls

In a batch the certificate for both parts comes from the same PlanResult.
Tail conversion keeps the code, and cache publication keeps every
declaration call. The stages compose even if the policy contains several
batches or more than one cache step.
-/

set_option autoImplicit false
namespace FirTalos.Binary.ExternalSlots

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Binary.HelperStays
open FirTalos.Linker (Code keep andThen planCode PlanResult persistentPlan bind_ok)
open private applyStep applyPersistentPlan applyStepsPlanned isTailCallStep
  requiresMaterializedBodies RewritePlan from Fir.Wasm.Emit.ResidentLinker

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

theorem planned_joint (inv : PlanInvariant I)
    (own : Caches G D)
    (k : Nat) (steps : List ResidentLinker.Step)
    (all : ∀ s ∈ steps, s ≠ .cacheSets → isTailCallStep s = false → BatchStep I G D F Ext s)
    (pending : Array ResidentLinker.Step)
    (known : ∀ s ∈ pending, BatchStep I G D F Ext s)
    {m out : Fir.Wasm.Module} (ready : I (pending.toList ++ steps) m)
    (ok : applyStepsPlanned k steps pending m = .ok out) :
    ∃ c, Joint G D F Ext k m.functions out.functions c := by
  have batch : ∀ {rest : List ResidentLinker.Step} {xs : Array ResidentLinker.Step}
      {a b : Fir.Wasm.Module}, (∀ s ∈ xs, BatchStep I G D F Ext s) →
      I (xs.toList ++ rest) a → applyPersistentPlan xs a = .ok b →
      ∃ c, Joint G D F Ext k a.functions b.functions c := by
    intro rest xs a b known ready ok
    rcases persistentPlan xs a b ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
    · exact ⟨keep, .refl _ _, .unchanged (fun _ => rfl)⟩
    · exact ⟨planCode plan,
        plan_stage_of inv rest (fun s mem => let h := known s mem; ⟨h.1, h.2.1 h.1⟩) ready r k,
        decl_plan r (fun s mem => let h := known s mem; ⟨h.1, h.2.2⟩)⟩
  induction steps generalizing pending m with
  | nil =>
    rw [applyStepsPlanned] at ok
    exact batch known ready ok
  | cons s xs ih =>
    have rest := ih fun t mem => all t (List.mem_cons_of_mem s mem)
    have left := fun a first => inv.plan (xs := pending) (out := a)
      (fun t mem => (known t mem).1) ready first
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      obtain ⟨c, one⟩ := batch known ready first
      obtain ⟨d, two⟩ := rest #[] (by simp) (inv.tails k (by assumption) (left a first)) run
      exact ⟨_, (one.trans ⟨tails_stage k a, .unchanged (fun _ => rfl)⟩).trans two⟩
    next plain =>
    split at ok
    · next materialized =>
      obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      obtain ⟨c, one⟩ := batch known ready first
      have eq : s = .cacheSets := by
        cases s <;> first | rfl |
          (simp only [requiresMaterializedBodies, Bool.false_eq_true] at materialized; done) |
          (simp only [isTailCallStep, not_true_eq_false] at plain)
      subst s
      obtain ⟨d, two, decl, _⟩ := cache_stage_marked (own.at a) second k
      obtain ⟨e, three⟩ := rest #[] (by simp) (inv.step rfl (left a first) second) run
      exact ⟨_, (one.trans ⟨two, .unchanged decl⟩).trans three⟩
    · refine rest _ (fun t mem => ?_) (by simpa using ready) ok
      rcases Array.mem_push.mp mem with mem | rfl
      · exact known t mem
      · rename_i light
        exact all t (by simp) (by rintro rfl; exact light rfl) (by simpa using plain)

end FirTalos.Binary.ExternalSlots
