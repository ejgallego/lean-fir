module

public import FirTalos.Binary.ExternalNameGrowth
public import FirTalos.Binary.LinkerFinal
import all Fir.Wasm.Emit.TailCall

/-!
# Function names through persistent linker plans

Each persistent batch runs its steps on headers and a single probe. Only
the new suffix survives that planning pass. The rewritten source cohort
keeps its own names. At a materialization boundary the same reasoning
starts again on the functions accumulated so far.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalNames

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps applyStepsPlanned applyPersistentPlan
  helperTailCalls rewriteProbeName rewriteFunctionBatch RewritePlan)

abbrev StepGrows (s : ResidentLinker.Step) := Grows (applyStep false s)

private theorem plain {steps : List ResidentLinker.Step}
    (all : ∀ s ∈ steps, StepGrows s) {m out : Fir.Wasm.Module}
    (ok : applySteps false steps m = .ok out) : Growth m.functions out.functions := by
  induction steps generalizing m with
  | nil => rw [applySteps] at ok; cases ok; exact .refl _
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨next, one, more⟩ := bind_ok ok
    exact (all s (by simp) _ _ one).trans (ih (fun t mem => all t (by simp [mem])) more)

private theorem headers (m : Fir.Wasm.Module) :
    Growth m.functions (probeModule m).functions := by
  intro g mem
  rcases Array.mem_push.mp mem with old | rfl
  · obtain ⟨f, at_, rfl⟩ := Array.mem_map.mp old
    exact .inl ⟨f, at_, rfl⟩
  · exact .inr ⟨"_fir_resident_link_rewrite_probe", rfl⟩

private theorem rewritten {steps : Array ResidentLinker.Step} {m n p : Fir.Wasm.Module}
    {plan : RewritePlan} {fs : Array Function} (r : PlanResult steps m n p plan)
    (ok : m.functions.mapM (rewriteFunctionBatch plan) = .ok fs) :
    Growth m.functions fs := by
  refine (Growth.refl _).mapM _ ?_ ok
  intro f member g first
  refine (rewriteFunctionBatch_keeps ?_ first).name
  rcases r.code (.declaration f.name) with same | ⟨i, _, at_, _⟩
  · exact same
  · exact (planTargets_defined member (Array.mem_of_getElem? at_)).elim

private theorem batch {steps : Array ResidentLinker.Step}
    (all : ∀ s ∈ steps, StepGrows s) {m out : Fir.Wasm.Module}
    (ok : applyPersistentPlan steps m = .ok out) : Growth m.functions out.functions := by
  rcases persistentPlan steps m out ok with ⟨_, rfl⟩ | ⟨p, plan, r⟩
  · exact .refl _
  obtain ⟨fs, rewrite, split⟩ := r.functions
  have newNames := (headers m).trans (plain (fun s mem => all s (by simpa using mem)) r.steps)
  intro g mem
  rw [split] at mem
  rcases Array.mem_append.mp mem with first | last
  · exact rewritten r rewrite g first
  · obtain ⟨i, hi, rfl⟩ := Array.mem_extract_iff_getElem.mp last
    exact newNames _ (Array.getElem_mem _)

theorem tail_name (f : Function) : (TailCall.rewriteFunction f).1.name = f.name := by
  unfold TailCall.rewriteFunction
  split <;> rfl

private theorem tails (n : Nat) (m : Fir.Wasm.Module) :
    Growth m.functions (helperTailCalls n m).functions := by
  intro g mem
  obtain ⟨i, bound, at_⟩ := Array.mem_iff_getElem.mp mem
  simp only [helperTailCalls, Array.size_mapIdx] at bound
  simp only [helperTailCalls, Array.getElem_mapIdx] at at_
  subst g
  refine .inl ⟨_, Array.getElem_mem bound, ?_⟩
  split
  · rfl
  · exact tail_name _

theorem planned {k : Nat} {steps : List ResidentLinker.Step}
    (all : ∀ s ∈ steps, StepGrows s) {pending : Array ResidentLinker.Step}
    (known : ∀ s ∈ pending, StepGrows s) {m out : Fir.Wasm.Module}
    (ok : applyStepsPlanned k steps pending m = .ok out) :
    Growth m.functions out.functions := by
  induction steps generalizing m pending with
  | nil =>
    rw [applyStepsPlanned] at ok
    exact batch known ok
  | cons s xs ih =>
    have rest : ∀ t ∈ xs, StepGrows t := fun t mem => all t (List.mem_cons_of_mem s mem)
    rw [applyStepsPlanned] at ok
    split at ok
    · obtain ⟨a, first, run⟩ := bind_ok ok
      exact ((batch known first).trans (tails k a)).trans (ih rest (by simp) run)
    split at ok
    · obtain ⟨a, first, more⟩ := bind_ok ok
      obtain ⟨b, second, run⟩ := bind_ok more
      exact ((batch known first).trans (all s (by simp) a b second)).trans (ih rest (by simp) run)
    · refine ih rest ?_ ok
      intro t mem
      rcases Array.mem_push.mp mem with old | rfl
      · exact known t old
      · exact all _ (by simp)

end FirTalos.Binary.ExternalNames
