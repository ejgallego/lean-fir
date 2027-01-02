module

public import FirTalos.Binary.FrontierSlots
import all FirTalos.Binary.BinaryPureBridge
import all FirTalos.Binary.HostedClosureStart

/-!
The projection pass assigns the next two globals to the active object and
the number of projections left. The allocator frontier comes immediately after
the cache slots and is the only earlier runtime global. The invariant tracks this fact
through the policy suffix and the probes used by persistent plans.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.HelperStays
open Fir.Wasm Fir.Wasm.Emit
open FirTalos.Linker (persistentPlan probeModule bind_ok)
open Fir.Wasm.Emit.ResidentLinker (applyStep applySteps isTailCallStep)
open private step_preserves_data_and_init persistent_preserves_data_and_init
  from FirTalos.Binary.BinaryPureBridge
open private availableClosedApp_split from FirTalos.Binary.HostedClosureStart
open FirTalos.Linking (postCacheSteps)
open FirTalos.Linking (midPreCacheSteps)

/-- Only the allocator adds a global before closure projections. -/
def SlotStage : List ResidentLinker.Step → Nat → Prop
  | [], _ => True
  | .closureProjections :: ss, k => k = 1 ∧ .closureProjections ∉ ss
  | .allocator :: ss, k => SlotStage ss 1 ∧ k = 0
  | s :: ss, k => SlotStage ss k ∧ s ≠ .closureMatches ∧ s ≠ .cacheSets

def ClosureSlotReadyAt (initializers : Array Lean.Name) (ss : List ResidentLinker.Step) (m : Fir.Wasm.Module) : Prop :=
  m.initializers = initializers ∧ (.closureProjections ∈ ss → SlotStage ss m.globals.size)

variable {initializers : Array Lean.Name}

theorem ClosureSlotReadyAt.here {ss m} (h : ClosureSlotReadyAt initializers (.closureProjections :: ss) m) :
    m.cacheGlobalCount + m.globals.size = 2 * initializers.size + 1 := by
  have hh := h.2 (List.mem_cons_self ..)
  rw [SlotStage] at hh
  simp [Fir.Wasm.Module.cacheGlobalCount, h.1, hh.1]

private theorem slot_step {s ss m out} (h : ClosureSlotReadyAt initializers (s :: ss) m)
    (ok : applyStep false s m = .ok out) : ClosureSlotReadyAt initializers ss out := by
  have data := step_preserves_data_and_init s m out ok
  refine ⟨data.2.1.trans h.1, fun mem => ?_⟩
  have before := h.2 (List.mem_cons_of_mem _ mem)
  by_cases a : s = .allocator
  · subst s
    rw [SlotStage] at before
    rw [(allocator_step_at (Array.eq_empty_of_size_eq_zero before.2) ok).2]
    exact before.1
  by_cases p : s = .closureProjections
  · subst s
    rw [SlotStage] at before
    exact (before.2 mem).elim
  have good : SlotStage ss m.globals.size ∧ s ≠ .closureMatches ∧ s ≠ .cacheSets := by
    cases s <;> first | exact before | contradiction
  rw [data.2.2 a p good.2.1 good.2.2]
  exact good.1

private theorem slot_steps (xs ss : List ResidentLinker.Step) {m out : Fir.Wasm.Module}
    (h : ClosureSlotReadyAt initializers (xs ++ ss) m) (ok : applySteps false xs m = .ok out) :
    ClosureSlotReadyAt initializers ss out := by
  induction xs generalizing m with
  | nil => cases ok; exact h
  | cons s xs ih =>
    rw [applySteps] at ok
    obtain ⟨_, step, rest⟩ := bind_ok ok
    exact ih (slot_step h step) rest

theorem closureSlotReadyAt_invariant (initializers : Array Lean.Name) :
    PlanInvariant (ClosureSlotReadyAt initializers) where
  probe h := ⟨h.1, h.2⟩
  step _ h ok := slot_step h ok
  tails := by
    intro s ss m n tail h
    refine ⟨h.1, fun mem => ?_⟩
    have before := h.2 (List.mem_cons_of_mem _ mem)
    cases s <;> first | exact before.1 | cases tail
  plan := by
    intro xs ss m out _ h ok
    refine ⟨(persistent_preserves_data_and_init ok).2.trans h.1, ?_⟩
    rcases persistentPlan xs m out ok with ⟨none, rfl⟩ | ⟨p, _, r⟩
    · have nil : xs.toList = [] := by simpa using none
      rw [nil, List.nil_append] at h
      exact h.2
    · rw [r.rest.2.2.2.2]
      exact (slot_steps xs.toList ss (m := probeModule m) ⟨h.1, h.2⟩ r.steps).2

theorem closureSlotReadyAt_start {m : Fir.Wasm.Module} (src : Fir.Wasm.Module)
    (hi : m.initializers = initializers) (hg : m.globals = #[]) :
    ClosureSlotReadyAt initializers (ResidentLinker.availableCommonSteps src ++
      ResidentLinker.closedApplicationFamilySteps).toList m := by
  obtain ⟨xs, pre, steps⟩ := availableClosedApp_split src
  rw [steps]
  refine ⟨hi, ?_⟩
  rw [hg]
  clear steps
  induction xs with
  | nil => simp [SlotStage, midPreCacheSteps, postCacheSteps]
  | cons s xs ih =>
    intro mem
    have tail := ih (fun x hx => pre x (List.mem_cons_of_mem _ hx)) (by simp)
    rcases pre s (List.mem_cons_self ..) with rfl | rfl | rfl | rfl <;>
      exact ⟨tail, by simp, by simp⟩

end FirTalos.Binary.HelperStays
