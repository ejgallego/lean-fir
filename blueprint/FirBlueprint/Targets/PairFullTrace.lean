import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairInvoke
import FirBlueprint.Targets.PairCountTrace
import FirBlueprint.Targets.PairTransfer
import FirBlueprint.Targets.PairResume
import FirBlueprint.Targets.SourceFuel

/-! Full source execution trace, evaluation, and exact fuel cutoff from
`q.initialBody` for every `PairProgram.Invocation`. -/

open Fir.LeanIR.Impure
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- Executing from `q.initialBody` through closure allocation, the `q.steps`
reference-count sequence, closure transfer into `project`, and caller
resumption reaches `q.finished` in exactly `q.steps.length + 6` steps. -/
theorem initialBody_steps (impl : ExternalImpl) :
    ExecSteps impl (q.steps.length + 6) q.initialBody q.finished := by
  have hAlloc : executeStep impl q.initialBody = .next (q.counted 1 q.steps) := by
    simp [executeStep, q.initialBody_step]
  have hCount : ExecSteps impl q.steps.length (q.counted 1 q.steps) (q.counted q.owners []) := by
    have trace := q.countTrace_steps impl (rest := []) q.balanced
    simpa using trace
  have hPending : executeStep impl (q.counted q.owners []) = .next q.pending := by
    simp [executeStep, q.coreStep_counted_nil]
  have hInside : executeStep impl q.pending = .next q.inside := by
    simp [executeStep, q.coreStep_pending]
  have hYielded : executeStep impl q.inside = .next q.yielded := by
    simp [executeStep, q.step_inside]
  have hResumed : executeStep impl q.yielded = .next q.resumed := by
    simp [executeStep, q.step_yielded]
  have hFinished : executeStep impl q.resumed = .next q.finished := by
    simp [executeStep, q.step_resumed]
  have hSuffix : ExecSteps impl 5 (q.counted q.owners []) q.finished :=
    .step hPending (.step hInside (.step hYielded (.step hResumed (.step hFinished (.refl _)))))
  exact .step hAlloc (execSteps_trans_exact hCount hSuffix)

/-- Every external implementation evaluates `q.initialBody` to the terminal
returned observation carrying `q.consumed` and `q.answer`. -/
theorem initialBody_evaluates (impl : ExternalImpl) :
    ExecEvaluates impl q.initialBody (ReturnedObservation q.consumed q.answer) :=
  ⟨q.steps.length + 6, q.finished, q.initialBody_steps impl, by
    simp [executeStep, q.step_finished]⟩

/-- Exact fuel cutoff for `run` from `q.initialBody` to finish with an
observation: it succeeds with `obs` if and only if at least `q.steps.length + 7`
fuel is provided and `obs = ReturnedObservation q.consumed q.answer`. -/
theorem initialBody_run_done_iff (impl : ExternalImpl) (fuel : Nat) (obs : Observation) :
    run fuel impl q.initialBody = .done obs ↔
      q.steps.length + 7 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer :=
  FirBlueprint.Targets.SourceFuel.result_iff (q.initialBody_steps impl) (by
    simp [executeStep, q.step_finished])

/-- Exact fuel exhaustion cutoff for `run` from `q.initialBody`: it runs out of
fuel if and only if strictly fewer than `q.steps.length + 7` fuel is provided. -/
theorem initialBody_run_outOfFuel_iff (impl : ExternalImpl) (fuel : Nat) :
    (∃ state, run fuel impl q.initialBody = .outOfFuel state) ↔
      fuel < q.steps.length + 7 := by
  cases hRun : run fuel impl q.initialBody with
  | done obs =>
      have ⟨hGe, _⟩ := (q.initialBody_run_done_iff impl fuel obs).mp hRun
      constructor
      · rintro ⟨_, h⟩
        cases h
      · intro hLt
        omega
  | outOfFuel state =>
      constructor
      · intro _
        by_contra hGe
        have hDone := (q.initialBody_run_done_iff impl fuel
          (ReturnedObservation q.consumed q.answer)).mpr ⟨by omega, rfl⟩
        rw [hRun] at hDone
        cases hDone
      · intro _
        exact ⟨state, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
