import FirBlueprint.Targets.PairFullTrace

/-! Direct source `runProgram` trace and exact fuel cutoffs for every
`PairProgram.Invocation`, arbitrary external implementation `impl`, and
arbitrary `fuel`, proved directly from `PairFullTrace` and `q.start` without
compilation checks, immediate-tag restrictions, or width bounds. -/

open Fir.LeanIR.Impure
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/-- Executing from `q.start` through entry invocation, closure allocation,
the `q.steps` reference-count sequence, closure transfer into `project`, and
caller resumption reaches `q.finished` in exactly `q.steps.length + 7` steps. -/
theorem papRunSource_steps (q : PairProgram.Invocation) (impl : ExternalImpl) :
    ExecSteps impl (q.steps.length + 7) q.start q.finished := by
  have hStart : executeStep impl q.start = .next q.initialBody := by
    simp [executeStep, q.start_step]
  exact .step hStart (q.initialBody_steps impl)

/-- The reached terminal state `q.finished` finishes in one step with
`ReturnedObservation q.consumed q.answer` under any external implementation. -/
theorem papRunSource_terminal (q : PairProgram.Invocation) (impl : ExternalImpl) :
    executeStep impl q.finished = .done (ReturnedObservation q.consumed q.answer) := by
  simp [executeStep, q.step_finished]

/-- Exact `runProgram` completion characterization for arbitrary observation `obs`:
it terminates with `obs` if and only if at least `q.steps.length + 8` fuel is
supplied and `obs = ReturnedObservation q.consumed q.answer`. -/
theorem papRunSource_runProgram_done_obs_iff
    (q : PairProgram.Invocation) (impl : ExternalImpl) (fuel : Nat) (obs : Observation) :
    runProgram fuel impl q.source `main q.args {} = .done obs ↔
      q.steps.length + 8 ≤ fuel ∧ obs = ReturnedObservation q.consumed q.answer :=
  FirBlueprint.Targets.SourceFuel.result_iff
    (papRunSource_steps q impl) (papRunSource_terminal q impl)

/-- Exact `runProgram` fuel cutoff for the terminal returned observation
`ReturnedObservation q.consumed q.answer`. -/
private theorem papRunSource_runProgram_done_iff
    (q : PairProgram.Invocation) (impl : ExternalImpl) (fuel : Nat) :
    runProgram fuel impl q.source `main q.args {} =
      .done (ReturnedObservation q.consumed q.answer) ↔
      q.steps.length + 8 ≤ fuel := by
  simpa using papRunSource_runProgram_done_obs_iff q impl fuel
    (ReturnedObservation q.consumed q.answer)

/-- Exact `runProgram` fuel exhaustion cutoff: it runs out of fuel if and only
if strictly fewer than `q.steps.length + 8` fuel units are provided. -/
theorem papRunSource_runProgram_outOfFuel_iff
    (q : PairProgram.Invocation) (impl : ExternalImpl) (fuel : Nat) :
    (∃ state, runProgram fuel impl q.source `main q.args {} = .outOfFuel state) ↔
      fuel < q.steps.length + 8 := by
  cases hRun : runProgram fuel impl q.source `main q.args {} with
  | done obs =>
      have ⟨hGe, _⟩ := (papRunSource_runProgram_done_obs_iff q impl fuel obs).mp hRun
      constructor
      · rintro ⟨_, h⟩
        cases h
      · intro hLt
        omega
  | outOfFuel state =>
      constructor
      · intro _
        by_contra hGe
        have hDone := (papRunSource_runProgram_done_iff q impl fuel).mpr (by omega)
        rw [hRun] at hDone
        cases hDone
      · intro _
        exact ⟨state, rfl⟩

/-- Whenever `fuel < q.steps.length + 8`, `runProgram` exhausts fuel at the
unique state reachable in `fuel` execution steps from `q.start`. -/
theorem papRunSource_runProgram_outOfFuel_of_lt
    (q : PairProgram.Invocation) (impl : ExternalImpl) {fuel : Nat}
    (hlt : fuel < q.steps.length + 8) :
    ∃ state,
      ExecSteps impl fuel q.start state ∧
      runProgram fuel impl q.source `main q.args {} = .outOfFuel state := by
  obtain ⟨state, hOut⟩ := (papRunSource_runProgram_outOfFuel_iff q impl fuel).mpr hlt
  exact ⟨state, FirBlueprint.Targets.SourceFuel.exhausted_iff.mp hOut, hOut⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
