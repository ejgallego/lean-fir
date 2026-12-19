import FirBlueprint.Targets.PairFullTrace

/-! Trace to the terminal state for every `PairProgram.Invocation` and
arbitrary external implementation, without compilation checks, immediate-tag
restrictions or width bounds. The general runner lemmas give the cutoff. -/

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

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
