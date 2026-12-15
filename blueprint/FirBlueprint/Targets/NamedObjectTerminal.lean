import FirBlueprint.Targets.NamedTerminal
import FirBlueprint.Targets.ObjectCompiledRun

/-! Exact source-side terminal evidence for all four `ObjectBoundary.Shape`
configurations on arbitrary `a b : UInt64`, without target-return premises.

1. Any successful named invocation of `s.source` at `main` on
   `(ObjectBoundary.pair a b).args` needs at least `8` units of fuel, observes
   `ReturnedObservation (ObjectBoundary.pair a b).consumed (.object (.tagged b))`,
   and reaches `s.finished a b` in `7` steps with full consumed runtime
   (`nextLocation = 1`, `globals = []`), `.yielded (.object (.tagged b))`
   control, and empty frame stack intact.
2. From `s.entryBody a b`, `6` source steps reach `s.finished a b`, and by
   source determinism every terminal execution from `s.entryBody a b` (and
   likewise from `s.start a b`) agrees in step count, terminal state, and
   observation. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem executeStep_finished (s : ObjectBoundary.Shape) (a b : UInt64)
    (impl : ExternalImpl) :
    executeStep impl (s.finished a b) =
      .done (ReturnedObservation (ObjectBoundary.pair a b).consumed (.object (.tagged b))) := by
  simp [executeStep, s.coreStep_finished a b, PairProgram.Invocation.answer,
    PairProgram.Invocation.right, ObjectBoundary.pair]

/-- Every terminal source execution starting from `s.start a b` takes exactly
`7` steps to `s.finished a b` and observes `ReturnedObservation` over the full
consumed runtime, retaining `nextLocation = 1`, `globals = []`,
`control = .yielded (.object (.tagged b))`, and `frames = []`. -/
theorem objectBoundary_named_terminal_unique (s : ObjectBoundary.Shape) (a b : UInt64)
    (impl : ExternalImpl) {n : Nat} {last : MachineState} {obs' : Observation}
    (hSteps : ExecSteps impl n (s.start a b) last)
    (hDone : executeStep impl last = .done obs') :
    n = 7 ∧
    last = s.finished a b ∧
    obs' = ReturnedObservation (ObjectBoundary.pair a b).consumed (.object (.tagged b)) ∧
    last.runtime = (ObjectBoundary.pair a b).consumed ∧
    last.runtime.nextLocation = 1 ∧
    last.runtime.globals = [] ∧
    last.control = .yielded (.object (.tagged b)) ∧
    last.frames = [] := by
  obtain ⟨hn, hlast, hobs⟩ :=
    execSteps_terminal_unique hSteps hDone (s.source_steps a b impl)
      (executeStep_finished s a b impl)
  subst hlast
  exact ⟨hn, rfl, hobs, rfl, rfl, rfl, rfl, rfl⟩

/-- Any successful named invocation of `s.source` at `main` on
`(ObjectBoundary.pair a b).args` requires `8 ≤ fuel`, returns
`ReturnedObservation (ObjectBoundary.pair a b).consumed (.object (.tagged b))`,
and reaches `s.finished a b` after `7` steps with full terminal runtime,
yielded control, and empty frame stack intact. Applies uniformly to all four
`ObjectBoundary.Shape` configurations and arbitrary `a b : UInt64`, without
assuming target return. -/
theorem objectBoundary_named_terminal (s : ObjectBoundary.Shape) (a b : UInt64)
    (impl : ExternalImpl) {fuel : Nat} {obs : Observation}
    (hRun : runProgram fuel impl s.source `main (ObjectBoundary.pair a b).args = .done obs) :
    8 ≤ fuel ∧
    obs = ReturnedObservation (ObjectBoundary.pair a b).consumed (.object (.tagged b)) ∧
    ∃ last : MachineState,
      ExecSteps impl 7 (s.start a b) last ∧
      executeStep impl last = .done obs ∧
      last = s.finished a b ∧
      last.runtime = (ObjectBoundary.pair a b).consumed ∧
      last.runtime.nextLocation = 1 ∧
      last.runtime.globals = [] ∧
      last.control = .yielded (.object (.tagged b)) ∧
      last.frames = [] := by
  obtain ⟨n, hLt, last, hSteps, hDone⟩ := FirBlueprint.Targets.SourceFuel.done_iff.mp hRun
  obtain ⟨rfl, hLast, hObs, hRt, hNext, hGlobals, hCtrl, hFrames⟩ :=
    objectBoundary_named_terminal_unique s a b impl hSteps hDone
  exact ⟨hLt, hObs, last, hSteps, hDone, hLast, hRt, hNext, hGlobals, hCtrl, hFrames⟩

/-- From `s.entryBody a b`, exactly `6` source steps (closure capture,
call staging, closure entry, and the 3-step return suffix) reach `s.finished a b`
for every `ObjectBoundary.Shape`, arbitrary `a b : UInt64`, and any `ExternalImpl`. -/
theorem objectBoundary_entryBody_steps (s : ObjectBoundary.Shape) (a b : UInt64)
    (impl : ExternalImpl) :
    ExecSteps impl 6 (s.entryBody a b) (s.finished a b) := by
  have hCapture : executeStep impl (s.entryBody a b) = .next (s.atCall a b) := by
    simp [executeStep, s.entryBody_step a b]
  have hStage : executeStep impl (s.atCall a b) = .next (s.pending a b) := by
    simp [executeStep, s.stage_step a b]
  have hEnter : executeStep impl (s.pending a b) = .next (s.inside a b) := by
    simp [executeStep, s.enter_step a b]
  exact .step hCapture (.step hStage (.step hEnter (s.finish_steps a b impl)))

/-- By source determinism, every terminal execution starting from `s.entryBody a b`
agrees with the canonical `6`-step execution to `s.finished a b` and its returned
observation over `(ObjectBoundary.pair a b).consumed`, retaining the full terminal
runtime (`nextLocation = 1`, `globals = []`), `.yielded (.object (.tagged b))`
control, and empty frame stack. -/
theorem objectBoundary_entryBody_terminal_unique (s : ObjectBoundary.Shape) (a b : UInt64)
    (impl : ExternalImpl) {n : Nat} {last : MachineState} {obs' : Observation}
    (hSteps : ExecSteps impl n (s.entryBody a b) last)
    (hDone : executeStep impl last = .done obs') :
    n = 6 ∧
    last = s.finished a b ∧
    obs' = ReturnedObservation (ObjectBoundary.pair a b).consumed (.object (.tagged b)) ∧
    last.runtime = (ObjectBoundary.pair a b).consumed ∧
    last.runtime.nextLocation = 1 ∧
    last.runtime.globals = [] ∧
    last.control = .yielded (.object (.tagged b)) ∧
    last.frames = [] := by
  obtain ⟨hn, hlast, hobs⟩ :=
    execSteps_terminal_unique hSteps hDone (objectBoundary_entryBody_steps s a b impl)
      (executeStep_finished s a b impl)
  subst hlast
  exact ⟨hn, rfl, hobs, rfl, rfl, rfl, rfl, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
