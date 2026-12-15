import FirBlueprint.Targets.ObjectBoundary
import FirBlueprint.Targets.SourceFuel

/-! Return suffix from `Shape.inside` to `Shape.finished`, exact terminal
`coreStep` equation at `Shape.finished`, and exact `runProgram` fuel cutoffs
for `ObjectBoundary.Shape`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private def yielded (s : Shape) (a b : UInt64) : MachineState :=
  { (pair a b).yielded with program := s.source }

private def resumed (s : Shape) (a b : UInt64) : MachineState :=
  { (pair a b).resumed with program := s.source }

private theorem coreStep_inside (s : Shape) (a b : UInt64) :
    coreStep (s.inside a b) = .next (s.yielded a b) := rfl

private theorem coreStep_yielded (s : Shape) (a b : UInt64) :
    coreStep (s.yielded a b) = .next (s.resumed a b) := rfl

private theorem coreStep_resumed (s : Shape) (a b : UInt64) :
    coreStep (s.resumed a b) = .next (s.finished a b) := rfl

/-- Three internal transitions take `s.inside a b` through the callee return,
caller frame resumption, and caller return to `s.finished a b`, for every
external implementation. -/
theorem finish_steps (s : Shape) (a b : UInt64) (impl : ExternalImpl) :
    ExecSteps impl 3 (s.inside a b) (s.finished a b) := by
  have h1 : executeStep impl (s.inside a b) = .next (s.yielded a b) := by
    simp [executeStep, s.coreStep_inside a b]
  have h2 : executeStep impl (s.yielded a b) = .next (s.resumed a b) := by
    simp [executeStep, s.coreStep_yielded a b]
  have h3 : executeStep impl (s.resumed a b) = .next (s.finished a b) := by
    simp [executeStep, s.coreStep_resumed a b]
  exact .step h1 (.step h2 (.step h3 (.refl _)))

/-- Exact terminal `coreStep` equation at `s.finished a b`: the empty-frame
yield completes with the returned observation for `(pair a b).consumed` and
`(pair a b).answer`. -/
theorem coreStep_finished (s : Shape) (a b : UInt64) :
    coreStep (s.finished a b) =
      .done (ReturnedObservation (pair a b).consumed (pair a b).answer) := rfl

/-- Exact `runProgram` completion characterization given a 7-step execution from
`s.start a b` to `s.finished a b`: it finishes with `obs` if and only if
`8 ≤ fuel` and `obs` is the returned observation. -/
theorem runProgram_done_iff (s : Shape) (a b : UInt64) (impl : ExternalImpl)
    (steps : ExecSteps impl 7 (s.start a b) (s.finished a b))
    (fuel : Nat) (obs : Observation) :
    runProgram fuel impl s.source `main (pair a b).args = .done obs ↔
      8 ≤ fuel ∧ obs = ReturnedObservation (pair a b).consumed (pair a b).answer :=
  FirBlueprint.Targets.SourceFuel.result_iff steps (by
    simp [executeStep, s.coreStep_finished a b])

/-- Exact `runProgram` fuel-exhaustion characterization given a 7-step execution
from `s.start a b` to `s.finished a b`: it runs out of fuel if and only if
`fuel < 8`. -/
theorem runProgram_outOfFuel_iff (s : Shape) (a b : UInt64) (impl : ExternalImpl)
    (steps : ExecSteps impl 7 (s.start a b) (s.finished a b))
    (fuel : Nat) :
    (∃ state, runProgram fuel impl s.source `main (pair a b).args = .outOfFuel state) ↔
      fuel < 8 := by
  cases hRun : runProgram fuel impl s.source `main (pair a b).args with
  | done obs =>
      have ⟨hGe, _⟩ := (s.runProgram_done_iff a b impl steps fuel obs).mp hRun
      constructor
      · rintro ⟨_, h⟩
        cases h
      · intro hLt
        omega
  | outOfFuel state =>
      constructor
      · intro _
        by_contra hGe
        have hDone := (s.runProgram_done_iff a b impl steps fuel
          (ReturnedObservation (pair a b).consumed (pair a b).answer)).mpr ⟨by omega, rfl⟩
        rw [hRun] at hDone
        cases hDone
      · intro _
        exact ⟨state, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
