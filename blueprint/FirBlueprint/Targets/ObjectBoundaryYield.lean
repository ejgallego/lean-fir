import FirBlueprint.Targets.ObjectBoundary

/-! Return suffix from `Shape.inside` to `Shape.finished`, and the exact terminal
`coreStep` equation at `Shape.finished` for `ObjectBoundary.Shape`. -/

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

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
