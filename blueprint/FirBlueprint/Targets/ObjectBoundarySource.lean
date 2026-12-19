import FirBlueprint.Targets.SourceFuel
import FirBlueprint.Targets.ObjectBoundaryEntry
import FirBlueprint.Targets.ObjectBoundaryTransfer
import FirBlueprint.Targets.ObjectBoundaryYield
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)

/-- Every input reaches the application after the capture, enters the
projection after two more steps and yields the supplied tag. -/
theorem source_steps (a b : UInt64) (impl : ExternalImpl) :
    ExecSteps impl 7 (s.start a b) (s.finished a b) := by
  have stage : executeStep impl (s.atCall a b) = .next (s.pending a b) := by
    simp [executeStep, s.stage_step]
  have enter : executeStep impl (s.pending a b) = .next (s.inside a b) := by
    simp [executeStep, s.enter_step]
  exact appendSourceSteps (m := 2) (n := 5) (s.reach_call a b impl)
    (.step stage (.step enter (s.finish_steps a b impl)))

/-- The receiving annotations do not affect what the source machine
returns or how much fuel it needs. -/
theorem source_result (a b : UInt64) (impl : ExternalImpl) (fuel : Nat) :
    (∀ obs, runProgram fuel impl s.source `main (pair a b).args = .done obs ↔
      8 ≤ fuel ∧ obs = ReturnedObservation (pair a b).consumed (.object (.tagged b))) ∧
    ((∃ st, runProgram fuel impl s.source `main (pair a b).args = .outOfFuel st) ↔
      fuel < 8) :=
  let steps := s.source_steps a b impl
  have done : executeStep impl (s.finished a b) =
      .done (ReturnedObservation (pair a b).consumed (pair a b).answer) := by
    simp [executeStep, s.coreStep_finished a b]
  ⟨fun _ => SourceFuel.result_iff steps done, SourceFuel.exhausted_exists_iff steps done⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
