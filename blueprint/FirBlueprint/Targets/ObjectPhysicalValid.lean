import FirBlueprint.Targets.ObjectBoundaryReached

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- The physical Wasm module built from `s.symbolic` passes Talos's module
validator across all four parameter/binder `Shape` configurations. -/
theorem physical_valid (s : Shape) :
    (s.physical s.symbolic).validate = .ok () := by
  rcases s with ⟨_, tb⟩
  cases tb <;> cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
