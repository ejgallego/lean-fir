import FirBlueprint.Targets.ObjectBoundaryReached
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

variable (s : Shape)


/-- The one extra partial-application row also moves both internal calls. -/
theorem symbolic_imports_size :
    s.symbolic.imports.size = if s.taggedBinder then 9 else 8 := by
  simp [symbolic, s.operations_size]

/-- The adapted caller uses the actual numeric indices throughout both
branches of each dispatch test. -/
theorem callerRow_body_adapted :
    FirTalos.instructions s.symbolic s.callerRow [] s.callerRow.body = .ok s.entryTape := by
  rw [callerRow, s.callCode_eq_dispatch]
  rcases s with ⟨tp,tb⟩
  cases tp <;> cases tb <;> cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
