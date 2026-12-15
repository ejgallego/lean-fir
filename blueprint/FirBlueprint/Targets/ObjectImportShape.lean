import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.NatFragmentAcceptance
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram
open private firstDuplicateIndexed? from Fir.Wasm.Validate
open private noDuplicate from FirBlueprint.Targets.NatFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Every runtime import key in `s.symbolic` is distinct across all four
parameter/binder shapes. -/
theorem import_keys (s : Shape) :
    firstDuplicateIndexed? (s.symbolic.imports.map (·.key)) = none := by
  rcases s with ⟨tp, tb⟩
  cases tb <;> (
    apply noDuplicate
    conv =>
      pattern Array.toList _
      cbv
    simp [List.nodup_cons]
  )

/-- Every `(moduleName, itemName)` import pair in `s.symbolic` is distinct
across all four parameter/binder shapes. -/
theorem import_names (s : Shape) :
    firstDuplicateIndexed? (s.symbolic.imports.map fun i => (i.moduleName, i.itemName)) = none := by
  rcases s with ⟨tp, tb⟩
  cases tb <;> cbv

/-- The imports of `s.symbolic` match the indexed runtime-import prefix derived
from `s.operations` across all four parameter/binder shapes. -/
theorem import_prefix (s : Shape) :
    validateImportPrefix (s.operations.mapIdx runtimeImport).toList
      s.symbolic.imports.toList 0 = .ok () := by
  rcases s with ⟨tp, tb⟩
  cases tb <;> cbv

/-- Every collected runtime operation in `s.operations` passes operation
validation across all four parameter/binder shapes. -/
theorem operations_valid (s : Shape) :
    validateOperations s.operations.toList 0 = .ok () := by
  rcases s with ⟨tp, tb⟩
  cases tb <;> cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
