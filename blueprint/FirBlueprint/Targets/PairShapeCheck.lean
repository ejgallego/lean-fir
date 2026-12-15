import FirBlueprint.Targets.PairScheduleNodup
import FirBlueprint.Targets.PairScheduleNames
import FirBlueprint.Targets.PairScheduleTables
import FirBlueprint.Targets.PairScheduleOperationCheck
import FirBlueprint.Targets.PairTableCoverage
import FirBlueprint.Targets.PairScheduleDeclarations
import FirBlueprint.Targets.PairScheduleLowered
import FirBlueprint.Targets.PairModuleShape
import FirBlueprint.Targets.CoreFragmentAcceptance
import Batteries.Tactic.OpenPrivate

open Lean Fir.Wasm
open private firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex
  from Fir.Wasm.Validate
open private FirBlueprint.Targets.CoreFragment.forIn_ok
  from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

open private pair_namesUnique pair_descriptorsUnique pair_targetsContains_project
  pair_targetsContains_main from FirBlueprint.Targets.PairModuleShape

namespace Invocation

/-- The module shape argument depends on the collected tables, not on
the number of branches retained in the caller. -/
private theorem collected_shape (m : Fir.Wasm.Module)
    (fn : m.functions.map (·.name) = #[`project, `main])
    (keys : firstDuplicateIndexed? (m.imports.map (·.key)) = none)
    (names : firstDuplicateIndexed?
      (m.imports.map fun i => (i.moduleName, i.itemName)) = none)
    (imports : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList
      m.imports.toList 0 = .ok ())
    (ops : validateOperations m.runtimeOperations.toList 0 = .ok ())
    (outside : m.imports.filterMap (·.declaration?) = #[])
    (collected : m.runtimeOperations = collectRuntimeOps m.functions)
    (dispatch : m.closureDispatch = collectClosureDispatch m.runtimeOperations)
    (fields : m.closureDescriptors = collectClosureDescriptors m.runtimeOperations)
    (dispatchUnique : firstDuplicateIndexed? m.closureDispatch = none)
    (fieldsUnique : firstDuplicateIndexed? m.closureDescriptors = none)
    (exports : m.exports = #[`project, `main])
    (memory : m.memory = none) (segments : m.dataSegments = #[])
    (init : m.initializers = #[]) (globals : m.globals = #[]) :
    validateModuleShape m = .ok () := by
  have order : (m.runtimeOperations == collectRuntimeOps m.functions) = true := by
    rw [← collected]
    simp
  simp only [validateModuleShape, validateModuleShapeWithIndex, fn, dispatchUnique,
    fieldsUnique, exports, memory, segments, init, globals, outside, order, keys, names,
    imports, ops, pair_namesUnique, Array.empty_append,
    show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn m.runtimeOperations PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro op mem
      have targets : ∀ name, op.closureTarget? = some name →
          (hashSetOfArray m.closureDispatch).contains name = true := by
        rw [dispatch]
        exact fun _ => hashSetOfArray_collectClosureDispatch_contains
          m.runtimeOperations (Array.mem_toList_iff.mp mem)
      have descriptors : ∀ kinds, op.closureDescriptor? = some kinds →
          (hashSetOfArray m.closureDescriptors).contains kinds = true := by
        rw [fields]
        exact fun _ => hashSetOfArray_collectClosureDescriptors_contains
          m.runtimeOperations (Array.mem_toList_iff.mp mem)
      cases h₁ : op.closureTarget? <;> cases h₂ : op.closureDescriptor? <;>
        simp [h₁, h₂, targets, descriptors]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
    pair_targetsContains_project, pair_targetsContains_main, ↓reduceIte,
    Bind.bind, Except.bind]
  rfl

variable (q : Invocation)

/-- Repeated counts introduce no duplicate imports or closure table
entries. The full symbolic shape check succeeds for every schedule. -/
theorem schedule_shape :
    validateModuleShape q.symbolicModule = .ok () := by
  apply collected_shape _ q.functionNames_eq q.noDuplicate_importKeys q.import_names_unique
    q.validateImportPrefix_ok q.validateOperations_ok q.imports_filterMap_declaration?_eq_empty
    rfl rfl rfl _ _ rfl rfl rfl rfl rfl
  · rw [q.symbolicModule_closureDispatch]
    exact pair_namesUnique
  · rw [q.symbolicModule_closureDescriptors]
    exact pair_descriptorsUnique

end Invocation
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
