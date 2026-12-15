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

variable (q : Invocation)

/-- Repeated counts introduce no duplicate imports or closure table
entries. The full symbolic shape check succeeds for every schedule. -/
theorem schedule_shape :
    validateModuleShape q.symbolicModule = .ok () := by
  have fn := q.functionNames_eq
  have keys := q.noDuplicate_importKeys
  have names := q.import_names_unique
  have imports := q.validateImportPrefix_ok
  have ops := q.validateOperations_ok
  have outside := q.imports_filterMap_declaration?_eq_empty
  have order : (q.symbolicModule.runtimeOperations ==
      collectRuntimeOps q.symbolicModule.functions) = true := by
    change (q.symbolicModule.runtimeOperations == q.symbolicModule.runtimeOperations) = true
    simp
  have dispatchUnique : firstDuplicateIndexed? q.symbolicModule.closureDispatch = none := by
    rw [q.symbolicModule_closureDispatch]
    exact pair_namesUnique
  have fieldsUnique : firstDuplicateIndexed? q.symbolicModule.closureDescriptors = none := by
    rw [q.symbolicModule_closureDescriptors]
    exact pair_descriptorsUnique
  have exports : q.symbolicModule.exports = #[`project, `main] := rfl
  have memory : q.symbolicModule.memory = none := rfl
  have segments : q.symbolicModule.dataSegments = #[] := rfl
  have init : q.symbolicModule.initializers = #[] := rfl
  have globals : q.symbolicModule.globals = #[] := rfl
  simp only [validateModuleShape, validateModuleShapeWithIndex, fn, dispatchUnique,
    fieldsUnique, exports, memory, segments, init, globals, outside, order, keys, names,
    imports, ops, pair_namesUnique, Array.empty_append,
    show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn q.symbolicModule.runtimeOperations PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro op mem
      have targets : ∀ name, op.closureTarget? = some name →
          (hashSetOfArray q.symbolicModule.closureDispatch).contains name = true :=
        fun _ => hashSetOfArray_collectClosureDispatch_contains _ (Array.mem_toList_iff.mp mem)
      have fields : ∀ kinds, op.closureDescriptor? = some kinds →
          (hashSetOfArray q.symbolicModule.closureDescriptors).contains kinds = true :=
        fun _ => hashSetOfArray_collectClosureDescriptors_contains _ (Array.mem_toList_iff.mp mem)
      cases h₁ : op.closureTarget? <;> cases h₂ : op.closureDescriptor? <;>
        simp [h₁, h₂, targets, fields]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
    pair_targetsContains_project, pair_targetsContains_main, ↓reduceIte,
    Bind.bind, Except.bind]
  rfl

end Invocation
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
