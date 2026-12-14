import FirTalos.Correctness.ABI
import Std.Data.HashSet.Lemmas
import FirBlueprint.Targets.PairProgram
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate

open Lean Fir.Wasm
open private firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex
  from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

private theorem pair_closureDispatch :
    collectClosureDispatch operations = #[`project, `main] := by
  cbv

private theorem pair_closureDescriptors :
    collectClosureDescriptors operations = #[#[.tobject]] := by
  cbv

private theorem pair_namesUnique :
    firstDuplicateIndexed? #[`project, `main] = none := by
  cbv

private theorem pair_descriptorsUnique :
    firstDuplicateIndexed? (#[#[.tobject]] : Array (Array AbiKind)) = none := by
  cbv

private theorem pair_externalNames :
    (operations.mapIdx runtimeImport).filterMap (·.declaration?) = #[] := by
  cbv

private theorem pair_operationsBeq :
    (operations == operations) = true := by
  cbv

private theorem pair_targetsContains_project :
    (hashSetOfArray #[`project, `main]).contains `project = true := by
  cbv

private theorem pair_targetsContains_main :
    (hashSetOfArray #[`project, `main]).contains `main = true := by
  cbv

private theorem pair_descriptorsContains :
    (hashSetOfArray (#[#[.tobject]] : Array (Array AbiKind))).contains #[.tobject] = true := by
  simp only [hashSetOfArray, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, Std.HashSet.contains_insert_self]

theorem pair_shape (first : Bool)
    (hOps : collectRuntimeOps #[projectRow first, entryRow schedule] = operations)
    (hKeyUnique : firstDuplicateIndexed? ((symbolic first).imports.map (·.key)) = none)
    (hImportUnique :
      firstDuplicateIndexed? ((symbolic first).imports.map fun i => (i.moduleName, i.itemName)) =
        none)
    (hImportPrefix :
      validateImportPrefix (operations.mapIdx runtimeImport).toList
        (symbolic first).imports.toList 0 = .ok ())
    (hValidOps : validateOperations operations.toList 0 = .ok ()) :
    validateModuleShape (symbolic first) = .ok () := by
  have hFnNames : (symbolic first).functions.map (·.name) = #[`project, `main] := by
    simp only [symbolic, List.map_toArray, List.map_cons, List.map_nil, projectRow, entryRow]
  have hDispatch : (symbolic first).closureDispatch = #[`project, `main] := pair_closureDispatch
  have hDescriptors : (symbolic first).closureDescriptors = #[#[.tobject]] := pair_closureDescriptors
  have hRuntimeOps : (symbolic first).runtimeOperations = operations := rfl
  have hExports : (symbolic first).exports = #[`project, `main] := rfl
  have hMemory : (symbolic first).memory = none := rfl
  have hSegments : (symbolic first).dataSegments = #[] := rfl
  have hInit : (symbolic first).initializers = #[] := rfl
  have hGlobals : (symbolic first).globals = #[] := rfl
  have hExtNames : (symbolic first).imports.filterMap (·.declaration?) = #[] := pair_externalNames
  have hOrder :
      (operations == collectRuntimeOps (symbolic first).functions) = true := by
    change (operations == collectRuntimeOps #[projectRow first, entryRow schedule]) = true
    rw [hOps]
    exact pair_operationsBeq
  simp only [validateModuleShape, validateModuleShapeWithIndex,
    hFnNames, hDispatch, hDescriptors, hRuntimeOps, hExports, hMemory, hSegments, hInit, hGlobals,
    hExtNames, hOrder, hKeyUnique, hImportUnique, hImportPrefix, hValidOps,
    pair_namesUnique, pair_descriptorsUnique, Array.empty_append,
    show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  simp only [operations, partialOp, fieldOp, ← Array.forIn_toList,
    List.forIn_cons, List.forIn_nil,
    RuntimeOp.closureTarget?, RuntimeOp.closureDescriptor?,
    pair_targetsContains_project, pair_targetsContains_main, pair_descriptorsContains,
    ↓reduceIte, Bind.bind, Except.bind]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
