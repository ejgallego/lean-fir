import FirBlueprint.Targets.ObjectBoundaryReached
import Fir.Wasm.Validate
import Std.Data.HashSet.Lemmas
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension PairProgram
open private firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex
  from Fir.Wasm.Validate

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem closureDispatch_eq (s : Shape) :
    collectClosureDispatch s.operations = #[`project, `main] := by
  rcases s with ⟨_, tb⟩
  cases tb <;> cbv

private theorem closureDescriptors_eq (s : Shape) :
    collectClosureDescriptors s.operations = #[#[.tobject]] := by
  rcases s with ⟨_, tb⟩
  cases tb <;> cbv

private theorem namesUnique :
    firstDuplicateIndexed? #[`project, `main] = none := by
  cbv

private theorem descriptorsUnique :
    firstDuplicateIndexed? (#[#[.tobject]] : Array (Array AbiKind)) = none := by
  cbv

private theorem externalNames_eq (s : Shape) :
    (s.operations.mapIdx runtimeImport).filterMap (·.declaration?) = #[] := by
  rcases s with ⟨_, tb⟩
  cases tb <;> cbv

private theorem operations_beq (s : Shape) :
    (s.operations == s.operations) = true := by
  rcases s with ⟨_, tb⟩
  cases tb <;> cbv

private theorem targetsContains_project :
    (hashSetOfArray #[`project, `main]).contains `project = true := by
  cbv

private theorem targetsContains_main :
    (hashSetOfArray #[`project, `main]).contains `main = true := by
  cbv

private theorem descriptorsContains :
    (hashSetOfArray (#[#[.tobject]] : Array (Array AbiKind))).contains #[.tobject] = true := by
  simp only [hashSetOfArray, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, Std.HashSet.contains_insert_self]

/-- Symbolic module-shape validation for every object-boundary shape, given
the four standard import and runtime-operation validation premises. -/
theorem module_shape (s : Shape)
    (hKeyUnique : firstDuplicateIndexed? (s.symbolic.imports.map (·.key)) = none)
    (hImportUnique :
      firstDuplicateIndexed? (s.symbolic.imports.map fun i => (i.moduleName, i.itemName)) =
        none)
    (hImportPrefix :
      validateImportPrefix (s.operations.mapIdx runtimeImport).toList
        s.symbolic.imports.toList 0 = .ok ())
    (hValidOps : validateOperations s.operations.toList 0 = .ok ()) :
    validateModuleShape s.symbolic = .ok () := by
  have hFnNames : s.symbolic.functions.map (·.name) = #[`project, `main] := by
    simp only [symbolic, List.map_toArray, List.map_cons, List.map_nil,
      targetRow, callerRow, projectRow, entryRow]
  have hDispatch : s.symbolic.closureDispatch = #[`project, `main] := s.closureDispatch_eq
  have hDescriptors : s.symbolic.closureDescriptors = #[#[.tobject]] := s.closureDescriptors_eq
  have hRuntimeOps : s.symbolic.runtimeOperations = s.operations := rfl
  have hExports : s.symbolic.exports = #[`project, `main] := rfl
  have hMemory : s.symbolic.memory = none := rfl
  have hSegments : s.symbolic.dataSegments = #[] := rfl
  have hInit : s.symbolic.initializers = #[] := rfl
  have hGlobals : s.symbolic.globals = #[] := rfl
  have hExtNames : s.symbolic.imports.filterMap (·.declaration?) = #[] := s.externalNames_eq
  have hOrder :
      (s.operations == collectRuntimeOps s.symbolic.functions) = true := by
    change (s.operations == collectRuntimeOps #[s.targetRow, s.callerRow]) = true
    rw [s.collected]
    exact s.operations_beq
  simp only [validateModuleShape, validateModuleShapeWithIndex,
    hFnNames, hDispatch, hDescriptors, hRuntimeOps, hExports, hMemory, hSegments, hInit, hGlobals,
    hExtNames, hOrder, hKeyUnique, hImportUnique, hImportPrefix, hValidOps,
    namesUnique, descriptorsUnique, Array.empty_append,
    show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  rcases s with ⟨_, tb⟩
  cases tb <;>
    simp only [operations, partialOp, fieldOp, Bool.false_eq_true, ↓reduceIte,
      ← Array.forIn_toList, List.forIn_cons, List.forIn_nil,
      RuntimeOp.closureTarget?, RuntimeOp.closureDescriptor?,
      targetsContains_project, targetsContains_main, descriptorsContains,
      Bind.bind, Except.bind] <;>
    rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
