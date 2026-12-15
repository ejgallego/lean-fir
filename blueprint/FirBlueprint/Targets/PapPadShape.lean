import FirBlueprint.Targets.PapPadOps
import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.CoreFragmentAcceptance
import FirBlueprint.Targets.NatFragmentAcceptance
import FirBlueprint.Targets.PairModuleShape
import FirBlueprint.Targets.PairTableCoverage
import FirBlueprint.Targets.PapCheckKeys
import FirBlueprint.Targets.PapCheckPrefix
import FirBlueprint.Targets.PapScanImports
import FirBlueprint.Targets.PapScanTables

/-! Symbolic module-shape validation for the padded pair-program module where
`pairRow q.steps` is placed first, followed by uniquely named projection pads
and `projectRow q.first`, with all functions exported. -/

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation
open Lean Fir.Wasm
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

open private firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex
  from Fir.Wasm.Validate
open private FirBlueprint.Targets.CoreFragment.forIn_ok
  from FirBlueprint.Targets.CoreFragmentAcceptance
open private FirBlueprint.Targets.NatFragment.noDuplicate
  from FirBlueprint.Targets.NatFragmentAcceptance
open private pair_descriptorsUnique
  from FirBlueprint.Targets.PairModuleShape

open private hashSetOfArray_contains_of_mem
  from FirBlueprint.Targets.PairTableCoverage

/-- The function names of the padded pair module are duplicate-free whenever
the extra helper names are distinct and avoid `` `main `` and `` `project ``. -/
theorem paddedPairModule_functionNames_nodup (q : PairProgram.Invocation)
    (extras : List (Name × Bool))
    (hNodup : (extras.map Prod.fst).Nodup)
    (hMain : `main ∉ extras.map Prod.fst)
    (hProject : `project ∉ extras.map Prod.fst) :
    let fs := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++
        [projectRow q.first])).toArray
    (fs.map (·.name)).toList.Nodup := by
  intro fs
  have hMap : (fs.map (·.name)).toList = `main :: (extras.map Prod.fst ++ [`project]) := by
    simp [fs, pairRow, entryRow, projectRow, List.map_map, Function.comp_def]
  rw [hMap, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp [hMain]
  · rw [List.nodup_append]
    refine ⟨hNodup, List.nodup_singleton _, ?_⟩
    intro a ha b hb hEq
    simp only [List.mem_singleton] at hb
    subst hb
    subst hEq
    exact hProject ha

/-- The padded pair-program symbolic module passes `validateModuleShape`
whenever the extra helper names are duplicate-free and disjoint from
`` `main `` and `` `project ``. -/
theorem paddedPairModule_shape (q : PairProgram.Invocation)
    (extras : List (Name × Bool))
    (hNodup : (extras.map Prod.fst).Nodup)
    (hMain : `main ∉ extras.map Prod.fst)
    (hProject : `project ∉ extras.map Prod.fst) :
    let fs := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++
        [projectRow q.first])).toArray
    let sym := { pairModule q with functions := fs, exports := fs.map (·.name) }
    validateModuleShape sym = .ok () := by
  intro fs sym
  have hFnUnique : firstDuplicateIndexed? (fs.map (·.name)) = none :=
    FirBlueprint.Targets.NatFragment.noDuplicate (fs.map (·.name))
      (paddedPairModule_functionNames_nodup q extras hNodup hMain hProject)
  have hDispatchUnique : firstDuplicateIndexed? (pairModule q).closureDispatch = none := by
    rw [pairModule_closureDispatch]
    cbv
  have hDescUnique : firstDuplicateIndexed? (pairModule q).closureDescriptors = none := by
    rw [pairModule_closureDescriptors]
    exact pair_descriptorsUnique
  have hOrder : ((pairModule q).runtimeOperations == collectRuntimeOps fs) = true := by
    rw [show collectRuntimeOps fs = (pairModule q).runtimeOperations from
      collectRuntimeOps_entry_pad_eq (pairRow q.steps) q.first extras]
    simp
  have hKeys := pairModule_noDuplicate_importKeys q
  have hNames := pairModule_import_names_unique q
  have hImports := pairModule_validateImportPrefix_ok q
  have hOps := pairModule_validateOperations_ok q
  have hOutside := pairModule_imports_filterMap_declaration?_eq_empty q
  have hMem : (pairModule q).memory = none := rfl
  have hSegs : (pairModule q).dataSegments = #[] := rfl
  have hInit : (pairModule q).initializers = #[] := rfl
  have hGlobals : (pairModule q).globals = #[] := rfl
  simp only [validateModuleShape, validateModuleShapeWithIndex, sym,
    hFnUnique, hDispatchUnique, hDescUnique, hOrder, hKeys, hNames, hImports, hOps, hOutside,
    hMem, hSegs, hInit, hGlobals, Array.empty_append,
    show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn (pairModule q).runtimeOperations PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro op mem
      have targets : ∀ name, op.closureTarget? = some name →
          (hashSetOfArray (pairModule q).closureDispatch).contains name = true := by
        exact fun _ => hashSetOfArray_collectClosureDispatch_contains
          (pairModule q).runtimeOperations (Array.mem_toList_iff.mp mem)
      have descriptors : ∀ kinds, op.closureDescriptor? = some kinds →
          (hashSetOfArray (pairModule q).closureDescriptors).contains kinds = true := by
        exact fun _ => hashSetOfArray_collectClosureDescriptors_contains
          (pairModule q).runtimeOperations (Array.mem_toList_iff.mp mem)
      cases h₁ : op.closureTarget? <;> cases h₂ : op.closureDescriptor? <;>
        simp [h₁, h₂, targets, descriptors]
  conv_lhs =>
    pattern (forIn (fs.map (·.name)) PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro name mem
      have hContains := hashSetOfArray_contains_of_mem (fs.map (·.name))
        (Array.mem_toList_iff.mp mem)
      simp [hContains]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
