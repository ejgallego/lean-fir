import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PapScanCount
import FirBlueprint.Targets.PairScheduleOperationCheck

/-! Operation validation, runtime import-prefix validation, and absence of
declaration imports for `pairModule q` across arbitrary schedules. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure

open private validateOperations_of_forall validateImportPrefix_runtime
  from FirBlueprint.Targets.PairScheduleOperationCheck

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem pairModule_isClosure_false_of_mem_runtimeOperations
    (q : PairProgram.Invocation) {op : RuntimeOp}
    (hMem : op ∈ (pairModule q).runtimeOperations) :
    op.isClosure = false := by
  rcases (mem_pairModule_runtimeOperations_iff q op).mp hMem with hFixed | ⟨⟨flag, n⟩, _, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hFixed
    rcases hFixed with rfl | rfl | rfl | rfl <;> rfl
  · cases flag <;> rfl

/-- Every collected runtime operation in `pairModule q` is ABI well-formed
and non-closure, so `validateOperations` succeeds at offset `0`. -/
theorem pairModule_validateOperations_ok (q : PairProgram.Invocation) :
    validateOperations (pairModule q).runtimeOperations.toList 0 = .ok () := by
  have hWfAll := pairModule_runtimeOperations_abiWellFormed q
  apply validateOperations_of_forall
  · intro op hMem
    exact Array.all_eq_true'.mp hWfAll op (Array.mem_toList_iff.mp hMem)
  · intro op hMem
    exact pairModule_isClosure_false_of_mem_runtimeOperations q (Array.mem_toList_iff.mp hMem)

/-- The imports of `pairModule q` match the indexed runtime imports of its
collected runtime operations with no trailing external imports. -/
theorem pairModule_validateImportPrefix_ok (q : PairProgram.Invocation) :
    validateImportPrefix ((pairModule q).runtimeOperations.mapIdx runtimeImport).toList
      (pairModule q).imports.toList 0 = .ok () := by
  have hMap : ((pairModule q).runtimeOperations.mapIdx runtimeImport).toList =
      ((pairModule q).runtimeOperations.toList.zipIdx 0).map
        fun (op, i) => runtimeImport i op := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  change validateImportPrefix ((pairModule q).runtimeOperations.mapIdx runtimeImport).toList
    ((pairModule q).runtimeOperations.mapIdx runtimeImport).toList 0 = .ok ()
  rw [hMap]
  exact validateImportPrefix_runtime (pairModule q).runtimeOperations.toList 0 0

/-- Every import in `pairModule q` is a runtime import, so filtering for
declaration imports produces an empty array. -/
theorem pairModule_imports_filterMap_declaration?_eq_empty (q : PairProgram.Invocation) :
    (pairModule q).imports.filterMap (·.declaration?) = #[] := by
  apply Array.toList_inj.mp
  rw [Array.toList_filterMap, List.filterMap_eq_nil_iff]
  intro imp hMem
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
  simp only [pairModule, Array.getElem_mapIdx]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
