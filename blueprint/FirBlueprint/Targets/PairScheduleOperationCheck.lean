import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairRuntimeMembers
import FirBlueprint.Targets.PairScheduleLowered
import Fir.Wasm.Validate

/-! Operation validation, runtime import-prefix validation, and absence of
declaration imports for `q.symbolicModule` across arbitrary schedules. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem isClosure_false_of_mem_runtimeOperations
    {op : RuntimeOp} (hMem : op ∈ q.symbolicModule.runtimeOperations) :
    op.isClosure = false := by
  have hChar := (mem_collectRuntimeOps_iff q op).mp hMem
  rcases hChar with ⟨hOp, _, _⟩ | ⟨flag, n, _, rfl⟩
  · simp only [operations, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hOp
    rcases hOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rfl
  · cases flag <;> rfl

private theorem validateOperations_of_forall
    (ops : List RuntimeOp) (offset : Nat)
    (hWf : ∀ op ∈ ops, op.abiWellFormed = true)
    (hNoClosure : ∀ op ∈ ops, op.isClosure = false) :
    validateOperations ops offset = .ok () := by
  induction ops generalizing offset with
  | nil => rfl
  | cons op rest ih =>
    simp only [validateOperations, hWf op List.mem_cons_self,
      hNoClosure op List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih (offset + 1)
      (fun r h => hWf r (List.mem_cons_of_mem op h))
      (fun r h => hNoClosure r (List.mem_cons_of_mem op h))

private theorem validateImportPrefix_runtime
    (ops : List RuntimeOp) (start offset : Nat) :
    let rows := (ops.zipIdx start).map fun (op, i) => runtimeImport i op
    validateImportPrefix rows rows offset = .ok () := by
  induction ops generalizing start offset with
  | nil => rfl
  | cons op rest ih =>
    have hRefl : (runtimeImport start op == runtimeImport start op) = true := by
      let row := runtimeImport start op
      change ((row.key == row.key) && ((row.moduleName == row.moduleName) &&
        ((row.itemName == row.itemName) && ((row.signature == row.signature) &&
          ((none : Option ExternalTypes) == none))))) = true
      simp
    simp only [List.zipIdx_cons, List.map_cons, validateImportPrefix, hRefl, ↓reduceIte]
    exact ih (start + 1) (offset + 1)

/-- Every collected runtime operation in `q.symbolicModule` is ABI well-formed
and non-closure, so `validateOperations` succeeds at offset `0`. -/
theorem validateOperations_ok :
    validateOperations q.symbolicModule.runtimeOperations.toList 0 = .ok () := by
  have hWfAll := q.collected_bounds.1
  apply validateOperations_of_forall
  · intro op hMem
    exact Array.all_eq_true'.mp hWfAll op (Array.mem_toList_iff.mp hMem)
  · intro op hMem
    exact q.isClosure_false_of_mem_runtimeOperations (Array.mem_toList_iff.mp hMem)

/-- The imports of `q.symbolicModule` match the indexed runtime imports of its
collected runtime operations with no trailing external imports. -/
theorem validateImportPrefix_ok :
    validateImportPrefix (q.symbolicModule.runtimeOperations.mapIdx runtimeImport).toList
      q.symbolicModule.imports.toList 0 = .ok () := by
  have hMap : (q.symbolicModule.runtimeOperations.mapIdx runtimeImport).toList =
      (q.symbolicModule.runtimeOperations.toList.zipIdx 0).map
        fun (op, i) => runtimeImport i op := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  change validateImportPrefix (q.symbolicModule.runtimeOperations.mapIdx runtimeImport).toList
    (q.symbolicModule.runtimeOperations.mapIdx runtimeImport).toList 0 = .ok ()
  rw [hMap]
  exact validateImportPrefix_runtime q.symbolicModule.runtimeOperations.toList 0 0

/-- Every import in `q.symbolicModule` is a runtime import, so filtering for
declaration imports produces an empty array. -/
theorem imports_filterMap_declaration?_eq_empty :
    q.symbolicModule.imports.filterMap (·.declaration?) = #[] := by
  apply Array.toList_inj.mp
  rw [Array.toList_filterMap, List.filterMap_eq_nil_iff]
  intro imp hMem
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hMem)
  simp only [symbolicModule, Array.getElem_mapIdx]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
