import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PapScanCount
import FirBlueprint.Targets.PairScheduleNodup
import FirBlueprint.Targets.PairScheduleNames

/-! Distinctness of runtime import keys and runtime import `(moduleName, itemName)`
pairs for the filtered pair module `pairModule q` across arbitrary reference-count
schedules. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open private firstDuplicateIndexed? from Fir.Wasm.Validate
open private noDuplicate importKeysNodup from FirBlueprint.Targets.NatFragmentAcceptance
open private pairModule_runtimeOperations_nodup from FirBlueprint.Targets.PapScanCount
open private PairStem pairStem_index_inj from FirBlueprint.Targets.PairScheduleNames

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem pairStem_of_mem_pairModule_runtimeOperations (q : PairProgram.Invocation)
    {op : RuntimeOp} (hMem : op ∈ (pairModule q).runtimeOperations) :
    PairStem op.stem := by
  rcases (mem_pairModule_runtimeOperations_iff q op).mp hMem with hFixed | ⟨⟨flag, n⟩, _, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hFixed
    rcases hFixed with rfl | rfl | rfl | rfl <;>
      simp [PairStem, partialOp, fieldOp, RuntimeOp.stem]
  · cases flag <;> simp [PairStem, RuntimeOp.stem]

/-- The runtime import keys of `pairModule q` contain no duplicates. -/
theorem pairModule_importKeys_nodup (q : PairProgram.Invocation) :
    ((pairModule q).imports.map (·.key)).toList.Nodup := by
  have h := importKeysNodup (pairModule q).runtimeOperations (pairModule_runtimeOperations_nodup q)
  rw [Array.map_append, Array.toList_append, List.nodup_append] at h
  exact h.1

/-- The validator's indexed duplicate scan finds no duplicate import key on
`pairModule q`. -/
theorem pairModule_noDuplicate_importKeys (q : PairProgram.Invocation) :
    firstDuplicateIndexed? ((pairModule q).imports.map (·.key)) = none :=
  noDuplicate ((pairModule q).imports.map (·.key)) (pairModule_importKeys_nodup q)

/-- All runtime import `(moduleName, itemName)` pairs of `pairModule q` are
list-distinct. -/
theorem pairModule_importNames_nodup (q : PairProgram.Invocation) :
    ((pairModule q).imports.map fun i => (i.moduleName, i.itemName)).toList.Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj equal
  have hi' : i < (pairModule q).runtimeOperations.size := by
    simpa [pairModule] using hi
  have hj' : j < (pairModule q).runtimeOperations.size := by
    simpa [pairModule] using hj
  simp only [pairModule, Array.toList_map, List.getElem_map, Array.getElem_toList,
    Array.getElem_mapIdx, runtimeImport, Prod.mk.injEq, true_and] at equal
  exact pairStem_index_inj
    (pairStem_of_mem_pairModule_runtimeOperations q (Array.getElem_mem hi'))
    (pairStem_of_mem_pairModule_runtimeOperations q (Array.getElem_mem hj'))
    equal

/-- The validator's indexed duplicate scan finds no duplicate import
`(moduleName, itemName)` pair on `pairModule q`. -/
theorem pairModule_import_names_unique (q : PairProgram.Invocation) :
    firstDuplicateIndexed?
      ((pairModule q).imports.map fun i => (i.moduleName, i.itemName)) = none :=
  noDuplicate _ (pairModule_importNames_nodup q)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
