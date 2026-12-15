import FirBlueprint.Targets.PapPhysicalDomain
import FirBlueprint.Targets.PapCheckTable
import FirBlueprint.Targets.PairScheduleNodup
import FirBlueprint.Targets.PairNumericCheck

/-! Exact suffix characterization and disjointness for the four `main` dispatch
runtime call indices of `q.symbolicModule` relative to the filtered import
domain of `pairModule q`, for arbitrary `q : PairProgram.Invocation` and
`i : ScheduleIndices q`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem symbolicModule_callIndex_eq_of_getElem (q : Invocation)
    {op : RuntimeOp} {id k : Nat}
    (hCall : callIndex? q.symbolicModule (.runtime op) = some id)
    (hk : k < q.symbolicModule.runtimeOperations.toList.length)
    (hAt : q.symbolicModule.runtimeOperations.toList[k] = op) :
    id = k := by
  have hFind :
      q.symbolicModule.imports.findIdx?
        (fun sourceImport => sourceImport.operation? == some op) = some id := by
    simpa [callIndex?, findImportTarget?] using hCall
  obtain ⟨hLt, hMatch, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFind
  have hLtOps : id < q.symbolicModule.runtimeOperations.toList.length := by
    simpa [symbolicModule] using hLt
  have hImpEq :
      q.symbolicModule.imports[id] =
        runtimeImport id (q.symbolicModule.runtimeOperations[id]'(by simpa using hLtOps)) := by
    simp [symbolicModule]
  have hOpEq : q.symbolicModule.runtimeOperations.toList[id] = op := by
    have hEq : q.symbolicModule.imports[id].operation? = some op := beq_iff_eq.mp hMatch
    rw [hImpEq] at hEq
    simpa [runtimeImport, Import.operation?] using hEq
  exact (List.Nodup.getElem_inj_iff q.collected_nodup).mp (hOpEq.trans hAt.symm)

private theorem symbolicModule_runtimeOp_at_suffix (q : Invocation) {offset : Nat}
    (hOff : offset < 4) :
    let tail : List RuntimeOp :=
      [.closureMatches `main 2 0, partialOp `main,
       .closureMatches `main 2 1, fieldOp `main]
    ∃ hLt : (pairModule q).imports.size + offset <
        q.symbolicModule.runtimeOperations.toList.length,
      q.symbolicModule.runtimeOperations.toList[(pairModule q).imports.size + offset]'hLt =
        tail[offset]'(by simpa [tail] using hOff) := by
  intro tail
  have hApp : q.symbolicModule.runtimeOperations.toList =
      (pairModule q).runtimeOperations.toList ++ tail :=
    symbolicModule_runtimeOperations_toList_eq_append q
  have hBase : (pairModule q).imports.size = (pairModule q).runtimeOperations.toList.length := by
    simp [pairModule]
  have hLt : (pairModule q).imports.size + offset <
      q.symbolicModule.runtimeOperations.toList.length := by
    rw [hApp, List.length_append, ← hBase]
    simp only [tail, List.length_cons, List.length_nil]
    omega
  refine ⟨hLt, ?_⟩
  have hGet :
      ((pairModule q).runtimeOperations.toList ++ tail)[(pairModule q).imports.size + offset]'(by
        simpa [hApp] using hLt) =
        tail[offset]'(by simpa [tail] using hOff) := by
    rw [List.getElem_append_right (by omega)]
    simp [hBase]
  simpa [hApp] using hGet

/-- `q.symbolicModule` has exactly four more imports than `pairModule q`. -/
theorem symbolicModule_imports_size_eq_pairModule_add_four (q : Invocation) :
    q.symbolicModule.imports.size = (pairModule q).imports.size + 4 := by
  have hLen := congrArg List.length (symbolicModule_imports_toList_eq_append q)
  simpa using hLen

/-- Exact import-slot positions of the four trailing `main` dispatch runtime
operations in `q.symbolicModule`. -/
theorem scheduleIndices_main_eq (q : Invocation) (i : ScheduleIndices q) :
    i.mainMatch0 = (pairModule q).imports.size ∧
    i.mainPartial = (pairModule q).imports.size + 1 ∧
    i.mainMatch1 = (pairModule q).imports.size + 2 ∧
    i.mainField = (pairModule q).imports.size + 3 := by
  obtain ⟨hLt0, hAt0⟩ := symbolicModule_runtimeOp_at_suffix q (offset := 0) (by omega)
  obtain ⟨hLt1, hAt1⟩ := symbolicModule_runtimeOp_at_suffix q (offset := 1) (by omega)
  obtain ⟨hLt2, hAt2⟩ := symbolicModule_runtimeOp_at_suffix q (offset := 2) (by omega)
  obtain ⟨hLt3, hAt3⟩ := symbolicModule_runtimeOp_at_suffix q (offset := 3) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact symbolicModule_callIndex_eq_of_getElem q i.hMainMatch0 hLt0 hAt0
  · exact symbolicModule_callIndex_eq_of_getElem q i.hMainPartial hLt1 hAt1
  · exact symbolicModule_callIndex_eq_of_getElem q i.hMainMatch1 hLt2 hAt2
  · exact symbolicModule_callIndex_eq_of_getElem q i.hMainField hLt3 hAt3

/-- The import slots of `q.symbolicModule` above `(pairModule q).imports.size`
are precisely the four `main` dispatch call indices of any schedule. -/
theorem symbolicModule_suffix_import_slot_iff
    (q : Invocation) (i : ScheduleIndices q) :
    ∀ j : Nat,
      (j < q.symbolicModule.imports.size ∧ (pairModule q).imports.size ≤ j) ↔
        (j = i.mainPartial ∨ j = i.mainMatch0 ∨ j = i.mainMatch1 ∨ j = i.mainField) := by
  intro j
  have hSize := symbolicModule_imports_size_eq_pairModule_add_four q
  obtain ⟨hMatch0, hPartial, hMatch1, hField⟩ := scheduleIndices_main_eq q i
  omega

/-- Every `main` dispatch call index lies outside the visited filtered runtime
call indices of `pairModule q`. -/
theorem main_indices_disjoint_visited
    (q : Invocation) (i : ScheduleIndices q) :
    ∀ j ∈ [i.mainPartial, i.mainMatch0, i.mainMatch1, i.mainField],
      j ∉ [i.projPartial, i.projMatch0, i.projMatch1, i.projField] ++ i.counts := by
  intro j hj hVis
  have hDisj : j = i.mainPartial ∨ j = i.mainMatch0 ∨ j = i.mainMatch1 ∨ j = i.mainField := by
    simpa [List.mem_cons] using hj
  have hGe : (pairModule q).imports.size ≤ j :=
    ((symbolicModule_suffix_import_slot_iff q i j).mpr hDisj).2
  have hLt : j < (pairModule q).imports.size :=
    (pairModule_import_slot_iff_mem_visited q i j).mpr hVis
  omega


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
