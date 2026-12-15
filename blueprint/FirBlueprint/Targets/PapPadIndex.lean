import FirBlueprint.Targets.PapPadLayout
import FirBlueprint.Targets.PapTargetPair
import FirTalos.Adapter

/-! Exact symbolic function lookup and physical `FirTalos.callIndex?` resolution
for the padded pair-program module where `pairRow q.steps` sits at index `0`,
followed by `extras.length` padded projection rows, followed by `projectRow q.first`
at index `extras.length + 1`. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure FirTalos

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation

private theorem main_beq_project_false : ((`main : Name) == `project) = false := by
  decide

/-- In the padded symbolic module, no import entry resolves a declaration call. -/
theorem papPad_findImportTarget?_declaration
    (q : PairProgram.Invocation) (extras : List (Name × Bool)) (name : Name) :
    FirTalos.findImportTarget?
      (paddedModule q extras)
      (.declaration name) = none := by
  unfold paddedModule FirTalos.findImportTarget?
  apply Array.findIdx?_eq_none_iff.mpr
  intro imp hMem
  obtain ⟨_, _, rfl⟩ := Array.mem_iff_getElem.mp hMem
  simp only [pairModule, Array.getElem_mapIdx, runtimeImport, Import.declaration?]
  rfl

/-- Assuming `` `project ∉ extras.map Prod.fst ``, `` `project `` is at function
index `extras.length + 1` in the padded symbolic module. -/
theorem papPad_functions_findIdx?_project
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hFresh : `project ∉ extras.map Prod.fst) :
    (paddedModule q extras).functions.findIdx?
      (·.name == `project) = some (extras.length + 1) := by
  unfold paddedModule
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.getElem_toArray, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    simp [projectRow]
  · intro j hj hHit
    cases j with
    | zero =>
        simp only [List.getElem_toArray, List.getElem_cons_zero] at hHit
        have hName : (pairRow q.steps).name = `main := rfl
        rw [hName, main_beq_project_false] at hHit
        exact Bool.false_ne_true hHit
    | succ k =>
        have hk : k < extras.length := by omega
        simp only [List.getElem_toArray, List.getElem_cons_succ] at hHit
        rw [List.getElem_append_left (by simp [hk])] at hHit
        simp only [List.getElem_map] at hHit
        have hEq : extras[k].1 = `project := beq_iff_eq.mp hHit
        apply hFresh
        rw [← hEq]
        exact List.mem_map_of_mem (List.getElem_mem hk)

/-- In the padded symbolic module, `FirTalos.findFunctionTarget?` resolves
`` `project `` to `(pairModule q).imports.size + (extras.length + 1)`. -/
theorem papPad_findFunctionTarget?_project
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hFresh : `project ∉ extras.map Prod.fst) :
    FirTalos.findFunctionTarget?
      (paddedModule q extras)
      `project = some ((pairModule q).imports.size + (extras.length + 1)) := by
  simp only [FirTalos.findFunctionTarget?, papPad_functions_findIdx?_project q extras hFresh,
    Option.map_some]
  rfl

/-- In the padded symbolic module, a declaration call to `` `project `` resolves
to `(pairModule q).imports.size + (extras.length + 1)`, assuming only
`` `project ∉ extras.map Prod.fst ``. -/
theorem papPad_callIndex_project
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (hFresh : `project ∉ extras.map Prod.fst) :
    FirTalos.callIndex?
      (paddedModule q extras)
      (.declaration `project) = some ((pairModule q).imports.size + (extras.length + 1)) := by
  simp only [FirTalos.callIndex?, papPad_findImportTarget?_declaration,
    papPad_findFunctionTarget?_project q extras hFresh]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
