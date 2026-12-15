import FirBlueprint.Targets.PapTargetPair
import FirTalos.Correctness.Adapter

/-! Exact declaration call indices, filtered-caller call adaptation, and adapted
exports for `pairModule q` across arbitrary reference-count schedules. -/

open Lean Fir.Wasm FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem sameBoolRec (b : Bool) :
    Bool.rec (motive := fun _ => Bool) true true b = true := by
  cases b <;> rfl

private theorem namePrinted {n : Name} {s : String}
    (render : ∀ escape : Bool, Name.toStringWithSep "." escape n = s) : n.toString = s := by
  unfold Name.toString Name.toStringWithToken
  exact render _

private theorem projectPrinted : (`project : Name).toString = "project" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

private theorem mainPrinted : (`main : Name).toString = "main" := by
  apply namePrinted
  intro escape
  cases escape <;> cbv
  simp only [sameBoolRec, ↓reduceIte]

private theorem findImportTarget?_pairModule_declaration
    (q : PairProgram.Invocation) (name : Name) :
    FirTalos.findImportTarget? (pairModule q) (.declaration name) = none := by
  unfold FirTalos.findImportTarget? pairModule
  apply Array.findIdx?_eq_none_iff.mpr
  intro imp hMem
  obtain ⟨_, _, rfl⟩ := Array.mem_iff_getElem.mp hMem
  simp only [Array.getElem_mapIdx, runtimeImport, Import.declaration?]
  rfl

private theorem findIdx?_pairModule_project (q : PairProgram.Invocation) :
    (pairModule q).functions.findIdx? (·.name == `project) = some 0 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp [pairModule], ?_, ?_⟩
  · simp [pairModule, projectRow]
  · intro _ hj
    omega

private theorem findIdx?_pairModule_main (q : PairProgram.Invocation) :
    (pairModule q).functions.findIdx? (·.name == `main) = some 1 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp [pairModule], ?_, ?_⟩
  · simp [pairModule, pairRow, entryRow]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change ¬((`project == `main) = true)
    decide

/-- In `pairModule q`, a declaration call to `` `project `` resolves to index
`(pairModule q).imports.size`. -/
theorem pairModule_callIndex_project (q : PairProgram.Invocation) :
    FirTalos.callIndex? (pairModule q) (.declaration `project) =
      some (pairModule q).imports.size := by
  simp only [FirTalos.callIndex?, findImportTarget?_pairModule_declaration,
    FirTalos.findFunctionTarget?, findIdx?_pairModule_project, Option.map_some, Nat.add_zero]
  rfl

/-- In `pairModule q`, a declaration call to `` `main `` resolves to index
`(pairModule q).imports.size + 1`. -/
theorem pairModule_callIndex_main (q : PairProgram.Invocation) :
    FirTalos.callIndex? (pairModule q) (.declaration `main) =
      some ((pairModule q).imports.size + 1) := by
  simp only [FirTalos.callIndex?, findImportTarget?_pairModule_declaration,
    FirTalos.findFunctionTarget?, findIdx?_pairModule_main, Option.map_some]
  rfl

/-- Adapting `.call (.declaration `project)` in `pairModule q` for the filtered
caller `pairRow q.steps` emits the numeric call `.call (pairModule q).imports.size`. -/
theorem pairModule_instruction_call_project
    (q : PairProgram.Invocation) (labels : LabelContext) :
    FirTalos.instruction (pairModule q) (pairRow q.steps) labels
        (.call (.declaration `project)) =
      .ok (.call (pairModule q).imports.size) :=
  instruction_call (pairModule_callIndex_project q)

/-- The adapter's export resolution for `pairModule q` maps `"project"` to
`(pairModule q).imports.size` and `"main"` to `(pairModule q).imports.size + 1`. -/
theorem pairModule_adapted_exports_eq (q : PairProgram.Invocation) :
    ((pairModule q).exports.toList.filterMap fun name =>
      ((pairModule q).functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := (pairModule q).imports.size + index : Wasm.Export }) =
      [ { name := "project", funcIdx := (pairModule q).imports.size },
        { name := "main", funcIdx := (pairModule q).imports.size + 1 } ] := by
  have hExps : (pairModule q).exports.toList = [`project, `main] := rfl
  rw [hExps]
  simp only [List.filterMap_cons, List.filterMap_nil,
    findIdx?_pairModule_project, findIdx?_pairModule_main,
    Option.map_some, projectPrinted, mainPrinted, Nat.add_zero]

/-- Any successful adaptation of `pairModule q` exports `"project"` at
`(pairModule q).imports.size` and `"main"` at `(pairModule q).imports.size + 1`. -/
theorem pairModule_adapted_exports
    (q : PairProgram.Invocation) {target : AdaptedModule}
    (adapted : FirTalos.adapt (pairModule q) = .ok target) :
    target.wasmModule.exports =
      [ { name := "project", funcIdx := (pairModule q).imports.size },
        { name := "main", funcIdx := (pairModule q).imports.size + 1 } ] := by
  obtain ⟨_, _, hLayout⟩ := adapt_preserves_module_layout adapted
  rw [hLayout]
  exact pairModule_adapted_exports_eq q

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
