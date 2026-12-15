import Batteries.Tactic.OpenPrivate
import Fir.Wasm.Validate
import FirBlueprint.Targets.CoreFragmentAcceptance
import FirBlueprint.Targets.PairScheduleDeclarations
import FirBlueprint.Targets.PapTargetPair

/-! Schedule-independent declaration lookups, lazy-cache initializer check,
`projectRow` validation, and function-name uniqueness for the filtered
pair-program symbolic module family `pairModule q`. -/

open Lean Fir.Wasm
open private validateLazyCacheInitializers from Fir.Wasm.Validate
open private FirBlueprint.Targets.CoreFragment.indexDeclarationLookup
  from FirBlueprint.Targets.CoreFragmentAcceptance
open private projectValid from FirBlueprint.Targets.PairScheduleDeclarations

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem pairModule_imports_no_decl (q : PairProgram.Invocation) (name : Name) :
    (pairModule q).imports.find? (·.declaration? == some name) = none := by
  apply Array.find?_eq_none.mpr
  intro row mem hit
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
  simp [pairModule, Array.getElem_mapIdx, runtimeImport, Import.declaration?] at hit

private theorem pairModule_callSignature_decl (q : PairProgram.Invocation) (name : Name) :
    (pairModule q).checkIndex.callSignature? (.declaration name) =
      ((pairModule q).functions.find? (·.name == name)).map Function.signature := by
  rw [FirBlueprint.Targets.CoreFragment.indexDeclarationLookup]
  simp only [Module.callSignature?, pairModule_imports_no_decl]

/-- Declaration signature lookup for `` `project `` in `(pairModule q).checkIndex`. -/
theorem pairModule_checkIndex_callSignature_project (q : PairProgram.Invocation) :
    (pairModule q).checkIndex.callSignature? (.declaration `project) =
      some { params := #[.tobject, .tobject], results := #[.tobject] } := by
  rw [pairModule_callSignature_decl]
  simp [pairModule, projectRow, pairRow, entryRow, Function.signature]

/-- Declaration signature lookup for `` `main `` in `(pairModule q).checkIndex`. -/
theorem pairModule_checkIndex_callSignature_main (q : PairProgram.Invocation) :
    (pairModule q).checkIndex.callSignature? (.declaration `main) =
      some { params := #[.tobject, .tobject], results := #[.tobject] } := by
  rw [pairModule_callSignature_decl]
  simp [pairModule, projectRow, pairRow, entryRow, Function.signature]

/-- Public Boolean lazy-cache initializer check for `pairModule q`. -/
theorem pairModule_lazyCacheInitializersValid (q : PairProgram.Invocation) :
    (pairModule q).lazyCacheInitializersValid = true := by
  simp [Module.lazyCacheInitializersValid, pairModule, listAllUnique]

/-- Executable lazy-cache initializer validation for `pairModule q`. -/
theorem pairModule_lazyCacheInitializers_valid (q : PairProgram.Invocation) :
    validateLazyCacheInitializers (pairModule q) = .ok () := by
  simp [validateLazyCacheInitializers, pairModule_lazyCacheInitializersValid,
    pure, Except.pure]

/-- `projectRow q.first` validates against `(pairModule q).checkIndex`
(definitionally `validateFunctionWithIndex (pairModule q).checkIndex (pairModule q) (projectRow q.first) = .ok ()`). -/
theorem pairModule_projectRow_valid (q : PairProgram.Invocation) :
    validateFunction (pairModule q) (projectRow q.first) = .ok () :=
  projectValid (pairModule q).checkIndex (pairModule q) q.first

/-- The function names of `pairModule q` are `#[`project, `main]`. -/
theorem pairModule_functionNames_eq (q : PairProgram.Invocation) :
    (pairModule q).functions.map (·.name) = #[`project, `main] := by
  simp only [pairModule, List.map_toArray, List.map_cons, List.map_nil, projectRow, pairRow, entryRow]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
