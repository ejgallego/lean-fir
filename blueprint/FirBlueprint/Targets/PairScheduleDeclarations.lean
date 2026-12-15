import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.CoreFragmentAcceptance
import Fir.Wasm.Validate
import Batteries.Tactic.OpenPrivate

/-! Schedule-independent declaration lookups, lazy-cache initializer check,
`projectRow` validation, and function-name uniqueness for the pair-program
symbolic module family. -/

open Lean Fir.Wasm
open private firstDuplicateIndexed? validateLazyCacheInitializers validateFunctionWithIndex
  from Fir.Wasm.Validate
open private FirBlueprint.Targets.CoreFragment.indexDeclarationLookup
  from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem symbolicModule_imports_no_decl (name : Name) :
    q.symbolicModule.imports.find? (·.declaration? == some name) = none := by
  apply Array.find?_eq_none.mpr
  intro row mem hit
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
  simp [symbolicModule, Array.getElem_mapIdx, runtimeImport, Import.declaration?] at hit

private theorem symbolicModule_callSignature_decl (name : Name) :
    q.symbolicModule.checkIndex.callSignature? (.declaration name) =
      (q.symbolicModule.functions.find? (·.name == name)).map Function.signature := by
  rw [FirBlueprint.Targets.CoreFragment.indexDeclarationLookup]
  simp only [Module.callSignature?, symbolicModule_imports_no_decl]

theorem checkIndex_callSignature_project :
    q.symbolicModule.checkIndex.callSignature? (.declaration `project) =
      some { params := #[.tobject, .tobject], results := #[.tobject] } := by
  rw [symbolicModule_callSignature_decl]
  simp [symbolicModule, projectRow, entryRow, Function.signature]

theorem checkIndex_callSignature_main :
    q.symbolicModule.checkIndex.callSignature? (.declaration `main) =
      some { params := #[.tobject, .tobject], results := #[.tobject] } := by
  rw [symbolicModule_callSignature_decl]
  simp [symbolicModule, projectRow, entryRow, Function.signature]

theorem lazyCacheInitializers_valid :
    validateLazyCacheInitializers q.symbolicModule = .ok () := by
  simp [validateLazyCacheInitializers, Module.lazyCacheInitializersValid, symbolicModule,
    listAllUnique, pure, Except.pure]

private theorem projectValid (index : CheckIndex) (module : Fir.Wasm.Module) (first : Bool) :
    validateFunctionWithIndex index module (projectRow first) = .ok () := by
  cases first <;> cbv

theorem projectRow_valid :
    validateFunction q.symbolicModule (projectRow q.first) = .ok () :=
  projectValid q.symbolicModule.checkIndex q.symbolicModule q.first

theorem functionNames_eq :
    q.symbolicModule.functions.map (·.name) = #[`project, `main] := by
  simp only [symbolicModule, List.map_toArray, List.map_cons, List.map_nil, projectRow, entryRow]

theorem functionNames_nodup :
    (q.symbolicModule.functions.map (·.name)).toList.Nodup := by
  rw [functionNames_eq]
  decide

theorem functionNames_firstDuplicate :
    firstDuplicateIndexed? (q.symbolicModule.functions.map (·.name)) = none := by
  rw [functionNames_eq]
  cbv

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
