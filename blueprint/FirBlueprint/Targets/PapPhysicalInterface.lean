import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.PapCheckImports

/-! Interface validation and exported function signatures for the filtered
physical module `filteredPhysical q b`. -/

open Lean Fir.Wasm FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem filteredPhysical_imports_length (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).imports.length = (pairModule q).imports.size :=
  pairModule_adaptedImports_length q

/-- The exported `project` slot in `filteredPhysical q b` has signature
`[i32, i32] -> [i32]`. -/
theorem filteredPhysical_project_sig (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).funcSig? (pairModule q).imports.size =
      some { params := [.i32, .i32], results := [.i32] } := by
  unfold _root_.Wasm.Module.funcSig?
  have hLen := filteredPhysical_imports_length q b
  have hImp : (filteredPhysical q b).imports[(pairModule q).imports.size]? = none :=
    List.getElem?_eq_none (by omega)
  rw [hImp, hLen, Nat.sub_self]
  rfl

/-- The exported `main` slot in `filteredPhysical q b` has signature
`[i32, i32] -> [i32]`. -/
theorem filteredPhysical_main_sig (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).funcSig? ((pairModule q).imports.size + 1) =
      some { params := [.i32, .i32], results := [.i32] } := by
  unfold _root_.Wasm.Module.funcSig?
  have hLen := filteredPhysical_imports_length q b
  have hImp : (filteredPhysical q b).imports[(pairModule q).imports.size + 1]? = none :=
    List.getElem?_eq_none (by omega)
  rw [hImp, hLen, Nat.add_sub_cancel_left]
  rfl

/-- The filtered physical module interface checks cleanly for any entry body `b`:
both exported functions resolve to declared signatures, export names are unique,
all non-function export lists are empty, and there is no start function. -/
theorem filteredPhysical_interface (q : Invocation) (b : Wasm.Program) :
    (filteredPhysical q b).checkInterface = .ok () := by
  have hProj := filteredPhysical_project_sig q b
  have hMain := filteredPhysical_main_sig q b
  have hExps :
      (filteredPhysical q b).exports =
        [ { name := "project", funcIdx := (pairModule q).imports.size },
          { name := "main", funcIdx := (pairModule q).imports.size + 1 } ] := rfl
  have hGlobal : (filteredPhysical q b).globalExports = [] := rfl
  have hTable : (filteredPhysical q b).tableExports = [] := rfl
  have hMem : (filteredPhysical q b).memoryExports = [] := rfl
  have hStart : (filteredPhysical q b).startFunc = none := rfl
  have hNodup : (["project", "main"] : List String).Nodup := by decide
  simp only [_root_.Wasm.Module.checkInterface, hExps, hGlobal, hTable, hMem,
    List.forIn_cons, List.forIn_nil, hProj, hMain, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte, List.map_cons, List.map_nil, List.append_nil, hNodup, ↓reduceDIte,
    _root_.Wasm.Module.checkStart, hStart, Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
