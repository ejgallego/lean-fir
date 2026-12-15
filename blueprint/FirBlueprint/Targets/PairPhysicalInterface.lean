import FirBlueprint.Targets.PairNumericCheck

/-! Interface validation and exported function signatures for the parametric
physical module `q.physicalModule b`. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem physicalModule_imports_length (b : _root_.Wasm.Program) :
    (q.physicalModule b).imports.length = q.symbolicModule.imports.size := by
  simp only [physicalModule, List.length_map, Array.length_toList]

/-- The exported `project` slot in `q.physicalModule b` has signature
`[i32, i32] -> [i32]`. -/
theorem physical_project_sig (b : _root_.Wasm.Program) :
    (q.physicalModule b).funcSig? q.symbolicModule.imports.size =
      some { params := [.i32, .i32], results := [.i32] } := by
  unfold _root_.Wasm.Module.funcSig?
  have hLen := q.physicalModule_imports_length b
  have hImp : (q.physicalModule b).imports[q.symbolicModule.imports.size]? = none :=
    List.getElem?_eq_none (by omega)
  rw [hImp, hLen, Nat.sub_self]
  rfl

/-- The exported `main` slot in `q.physicalModule b` has signature
`[i32, i32] -> [i32]`. -/
theorem physical_main_sig (b : _root_.Wasm.Program) :
    (q.physicalModule b).funcSig? (q.symbolicModule.imports.size + 1) =
      some { params := [.i32, .i32], results := [.i32] } := by
  unfold _root_.Wasm.Module.funcSig?
  have hLen := q.physicalModule_imports_length b
  have hImp : (q.physicalModule b).imports[q.symbolicModule.imports.size + 1]? = none :=
    List.getElem?_eq_none (by omega)
  rw [hImp, hLen, Nat.add_sub_cancel_left]
  rfl

/-- The physical module interface checks cleanly for any entry body `b`:
both exported functions resolve to declared signatures, export names are unique,
all non-function export lists are empty, and there is no start function. -/
theorem physical_interface (b : _root_.Wasm.Program) :
    (q.physicalModule b).checkInterface = .ok () := by
  have hProj := q.physical_project_sig b
  have hMain := q.physical_main_sig b
  have hExps :
      (q.physicalModule b).exports =
        [ { name := "project", funcIdx := q.symbolicModule.imports.size },
          { name := "main", funcIdx := q.symbolicModule.imports.size + 1 } ] := rfl
  have hGlobal : (q.physicalModule b).globalExports = [] := rfl
  have hTable : (q.physicalModule b).tableExports = [] := rfl
  have hMem : (q.physicalModule b).memoryExports = [] := rfl
  have hStart : (q.physicalModule b).startFunc = none := rfl
  have hNodup : (["project", "main"] : List String).Nodup := by decide
  simp only [_root_.Wasm.Module.checkInterface, hExps, hGlobal, hTable, hMem,
    List.forIn_cons, List.forIn_nil, hProj, hMain, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte, List.map_cons, List.map_nil, List.append_nil, hNodup, ↓reduceDIte,
    _root_.Wasm.Module.checkStart, hStart, Bind.bind, Except.bind, pure, Except.pure]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
