import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairScheduleLowered
import FirTalos.Correctness.Adapter

/-! Exact declaration call indices and adapted internal function selection for
the pair-program family across arbitrary reference-count schedules. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem findImportTarget?_symbolicModule_declaration
    (q : Invocation) (name : Name) :
    FirTalos.findImportTarget? q.symbolicModule (.declaration name) = none := by
  unfold FirTalos.findImportTarget? symbolicModule
  apply Array.findIdx?_eq_none_iff.mpr
  intro imp hMem
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hMem
  simp only [Array.getElem_mapIdx, runtimeImport, Import.declaration?]
  rfl

private theorem findIdx?_pair_project (q : Invocation) :
    (#[projectRow q.first, entryRow q.steps] : Array Fir.Wasm.Function).findIdx?
        (·.name == (project q.first).name) = some 0 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp, ?_, ?_⟩
  · simp [projectRow, project, Fir.LeanIR.InterpreterExamples.decl]
  · intro _ hj
    omega

private theorem findIdx?_pair_main (q : Invocation) :
    (#[projectRow q.first, entryRow q.steps] : Array Fir.Wasm.Function).findIdx?
        (·.name == (entry q.steps).name) = some 1 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp, ?_, ?_⟩
  · simp [entryRow, entry, Fir.LeanIR.InterpreterExamples.decl]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change ¬((`project == `main) = true)
    decide

private theorem adapt_sourceMap
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    (adapted : FirTalos.adapt source = .ok target) :
    target.sourceMap.functionOrigins =
      source.imports.map (FunctionOrigin.import ·.key) ++
      source.functions.map (FunctionOrigin.definition ·.name) := by
  cases sourceValid : Fir.Wasm.validateModule source with
  | error error =>
      simp only [FirTalos.adapt, sourceValid] at adapted
      change Except.error (AdapterError.invalidModule error) = Except.ok target at adapted
      contradiction
  | ok sourceValidation =>
      simp only [FirTalos.adapt, sourceValid] at adapted
      cases functionsResult : source.functions.toList.mapM (FirTalos.function source) with
      | error error =>
          rw [functionsResult] at adapted
          change Except.error error = Except.ok target at adapted
          contradiction
      | ok functions =>
          rw [functionsResult] at adapted
          let exports := source.exports.toList.filterMap fun name =>
            (source.functions.findIdx? (·.name == name)).map fun index =>
              { name := name.toString, funcIdx := source.imports.size + index : Wasm.Export }
          let targetModule : Wasm.Module := {
            funcs := functions
            imports := source.imports.toList.map importDecl
            memory := source.memory.map fun memory =>
              { pagesMin := memory.pagesMin
                pagesMax := memory.pagesMax
                data := source.dataSegments.toList.map dataSegment }
            memoryExports := source.memory.toList.filterMap fun memory =>
              memory.exportName.map fun name => (name, 0)
            globals := globalDecls source
            exports }
          cases targetValid : targetModule.validate with
          | error message =>
              change (match targetModule.validate with
                | .ok _ => _
                | .error message => Except.error (AdapterError.targetValidation message)) =
                  Except.ok target at adapted
              rw [targetValid] at adapted
              contradiction
          | ok targetValidation =>
              change (match targetModule.validate with
                | .ok _ => Except.ok {
                    wasmModule := targetModule
                    sourceMap := {
                      functionOrigins :=
                        source.imports.map (FunctionOrigin.import ·.key) ++
                        source.functions.map (FunctionOrigin.definition ·.name) } }
                | .error message => Except.error (AdapterError.targetValidation message)) =
                  Except.ok target at adapted
              rw [targetValid] at adapted
              injection adapted with targetEq
              rw [← targetEq]

variable (q : Invocation)

/-- In `q.symbolicModule`, a declaration call to `(project q.first).name`
resolves to index `q.symbolicModule.imports.size`. -/
theorem callIndex_project_symbolicModule :
    FirTalos.callIndex? q.symbolicModule (.declaration (project q.first).name) =
      some q.symbolicModule.imports.size := by
  simp only [FirTalos.callIndex?, findImportTarget?_symbolicModule_declaration,
    FirTalos.findFunctionTarget?]
  change Option.map (q.symbolicModule.imports.size + ·)
      ((#[projectRow q.first, entryRow q.steps] : Array Fir.Wasm.Function).findIdx?
        (·.name == (project q.first).name)) =
    some q.symbolicModule.imports.size
  rw [findIdx?_pair_project]
  simp

/-- In `q.symbolicModule`, a declaration call to `(entry q.steps).name`
resolves to index `q.symbolicModule.imports.size + 1`. -/
theorem callIndex_main_symbolicModule :
    FirTalos.callIndex? q.symbolicModule (.declaration (entry q.steps).name) =
      some (q.symbolicModule.imports.size + 1) := by
  simp only [FirTalos.callIndex?, findImportTarget?_symbolicModule_declaration,
    FirTalos.findFunctionTarget?]
  change Option.map (q.symbolicModule.imports.size + ·)
      ((#[projectRow q.first, entryRow q.steps] : Array Fir.Wasm.Function).findIdx?
        (·.name == (entry q.steps).name)) =
    some (q.symbolicModule.imports.size + 1)
  rw [findIdx?_pair_main]
  rfl

/-- For any successful lowering of `q.source`, a declaration call to
`(project q.first).name` resolves to `sym.imports.size`. -/
theorem callIndex_project
    {sym : Fir.Wasm.Module}
    (lowered : lowerSupported q.source = .ok sym) :
    FirTalos.callIndex? sym (.declaration (project q.first).name) =
      some sym.imports.size := by
  rw [q.lowered_schedule.1] at lowered
  cases lowered
  exact q.callIndex_project_symbolicModule

/-- For any successful lowering of `q.source`, a declaration call to
`(entry q.steps).name` resolves to `sym.imports.size + 1`. -/
theorem callIndex_main
    {sym : Fir.Wasm.Module}
    (lowered : lowerSupported q.source = .ok sym) :
    FirTalos.callIndex? sym (.declaration (entry q.steps).name) =
      some (sym.imports.size + 1) := by
  rw [q.lowered_schedule.1] at lowered
  cases lowered
  exact q.callIndex_main_symbolicModule

/-- Adapting a declaration call instruction to `(project q.first).name` emits
`.call sym.imports.size`. -/
theorem instruction_call_project
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    (lowered : lowerSupported q.source = .ok sym) :
    FirTalos.instruction sym fn labels (.call (.declaration (project q.first).name)) =
      .ok (.call sym.imports.size) :=
  instruction_call (q.callIndex_project lowered)

/-- Adapting a declaration call instruction to `(entry q.steps).name` emits
`.call (sym.imports.size + 1)`. -/
theorem instruction_call_main
    {sym : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
    (lowered : lowerSupported q.source = .ok sym) :
    FirTalos.instruction sym fn labels (.call (.declaration (entry q.steps).name)) =
      .ok (.call (sym.imports.size + 1)) :=
  instruction_call (q.callIndex_main lowered)

/-- Successful adaptation of a lowered `q.source` module preserves the import
count and places the adapted `project` and `main` definitions in `funcs` at
slots `0` and `1` with matching source-map origins. -/
theorem adapted_internal_functions
    {sym : Fir.Wasm.Module} {target : AdaptedModule}
    (lowered : lowerSupported q.source = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target) :
    target.wasmModule.imports.length = sym.imports.size ∧
      target.sourceMap.origin? sym.imports.size = some (.definition (project q.first).name) ∧
      target.sourceMap.origin? (sym.imports.size + 1) = some (.definition (entry q.steps).name) ∧
      ∃ projectFn entryFn,
        FirTalos.function sym (projectRow q.first) = .ok projectFn ∧
          FirTalos.function sym (entryRow q.steps) = .ok entryFn ∧
          target.wasmModule.funcs = [projectFn, entryFn] := by
  rw [q.lowered_schedule.1] at lowered
  cases lowered
  have hImpLen : target.wasmModule.imports.length = q.symbolicModule.imports.size :=
    adapt_preserves_import_count adapted
  obtain ⟨functions, hMap, hLayout⟩ := adapt_preserves_module_layout adapted
  have hFuncsToList :
      q.symbolicModule.functions.toList = [projectRow q.first, entryRow q.steps] := rfl
  rw [hFuncsToList] at hMap
  simp only [List.mapM_cons, List.mapM_nil, Bind.bind, Except.bind, pure, Except.pure] at hMap
  cases hProj : FirTalos.function q.symbolicModule (projectRow q.first) with
  | error err =>
      rw [hProj] at hMap
      cases hMap
  | ok projectFn =>
      rw [hProj] at hMap
      cases hEntry : FirTalos.function q.symbolicModule (entryRow q.steps) with
      | error err =>
          rw [hEntry] at hMap
          cases hMap
      | ok entryFn =>
          rw [hEntry] at hMap
          cases hMap
          have hFuncsEq : target.wasmModule.funcs = [projectFn, entryFn] := by
            rw [hLayout]
          have hOrigins := adapt_sourceMap adapted
          have hOrigProj :
              target.sourceMap.origin? q.symbolicModule.imports.size =
                some (.definition (project q.first).name) := by
            unfold SourceMap.origin?
            rw [hOrigins]
            have hLen :
                (q.symbolicModule.imports.map (FunctionOrigin.import ·.key)).size =
                  q.symbolicModule.imports.size := by
              simp
            rw [Array.getElem?_append_right (by omega), hLen, Nat.sub_self]
            simp [symbolicModule, projectRow, project, Fir.LeanIR.InterpreterExamples.decl]
          have hOrigMain :
              target.sourceMap.origin? (q.symbolicModule.imports.size + 1) =
                some (.definition (entry q.steps).name) := by
            unfold SourceMap.origin?
            rw [hOrigins]
            have hLen :
                (q.symbolicModule.imports.map (FunctionOrigin.import ·.key)).size =
                  q.symbolicModule.imports.size := by
              simp
            rw [Array.getElem?_append_right (by omega), hLen]
            have hSub : q.symbolicModule.imports.size + 1 - q.symbolicModule.imports.size = 1 := by
              omega
            rw [hSub]
            simp [symbolicModule, entryRow, entry, Fir.LeanIR.InterpreterExamples.decl]
          exact ⟨hImpLen, hOrigProj, hOrigMain, projectFn, entryFn, rfl, rfl, hFuncsEq⟩

/-- The declaration call to `(project q.first).name` resolves to
`sym.imports.size`, which is not an import in the adapted module, has
source-map origin `.definition (project q.first).name`, and selects the adapted
internal function for `projectRow q.first`. -/
theorem call_project_selects_internal
    {sym : Fir.Wasm.Module} {target : AdaptedModule}
    (lowered : lowerSupported q.source = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target) :
    FirTalos.callIndex? sym (.declaration (project q.first).name) = some sym.imports.size ∧
      target.wasmModule.imports[sym.imports.size]? = none ∧
      target.sourceMap.origin? sym.imports.size = some (.definition (project q.first).name) ∧
      ∃ projectFn,
        FirTalos.function sym (projectRow q.first) = .ok projectFn ∧
          target.wasmModule.funcs[sym.imports.size - target.wasmModule.imports.length]? =
            some projectFn := by
  obtain ⟨hImpLen, hOrigProj, _, projectFn, entryFn, hProj, _, hFuncs⟩ :=
    q.adapted_internal_functions lowered adapted
  refine ⟨q.callIndex_project lowered, ?_, hOrigProj, projectFn, hProj, ?_⟩
  · exact List.getElem?_eq_none (by omega)
  · rw [hImpLen, Nat.sub_self, hFuncs]
    rfl

/-- The declaration call to `(entry q.steps).name` resolves to
`sym.imports.size + 1`, which is not an import in the adapted module, has
source-map origin `.definition (entry q.steps).name`, and selects the adapted
internal function for `entryRow q.steps`. -/
theorem call_main_selects_internal
    {sym : Fir.Wasm.Module} {target : AdaptedModule}
    (lowered : lowerSupported q.source = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target) :
    FirTalos.callIndex? sym (.declaration (entry q.steps).name) = some (sym.imports.size + 1) ∧
      target.wasmModule.imports[sym.imports.size + 1]? = none ∧
      target.sourceMap.origin? (sym.imports.size + 1) = some (.definition (entry q.steps).name) ∧
      ∃ entryFn,
        FirTalos.function sym (entryRow q.steps) = .ok entryFn ∧
          target.wasmModule.funcs[(sym.imports.size + 1) - target.wasmModule.imports.length]? =
            some entryFn := by
  obtain ⟨hImpLen, _, hOrigMain, projectFn, entryFn, _, hEntry, hFuncs⟩ :=
    q.adapted_internal_functions lowered adapted
  refine ⟨q.callIndex_main lowered, ?_, hOrigMain, entryFn, hEntry, ?_⟩
  · exact List.getElem?_eq_none (by omega)
  · rw [hImpLen, Nat.add_sub_cancel_left, hFuncs]
    rfl

/-- Adapting `projectRow q.first` in any symbolic module yields the exact
two-parameter Wasm projection function with no validation-only terminal suffix. -/
theorem adapt_projectRow
    (sym : Fir.Wasm.Module) :
    FirTalos.function sym (projectRow q.first) =
      .ok { params := [.i32, .i32]
            locals := []
            results := [.i32]
            body := [.localGet (if q.first then 0 else 1), .ret] } := by
  have hTerm : functionTerminal sym (projectRow q.first) = [] := by
    unfold functionTerminal
    have hLast : (projectRow q.first).body.getLast? = some .ret := rfl
    simp only [hLast]
    cases checkInstructions _ _ _ <;> simp
  have hBody :
      instructions sym (projectRow q.first) [] (projectRow q.first).body =
        .ok [.localGet (if q.first then 0 else 1), .ret] := by
    have hxy : x.name ≠ y.name := by decide
    cases hFirst : q.first <;>
      simp [projectRow, instructions, instruction, findFVar?, hxy, pure, Except.pure,
        Bind.bind, Except.bind]
  unfold FirTalos.function
  rw [hBody, hTerm]
  simp [projectRow, FirTalos.abiKind, AbiKind.valueType, valueType, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Successful adaptation of a lowered `q.source` module exports `project` at
`sym.imports.size` and `main` at `sym.imports.size + 1`. -/
theorem adapted_exports
    {sym : Fir.Wasm.Module} {target : AdaptedModule}
    (lowered : lowerSupported q.source = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target) :
    target.wasmModule.exports =
      [{ name := (project q.first).name.toString, funcIdx := sym.imports.size },
       { name := (entry q.steps).name.toString, funcIdx := sym.imports.size + 1 }] := by
  rw [q.lowered_schedule.1] at lowered
  cases lowered
  obtain ⟨_, _, hLayout⟩ := adapt_preserves_module_layout adapted
  rw [hLayout]
  have hProj :
      q.symbolicModule.functions.findIdx? (·.name == (project q.first).name) = some 0 :=
    findIdx?_pair_project q
  have hMain :
      q.symbolicModule.functions.findIdx? (·.name == (entry q.steps).name) = some 1 :=
    findIdx?_pair_main q
  have hExps :
      q.symbolicModule.exports.toList = [(project q.first).name, (entry q.steps).name] := rfl
  simp only [hExps, List.filterMap_cons, List.filterMap_nil, hProj, hMain,
    Option.map_some, Nat.add_zero]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
