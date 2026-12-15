import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairCountPath

/-! Assembly of `FirTalos.adapt` for the parametric pair-program family
`q.symbolicModule` across arbitrary reference-count schedules. Given symbolic
validation, adapted entry-body instructions, and physical validation of the
assembled `Wasm.Module`, module adaptation succeeds and yields that exact
physical module. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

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

private theorem findIdx?_symbolicModule_project (q : Invocation) :
    q.symbolicModule.functions.findIdx? (·.name == `project) = some 0 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp [symbolicModule], ?_, ?_⟩
  · simp [symbolicModule, projectRow]
  · intro _ hj
    omega

private theorem findIdx?_symbolicModule_main (q : Invocation) :
    q.symbolicModule.functions.findIdx? (·.name == `main) = some 1 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp [symbolicModule], ?_, ?_⟩
  · simp [symbolicModule, entryRow]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change ¬((`project == `main) = true)
    decide

private theorem globalDecls_symbolicModule (q : Invocation) :
    FirTalos.globalDecls q.symbolicModule = [] := by
  simp [FirTalos.globalDecls, Module.cacheGlobalKinds, symbolicModule]

private theorem adapted_exports_symbolicModule (q : Invocation) :
    (q.symbolicModule.exports.toList.filterMap fun name =>
      (q.symbolicModule.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := q.symbolicModule.imports.size + index : Wasm.Export }) =
      [ { name := "project", funcIdx := q.symbolicModule.imports.size },
        { name := "main", funcIdx := q.symbolicModule.imports.size + 1 } ] := by
  have hExps : q.symbolicModule.exports.toList = [`project, `main] := rfl
  rw [hExps]
  simp only [List.filterMap_cons, List.filterMap_nil,
    findIdx?_symbolicModule_project, findIdx?_symbolicModule_main,
    Option.map_some, projectPrinted, mainPrinted, Nat.add_zero]

variable (q : Invocation)

/-- Explicit physical Wasm module assembled by `FirTalos.adapt q.symbolicModule`
once `(entryRow q.steps).body` adapts to `entryBody`. -/
def physicalModule (entryBody : Wasm.Program) : Wasm.Module :=
  { funcs :=
      [ { params := [.i32, .i32]
          locals := []
          results := [.i32]
          body := [.localGet (if q.first then 0 else 1), .ret] },
        { params := [.i32, .i32]
          locals := [.i32, .i32]
          results := [.i32]
          body := entryBody } ]
    imports := q.symbolicModule.imports.toList.map FirTalos.importDecl
    exports :=
      [ { name := "project", funcIdx := q.symbolicModule.imports.size },
        { name := "main", funcIdx := q.symbolicModule.imports.size + 1 } ]
    memory := none
    memoryExports := []
    globals := [] }

/-- Adapting `entryRow q.steps` in any symbolic module from an adapted body
`entryBody` yields the exact physical entry function with no validation-only
terminal suffix. -/
theorem adapt_entryRow
    (sym : Fir.Wasm.Module)
    {entryBody : Wasm.Program}
    (hBody :
      FirTalos.instructions sym (entryRow q.steps) [] (entryRow q.steps).body =
        .ok entryBody) :
    FirTalos.function sym (entryRow q.steps) =
      .ok { params := [.i32, .i32]
            locals := [.i32, .i32]
            results := [.i32]
            body := entryBody } := by
  unfold FirTalos.function
  rw [hBody, q.entryRow_functionTerminal_nil sym]
  simp [entryRow, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem adapt_functions_symbolicModule
    {entryBody : Wasm.Program}
    (hBody :
      FirTalos.instructions q.symbolicModule (entryRow q.steps) [] (entryRow q.steps).body =
        .ok entryBody) :
    q.symbolicModule.functions.toList.mapM (FirTalos.function q.symbolicModule) =
      .ok [ { params := [.i32, .i32]
              locals := []
              results := [.i32]
              body := [.localGet (if q.first then 0 else 1), .ret] },
            { params := [.i32, .i32]
              locals := [.i32, .i32]
              results := [.i32]
              body := entryBody } ] := by
  have hFuncs : q.symbolicModule.functions.toList = [projectRow q.first, entryRow q.steps] := rfl
  rw [hFuncs]
  simp only [List.mapM_cons, List.mapM_nil, q.adapt_projectRow q.symbolicModule,
    q.adapt_entryRow q.symbolicModule hBody, Bind.bind, Except.bind, pure, Except.pure]

/-- Assembly of `FirTalos.adapt q.symbolicModule`: given symbolic validation,
successful adaptation of `(entryRow q.steps).body` to `entryBody`, and target
validation of `q.physicalModule entryBody`, adaptation succeeds with that exact
physical Wasm module. -/
theorem adapt_symbolicModule
    {entryBody : Wasm.Program}
    (hSymValid : validateModule q.symbolicModule = .ok ())
    (hEntryBody :
      FirTalos.instructions q.symbolicModule (entryRow q.steps) [] (entryRow q.steps).body =
        .ok entryBody)
    (hPhysValid : Wasm.Module.validate (q.physicalModule entryBody) = .ok ()) :
    ∃ t, FirTalos.adapt q.symbolicModule = .ok t ∧ t.wasmModule = q.physicalModule entryBody := by
  simp only [FirTalos.adapt, hSymValid, pure, Except.pure, Bind.bind, Except.bind]
  rw [q.adapt_functions_symbolicModule hEntryBody]
  dsimp only
  have hWasm :
      ({ funcs :=
           [ { params := [.i32, .i32]
               locals := []
               results := [.i32]
               body := [.localGet (if q.first then 0 else 1), .ret] },
             { params := [.i32, .i32]
               locals := [.i32, .i32]
               results := [.i32]
               body := entryBody } ]
         imports := q.symbolicModule.imports.toList.map FirTalos.importDecl
         exports := q.symbolicModule.exports.toList.filterMap fun name =>
           (q.symbolicModule.functions.findIdx? (·.name == name)).map fun index =>
             { name := name.toString
               funcIdx := q.symbolicModule.imports.size + index : Wasm.Export }
         memory := q.symbolicModule.memory.map fun memory =>
           { pagesMin := memory.pagesMin
             pagesMax := memory.pagesMax
             data := q.symbolicModule.dataSegments.toList.map FirTalos.dataSegment }
         memoryExports := q.symbolicModule.memory.toList.filterMap fun memory =>
           memory.exportName.map fun name => (name, 0)
         globals := FirTalos.globalDecls q.symbolicModule } : Wasm.Module) =
        q.physicalModule entryBody := by
    simp only [physicalModule, adapted_exports_symbolicModule, globalDecls_symbolicModule]
    rfl
  rw [hWasm, hPhysValid]
  exact ⟨_, rfl, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
