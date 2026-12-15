import FirBlueprint.Targets.ObjectBoundaryReached

/-! Assembly of `FirTalos.adapt` for the four-shape object-boundary family
`s.symbolic`. Given symbolic validation, adapted caller-body instructions
matching `s.entryTape`, and physical validation of `s.physical s.symbolic`,
module adaptation succeeds and yields that exact physical module. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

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

private theorem abiKind_tobject : FirTalos.abiKind .tobject = .i32 := rfl

private theorem abiKind_kind (b : Bool) : FirTalos.abiKind (kind b) = .i32 := by
  cases b <;> rfl

private theorem functionTerminal_eq_nil_of_getLast?_ret
    (sym : Fir.Wasm.Module) (fn : Fir.Wasm.Function)
    (hLast : fn.body.getLast? = some .ret) :
    FirTalos.functionTerminal sym fn = [] := by
  unfold FirTalos.functionTerminal
  dsimp only
  split
  · split
    · rw [hLast]
    · rfl
  · rfl

private theorem targetRow_functionTerminal_nil (s : Shape) (sym : Fir.Wasm.Module) :
    FirTalos.functionTerminal sym s.targetRow = [] :=
  functionTerminal_eq_nil_of_getLast?_ret sym s.targetRow rfl

private theorem callerRow_functionTerminal_nil (s : Shape) (sym : Fir.Wasm.Module) :
    FirTalos.functionTerminal sym s.callerRow = [] := by
  apply functionTerminal_eq_nil_of_getLast?_ret
  have hBody :
      s.callerRow.body =
        ([.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++ s.callCode) ++
          [.localSet r, .localGet r, .ret] := rfl
  rw [hBody, List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

private theorem targetRow_instructions (s : Shape) (sym : Fir.Wasm.Module) :
    FirTalos.instructions sym s.targetRow [] s.targetRow.body =
      .ok [.localGet 1, .ret] := by
  simp [targetRow, projectRow, FirTalos.instructions, FirTalos.instruction,
    FirTalos.findFVar?, x, y, Bind.bind, Except.bind, pure, Except.pure]

private theorem findIdx?_symbolic_project (s : Shape) :
    s.symbolic.functions.findIdx? (·.name == `project) = some 0 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp [symbolic], ?_, ?_⟩
  · simp [symbolic, targetRow, projectRow]
  · intro _ hj
    omega

private theorem findIdx?_symbolic_main (s : Shape) :
    s.symbolic.functions.findIdx? (·.name == `main) = some 1 := by
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simp [symbolic], ?_, ?_⟩
  · simp [symbolic, callerRow, entryRow]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    change ¬((`project == `main) = true)
    decide

private theorem globalDecls_symbolic (s : Shape) :
    FirTalos.globalDecls s.symbolic = [] := by
  simp [FirTalos.globalDecls, Module.cacheGlobalKinds, symbolic]

private theorem adapted_exports_symbolic (s : Shape) :
    (s.symbolic.exports.toList.filterMap fun name =>
      (s.symbolic.functions.findIdx? (·.name == name)).map fun index =>
        { name := name.toString, funcIdx := s.symbolic.imports.size + index : Wasm.Export }) =
      [ { name := "project", funcIdx := s.symbolic.imports.size },
        { name := "main", funcIdx := s.symbolic.imports.size + 1 } ] := by
  have hExps : s.symbolic.exports.toList = [`project, `main] := rfl
  rw [hExps]
  simp only [List.filterMap_cons, List.filterMap_nil,
    findIdx?_symbolic_project, findIdx?_symbolic_main,
    Option.map_some, projectPrinted, mainPrinted, Nat.add_zero]

variable (s : Shape)

/-- Adapting `s.targetRow` in any symbolic module yields the physical
second-argument projection function `Invocation.projectionFunc false`,
regardless of whether the second parameter is tagged. -/
theorem adapt_targetRow (sym : Fir.Wasm.Module) :
    FirTalos.function sym s.targetRow = .ok (Invocation.projectionFunc false) := by
  unfold FirTalos.function
  rw [s.targetRow_instructions sym, s.targetRow_functionTerminal_nil sym]
  simp [targetRow, projectRow, Invocation.projectionFunc, abiKind_tobject, abiKind_kind,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Adapting `s.callerRow` in any symbolic module from an adapted body
`entryBody` yields the exact physical caller function with no validation-only
terminal suffix. -/
theorem adapt_callerRow
    (sym : Fir.Wasm.Module)
    {entryBody : Wasm.Program}
    (hBody :
      FirTalos.instructions sym s.callerRow [] s.callerRow.body = .ok entryBody) :
    FirTalos.function sym s.callerRow =
      .ok { params := [.i32, .i32]
            locals := [.i32, .i32]
            results := [.i32]
            body := entryBody } := by
  unfold FirTalos.function
  rw [hBody, s.callerRow_functionTerminal_nil sym]
  simp [callerRow, entryRow, abiKind_tobject, abiKind_kind,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem adapt_functions_symbolic
    (hEntryBody :
      FirTalos.instructions s.symbolic s.callerRow [] s.callerRow.body = .ok s.entryTape) :
    s.symbolic.functions.toList.mapM (FirTalos.function s.symbolic) =
      .ok [ Invocation.projectionFunc false,
            { params := [.i32, .i32]
              locals := [.i32, .i32]
              results := [.i32]
              body := s.entryTape } ] := by
  have hFuncs : s.symbolic.functions.toList = [s.targetRow, s.callerRow] := rfl
  rw [hFuncs]
  simp only [List.mapM_cons, List.mapM_nil, s.adapt_targetRow s.symbolic,
    s.adapt_callerRow s.symbolic hEntryBody, Bind.bind, Except.bind, pure, Except.pure]

/-- Assembly of `FirTalos.adapt s.symbolic`: given symbolic validation,
successful adaptation of `s.callerRow.body` to `s.entryTape`, and physical
validation of `s.physical s.symbolic`, adaptation succeeds with that exact
physical Wasm module. -/
theorem adapt_symbolic
    (hSymValid : validateModule s.symbolic = .ok ())
    (hEntryBody :
      FirTalos.instructions s.symbolic s.callerRow [] s.callerRow.body = .ok s.entryTape)
    (hPhysValid : (s.physical s.symbolic).validate = .ok ()) :
    ∃ t, FirTalos.adapt s.symbolic = .ok t ∧ t.wasmModule = s.physical s.symbolic := by
  simp only [FirTalos.adapt, hSymValid, pure, Except.pure, Bind.bind, Except.bind]
  rw [s.adapt_functions_symbolic hEntryBody]
  dsimp only
  have hWasm :
      ({ funcs :=
           [ Invocation.projectionFunc false,
             { params := [.i32, .i32]
               locals := [.i32, .i32]
               results := [.i32]
               body := s.entryTape } ]
         imports := s.symbolic.imports.toList.map FirTalos.importDecl
         exports := s.symbolic.exports.toList.filterMap fun name =>
           (s.symbolic.functions.findIdx? (·.name == name)).map fun index =>
             { name := name.toString
               funcIdx := s.symbolic.imports.size + index : Wasm.Export }
         memory := s.symbolic.memory.map fun memory =>
           { pagesMin := memory.pagesMin
             pagesMax := memory.pagesMax
             data := s.symbolic.dataSegments.toList.map FirTalos.dataSegment }
         memoryExports := s.symbolic.memory.toList.filterMap fun memory =>
           memory.exportName.map fun name => (name, 0)
         globals := FirTalos.globalDecls s.symbolic } : Wasm.Module) =
        s.physical s.symbolic := by
    simp only [physical, adapted_exports_symbolic, globalDecls_symbolic]
    rfl
  rw [hWasm, hPhysValid]
  exact ⟨_, rfl, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
