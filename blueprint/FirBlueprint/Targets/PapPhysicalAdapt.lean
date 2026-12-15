import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.PairScheduleAdapter

/-! Assembly of `FirTalos.adapt (pairModule q)` for arbitrary pair-program
invocations `q` and schedule indices `i`, assuming only physical validation of
`filteredPhysical q (filteredBody q i)`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem globalDecls_pairModule (q : Invocation) :
    FirTalos.globalDecls (pairModule q) = [] := by
  simp [FirTalos.globalDecls, Module.cacheGlobalKinds, pairModule]

/-- The filtered caller body ends with `.ret`, so physical function adaptation
appends no validation-only terminal suffix. -/
theorem pairRow_functionTerminal_nil (sym : Fir.Wasm.Module) (steps : List (Bool × Nat)) :
    FirTalos.functionTerminal sym (pairRow steps) = [] := by
  have hLast : (pairRow steps).body.getLast? = some .ret := by
    unfold pairRow
    dsimp only
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  unfold FirTalos.functionTerminal
  dsimp only
  rw [hLast]
  split
  · split <;> rfl
  · rfl

/-- Adapting `pairRow steps` in any symbolic module from an adapted body
`body` yields the exact physical caller function with no terminal suffix. -/
theorem adapt_pairRow
    (sym : Fir.Wasm.Module) (steps : List (Bool × Nat))
    {body : Wasm.Program}
    (hBody :
      FirTalos.instructions sym (pairRow steps) [] (pairRow steps).body = .ok body) :
    FirTalos.function sym (pairRow steps) =
      .ok { params := [.i32, .i32]
            locals := [.i32, .i32]
            results := [.i32]
            body := body } := by
  unfold FirTalos.function
  rw [hBody, pairRow_functionTerminal_nil sym steps]
  simp [pairRow, entryRow, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem adapt_functions_pairModule (q : Invocation) (i : ScheduleIndices q) :
    (pairModule q).functions.toList.mapM (FirTalos.function (pairModule q)) =
      .ok [ { params := [.i32, .i32]
              locals := []
              results := [.i32]
              body := [.localGet (if q.first then 0 else 1), .ret] },
            { params := [.i32, .i32]
              locals := [.i32, .i32]
              results := [.i32]
              body := filteredBody q i } ] := by
  have hFuncs : (pairModule q).functions.toList = [projectRow q.first, pairRow q.steps] := rfl
  rw [hFuncs]
  simp only [List.mapM_cons, List.mapM_nil, q.adapt_projectRow (pairModule q),
    adapt_pairRow (pairModule q) q.steps (filtered_numeric q i),
    Bind.bind, Except.bind, pure, Except.pure]

/-- Assembly of `FirTalos.adapt (pairModule q)` from physical validation of
`filteredPhysical q (filteredBody q i)` alone, without assuming ordinary
compilation. -/
theorem adapt_pairModule
    (q : Invocation) (i : ScheduleIndices q)
    (hPhysValid : (filteredPhysical q (filteredBody q i)).validate = .ok ()) :
    ∃ target,
      FirTalos.adapt (pairModule q) = .ok target ∧
      target.wasmModule = filteredPhysical q (filteredBody q i) := by
  simp only [FirTalos.adapt, pairModule_valid q, pure, Except.pure, Bind.bind, Except.bind]
  rw [adapt_functions_pairModule q i]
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
               body := filteredBody q i } ]
         imports := (pairModule q).imports.toList.map FirTalos.importDecl
         exports := (pairModule q).exports.toList.filterMap fun name =>
           ((pairModule q).functions.findIdx? (·.name == name)).map fun index =>
             { name := name.toString
               funcIdx := (pairModule q).imports.size + index : Wasm.Export }
         memory := (pairModule q).memory.map fun memory =>
           { pagesMin := memory.pagesMin
             pagesMax := memory.pagesMax
             data := (pairModule q).dataSegments.toList.map FirTalos.dataSegment }
         memoryExports := (pairModule q).memory.toList.filterMap fun memory =>
           memory.exportName.map fun name => (name, 0)
         globals := FirTalos.globalDecls (pairModule q) } : Wasm.Module) =
        filteredPhysical q (filteredBody q i) := by
    simp only [filteredPhysical, physicalModule, pairModule_adapted_exports_eq,
      globalDecls_pairModule]
    rfl
  rw [hWasm, hPhysValid]
  exact ⟨_, rfl, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
