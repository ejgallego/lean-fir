import FirBlueprint.Targets.PapPhysicalAdapt

/-! Function-list adaptation and global-declaration emptiness for padded
filtered pair-program symbolic modules `sym` whose function table starts with
`pairRow q.steps`, followed by renamed projection copies `extras` and
`projectRow q.first`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation

private theorem renamed_projectRow_functionTerminal_nil
    (sym0 : Fir.Wasm.Module) (name : Name) (choice : Bool) :
    FirTalos.functionTerminal sym0 { projectRow choice with name := name } = [] := by
  have hLast : ({ projectRow choice with name := name } : Fir.Wasm.Function).body.getLast? =
      some .ret := rfl
  unfold FirTalos.functionTerminal
  dsimp only
  rw [hLast]
  split
  · split <;> rfl
  · rfl

private theorem renamed_projectRow_instructions
    (sym0 : Fir.Wasm.Module) (name : Name) (choice : Bool) :
    FirTalos.instructions sym0 { projectRow choice with name := name } []
        ({ projectRow choice with name := name } : Fir.Wasm.Function).body =
      .ok [.localGet (if choice then 0 else 1), .ret] := by
  cases choice <;>
    simp [projectRow, FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
      x, y, Bind.bind, Except.bind, pure, Except.pure]

/-- Adapting a renamed copy of `projectRow choice` in an arbitrary symbolic
module `sym0` produces the exact physical projection function. -/
theorem adapt_renamed_projectRow
    (sym0 : Fir.Wasm.Module) (name : Name) (choice : Bool) :
    FirTalos.function sym0 { projectRow choice with name := name } =
      .ok { params := [.i32, .i32]
            locals := []
            results := [.i32]
            body := [.localGet (if choice then 0 else 1), .ret] } := by
  unfold FirTalos.function
  rw [renamed_projectRow_instructions sym0 name choice,
    renamed_projectRow_functionTerminal_nil sym0 name choice]
  simp [projectRow, FirTalos.abiKind, AbiKind.valueType, FirTalos.valueType,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem adapt_padTail
    (sym0 : Fir.Wasm.Module) (extras : List (Name × Bool)) (first : Bool) :
    (extras.map (fun e : Name × Bool => { projectRow e.2 with name := e.1 }) ++
        [projectRow first]).mapM (FirTalos.function sym0) =
      .ok (extras.map (fun e : Name × Bool =>
        ({ params := [.i32, .i32]
           locals := []
           results := [.i32]
           body := [.localGet (if e.2 then 0 else 1), .ret] } : Wasm.Function)) ++
        [({ params := [.i32, .i32]
            locals := []
            results := [.i32]
            body := [.localGet (if first then 0 else 1), .ret] } : Wasm.Function)]) := by
  induction extras with
  | nil =>
      have hFirst :
          FirTalos.function sym0 (projectRow first) =
            .ok { params := [.i32, .i32]
                  locals := []
                  results := [.i32]
                  body := [.localGet (if first then 0 else 1), .ret] } :=
        adapt_renamed_projectRow sym0 `project first
      simp only [List.map_nil, List.nil_append, List.mapM_cons, List.mapM_nil,
        hFirst, Bind.bind, Except.bind, pure, Except.pure]
  | cons e rest ih =>
      simp only [List.map_cons, List.cons_append, List.mapM_cons,
        adapt_renamed_projectRow sym0 e.1 e.2, ih,
        Bind.bind, Except.bind, pure, Except.pure]

/-- Adapting all functions of the padded filtered symbolic module yields the
adapted caller followed by the adapted extra projections and final projection. -/
theorem adapt_padFunctions
    (q : PairProgram.Invocation) (extras : List (Name × Bool)) {b : Wasm.Program}
    (hBody :
      let fs : Array Fir.Wasm.Function := (pairRow q.steps ::
        (extras.map (fun e : Name × Bool => { projectRow e.2 with name := e.1 }) ++
          [projectRow q.first])).toArray
      let sym : Fir.Wasm.Module := { pairModule q with functions := fs, exports := fs.map (·.name) }
      FirTalos.instructions sym (pairRow q.steps) [] (pairRow q.steps).body = .ok b) :
    let fs : Array Fir.Wasm.Function := (pairRow q.steps ::
      (extras.map (fun e : Name × Bool => { projectRow e.2 with name := e.1 }) ++
        [projectRow q.first])).toArray
    let sym : Fir.Wasm.Module := { pairModule q with functions := fs, exports := fs.map (·.name) }
    let mainFn : Wasm.Program → Wasm.Function := fun body =>
      { params := [.i32, .i32], locals := [.i32, .i32], results := [.i32], body := body }
    let projFn : Bool → Wasm.Function := fun choice =>
      { params := [.i32, .i32], locals := [], results := [.i32],
        body := [.localGet (if choice then 0 else 1), .ret] }
    sym.functions.toList.mapM (FirTalos.function sym) =
      .ok (mainFn b :: extras.map (fun e : Name × Bool => projFn e.2) ++ [projFn q.first]) := by
  intro fs sym mainFn projFn
  have hMain : FirTalos.function sym (pairRow q.steps) = .ok (mainFn b) :=
    adapt_pairRow sym q.steps hBody
  have hTail := adapt_padTail sym extras q.first
  change (pairRow q.steps ::
      (extras.map (fun e : Name × Bool => { projectRow e.2 with name := e.1 }) ++
        [projectRow q.first])).mapM (FirTalos.function sym) = _
  simp only [List.mapM_cons, hMain, hTail, Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- The padded filtered symbolic module has no physical global declarations. -/
theorem globalDecls_padModule
    (q : PairProgram.Invocation) (extras : List (Name × Bool)) :
    let fs : Array Fir.Wasm.Function := (pairRow q.steps ::
      (extras.map (fun e : Name × Bool => { projectRow e.2 with name := e.1 }) ++
        [projectRow q.first])).toArray
    let sym : Fir.Wasm.Module := { pairModule q with functions := fs, exports := fs.map (·.name) }
    FirTalos.globalDecls sym = [] := by
  simp [FirTalos.globalDecls, Module.cacheGlobalKinds, pairModule]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
