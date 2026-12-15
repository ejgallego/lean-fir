import FirBlueprint.Targets.ObjectBoundary

/-! Source-side transfer across the closure call in `ObjectBoundary.Shape`:
staging `s.call` from `s.atCall a b` to `s.pending a b`, consuming the singleton
closure cell at location `0` from `(pair a b).liveHeap 1` to `(pair a b).consumed`,
and entering `s.target` at `s.inside a b` with the saved caller frame intact. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem evalLetValue_call (s : Shape) (a b : UInt64) :
    evalLetValue (s.atCall a b) s.call =
      .ok ((pair a b).liveHeap 1, .invokeValue (.object (.heap 0)) #[(pair a b).right]) := by
  have hLookupC : lookupValue (pair a b).callerEnv c = .ok (.object (.heap 0)) := rfl
  have hLookupP : lookup (pair a b).callerEnv p = some (pair a b).right := rfl
  have hEvalArgs : evalArgs (pair a b).callerEnv #[.fvar p] = .ok #[(pair a b).right] := by
    simp [evalArgs, evalArg, hLookupP, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [atCall, evalLetValue, call, letDecl, hLookupC, hEvalArgs,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Executing `s.call` at `s.atCall a b` pushes the saved caller frame and enters
`s.pending a b`. -/
theorem stage_step (s : Shape) (a b : UInt64) :
    coreStep (s.atCall a b) = .next (s.pending a b) := by
  have hEval := s.evalLetValue_call a b
  simp only [atCall] at hEval ⊢
  simp only [coreStep, hEval]
  rfl

/-- Consuming the singleton closure cell at location `0` in `(pair a b).liveHeap 1`
produces `(pair a b).consumed` together with the captured projection target and
argument. -/
theorem take_closure (a b : UInt64) :
    takeClosureApplication ((pair a b).liveHeap 1) 0 =
      .ok ((pair a b).consumed, `project, 2, #[(pair a b).left]) := by
  have hNoHeap : ∀ l, Value.object (.heap l) ∉ (#[(pair a b).left] : Array Value).toList := by
    intro _ hMem
    simp [Invocation.left] at hMem
  exact applyEntry_take_singleton (before := (pair a b).liveHeap 1) (fn := `project) (arity := 2)
    (caps := #[(pair a b).left]) (owners := 1) rfl Nat.zero_lt_one hNoHeap

private theorem findDecl_target (s : Shape) :
    s.source.findDecl? `project = some s.target := rfl

private theorem bindParams_target (s : Shape) (a b : UInt64) :
    bindParams s.target.params #[(pair a b).left, (pair a b).right] =
      .ok (pair a b).calleeEnv := rfl

private theorem invokeDecl_target (s : Shape) (a b : UInt64) (state : MachineState)
    (hProg : state.program = s.source) :
    invokeDecl state `project #[(pair a b).left, (pair a b).right] =
      .next { state with
        env := (pair a b).calleeEnv
        joins := []
        control := .code (.return y) } := by
  unfold invokeDecl
  rw [hProg, s.findDecl_target]
  have hSize : s.target.params.size = 2 := rfl
  have hArgsSize : (#[(pair a b).left, (pair a b).right] : Array Value).size = 2 := rfl
  have hNotLt :
      ¬ (#[(pair a b).left, (pair a b).right] : Array Value).size < s.target.params.size := by
    rw [hSize, hArgsSize]
    exact Nat.lt_irrefl 2
  have hExtractCall :
      (#[(pair a b).left, (pair a b).right] : Array Value).extract 0 s.target.params.size =
        #[(pair a b).left, (pair a b).right] := by
    rw [hSize]
    rfl
  have hExtractExtra :
      (#[(pair a b).left, (pair a b).right] : Array Value).extract s.target.params.size
        (#[(pair a b).left, (pair a b).right] : Array Value).size = #[] := by
    rw [hSize, hArgsSize]
    rfl
  dsimp only
  rw [ite_eq_right hNotLt, hExtractCall, hExtractExtra, s.bindParams_target a b]
  rfl

/-- Stepping from `s.pending a b` consumes the singleton closure cell at `0` and
enters `s.target` at `s.inside a b` with the saved caller frame intact. -/
theorem enter_step (s : Shape) (a b : UInt64) :
    coreStep (s.pending a b) = .next (s.inside a b) := by
  have hOwners : (pair a b).owners = 1 := rfl
  have hTake := take_closure a b
  have hAppend :
      (#[(pair a b).left] : Array Value) ++ #[(pair a b).right] =
        #[(pair a b).left, (pair a b).right] := rfl
  simp only [coreStep, pending, Invocation.pending, hOwners, invokeClosure, hTake, hAppend]
  exact s.invokeDecl_target a b { s.pending a b with runtime := (pair a b).consumed } rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
