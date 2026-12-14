import FirBlueprint.Targets.PairInvariant

/-! Source-side transfer across the closure application in `PairProgram`:
pushing the caller continuation frame at `applyPair`, then consuming the
singleton closure cell via `applyEntry_take_singleton` and entering `project`
with the saved frame intact. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- A balanced reference-count schedule leaves a positive owner count. -/
theorem owners_pos : 0 < q.owners :=
  (rcBalance_accounting Nat.zero_lt_one (by decide) q.balanced).1

private theorem evalLetValue_applyPair :
    evalLetValue (q.counted q.owners []) applyPair =
      .ok (q.liveHeap q.owners, .invokeValue (.object (.heap 0)) #[q.right]) := by
  have hLookupC : lookupValue q.callerEnv c = .ok (.object (.heap 0)) := rfl
  have hLookupP : lookup q.callerEnv p = some q.right := rfl
  have hEvalArgs : evalArgs q.callerEnv #[.fvar p] = .ok #[q.right] := by
    simp [evalArgs, evalArg, hLookupP, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Functor.map, Except.map]
  simp [counted, evalLetValue, applyPair, letDecl, hLookupC, hEvalArgs,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Executing `applyPair` after the reference-count prefix pushes the saved
caller frame and enters the pending closure-invocation state. -/
theorem coreStep_counted_nil :
    coreStep (q.counted q.owners []) = .next q.pending := by
  have hEval := q.evalLetValue_applyPair
  simp only [counted, rcPrefix, List.foldr_nil] at hEval ⊢
  simp only [coreStep, hEval]
  rfl

private theorem findDecl_project :
    q.source.findDecl? `project = some (project q.first) := rfl

private theorem bindParams_project :
    bindParams (project q.first).params #[q.left, q.right] = .ok q.calleeEnv := rfl

private theorem invokeDecl_project (state : MachineState)
    (hProg : state.program = q.source) :
    invokeDecl state `project #[q.left, q.right] =
      .next { state with
        env := q.calleeEnv
        joins := []
        control := .code (.return (if q.first then x else y)) } := by
  unfold invokeDecl
  rw [hProg, q.findDecl_project]
  have hSize : (project q.first).params.size = 2 := rfl
  have hArgsSize : (#[q.left, q.right] : Array Value).size = 2 := rfl
  have hNotLt : ¬ (#[q.left, q.right] : Array Value).size < (project q.first).params.size := by
    rw [hSize, hArgsSize]
    exact Nat.lt_irrefl 2
  have hExtractCall : (#[q.left, q.right] : Array Value).extract 0 (project q.first).params.size =
      #[q.left, q.right] := by
    rw [hSize]
    rfl
  have hExtractExtra :
      (#[q.left, q.right] : Array Value).extract (project q.first).params.size
        (#[q.left, q.right] : Array Value).size = #[] := by
    rw [hSize, hArgsSize]
    rfl
  dsimp only
  rw [ite_eq_right hNotLt, hExtractCall, hExtractExtra, q.bindParams_project]
  rfl

/-- Stepping from `q.pending` consumes the singleton closure cell and invokes
`project` with `q.calleeEnv`, keeping the saved caller frame intact. -/
theorem coreStep_pending :
    coreStep q.pending = .next q.inside := by
  have hNoHeap : ∀ l, Value.object (.heap l) ∉ (#[q.left] : Array Value).toList := by
    intro _ hMem
    simp [left] at hMem
  have hTake :
      takeClosureApplication (q.liveHeap q.owners) 0 =
        .ok (q.consumed, `project, 2, #[q.left]) :=
    applyEntry_take_singleton (before := q.liveHeap q.owners) (fn := `project) (arity := 2)
      (caps := #[q.left]) (owners := q.owners) rfl q.owners_pos hNoHeap
  have hAppend : (#[q.left] : Array Value) ++ #[q.right] = #[q.left, q.right] := rfl
  simp only [coreStep, pending, invokeClosure, hTake, hAppend]
  exact q.invokeDecl_project { q.pending with runtime := q.consumed } rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
