import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.ApplyEntryCells
import FirBlueprint.Targets.RcBalance
import FirBlueprint.Targets.RcFlowTail

/-! Prefix execution trace for the reference-count operations in `PairProgram.Invocation`. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

/-- Executing a balanced prefix `pre` of count operations from `q.counted start (pre ++ rest)`
takes `pre.length` interpreter steps and updates the closure's reference count to `n`. -/
theorem countTrace_steps (q : Invocation) (impl : ExternalImpl)
    {start n : Nat} {pre rest : List (Bool × Nat)}
    (hBalance : rcBalance start pre = some n) :
    ExecSteps impl pre.length
      (q.counted start (pre ++ rest))
      (q.counted n rest) := by
  have hLookup : lookupValue q.callerEnv c = .ok (.object (.heap 0)) := by
    simp [callerEnv, lookupValue]
  have hExec :=
    rcPrefix_singleton_steps
      (program := q.source)
      (env := q.callerEnv)
      (joins := [])
      (frames := [])
      (rt := q.liveHeap start)
      (x := c)
      (steps := pre)
      (k := rcPrefix c rest (.let applyPair (.return r)))
      (cell := semanticClosureCell `project 2 #[q.left])
      (start := start)
      (owners := n)
      hLookup rfl rfl rfl hBalance impl
  simpa [counted, liveHeap, rcPrefix_append] using hExec

/-- Every split `pre ++ rest = q.steps` of an invocation's count schedule exposes an
in-bounds intermediate reference count `n` witnessing both the prefix and suffix balances
and the exact `pre.length`-step execution from `q.counted 1 q.steps` to `q.counted n rest`. -/
theorem countTrace_split (q : Invocation)
    (pre rest : List (Bool × Nat))
    (hSplit : pre ++ rest = q.steps) :
    ∃ n,
      0 < n ∧
      n < UInt32.size ∧
      rcBalance 1 pre = some n ∧
      rcBalance n rest = some q.owners ∧
      ∀ impl : ExternalImpl,
        ExecSteps impl pre.length (q.counted 1 q.steps) (q.counted n rest) := by
  have hBal : rcBalance 1 (pre ++ rest) = some q.owners := by
    rw [hSplit]
    exact q.balanced
  rw [rcBalance_append, Option.bind_eq_some_iff] at hBal
  obtain ⟨n, hPre, hRest⟩ := hBal
  obtain ⟨hPos, hFits, _⟩ := rcBalance_accounting Nat.zero_lt_one (by decide) hPre
  refine ⟨n, hPos, hFits, hPre, hRest, ?_⟩
  intro impl
  rw [← hSplit]
  exact q.countTrace_steps impl hPre

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
