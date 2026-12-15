import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairCaptureCompile
import FirBlueprint.Targets.PairCountStep
import FirTalos.ConcreteCompilerCorrectness

/-!
Production `OrdinaryIncrementEffectSupported` admission and matching
`executeStep` transition for reference-count increments on the pair-program
closure `c`. Every theorem holds for an arbitrary `Fir.Wasm.Context` whose
`localKinds` match `functionBindings (entryRow q.steps)`, any reference count
`n` and increment `amount` with `n + amount < UInt32.size`, and any
continuation or external implementation.
-/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem lookupValue_callerEnv_c (q : Invocation) :
    lookupValue q.callerEnv c = .ok (.object (.heap 0)) := by
  simp [callerEnv, lookupValue]

/-- Production `OrdinaryIncrementEffectSupported` witness for incrementing the
captured closure `c` from reference count `n` by `amount` before an arbitrary
`continuation`, in any context whose `localKinds` match
`functionBindings (entryRow q.steps)` provided `n + amount < UInt32.size`. -/
theorem inc_supported
    (q : Invocation) {ctx : Fir.Wasm.Context}
    {n amount : Nat} (continuation : LCNF.Code .impure)
    (hLocals : ctx.localKinds = functionBindings (entryRow q.steps))
    (hFits : n + amount < UInt32.size) :
    OrdinaryIncrementEffectSupported ctx (q.liveHeap n) q.callerEnv
      (.inc c amount true false continuation) continuation
      (q.liveHeap (n + amount)) := by
  refine OrdinaryIncrementEffectSupported.inc
    (q.liveHeap n) (q.liveHeap (n + amount)) q.callerEnv c amount true continuation
    .tobject (.object (.heap 0))
    (q.capture_result_local hLocals)
    rfl
    (q.lookupValue_callerEnv_c)
    (q.incValue_liveHeap n amount)
    ?_
  intro location cell hObj hFound
  cases hObj
  simp [liveHeap, findCell?] at hFound
  subst cell
  exact hFits

/-- Single-step `executeStep` transition for an increment at the head of a
`q.counted` state, for arbitrary `externals`, `n`, `amount`, and `rest`. -/
theorem executeStep_counted_inc
    (q : Invocation) (externals : ExternalImpl)
    (n amount : Nat) (rest : List (Bool × Nat)) :
    executeStep externals (q.counted n ((true, amount) :: rest)) =
      .next (q.counted (n + amount) rest) := by
  simp [executeStep, coreStep, counted, rcPrefix, q.lookupValue_callerEnv_c,
    q.incValue_liveHeap n amount]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
