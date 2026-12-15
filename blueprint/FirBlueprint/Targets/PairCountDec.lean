import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairCaptureCompile
import FirBlueprint.Targets.PairCountStep
import FirTalos.ConcreteCompilerCorrectness

/-! Production ordinary-decrement admission and matching single-step `executeStep`
transition for the pair-program closure `c`. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples
open Fir.LeanIR.Impure FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem lookupValue_callerEnv_c (q : Invocation) :
    lookupValue q.callerEnv c = .ok (.object (.heap 0)) := by
  simp [callerEnv, lookupValue]

/-- Production `OrdinaryDecrementEffectSupported` admission for decrementing the
pair-program closure `c` by `amount` from live reference count `n`, in any
compiler context whose `localKinds` equals `functionBindings (entryRow q.steps)`
and for any continuation whenever `amount < n`. -/
theorem dec_supported
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (hLocals : ctx.localKinds = functionBindings (entryRow q.steps))
    {n amount : Nat} (amountLt : amount < n)
    (continuation : LCNF.Code .impure) :
    OrdinaryDecrementEffectSupported ctx (q.liveHeap n) q.callerEnv
      (.dec c amount true false none continuation) continuation
      (q.liveHeap (n - amount)) :=
  .dec (q.liveHeap n) (q.liveHeap (n - amount)) q.callerEnv c amount true none
    continuation .tobject (.object (.heap 0))
    (q.capture_result_local hLocals) rfl
    q.lookupValue_callerEnv_c
    (q.decValue_liveHeap amountLt)

/-- Matching single-step `executeStep` transition for a leading decrement in
`q.counted n ((false, amount) :: rest)`, for arbitrary suffix `rest` and
external implementation `externals`. -/
theorem executeStep_counted_dec
    (q : Invocation) (externals : ExternalImpl)
    {n amount : Nat} (amountLt : amount < n)
    (rest : List (Bool × Nat)) :
    executeStep externals (q.counted n ((false, amount) :: rest)) =
      .next (q.counted (n - amount) rest) := by
  simp [executeStep, coreStep, counted, rcPrefix,
    q.lookupValue_callerEnv_c, q.decValue_liveHeap amountLt]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
