import FirBlueprint.Targets.CallEnterExact
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem execSteps_append
    {impl : ExternalImpl} {m n : Nat} {a b c : MachineState}
    (first : ExecSteps impl m a b) (second : ExecSteps impl n b c) :
    ExecSteps impl (n + m) a c := by
  induction first with
  | refl _ => exact second
  | step head _ ih => exact .step head (ih second)

/-- Exact two-step source entry for a resolved saturated closure application:
the first step stages `.let decl k` into `.invokeValue` while pushing the
caller's bind frame (preserving `callerJoins` and `callerFrames`), and the
second step consumes the closure via `Fir.LeanIR.Impure.takeClosureApplication`
and enters `r.calleeCode` with `r.calleeEnv` and cleared joins via
`invokeDecl_exact_of_bindParams`. -/
theorem saturated_source_entry
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {sourceRuntime consumed : RuntimeState}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    (take : Fir.LeanIR.Impure.takeClosureApplication sourceRuntime r.location =
      .ok (consumed, r.function, r.arity, r.captures))
    (impl : ExternalImpl) (k : LCNF.Code .impure)
    (callerJoins : JoinEnv) (callerFrames : List Frame) :
    ExecSteps impl 2
      { program := context.program
        control := .code (.let decl k)
        env := sourceEnv
        joins := callerJoins
        frames := callerFrames
        runtime := sourceRuntime }
      { program := context.program
        control := .code r.calleeCode
        env := r.calleeEnv
        joins := []
        frames := .bind decl.fvarId k sourceEnv callerJoins :: callerFrames
        runtime := consumed } := by
  have semanticNonempty : site.semanticArgs.isEmpty = false := by
    simpa [Array.isEmpty, site.semanticArgs_size] using site.nonempty
  have argsNonempty : (r.captures ++ site.semanticArgs).isEmpty = false := by
    have semNe : site.semanticArgs.size ≠ 0 := by
      simpa [Array.isEmpty] using semanticNonempty
    have totalNe : (r.captures ++ site.semanticArgs).size ≠ 0 := by
      rw [Array.size_append]
      omega
    simpa [Array.isEmpty] using totalNe
  let mid : MachineState :=
    { program := context.program
      control := .invokeValue site.sourceClosure site.semanticArgs
      env := sourceEnv
      joins := callerJoins
      frames := .bind decl.fvarId k sourceEnv callerJoins :: callerFrames
      runtime := sourceRuntime }
  have staged :
      executeStep impl
        { program := context.program
          control := .code (.let decl k)
          env := sourceEnv
          joins := callerJoins
          frames := callerFrames
          runtime := sourceRuntime } = .next mid := by
    simp [executeStep, coreStep, evalLetValue, lookupValue, site.valueEq,
      site.sourceLookup, site.argumentsEvaluated, semanticNonempty,
      pushBindFrame, mid, Bind.bind, Except.bind, pure, Except.pure]
  have invoked :=
    invokeDecl_exact_of_bindParams
      (s := { program := context.program
              control := .invokeValue (.object (.heap r.location)) site.semanticArgs
              env := sourceEnv
              joins := callerJoins
              frames := .bind decl.fvarId k sourceEnv callerJoins :: callerFrames
              runtime := consumed })
      r.targetFound r.bodyEq r.parametersBound argsNonempty
  have entered :
      executeStep impl mid =
        .next
          { program := context.program
            control := .code r.calleeCode
            env := r.calleeEnv
            joins := []
            frames := .bind decl.fvarId k sourceEnv callerJoins :: callerFrames
            runtime := consumed } := by
    simp only [executeStep, coreStep, invokeClosure, mid, r.sourceClosureEq, take]
    rw [invoked]
  exact .step staged (.step entered (.refl _))

/-- Exact one-step return from a yielded callee state through a caller bind
frame, binding the returned value to `fvarId` in `sourceEnv` and restoring
`callerJoins` and `callerFrames` for any returned value and runtime state. -/
theorem saturated_source_return
    (impl : ExternalImpl) (program : Fir.LeanIR.ImpureProgram)
    (fvarId : FVarId) (k : LCNF.Code .impure)
    (sourceEnv calleeEnv : Env) (callerJoins calleeJoins : JoinEnv)
    (callerFrames : List Frame) (value : Value) (runtime : RuntimeState) :
    ExecSteps impl 1
      { program
        control := .yielded value
        env := calleeEnv
        joins := calleeJoins
        frames := .bind fvarId k sourceEnv callerJoins :: callerFrames
        runtime }
      { program
        control := .code k
        env := bind sourceEnv fvarId value
        joins := callerJoins
        frames := callerFrames
        runtime } :=
  .step (by simp [executeStep, coreStep]) (.refl _)

/-- Bracket an arbitrary `n`-step callee execution between the 2-step saturated
closure entry and the 1-step return into the caller continuation, restoring
`callerJoins` and `callerFrames` in `n + 3` steps. -/
theorem saturated_source_bracket
    {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {sourceEnv : Env}
    {sourceRuntime consumed returnRuntime : RuntimeState}
    (site : SaturatedClosureCallSite context decl sourceEnv)
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    (take : Fir.LeanIR.Impure.takeClosureApplication sourceRuntime r.location =
      .ok (consumed, r.function, r.arity, r.captures))
    {impl : ExternalImpl} {k : LCNF.Code .impure}
    {callerJoins calleeJoins : JoinEnv} {callerFrames : List Frame}
    {calleeResultEnv : Env} {retValue : Value} {n : Nat}
    (callee :
      ExecSteps impl n
        { program := context.program
          control := .code r.calleeCode
          env := r.calleeEnv
          joins := []
          frames := .bind decl.fvarId k sourceEnv callerJoins :: callerFrames
          runtime := consumed }
        { program := context.program
          control := .yielded retValue
          env := calleeResultEnv
          joins := calleeJoins
          frames := .bind decl.fvarId k sourceEnv callerJoins :: callerFrames
          runtime := returnRuntime }) :
    ExecSteps impl (n + 3)
      { program := context.program
        control := .code (.let decl k)
        env := sourceEnv
        joins := callerJoins
        frames := callerFrames
        runtime := sourceRuntime }
      { program := context.program
        control := .code k
        env := bind sourceEnv decl.fvarId retValue
        joins := callerJoins
        frames := callerFrames
        runtime := returnRuntime } := by
  have entry := saturated_source_entry site r take impl k callerJoins callerFrames
  have ret := saturated_source_return impl context.program decl.fvarId k sourceEnv
    calleeResultEnv callerJoins calleeJoins callerFrames retValue returnRuntime
  have bodyAndReturn := execSteps_append callee ret
  have combined := execSteps_append entry bodyAndReturn
  rw [show n + 3 = 1 + n + 2 by omega]
  exact combined

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
