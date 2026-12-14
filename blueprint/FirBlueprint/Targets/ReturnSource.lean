import FirTalos.Correctness.Program

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem coreStep_sourceYieldState
    (ctx : Fir.Wasm.Context) (rt : RuntimeState) (env : Env) (v : Value) :
    coreStep (sourceYieldState ctx rt env v) =
      .done (observe (sourceYieldState ctx rt env v) (.returned v)) :=
  rfl

private theorem executeStep_sourceYieldState_ne_next
    (ctx : Fir.Wasm.Context) (externals : ExternalImpl)
    (rt : RuntimeState) (env : Env) (v : Value) (next : MachineState) :
    executeStep externals (sourceYieldState ctx rt env v) ≠ .next next := by
  simp [executeStep, coreStep_sourceYieldState]

private theorem coreStep_sourceReturn_of_lookup
    {ctx : Fir.Wasm.Context} {rt : RuntimeState} {env : Env}
    {id : FVarId} {v : Value}
    (found : lookup env id = some v) :
    coreStep (sourceCodeState ctx rt env (.return id)) =
      .next (sourceYieldState ctx rt env v) := by
  simp [coreStep, sourceCodeState, sourceYieldState, lookupValue, found]

private theorem executeStep_sourceReturn_next_inv
    {ctx : Fir.Wasm.Context} {externals : ExternalImpl}
    {rt : RuntimeState} {env : Env} {id : FVarId} {mid : MachineState}
    (step : executeStep externals (sourceCodeState ctx rt env (.return id)) = .next mid) :
    ∃ w, lookup env id = some w ∧ mid = sourceYieldState ctx rt env w := by
  unfold executeStep at step
  cases hLookup : lookup env id with
  | none =>
      have hCore :
          coreStep (sourceCodeState ctx rt env (.return id)) =
            fail (sourceCodeState ctx rt env (.return id)) (.unknownVar id) := by
        simp [coreStep, sourceCodeState, lookupValue, hLookup]
      rw [hCore] at step
      simp [fail] at step
  | some w =>
      rw [coreStep_sourceReturn_of_lookup hLookup] at step
      exact ⟨w, rfl, ExecResult.next.inj step.symm⟩

private theorem execSteps_sourceYieldState_inv
    {ctx : Fir.Wasm.Context} {externals : ExternalImpl}
    {rt : RuntimeState} {env : Env} {v : Value}
    {n : Nat} {target : MachineState}
    (steps : ExecSteps externals n (sourceYieldState ctx rt env v) target) :
    n = 0 ∧ target = sourceYieldState ctx rt env v := by
  cases steps with
  | refl => exact ⟨rfl, rfl⟩
  | step head _ =>
      exact False.elim (executeStep_sourceYieldState_ne_next ctx externals rt env v _ head)

/-- Every `ExecSteps` execution from a canonical `.return id` source state to a
canonical yielded state takes exactly one step, preserves both `runtime` and
`env`, and returns the value bound to `id` in `env`. -/
theorem parameter_return_execSteps_inv
    {ctx : Fir.Wasm.Context} {externals : ExternalImpl}
    {rt final : RuntimeState} {env finalEnv : Env}
    {id : FVarId} {v : Value} {n : Nat}
    (steps :
      ExecSteps externals n
        (sourceCodeState ctx rt env (.return id))
        (sourceYieldState ctx final finalEnv v)) :
    n = 1 ∧ final = rt ∧ finalEnv = env ∧ lookup env id = some v := by
  cases steps with
  | step head tail =>
      obtain ⟨w, hLookup, rfl⟩ := executeStep_sourceReturn_next_inv head
      obtain ⟨rfl, hState⟩ := execSteps_sourceYieldState_inv tail
      have hRt : final = rt := congrArg MachineState.runtime hState
      have hEnv : finalEnv = env := congrArg MachineState.env hState
      have hVal : v = w := by
        have hCtrl := congrArg MachineState.control hState
        simpa [sourceYieldState] using hCtrl
      subst hVal
      exact ⟨rfl, hRt, hEnv, hLookup⟩

/-- Exact characterization of `ExecSteps` from a canonical `.return id` source
state to a canonical yielded state: it executes in a single step, preserves
`runtime` and `env`, and yields the value looked up at `id`. -/
theorem parameter_return_execSteps_iff
    (ctx : Fir.Wasm.Context) (externals : ExternalImpl)
    (rt final : RuntimeState) (env finalEnv : Env)
    (id : FVarId) (v : Value) (n : Nat) :
    ExecSteps externals n
        (sourceCodeState ctx rt env (.return id))
        (sourceYieldState ctx final finalEnv v) ↔
      n = 1 ∧ final = rt ∧ finalEnv = env ∧ lookup env id = some v := by
  constructor
  · exact parameter_return_execSteps_inv
  · rintro ⟨rfl, rfl, rfl, found⟩
    refine .step ?_ (.refl _)
    simp [executeStep, coreStep_sourceReturn_of_lookup found]

/-- Exact source semantics for returning a single variable: `SourceCodeResult`
holds if and only if the runtime state is unchanged and `id` resolves to `v` in
`env`. -/
theorem parameter_return_source
    (ctx : Fir.Wasm.Context) (externals : ExternalImpl)
    (rt : RuntimeState) (env : Env) (id : FVarId)
    (final : RuntimeState) (v : Value) :
    SourceCodeResult ctx externals rt env (.return id) final v ↔
      final = rt ∧ lookup env id = some v := by
  constructor
  · rintro ⟨n, finalEnv, steps⟩
    obtain ⟨_, hRt, _, hLookup⟩ := parameter_return_execSteps_inv steps
    exact ⟨hRt, hLookup⟩
  · rintro ⟨rfl, found⟩
    exact ⟨1, env,
      (parameter_return_execSteps_iff ctx externals final final env env id v 1).mpr
        ⟨rfl, rfl, rfl, found⟩⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
