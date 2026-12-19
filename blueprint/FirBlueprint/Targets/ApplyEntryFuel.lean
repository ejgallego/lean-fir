import FirBlueprint.Targets.NamedFirstStep
import FirBlueprint.Targets.SourceFuel
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Invoke a supported export on nonempty actuals in any initial runtime.
Entry takes one step. An `n`-step body ending at a variable return reaches
the terminal yield in `n + 2` steps from invocation. -/
theorem projection_entry_execSteps
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String} {externals : ExternalImpl} {n : Nat}
    {initial : RuntimeState} {actuals : Array Value} {env finalEnv : Env}
    {id : FVarId} {final : RuntimeState} {value : Value}
    (spec : ConcreteSupportedExport program context body sm sf module hosts label)
    (positive : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    (steps : ExecSteps externals n
      { program := context.program, control := .code body, env, runtime := initial }
      { program := context.program, control := .code (.return id),
        env := finalEnv, runtime := final })
    (returned : lookup finalEnv id = some value) :
    ExecSteps externals (n + 2)
      (initialState program spec.sourceDeclaration.name actuals initial)
      { program := context.program, control := .yielded value,
        env := finalEnv, runtime := final } := by
  let yielded : MachineState :=
    { program := context.program, control := .yielded value,
      env := finalEnv, runtime := final }
  have retStep : executeStep externals
      { program := context.program, control := .code (.return id),
        env := finalEnv, runtime := final } = .next yielded := by
    simp [executeStep, coreStep, lookupValue, returned, yielded]
  have bodySteps : ExecSteps externals (n + 1)
      { program := context.program, control := .code body, env, runtime := initial }
      yielded :=
    FirTalos.Concrete.execSteps_trans_exact steps (.step retStep (.refl yielded))
  have arity : 0 < spec.sourceDeclaration.params.size := by
    rw [← NamedEntry.bindParams_size_eq bound]
    exact Array.size_pos_iff.mpr (Array.isEmpty_eq_false_iff.mp positive)
  refine .step ?_ bodySteps
  rw [spec.contextProgram]
  exact NamedEntry.executeStep_initialState_saturated
    spec.sourceDeclarationFound spec.sourceDeclarationBody arity bound

/-- Exact fuel threshold and returned observation for a supported export whose
body reaches `.return id` in `n` interpreter steps from bound nonempty actuals.
Generalizes the source-fuel conclusion of `compiledPap_rc_return`. -/
theorem projection_entry_fuel
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String} {externals : ExternalImpl} {n : Nat}
    {initial : RuntimeState} {actuals : Array Value} {env finalEnv : Env}
    {id : FVarId} {final : RuntimeState} {value : Value}
    (spec : ConcreteSupportedExport program context body sm sf module hosts label)
    (positive : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    (steps : ExecSteps externals n
      { program := context.program, control := .code body, env, runtime := initial }
      { program := context.program, control := .code (.return id),
        env := finalEnv, runtime := final })
    (returned : lookup finalEnv id = some value) :
    ∀ fuel obs,
      runProgram fuel externals program spec.sourceDeclaration.name actuals initial = .done obs ↔
        n + 3 ≤ fuel ∧ obs = ReturnedObservation final value := by
  intro fuel obs
  exact FirBlueprint.Targets.SourceFuel.result_iff
    (projection_entry_execSteps spec positive bound steps returned)
    (obs := ReturnedObservation final value) rfl

/-- Below the `n + 3` threshold, `runProgram` runs out of fuel at the exact
state reached in `fuel` steps along the `(n + 2)`-step execution to the yielded
state; at or above `n + 3`, it never runs out of fuel. -/
theorem projection_entry_outOfFuel_iff
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String} {externals : ExternalImpl} {n : Nat}
    {initial : RuntimeState} {actuals : Array Value} {env finalEnv : Env}
    {id : FVarId} {final : RuntimeState} {value : Value}
    (spec : ConcreteSupportedExport program context body sm sf module hosts label)
    (positive : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    (steps : ExecSteps externals n
      { program := context.program, control := .code body, env, runtime := initial }
      { program := context.program, control := .code (.return id),
        env := finalEnv, runtime := final })
    (returned : lookup finalEnv id = some value) :
    ∀ fuel state,
      runProgram fuel externals program spec.sourceDeclaration.name actuals initial = .outOfFuel state ↔
        fuel < n + 3 ∧
        ExecSteps externals fuel
          (initialState program spec.sourceDeclaration.name actuals initial) state ∧
        ExecSteps externals (n + 2 - fuel) state
          { program := context.program, control := .yielded value,
            env := finalEnv, runtime := final } := by
  intro fuel state
  exact FirBlueprint.Targets.SourceFuel.exhausted_at_iff
    (projection_entry_execSteps spec positive bound steps returned)
    (obs := ReturnedObservation final value) rfl

/-- `runProgram` exhausts fuel if and only if `fuel < n + 3`. -/
theorem projection_entry_outOfFuel_exists_iff
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String} {externals : ExternalImpl} {n : Nat}
    {initial : RuntimeState} {actuals : Array Value} {env finalEnv : Env}
    {id : FVarId} {final : RuntimeState} {value : Value}
    (spec : ConcreteSupportedExport program context body sm sf module hosts label)
    (positive : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    (steps : ExecSteps externals n
      { program := context.program, control := .code body, env, runtime := initial }
      { program := context.program, control := .code (.return id),
        env := finalEnv, runtime := final })
    (returned : lookup finalEnv id = some value) :
    ∀ fuel,
      (∃ state, runProgram fuel externals program spec.sourceDeclaration.name actuals initial =
        .outOfFuel state) ↔
        fuel < n + 3 := by
  intro fuel
  exact FirBlueprint.Targets.SourceFuel.exhausted_exists_iff
    (projection_entry_execSteps spec positive bound steps returned)
    (obs := ReturnedObservation final value) rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
