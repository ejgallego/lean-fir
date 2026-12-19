import FirBlueprint.Targets.SourceFuel
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem execSteps_split
    {impl : ExternalImpl} {count k : Nat} {start final : MachineState}
    (steps : ExecSteps impl count start final) (le : k ≤ count) :
    ∃ mid, ExecSteps impl k start mid ∧ ExecSteps impl (count - k) mid final := by
  induction steps generalizing k with
  | refl state =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero le
    subst hk
    exact ⟨state, .refl state, .refl state⟩
  | @step m first second last head tail ih =>
    cases k with
    | zero =>
      exact ⟨first, .refl first, .step head tail⟩
    | succ k' =>
      obtain ⟨mid, hPrefix, hSuffix⟩ := ih (Nat.le_of_succ_le_succ le)
      exact ⟨mid, .step head hPrefix, by simpa [Nat.succ_sub_succ] using hSuffix⟩

private theorem execSteps_suffix
    {impl : ExternalImpl} {count k : Nat} {start mid final : MachineState}
    (prefixSteps : ExecSteps impl k start mid)
    (fullSteps : ExecSteps impl count start final)
    (le : k ≤ count) :
    ExecSteps impl (count - k) mid final := by
  induction prefixSteps generalizing count with
  | refl _ =>
    simpa using fullSteps
  | @step k' first second mid head1 tail1 ih =>
    cases fullSteps with
    | refl _ =>
      exact absurd le (Nat.not_succ_le_zero k')
    | @step m _ second' _ head2 tail2 =>
      have hEq : second = second' := ExecResult.next.inj (head1.symm.trans head2)
      subst hEq
      simpa [Nat.succ_sub_succ] using ih tail2 (Nat.le_of_succ_le_succ le)

private theorem run_outOfFuel_iff_of_terminal
    {impl : ExternalImpl} {count fuel : Nat} {start final state : MachineState}
    {obs : Observation}
    (steps : ExecSteps impl count start final)
    (terminal : executeStep impl final = .done obs) :
    run fuel impl start = .outOfFuel state ↔
      fuel < count + 1 ∧
      ExecSteps impl fuel start state ∧
      ExecSteps impl (count - fuel) state final := by
  constructor
  · intro exhausted
    have lt : fuel < count + 1 := by
      by_contra notLt
      have done : run fuel impl start = .done obs :=
        (FirBlueprint.Targets.SourceFuel.result_iff steps terminal).mpr ⟨Nat.le_of_not_lt notLt, rfl⟩
      rw [exhausted] at done
      contradiction
    have hPrefix : ExecSteps impl fuel start state :=
      FirBlueprint.Targets.SourceFuel.exhausted_iff.mp exhausted
    have hSuffix : ExecSteps impl (count - fuel) state final :=
      execSteps_suffix hPrefix steps (Nat.le_of_lt_succ lt)
    exact ⟨lt, hPrefix, hSuffix⟩
  · rintro ⟨_, hPrefix, _⟩
    exact FirBlueprint.Targets.SourceFuel.exhausted_iff.mpr hPrefix

private theorem run_outOfFuel_exists_iff_of_terminal
    {impl : ExternalImpl} {count fuel : Nat} {start final : MachineState}
    {obs : Observation}
    (steps : ExecSteps impl count start final)
    (terminal : executeStep impl final = .done obs) :
    (∃ state, run fuel impl start = .outOfFuel state) ↔ fuel < count + 1 := by
  constructor
  · rintro ⟨state, exhausted⟩
    exact ((run_outOfFuel_iff_of_terminal steps terminal).mp exhausted).1
  · intro lt
    obtain ⟨mid, hPrefix, _⟩ := execSteps_split steps (Nat.le_of_lt_succ lt)
    exact ⟨mid, FirBlueprint.Targets.SourceFuel.exhausted_iff.mpr hPrefix⟩

private theorem projection_entry_start_step
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {body : LCNF.Code .impure} {sm : Fir.Wasm.Module} {sf : Fir.Wasm.Function}
    {module : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String} {externals : ExternalImpl}
    {initial : RuntimeState} {actuals : Array Value} {env : Env}
    (spec : ConcreteSupportedExport program context body sm sf module hosts label)
    (positive : actuals.isEmpty = false)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env) :
    executeStep externals
      (initialState program spec.sourceDeclaration.name actuals initial) =
      .next { program := context.program, control := .code body, env, runtime := initial } := by
  have arity : spec.sourceDeclaration.params.size = actuals.size := by
    by_contra ne
    simp [bindParams, ne] at bound
  simp [executeStep, coreStep, initialState, positive, invokeDecl, spec.sourceDeclarationFound,
    arity, bound, spec.sourceDeclarationBody, spec.contextProgram]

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
  exact .step (projection_entry_start_step spec positive bound) bodySteps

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
  exact run_outOfFuel_iff_of_terminal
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
  exact run_outOfFuel_exists_iff_of_terminal
    (projection_entry_execSteps spec positive bound steps returned)
    (obs := ReturnedObservation final value) rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
