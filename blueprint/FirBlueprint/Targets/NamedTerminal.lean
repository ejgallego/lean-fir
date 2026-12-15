import FirTalos.ConcreteTerminalExtraction
import FirBlueprint.Targets.SourceFuel

/-! Determinism and unique terminal-state extraction for arbitrary executable
impure-LCNF invocations (`start : MachineState`, `impl : ExternalImpl`).

Because `Observation` forgets `MachineState` fields such as `control`, `frames`,
`runtime.globals`, and `runtime.nextLocation`, terminal-state uniqueness is
established directly from step determinism of `executeStep` along `ExecSteps`,
without assuming observation injectivity. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Any two terminating executable traces from the same machine state and
external implementation have the same step count, full terminal `MachineState`
(retaining all of `runtime`, including `globals` and `nextLocation`), and
observation. -/
theorem execSteps_terminal_unique
    {impl : ExternalImpl} {start last₁ last₂ : MachineState}
    {n₁ n₂ : Nat} {obs₁ obs₂ : Observation}
    (steps₁ : ExecSteps impl n₁ start last₁)
    (done₁ : executeStep impl last₁ = .done obs₁)
    (steps₂ : ExecSteps impl n₂ start last₂)
    (done₂ : executeStep impl last₂ = .done obs₂) :
    n₁ = n₂ ∧ last₁ = last₂ ∧ obs₁ = obs₂ := by
  induction steps₁ generalizing n₂ with
  | refl s =>
    cases steps₂ with
    | refl _ =>
      exact ⟨rfl, rfl, ExecResult.done.inj (done₁.symm.trans done₂)⟩
    | step head₂ _ =>
      rw [done₁] at head₂
      cases head₂
  | step head₁ _ ih =>
    cases steps₂ with
    | refl _ =>
      rw [head₁] at done₂
      cases done₂
    | step head₂ tail₂ =>
      rw [head₁] at head₂
      cases head₂
      obtain ⟨countEq, lastEq, obsEq⟩ := ih done₁ tail₂
      exact ⟨congrArg Nat.succ countEq, lastEq, obsEq⟩

/-- A terminal executable step whose observation reports `.returned v` can only
arise from an unframed `.yielded v` state, and its observation is
`ReturnedObservation last.runtime v`. -/
theorem executeStep_done_returned
    {impl : ExternalImpl} {last : MachineState} {obs : Observation} {v : Value}
    (done : executeStep impl last = .done obs)
    (returned : obs.outcome = .returned v) :
    last.control = .yielded v ∧ last.frames = [] ∧
      obs = ReturnedObservation last.runtime v := by
  obtain ⟨control, empty, obsEq⟩ := sourceExecReturned_terminal done returned
  exact ⟨control, empty, by simpa only [observe, ReturnedObservation] using obsEq⟩

/-- A completed fuelled run yields a unique step count `n < fuel` and a unique
full terminal `MachineState` `last` with `ExecSteps impl n start last` and
`executeStep impl last = .done obs`, together with the exact least-fuel
characterization `n + 1` via `SourceFuel.result_iff`. -/
theorem run_done_unique_terminal
    {fuel : Nat} {impl : ExternalImpl} {start : MachineState} {obs : Observation}
    (done : run fuel impl start = .done obs) :
    ∃ n < fuel, ∃ last : MachineState,
      ExecSteps impl n start last ∧
      executeStep impl last = .done obs ∧
      (∀ f actual, run f impl start = .done actual ↔ n + 1 ≤ f ∧ actual = obs) ∧
      (∀ n' last' obs',
        ExecSteps impl n' start last' → executeStep impl last' = .done obs' →
          n' = n ∧ last' = last ∧ obs' = obs) := by
  obtain ⟨n, lt, last, steps, terminal⟩ := SourceFuel.done_iff.mp done
  exact ⟨n, lt, last, steps, terminal,
    fun _ _ => SourceFuel.result_iff steps terminal,
    fun _ _ _ steps' terminal' =>
      execSteps_terminal_unique steps' terminal' steps terminal⟩

/-- Specialization of `run_done_unique_terminal` to successful returns
(`obs.outcome = .returned v`), adding `last.control = .yielded v`,
`last.frames = []`, and `obs = ReturnedObservation last.runtime v`. -/
theorem run_done_returned_unique_terminal
    {fuel : Nat} {impl : ExternalImpl} {start : MachineState}
    {obs : Observation} {v : Value}
    (done : run fuel impl start = .done obs)
    (returned : obs.outcome = .returned v) :
    ∃ n < fuel, ∃ last : MachineState,
      ExecSteps impl n start last ∧
      executeStep impl last = .done obs ∧
      last.control = .yielded v ∧
      last.frames = [] ∧
      obs = ReturnedObservation last.runtime v ∧
      (∀ f actual, run f impl start = .done actual ↔ n + 1 ≤ f ∧ actual = obs) ∧
      (∀ n' last' obs',
        ExecSteps impl n' start last' → executeStep impl last' = .done obs' →
          n' = n ∧ last' = last ∧ obs' = obs) := by
  obtain ⟨n, lt, last, steps, terminal, fuelIff, unique⟩ := run_done_unique_terminal done
  obtain ⟨control, empty, obsEq⟩ := executeStep_done_returned terminal returned
  exact ⟨n, lt, last, steps, terminal, control, empty, obsEq, fuelIff, unique⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
