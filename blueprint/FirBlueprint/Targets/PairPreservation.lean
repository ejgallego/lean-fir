import FirBlueprint.Targets.PairInvoke
import FirBlueprint.Targets.PairCountStep
import FirBlueprint.Targets.PairTransfer
import FirBlueprint.Targets.PairResume
import FirBlueprint.Targets.PairCountTrace
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation


variable (q : Invocation)

/-- Once a closure has been created, every successful transition keeps
the concrete environment, continuation and residual count in agreement. -/
theorem preserve {impl : ExternalImpl} {s t : MachineState}
    (inv : q.Residual s) (step : executeStep impl s = .next t) :
    q.Residual t := by
  cases inv with
  | counts n rest pos fits tail =>
    cases rest with
    | nil =>
      have eq : n = q.owners := Option.some.inj tail
      subst n
      simp only [executeStep, q.coreStep_counted_nil] at step
      cases step
      exact .pending
    | cons change rest =>
      rcases change with ⟨inc, amount⟩
      cases inc
      · obtain ⟨p, f, b⟩ := q.counted_dec_next_invariant pos fits tail
        simp only [executeStep, q.coreStep_counted_dec pos fits tail] at step
        cases step
        exact .counts _ _ p f b
      · obtain ⟨p, f, b⟩ := q.counted_inc_next_invariant pos fits tail
        simp only [executeStep, q.coreStep_counted_inc pos fits tail] at step
        cases step
        exact .counts _ _ p f b
  | pending =>
    simp only [executeStep, q.coreStep_pending] at step
    cases step
    exact .inside
  | inside =>
    simp only [executeStep, q.step_inside] at step
    cases step
    exact .yielded
  | yielded =>
    simp only [executeStep, q.step_yielded] at step
    cases step
    exact .resumed
  | resumed =>
    simp only [executeStep, q.step_resumed] at step
    cases step
    exact .finished
  | finished => simp [executeStep, q.step_finished] at step

theorem preserve_steps {impl : ExternalImpl} {s t : MachineState} {k : Nat}
    (inv : q.Residual s) (steps : ExecSteps impl k s t) :
    q.Residual t := by
  induction steps with
  | refl => exact inv
  | step head _ ih => exact ih (q.preserve inv head)

/-- Any execution of at least two transitions from the public entry
has crossed the allocation boundary. -/
theorem after_allocation {impl : ExternalImpl} {s : MachineState} {k : Nat}
    (steps : ExecSteps impl (k + 2) q.start s) : q.Residual s := by
  cases steps with
  | step enter tail =>
    simp only [executeStep, q.start_step] at enter
    cases enter
    cases tail with
    | step create rest =>
      simp only [executeStep, q.initialBody_step] at create
      cases create
      exact q.preserve_steps (.counts 1 q.steps (by decide) (by decide) q.balanced) rest

/-- The state used to resolve the saturated call occurs after exactly
the two entry steps and one transition per count operation. -/
theorem reaches_call (impl : ExternalImpl) :
    ExecSteps impl (q.steps.length + 2) q.start (q.counted q.owners []) := by
  have trace := q.countTrace_steps impl (rest := []) q.balanced
  rw [List.append_nil] at trace
  exact .step (second := q.initialBody) (by simp [executeStep, q.start_step])
    (.step (by simp [executeStep, q.initialBody_step]) trace)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
