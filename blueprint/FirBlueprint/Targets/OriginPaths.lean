import FirBlueprint.Targets.ClosureControlOrigin

open Lean Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem step_origin {p : ImpureProgram} {names : Array Name} {spec : ExternalSpec}
    {s t : MachineState}
    (valid : StateOrigin p names s)
    (core : ∀ state, StateOrigin p names state → ResultOrigin p names (coreStep state))
    (resume : ∀ req waiting response,
      StateOrigin p names waiting → spec req waiting.runtime response →
      StateOrigin p names (resumeExternal req waiting response))
    (step : Step spec s t) :
    StateOrigin p names t := by
  cases step with
  | internal transition =>
    have res := core _ valid
    rw [transition] at res
    exact res
  | external transition ext =>
    have res := core _ valid
    rw [transition] at res
    exact resume _ _ _ res ext

/-- Multi-step preservation of `StateOrigin` along relational small-step executions. -/
theorem steps_origin {p : ImpureProgram} {names : Array Name} {spec : ExternalSpec}
    {n : Nat} {s t : MachineState}
    (valid : StateOrigin p names s)
    (core : ∀ state, StateOrigin p names state → ResultOrigin p names (coreStep state))
    (resume : ∀ req waiting response,
      StateOrigin p names waiting → spec req waiting.runtime response →
      StateOrigin p names (resumeExternal req waiting response))
    (steps : Steps spec n s t) :
    StateOrigin p names t := by
  induction steps with
  | refl _ => exact valid
  | step head _ ih =>
    exact ih (step_origin valid core resume head)

/-- Multi-step preservation of `StateOrigin` along executable interpreter traces whose
external implementation refines `spec`. -/
theorem execSteps_origin {p : ImpureProgram} {names : Array Name}
    {spec : ExternalSpec} {impl : ExternalImpl}
    {n : Nat} {s t : MachineState}
    (implements : impl.Implements spec)
    (valid : StateOrigin p names s)
    (core : ∀ state, StateOrigin p names state → ResultOrigin p names (coreStep state))
    (resume : ∀ req waiting response,
      StateOrigin p names waiting → spec req waiting.runtime response →
      StateOrigin p names (resumeExternal req waiting response))
    (steps : ExecSteps impl n s t) :
    StateOrigin p names t := by
  have lifted : Steps spec n s t := by
    clear valid
    induction steps with
    | refl state => exact .refl state
    | step head _ ih => exact .step (executeStep_sound implements head) ih
  exact steps_origin valid core resume lifted

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
