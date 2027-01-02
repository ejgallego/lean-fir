module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedBackend
public import FirTalos.HostedGeneralExternalCall
import all FirTalos.HostedGeneralExternalCall

/-!
# Well-formed requests at accepted external dispatches

Tier 1 gives parameter-name uniqueness. A successful initial bind followed by
loading those bindings therefore produces arguments that can be rebound as a
well-formed external request.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Fir.LeanIR
open Fir.Compiler.Contract
open Fir.LeanIR.Spec.RC (bindList bind_eq)
open private boundVals_eq_extArgs inputs_of_bindParams_shape
  from FirTalos.HostedGeneralExternalCall

private theorem bindList_env_shape
    {acc out : Spec.Env .bits32} {ps : List Spec.Param}
    {vs : List (Spec.Value .bits32)}
    (run : bindList acc ps vs = .ok out) (length : ps.length = vs.length) :
    ∃ boundVals : List (Spec.Value .bits32),
      boundVals.length = ps.length ∧
      out = (Spec.RC.pairs ps boundVals).reverse ++ acc := by
  induction ps generalizing acc vs with
  | nil =>
      cases vs with
      | nil =>
          simp only [bindList, Except.ok.injEq] at run
          subst out
          exact ⟨[], rfl, by simp [Spec.RC.pairs]⟩
      | cons v vs => simp at length
  | cons p ps ih =>
      cases vs with
      | nil => simp at length
      | cons v vs =>
          simp only [bindList, Bind.bind, Except.bind] at run
          cases hType : Spec.need (ImpureType.ofExpr? p.type) with
          | error err => simp [hType] at run
          | ok ty =>
              cases hValue : Spec.checkedValue v ty with
              | error err => simp [hType, hValue] at run
              | ok bound =>
                  have runTail : bindList ((p.fvarId, bound) :: acc) ps vs = .ok out := by
                    simp only [hType, hValue] at run
                    exact run
                  have tail := ih (acc := (p.fvarId, bound) :: acc)
                    (vs := vs) runTail (by simpa using length)
                  rcases tail with ⟨boundVals, boundLength, shape⟩
                  refine ⟨bound :: boundVals, by simp [boundLength], ?_⟩
                  simpa [Spec.RC.pairs, List.reverse_cons, List.singleton_append,
                    List.append_assoc] using shape

/-- Every request emitted by an accepted, non-panic external call satisfies
the source request's executable binding check. -/
theorem dispatched_wellFormed_of_accepted
    {m : Spec.Module} {entry f : Name} {args : Array (Spec.Value .bits32)}
    {q : Spec.Request .bits32}
    (accepted : Accepted m entry)
    (dispatched : Spec.Dispatched m f args q)
    (notPanic : Spec.isPanicCore q.name q.attr = false) :
    q.wellFormed m := by
  rcases dispatched with
    ⟨nameEq, d, found, value, paramsEq, typeEq, publicEq, modeEq, env,
      bind, load⟩
  subst f
  have unique := FirTalos.checkedModule_declarationParams_nodup
    (FirTalos.HostedSteps.accepted_start accepted).1 found
  have bindTyped := Spec.RC.bindParams_typed bind
  have bindListRun : bindList [] d.params.toList args.toList = .ok env := by
    rw [bind_eq [] bindTyped.1] at bind
    exact bind
  obtain ⟨boundVals, boundLength, envShape⟩ :=
    bindList_env_shape bindListRun (by simpa using bindTyped.1)
  have loadedEq : q.args = boundVals.toArray :=
    boundVals_eq_extArgs boundLength unique (by simpa using envShape) load
  have inputs : Spec.RC.Inputs d.params.toList boundVals :=
    inputs_of_bindParams_shape bind boundLength (by simpa using envShape)
  refine ⟨notPanic, d, found, value, paramsEq, typeEq, publicEq, modeEq, ?_⟩
  refine ⟨(Spec.RC.pairs d.params.toList boundVals).reverse, ?_⟩
  rw [paramsEq, loadedEq]
  exact inputs.bind

end FirTalos.Linking
