import FirBlueprint.Targets.UnifiedScalarFlowCheck

/-! A saturated invocation may start with a fact about an actual
argument. For straight-line code with no calls this fact only needs
to be justified at the distinguished entry. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private invokeSaturated from FirBlueprint.Targets.CoreFragmentExecution

namespace FirBlueprint.Targets.UnifiedFragment.ScalarFlow

def direct : LCNF.LetValue .impure → Bool
  | .fvar .. | .fap .. => false
  | _ => true

def straight : LCNF.Code .impure → Bool
  | .return _ | .unreach .. => true
  | .let decl tail => direct decl.value && straight tail
  | .inc _ _ _ _ tail | .dec _ _ _ _ _ tail => straight tail
  | _ => false

private theorem valueOnly {s : MachineState} {decl : LCNF.LetDecl .impure} {rt action}
    (pass : direct decl.value = true) (step : evalLetValue s decl = .ok (rt, action)) :
    ∃ value, action = .value value := by
  unfold evalLetValue at step
  cases eq : decl.value <;> rw [eq] at pass step <;> try contradiction
  all_goals
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at step
    repeat' first
      | contradiction
      | split at step
      | cases step; exact ⟨_, rfl⟩

private def Local (s : MachineState) : Prop :=
  s.frames = [] ∧ match s.control with
    | .code code => straight code = true ∧ Active code s.runtime s.env
    | .yielded _ => True
    | _ => False

private theorem Local.guard {s : MachineState} (ok : Local s) : StepGuard s := by
  obtain ⟨_, h⟩ := ok
  cases ctrl : s.control <;> try solve | simp [StepGuard, ctrl]
  rw [ctrl] at h
  rename_i code
  exact Active.guard ctrl h.2

private theorem Local.next {s t : MachineState} {impl} (ok : Local s)
    (step : executeStep impl s = .next t) : Local t := by
  obtain ⟨empty, h⟩ := ok
  unfold executeStep coreStep at step
  cases ctrl : s.control <;> rw [ctrl] at h step <;> try contradiction
  case yielded =>
    simp [empty] at step
  case code code =>
    obtain ⟨line, active⟩ := h
    cases code <;> simp only [straight, Bool.and_eq_true] at line <;> try contradiction
    case «return» id =>
      cases got : lookupValue s.env id <;> simp [got, fail] at step
      subst t
      exact ⟨empty, trivial⟩
    case «let» decl tail =>
      obtain ⟨fact, held, pass⟩ := active
      rw [checkBody, Bool.and_eq_true] at pass
      cases got : evalLetValue s decl with
      | error => simp [got, fail] at step
      | ok pair =>
        obtain ⟨rt, action⟩ := pair
        obtain ⟨v, rfl⟩ := valueOnly line.1 got
        simp only [got, ExecResult.next.injEq] at step
        subst t
        exact ⟨empty, line.2, _, binding held pass.1 got, pass.2⟩
    case inc id amount checked persist tail _ =>
      cases skip : persist with
      | true =>
        simp only [skip, ↓reduceIte, ExecResult.next.injEq] at step
        subst t
        exact ⟨empty, line, active.increment (.inl ⟨skip, rfl⟩)⟩
      | false =>
        cases got : lookupValue s.env id with
        | error => simp [skip, got, fail] at step
        | ok v =>
          cases inc : incValue s.runtime v amount checked <;> simp [skip, got, inc, fail] at step
          subst t
          exact ⟨empty, line, active.increment (.inr ⟨skip, v, got, inc⟩)⟩
    case dec id amount checked persist _ tail _ =>
      obtain ⟨_, _, pass⟩ := active
      rw [checkBody] at pass
      cases skip : persist with
      | true =>
        simp only [skip, ↓reduceIte, ExecResult.next.injEq] at step
        subst t
        exact ⟨empty, line, .unknown, trivial, pass⟩
      | false =>
        cases got : lookupValue s.env id with
        | error => simp [skip, got, fail] at step
        | ok v =>
          cases dec : decValue s.runtime v amount checked <;> simp [skip, got, dec, fail] at step
          subst t
          exact ⟨empty, line, .unknown, trivial, pass⟩

private theorem Local.after {s t : MachineState} {impl n} (ok : Local s)
    (path : ExecSteps impl n s t) : Local t := by
  induction path with
  | refl => exact ok
  | step step _ ih => exact ih (ok.next step)

variable {p : ImpureProgram} {entry : Name} {args : Array Value} {runtime : RuntimeState}
  {decl : LCNF.Decl .impure} {body : LCNF.Code .impure} {env : Env}

/-- A saturated call with a verified incoming fact satisfies the guards
through the final return. No other declaration is invoked. -/
theorem straight_guards (found : p.findDecl? entry = some decl) (code : decl.value = .code body)
    (positive : 0 < decl.params.size) (bound : bindParams decl.params args = .ok env)
    (line : straight body = true) (active : Active body runtime env) :
    GuardsHold (initialState p entry args runtime) := by
  intro count current next path _
  cases path with
  | refl => trivial
  | @step _ _ entered _ head tail =>
    have call := invokeSaturated (state := initialState p entry args runtime) rfl found positive bound
    rw [code] at call
    simp only [executeStep, call, ExecResult.next.injEq] at head
    subst entered
    apply Local.guard
    apply Local.after _ tail
    exact ⟨rfl, line, active⟩


end FirBlueprint.Targets.UnifiedFragment.ScalarFlow
