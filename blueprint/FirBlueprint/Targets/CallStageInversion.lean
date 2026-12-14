import Fir.LeanIR.Interpreter

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem evalArgs_empty (env : Env) : evalArgs env #[] = .ok #[] := by
  simp [evalArgs]
  rfl

private theorem evalArgs_nonempty_of_ok {env : Env} {args : Array (LCNF.Arg .impure)}
    {vs : Array Value} (heval : evalArgs env args = .ok vs) (hne : vs.isEmpty = false) :
    args.isEmpty = false := by
  cases hempty : args.isEmpty with
  | false => rfl
  | true =>
      have hzero : args.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hempty
      have hnil : args = #[] := Array.eq_empty_of_size_eq_zero hzero
      subst hnil
      rw [evalArgs_empty] at heval
      cases heval
      simp at hne

/-- An internal interpreter step from a `.let` binding of an `.fvar` call
that enters `.invokeValue` uniquely determines the looked-up callee, the
evaluated argument array, non-emptiness of both source and evaluated
arguments, and the exact successor machine state. -/
theorem closure_stage_invert
    {s mid : MachineState} {decl : LCNF.LetDecl .impure} {k : LCNF.Code .impure}
    {id : FVarId} {args : Array (LCNF.Arg .impure)} {v : Value} {vs : Array Value}
    (hctl : s.control = .code (.let decl k))
    (hval : decl.value = .fvar id args)
    (hstep : coreStep s = .next mid)
    (hmid : mid.control = .invokeValue v vs) :
    lookup s.env id = some v ∧
      evalArgs s.env args = .ok vs ∧
      args.isEmpty = false ∧
      vs.isEmpty = false ∧
      mid = { s with
        control := .invokeValue v vs
        frames := .bind decl.fvarId k s.env s.joins :: s.frames } := by
  unfold coreStep at hstep
  rw [hctl] at hstep
  simp only at hstep
  unfold evalLetValue at hstep
  rw [hval] at hstep
  simp only [lookupValue] at hstep
  cases hlook : lookup s.env id with
  | none =>
      rw [hlook] at hstep
      simp [fail, Bind.bind, Except.bind] at hstep
  | some fn =>
      rw [hlook] at hstep
      simp only [Bind.bind, Except.bind] at hstep
      cases heval : evalArgs s.env args with
      | error fault =>
          rw [heval] at hstep
          simp [fail] at hstep
      | ok vals =>
          rw [heval] at hstep
          simp only at hstep
          cases hempty : vals.isEmpty with
          | true =>
              rw [hempty] at hstep
              simp only [Pure.pure, Except.pure, ↓reduceIte] at hstep
              cases hstep
              simp at hmid
          | false =>
              rw [hempty] at hstep
              simp only [Pure.pure, Except.pure, Bool.false_eq_true, ↓reduceIte,
                pushBindFrame] at hstep
              cases hstep
              simp only at hmid
              cases hmid
              exact ⟨rfl, rfl, evalArgs_nonempty_of_ok heval hempty, hempty, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
