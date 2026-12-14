import FirBlueprint.Targets.ClosureControlOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem evalArgs_size {env : Env} {args : Array (LCNF.Arg .impure)}
    {values : Array Value} (h : evalArgs env args = .ok values) :
    values.size = args.size := by
  unfold evalArgs at h
  rw [Array.mapM_eq_mapM_toList] at h
  cases hlist : args.toList.mapM (evalArg env) with
  | error _ => simp [hlist, Functor.map, Except.map] at h
  | ok ys =>
    simp only [hlist, Functor.map, Except.map] at h
    cases h
    have hlen : ∀ (xs : List (LCNF.Arg .impure)) (ys : List Value),
        xs.mapM (evalArg env) = .ok ys → ys.length = xs.length := by
      intro xs
      induction xs with
      | nil =>
        intro ys hys
        simp [List.mapM_nil, pure, Except.pure] at hys
        subst hys
        rfl
      | cons x xs ih =>
        intro ys hys
        simp only [List.mapM_cons, Bind.bind, Except.bind] at hys
        cases hx : evalArg env x with
        | error _ => simp [hx] at hys
        | ok _ =>
          simp only [hx] at hys
          cases hxs : xs.mapM (evalArg env) with
          | error _ => simp [hxs] at hys
          | ok vs =>
            simp [hxs, pure, Except.pure] at hys
            subst hys
            simp [ih vs hxs]
    simpa using hlen args.toList ys hlist

theorem evalLet_origin_call
    {s : MachineState} {names : Array Name} {decl : LCNF.LetDecl .impure}
    {rt : RuntimeState} {fn : Name} {values : Array Value}
    (covered : LetOrigin s.program names decl.value)
    (eval : evalLetValue s decl = .ok (rt, .invokeName fn values)) :
    NamedEntry s.program names fn values.size := by
  unfold evalLetValue at eval
  cases hval : decl.value with
  | proj _ _ _ h | const _ _ _ h => nomatch h
  | fap target args =>
    rw [hval] at covered
    simp only [hval, Bind.bind, Except.bind, pure, Except.pure] at eval
    cases evaluated : evalArgs s.env args with
    | error _ => simp [evaluated] at eval
    | ok vals =>
      rw [evaluated] at eval
      cases eval
      rw [evalArgs_size evaluated]
      exact covered
  | _ =>
    simp only [hval, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at eval
    repeat' split at eval
    all_goals cases eval

theorem evalLet_origin_pap
    {s : MachineState} {names : Array Name} {decl : LCNF.LetDecl .impure}
    {fn : Name} {args : Array (LCNF.Arg .impure)}
    {rt : RuntimeState} {action : LetAction}
    (hval : decl.value = .pap fn args)
    (covered : names.contains fn = true)
    (valid : ClosureHeap (ClosureOrigin s.program names) s.runtime.heap)
    (eval : evalLetValue s decl = .ok (rt, action)) :
    ClosureHeap (ClosureOrigin s.program names) rt.heap := by
  unfold evalLetValue at eval
  simp only [hval, Bind.bind, Except.bind] at eval
  cases h1 : evalArgs s.env args with
  | error _ => simp [h1] at eval
  | ok vs =>
    simp only [h1] at eval
    cases h2 : s.program.findDecl? fn with
    | none => simp [h2, throw, throwThe, MonadExceptOf.throw] at eval
    | some target =>
      simp only [h2] at eval
      by_cases hge : vs.size ≥ target.params.size
      · simp [hge, throw, throwThe, MonadExceptOf.throw] at eval
      · simp only [hge, ite_false, pure, Except.pure] at eval
        cases eval
        refine valid.alloc (.closure fn target.params.size vs) false ?_
        intro fn' arity fixed heq
        cases heq
        exact ⟨covered, target, h2, rfl, by omega⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
