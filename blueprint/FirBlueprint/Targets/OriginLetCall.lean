import FirBlueprint.Targets.EvaluatedArguments
import FirBlueprint.Targets.ClosureControlOrigin

open Lean Lean.Compiler Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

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
      have size : values.size = args.size := by
        rw [← Array.length_toList, ← Array.length_toList]
        have row := evaluatedArguments evaluated
        generalize args.toList = xs, values.toList = vs at row ⊢
        induction row <;> simp_all only [List.length_nil, List.length_cons]
      rw [size]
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
