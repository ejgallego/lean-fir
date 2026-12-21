import Fir.LeanIR.Runtime
import Batteries.Data.List.Lemmas

open Lean Lean.Compiler Fir.LeanIR.Impure

namespace FirBlueprint.Targets

/-- Project a related row by membership in its value list. -/
theorem forall₂_mem_right {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hy with rfl | hTail
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hR⟩ := ih hTail
      exact ⟨x, List.mem_cons_of_mem _ hx, hR⟩

/-- A successful source evaluation pairs every operand with its own value,
in order, including erased slots and repeated variables. -/
theorem evaluatedArguments {env : Env} {args : Array (LCNF.Arg .impure)} {vs : Array Value}
    (read : evalArgs env args = .ok vs) :
    List.Forall₂ (fun a v => evalArg env a = .ok v) args.toList vs.toList := by
  apply List.mapM_eq_ok_iff_forall₂.mp
  unfold evalArgs at read
  rw [Array.mapM_eq_mapM_toList] at read
  cases h : args.toList.mapM (evalArg env) with
  | error _ => simp [h, Functor.map, Except.map] at read
  | ok vals =>
    have eq : vals.toArray = vs := by simpa [h, Functor.map, Except.map] using read
    simp [← eq]

namespace UnifiedFragment.ReuseClosureExtension

/-- Every argument in a successfully evaluated argument array succeeds under
`evalArg`: `.erased` arguments yield `.erased` and each `.fvar y` resolves in
`env`. -/
theorem evalArg_mem_of_evalArgs_ok
    {env : Env} {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (evaluated : evalArgs env args = .ok values)
    {arg : LCNF.Arg .impure} (mem : arg ∈ args.toList) :
    ∃ val, evalArg env arg = .ok val := by
  exact List.exists_mapM_eq_ok_iff.mp
    ⟨_, List.mapM_eq_ok_iff_forall₂.mpr (evaluatedArguments evaluated)⟩ arg mem

end UnifiedFragment.ReuseClosureExtension

end FirBlueprint.Targets
