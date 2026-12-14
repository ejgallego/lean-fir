import FirBlueprint.Targets.CompiledPapRcReturn

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem lookup_eq_of_name_eq (env : Env) {x y : FVarId} (h : x.name = y.name) :
    lookup env x = lookup env y := by
  cases x
  cases y
  cases h
  rfl

private theorem lookup_bind_of_ne_name (env : Env) {x y : FVarId} (v : Value)
    (hne : y.name ≠ x.name) :
    lookup (bind env x v) y = lookup env y := by
  have hne' : x.name ≠ y.name := Ne.symm hne
  change lookup ((x, v) :: env) y = lookup env y
  simp [lookup, hne']

/-- Binding `x` leaves `evalArg` unchanged on `.erased` arguments and on any
`.fvar y` whose name differs from `x.name`. -/
theorem evalArg_bind_unchanged (env : Env) (x : FVarId) (v : Value)
    (arg : LCNF.Arg .impure)
    (fresh : ∀ y, arg = .fvar y → y.name ≠ x.name) :
    evalArg (bind env x v) arg = evalArg env arg := by
  cases arg with
  | erased => rfl
  | fvar y =>
      have hne : y.name ≠ x.name := fresh y rfl
      simp [evalArg, lookup_bind_of_ne_name env v hne]
  | type _ h => nomatch h

private theorem list_mapM_evalArg_bind_unchanged (env : Env) (x : FVarId) (v : Value)
    (args : List (LCNF.Arg .impure))
    (fresh : ∀ y, .fvar y ∈ args → y.name ≠ x.name) :
    args.mapM (evalArg (bind env x v)) = args.mapM (evalArg env) := by
  induction args with
  | nil => rfl
  | cons arg rest ih =>
      simp only [List.mapM_cons]
      have hHead : evalArg (bind env x v) arg = evalArg env arg := by
        apply evalArg_bind_unchanged
        intro y hy
        subst hy
        exact fresh y (List.mem_cons_self ..)
      have hTail : rest.mapM (evalArg (bind env x v)) = rest.mapM (evalArg env) :=
        ih fun y hy => fresh y (List.mem_cons_of_mem _ hy)
      rw [hHead, hTail]

/-- If every `.fvar` in `args` has name distinct from `x.name` (`.erased`
arguments are unconstrained), extending `env` with `(x, v)` leaves `evalArgs`
unchanged. -/
theorem evalArgs_bind_unchanged (env : Env) (x : FVarId) (v : Value)
    (args : Array (LCNF.Arg .impure))
    (fresh : ∀ y, .fvar y ∈ args.toList → y.name ≠ x.name) :
    evalArgs (bind env x v) args = evalArgs env args := by
  unfold evalArgs
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]
  rw [list_mapM_evalArg_bind_unchanged env x v args.toList fresh]

private theorem list_mapM_evalArg_mem_ok
    {env : Env} {args : List (LCNF.Arg .impure)} {values : List Value}
    (evaluated : args.mapM (evalArg env) = .ok values)
    {arg : LCNF.Arg .impure} (mem : arg ∈ args) :
    ∃ val, evalArg env arg = .ok val := by
  induction args generalizing values with
  | nil => cases mem
  | cons head rest ih =>
      rw [List.mapM_cons] at evaluated
      cases hHead : evalArg env head with
      | error _ => simp [hHead, Bind.bind, Except.bind] at evaluated
      | ok headVal =>
          cases hTail : rest.mapM (evalArg env) with
          | error _ => simp [hHead, hTail, Bind.bind, Except.bind] at evaluated
          | ok _ =>
              rcases List.mem_cons.mp mem with rfl | later
              · exact ⟨headVal, hHead⟩
              · exact ih hTail later

/-- Every argument in a successfully evaluated argument array succeeds under
`evalArg`: `.erased` arguments yield `.erased` and each `.fvar y` resolves in
`env`. -/
theorem evalArg_mem_of_evalArgs_ok
    {env : Env} {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (evaluated : evalArgs env args = .ok values)
    {arg : LCNF.Arg .impure} (mem : arg ∈ args.toList) :
    ∃ val, evalArg env arg = .ok val := by
  unfold evalArgs at evaluated
  rw [Array.mapM_eq_mapM_toList] at evaluated
  cases mapped : args.toList.mapM (evalArg env) with
  | error _ => simp [mapped] at evaluated
  | ok _ => exact list_mapM_evalArg_mem_ok mapped mem

/-- Automatic freshness: if `evalArgs env args = .ok values` and `x` is unbound
in `env`, then every `.fvar y` in `args` has `y.name ≠ x.name`. Erased arguments
in `args` require no lookup in `env` and vacuously satisfy the condition. -/
theorem evalArgs_fvar_fresh_of_lookup_none
    {env : Env} {x : FVarId}
    {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (evaluated : evalArgs env args = .ok values)
    (unbound : lookup env x = none) :
    ∀ y, .fvar y ∈ args.toList → y.name ≠ x.name := by
  intro y mem nameEq
  obtain ⟨val, hArg⟩ := evalArg_mem_of_evalArgs_ok evaluated mem
  have hLookup : lookup env y = none := (lookup_eq_of_name_eq env nameEq).trans unbound
  simp [evalArg, hLookup] at hArg

/-- If `args` (which may freely mix `.fvar` and `.erased` arguments) evaluates
to `values` in `env` and `x` is unbound in `env`, then binding `x` to any value
`v` preserves the exact evaluation result `.ok values`. -/
theorem evalArgs_bind_of_lookup_none
    {env : Env} {x : FVarId} (v : Value)
    {args : Array (LCNF.Arg .impure)} {values : Array Value}
    (evaluated : evalArgs env args = .ok values)
    (unbound : lookup env x = none) :
    evalArgs (bind env x v) args = .ok values := by
  rw [evalArgs_bind_unchanged env x v args
    (evalArgs_fvar_fresh_of_lookup_none evaluated unbound)]
  exact evaluated

private theorem lookup_foldl_bind_none
    (pairs : List (LCNF.Param .impure × Value)) (env : Env) (x : FVarId)
    (initNone : lookup env x = none)
    (fresh : ∀ pair ∈ pairs, pair.fst.fvarId.name ≠ x.name) :
    lookup (pairs.foldl (fun env pair => bind env pair.fst.fvarId pair.snd) env) x = none := by
  induction pairs generalizing env with
  | nil => exact initNone
  | cons pair rest ih =>
      simp only [List.foldl]
      apply ih
      · have hne : pair.fst.fvarId.name ≠ x.name := fresh pair (List.mem_cons_self ..)
        rw [lookup_bind_of_ne_name env pair.snd (Ne.symm hne)]
        exact initNone
      · intro q hq
        exact fresh q (List.mem_cons_of_mem _ hq)

/-- In an environment constructed by `bindParams params actuals`, any variable
whose name is disjoint from `params` is unbound. -/
theorem lookup_none_of_bindParams
    {params : Array (LCNF.Param .impure)} {actuals : Array Value}
    {env : Env} {x : FVarId}
    (bound : bindParams params actuals = .ok env)
    (notParam : ∀ p ∈ params.toList, p.fvarId.name ≠ x.name) :
    lookup env x = none := by
  unfold bindParams at bound
  split at bound
  · cases Except.ok.inj bound
    apply lookup_foldl_bind_none _ [] x rfl
    intro pair hPair
    exact notParam pair.fst (List.of_mem_zip hPair).1
  · cases bound

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
