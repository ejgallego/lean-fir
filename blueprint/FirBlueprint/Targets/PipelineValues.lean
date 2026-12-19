import FirBlueprint.Targets.NamedAlias
import FirBlueprint.Targets.CompiledPapRcProjectionReturn

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- In an environment produced by `bindParams params actuals`, any variable
whose name matches some parameter in `params` resolves to a value (without
requiring duplicate-free parameter names or value assumptions). -/
theorem lookup_some_of_bindParams
    {params : Array (LCNF.Param .impure)} {actuals : Array Value}
    {env : Env} {x : FVarId}
    (bound : bindParams params actuals = .ok env)
    (inParams : ∃ p ∈ params.toList, p.fvarId.name = x.name) :
    ∃ v, lookup env x = some v := by
  exact (lookup_bindParams_iff bound).mpr inParams

private theorem list_mapM_evalArg_ok
    {env : Env} {args : List (LCNF.Arg .impure)}
    (resolvable : ∀ y, .fvar y ∈ args → ∃ v, lookup env y = some v) :
    ∃ values, args.mapM (evalArg env) = .ok values := by
  induction args with
  | nil => exact ⟨[], rfl⟩
  | cons arg rest ih =>
      have hHead : ∃ v, evalArg env arg = .ok v := by
        cases arg with
        | erased => exact ⟨.erased, rfl⟩
        | fvar y =>
            obtain ⟨v, hv⟩ := resolvable y (List.mem_cons_self ..)
            exact ⟨v, by simp [evalArg, hv]⟩
        | type _ h => nomatch h
      obtain ⟨v, hv⟩ := hHead
      obtain ⟨vs, hvs⟩ := ih fun y hy => resolvable y (List.mem_cons_of_mem _ hy)
      refine ⟨v :: vs, ?_⟩
      simp [List.mapM_cons, hv, hvs, Bind.bind, Except.bind, pure, Except.pure]

/-- `evalArgs` succeeds whenever every `.fvar` in `args` resolves in `env`
(`.erased` arguments are always permitted). -/
theorem evalArgs_ok_of_lookup
    {env : Env} {args : Array (LCNF.Arg .impure)}
    (resolvable : ∀ y, .fvar y ∈ args.toList → ∃ v, lookup env y = some v) :
    ∃ values, evalArgs env args = .ok values := by
  obtain ⟨vals, hMap⟩ := list_mapM_evalArg_ok resolvable
  refine ⟨vals.toArray, ?_⟩
  unfold evalArgs
  rw [Array.mapM_eq_mapM_toList, hMap]
  rfl

/-- `evalArgs` succeeds on entry operands from `bindParams params actuals = .ok env`
whenever each `.fvar` name belongs to some parameter in `params` (allowing `.erased`). -/
theorem evalArgs_ok_of_bindParams
    {params : Array (LCNF.Param .impure)} {actuals : Array Value}
    {env : Env} {args : Array (LCNF.Arg .impure)}
    (bound : bindParams params actuals = .ok env)
    (inParams : ∀ y, .fvar y ∈ args.toList →
      ∃ p ∈ params.toList, p.fvarId.name = y.name) :
    ∃ values, evalArgs env args = .ok values :=
  evalArgs_ok_of_lookup fun y hy => lookup_some_of_bindParams bound (inParams y hy)

/-- After extending a parameter-bound environment with `bind env x v`, `evalArgs`
succeeds on any arguments whose `.fvar` names refer to `x` and/or entry parameters
(allowing `.erased`). -/
theorem evalArgs_ok_bind_of_bindParams
    {params : Array (LCNF.Param .impure)} {actuals : Array Value}
    {env : Env} {args : Array (LCNF.Arg .impure)}
    (bound : bindParams params actuals = .ok env)
    (x : FVarId) (v : Value)
    (inScope : ∀ y, .fvar y ∈ args.toList →
      y.name = x.name ∨ ∃ p ∈ params.toList, p.fvarId.name = y.name) :
    ∃ values, evalArgs (bind env x v) args = .ok values := by
  apply evalArgs_ok_of_lookup
  intro y hy
  rw [lookup_bind_iff, lookup_bindParams_iff bound, eq_comm (a := x.name)]
  exact inScope y hy

/-- Both fixed PAP arguments (referencing entry parameters) and supplied call
arguments after `bind env papId (.object (.heap 0))` (referencing the fresh PAP
and/or entry parameters, plus `.erased`) evaluate successfully. -/
theorem evalArgs_ok_pap_operands
    {params : Array (LCNF.Param .impure)} {actuals : Array Value}
    {env : Env} {papId : FVarId}
    {fixed args : Array (LCNF.Arg .impure)}
    (bound : bindParams params actuals = .ok env)
    (fixedInParams : ∀ y, .fvar y ∈ fixed.toList →
      ∃ p ∈ params.toList, p.fvarId.name = y.name)
    (argsInScope : ∀ y, .fvar y ∈ args.toList →
      y.name = papId.name ∨ ∃ p ∈ params.toList, p.fvarId.name = y.name) :
    ∃ captures values,
      evalArgs env fixed = .ok captures ∧
      evalArgs (bind env papId (.object (.heap 0))) args = .ok values := by
  obtain ⟨captures, hFixed⟩ := evalArgs_ok_of_bindParams bound fixedInParams
  obtain ⟨values, hArgs⟩ :=
    evalArgs_ok_bind_of_bindParams bound papId (.object (.heap 0)) argsInScope
  exact ⟨captures, values, hFixed, hArgs⟩


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
