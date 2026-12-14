import FirBlueprint.Targets.CompiledPapRcProjectionReturn

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem lookup_some_bind_self (env : Env) {x y : FVarId} (v : Value)
    (hName : y.name = x.name) :
    lookup (bind env x v) y = some v := by
  have hEq : x.name = y.name := hName.symm
  change lookup ((x, v) :: env) y = some v
  simp [lookup, hEq]

private theorem lookup_some_bind (env : Env) (x : FVarId) (v : Value) {y : FVarId}
    (hSome : ∃ w, lookup env y = some w) :
    ∃ w', lookup (bind env x v) y = some w' := by
  by_cases hEq : x.name = y.name
  · exact ⟨v, lookup_some_bind_self env v hEq.symm⟩
  · obtain ⟨w, hw⟩ := hSome
    refine ⟨w, ?_⟩
    change lookup ((x, v) :: env) y = some w
    simp [lookup, hEq, hw]

private theorem lookup_some_foldl_bind
    (pairs : List (LCNF.Param .impure × Value)) (acc : Env) {y : FVarId}
    (hInit : ∃ w, lookup acc y = some w) :
    ∃ w', lookup (pairs.foldl (fun env pair => bind env pair.fst.fvarId pair.snd) acc) y =
      some w' := by
  induction pairs generalizing acc with
  | nil => exact hInit
  | cons pair rest ih =>
      simp only [List.foldl_cons]
      exact ih (bind acc pair.fst.fvarId pair.snd)
        (lookup_some_bind acc pair.fst.fvarId pair.snd hInit)

private theorem lookup_some_foldl_bind_of_mem
    (pairs : List (LCNF.Param .impure × Value)) (acc : Env) {y : FVarId}
    {pair : LCNF.Param .impure × Value}
    (hMem : pair ∈ pairs) (hName : pair.fst.fvarId.name = y.name) :
    ∃ w, lookup (pairs.foldl (fun env pair => bind env pair.fst.fvarId pair.snd) acc) y =
      some w := by
  induction pairs generalizing acc with
  | nil => cases hMem
  | cons head tail ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact lookup_some_foldl_bind tail (bind acc pair.fst.fvarId pair.snd)
          ⟨pair.snd, lookup_some_bind_self acc pair.snd hName.symm⟩
      · exact ih (bind acc head.fst.fvarId head.snd) hTail

private theorem bindParams_size_eq'
    {params : Array (LCNF.Param .impure)} {actuals : Array Value} {env : Env}
    (bound : bindParams params actuals = .ok env) :
    params.size = actuals.size := by
  unfold bindParams at bound
  split at bound
  · next hEq => exact beq_iff_eq.mp hEq
  · cases bound

/-- In an environment produced by `bindParams params actuals`, any variable
whose name matches some parameter in `params` resolves to a value (without
requiring duplicate-free parameter names or value assumptions). -/
theorem lookup_some_of_bindParams
    {params : Array (LCNF.Param .impure)} {actuals : Array Value}
    {env : Env} {x : FVarId}
    (bound : bindParams params actuals = .ok env)
    (inParams : ∃ p ∈ params.toList, p.fvarId.name = x.name) :
    ∃ v, lookup env x = some v := by
  have hSize : params.size = actuals.size := bindParams_size_eq' bound
  have hEnv :
      env = (params.toList.zip actuals.toList).foldl
        (fun env pair => bind env pair.fst.fvarId pair.snd) [] := by
    unfold bindParams at bound
    have hBeq : (params.size == actuals.size) = true := beq_iff_eq.mpr hSize
    rw [ite_eq_left hBeq] at bound
    exact (Except.ok.inj bound).symm
  obtain ⟨p, hpMem, hpName⟩ := inParams
  have hLenLe : params.toList.length ≤ actuals.toList.length := by
    simpa using Nat.le_of_eq hSize
  have hpMap : p ∈ (params.toList.zip actuals.toList).map Prod.fst := by
    rw [List.map_fst_zip hLenLe]
    exact hpMem
  obtain ⟨pair, hPairMem, hPairFst⟩ := List.mem_map.mp hpMap
  rw [hEnv]
  exact lookup_some_foldl_bind_of_mem (params.toList.zip actuals.toList) [] hPairMem
    (hPairFst.symm ▸ hpName)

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
  rcases inScope y hy with hEq | hParam
  · exact ⟨v, lookup_some_bind_self env v hEq⟩
  · exact lookup_some_bind env x v (lookup_some_of_bindParams bound hParam)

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
