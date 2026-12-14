import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Folding parameter bindings whose names are all distinct from `target.name`
leaves `lookup · target` unchanged. -/
private theorem lookup_foldl_bind_of_not_mem
    (pairs : List (LCNF.Param .impure × Value)) (acc : Env) (target : FVarId)
    (hNotMem : target.name ∉ pairs.map (fun pair => pair.fst.fvarId.name)) :
    lookup (pairs.foldl (fun env pair => bind env pair.fst.fvarId pair.snd) acc) target =
      lookup acc target := by
  induction pairs generalizing acc with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    obtain ⟨hNe, hTail⟩ := hNotMem
    simp only [List.foldl_cons]
    rw [ih (bind acc head.fst.fvarId head.snd) hTail]
    have hNe' : head.fst.fvarId.name ≠ target.name := Ne.symm hNe
    unfold Fir.LeanIR.Impure.bind
    simp [lookup, hNe']

/-- When the parameter names in `pairs` are duplicate-free, folding `bind`
over `pairs` maps the `i`-th parameter to the `i`-th value regardless of the
initial accumulator `acc`. -/
private theorem lookup_foldl_bind_of_getElem?
    (pairs : List (LCNF.Param .impure × Value)) (acc : Env)
    {i : Nat} {param : LCNF.Param .impure} {v : Value}
    (hNodup : (pairs.map (fun pair => pair.fst.fvarId.name)).Nodup)
    (hAt : pairs[i]? = some (param, v)) :
    lookup (pairs.foldl (fun env pair => bind env pair.fst.fvarId pair.snd) acc) param.fvarId =
      some v := by
  induction pairs generalizing acc i with
  | nil => simp at hAt
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    obtain ⟨hFresh, hTailNodup⟩ := hNodup
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt
      cases hAt
      simp only [List.foldl_cons]
      rw [lookup_foldl_bind_of_not_mem tail (bind acc param.fvarId v) param.fvarId hFresh]
      exact lookup_bind_self acc param.fvarId v
    | succ _ =>
      simp only [List.getElem?_cons_succ] at hAt
      simp only [List.foldl_cons]
      exact ih (bind acc head.fst.fvarId head.snd) hTailNodup hAt

/-- Successful `bindParams` forces the parameter and value arrays to have the
same size. -/
private theorem bindParams_size_eq
    {params : Array (LCNF.Param .impure)}
    {values : Array Value}
    {env : Env}
    (hBound : bindParams params values = .ok env) :
    params.size = values.size := by
  unfold bindParams at hBound
  split at hBound
  · next hEq => exact beq_iff_eq.mp hEq
  · contradiction

/-- Under `bindParams params values = .ok env` with duplicate-free parameter
names, looking up the `i`-th parameter in `env` yields the `i`-th bound value
for any in-bounds index `i`. -/
theorem parameter_value_at_index
    {params : Array (LCNF.Param .impure)}
    {values : Array Value}
    {env : Env}
    {i : Nat}
    {param : LCNF.Param .impure}
    {v : Value}
    (hBound : bindParams params values = .ok env)
    (hNodup : (params.toList.map (·.fvarId.name)).Nodup)
    (hParam : params[i]? = some param)
    (hVal : values[i]? = some v) :
    lookup env param.fvarId = some v := by
  have hSize : params.size = values.size := bindParams_size_eq hBound
  have hEnv :
      env = (params.toList.zip values.toList).foldl
        (fun env pair => bind env pair.fst.fvarId pair.snd) [] := by
    unfold bindParams at hBound
    have hBeq : (params.size == values.size) = true := beq_iff_eq.mpr hSize
    rw [ite_eq_left hBeq] at hBound
    exact (Except.ok.inj hBound).symm
  have hLenEq : params.toList.length = values.toList.length := by
    simpa using hSize
  have hMapEq :
      (params.toList.zip values.toList).map (fun pair => pair.fst.fvarId.name) =
        params.toList.map (·.fvarId.name) := by
    conv_rhs => rw [← List.map_fst_zip (l₁ := params.toList) (l₂ := values.toList) (Nat.le_of_eq hLenEq)]
    rw [List.map_map]
    rfl
  have hPairsNodup :
      ((params.toList.zip values.toList).map (fun pair => pair.fst.fvarId.name)).Nodup := by
    rw [hMapEq]
    exact hNodup
  have hParamLt : i < params.size := (getElem?_eq_some_iff.mp hParam).choose
  have hParamEq : params[i] = param := (getElem?_eq_some_iff.mp hParam).choose_spec
  have hValLt : i < values.size := (getElem?_eq_some_iff.mp hVal).choose
  have hValEq : values[i] = v := (getElem?_eq_some_iff.mp hVal).choose_spec
  have hZipLt : i < (params.toList.zip values.toList).length := by
    simp [hParamLt, hValLt]
  have hZipAt : (params.toList.zip values.toList)[i]? = some (param, v) := by
    rw [getElem?_pos (params.toList.zip values.toList) i hZipLt, List.getElem_zip]
    exact congrArg some (Prod.ext hParamEq hValEq)
  rw [hEnv]
  exact lookup_foldl_bind_of_getElem? (params.toList.zip values.toList) [] hPairsNodup hZipAt

/-- For a resolved saturated closure call with duplicate-free target parameter
names, every parameter slot in the capture prefix (`i < r.captures.size`)
resolves in `r.calleeEnv` to the `i`-th captured value. -/
theorem saturated_parameter_value_capture
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite context decl sourceEnv}
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    {i : Nat}
    {param : LCNF.Param .impure}
    (hNodup : (r.target.params.toList.map (·.fvarId.name)).Nodup)
    (hParam : r.target.params[i]? = some param)
    (hLt : i < r.captures.size) :
    lookup r.calleeEnv param.fvarId = some r.captures[i] := by
  have hVal : (r.captures ++ site.semanticArgs)[i]? = some r.captures[i] := by
    rw [Array.getElem?_append_left hLt, getElem?_pos r.captures i hLt]
  exact parameter_value_at_index r.parametersBound hNodup hParam hVal

/-- For a resolved saturated closure call with duplicate-free target parameter
names, every parameter slot beyond the capture prefix (`r.captures.size ≤ i`)
is in bounds for `site.semanticArgs` at `i - r.captures.size` and resolves in
`r.calleeEnv` to that ordinary semantic argument. -/
theorem saturated_parameter_value_arg
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite context decl sourceEnv}
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    {i : Nat}
    {param : LCNF.Param .impure}
    (hNodup : (r.target.params.toList.map (·.fvarId.name)).Nodup)
    (hParam : r.target.params[i]? = some param)
    (hGe : r.captures.size ≤ i) :
    ∃ (hArg : i - r.captures.size < site.semanticArgs.size),
      lookup r.calleeEnv param.fvarId = some site.semanticArgs[i - r.captures.size] := by
  have hSize : r.target.params.size = r.captures.size + site.semanticArgs.size := by
    simpa [Array.size_append] using bindParams_size_eq r.parametersBound
  have hLtParams : i < r.target.params.size := (getElem?_eq_some_iff.mp hParam).choose
  have hArg : i - r.captures.size < site.semanticArgs.size := by omega
  have hVal :
      (r.captures ++ site.semanticArgs)[i]? = some site.semanticArgs[i - r.captures.size] := by
    rw [Array.getElem?_append_right hGe, getElem?_pos site.semanticArgs (i - r.captures.size) hArg]
  exact ⟨hArg, parameter_value_at_index r.parametersBound hNodup hParam hVal⟩

/-- Unified lookup equation for any target parameter `r.target.params[i]? = some param`
of a resolved saturated closure call with duplicate-free parameter names:
slots below `r.captures.size` yield the captured value, and remaining slots
yield the ordinary semantic argument at `i - r.captures.size`. -/
theorem saturated_parameter_value_at_index
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite context decl sourceEnv}
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    {i : Nat}
    {param : LCNF.Param .impure}
    (hNodup : (r.target.params.toList.map (·.fvarId.name)).Nodup)
    (hParam : r.target.params[i]? = some param) :
    lookup r.calleeEnv param.fvarId =
      if i < r.captures.size then
        r.captures[i]?
      else
        site.semanticArgs[i - r.captures.size]? := by
  by_cases hLt : i < r.captures.size
  · rw [ite_eq_left hLt, getElem?_pos r.captures i hLt]
    exact saturated_parameter_value_capture r hNodup hParam hLt
  · have hGe : r.captures.size ≤ i := Nat.le_of_not_lt hLt
    obtain ⟨hArg, hLookup⟩ := saturated_parameter_value_arg r hNodup hParam hGe
    rw [ite_eq_right hLt, getElem?_pos site.semanticArgs (i - r.captures.size) hArg]
    exact hLookup

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
