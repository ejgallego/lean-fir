import FirBlueprint.Targets.NamedAlias
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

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
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hParam
  obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp hVal
  exact NamedEntry.lookup_bindParams_getElem (NamedEntry.distinct_parameter_ids hNodup)
    hBound i hi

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
    simpa [Array.size_append] using (NamedEntry.bindParams_size_eq r.parametersBound).symm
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
