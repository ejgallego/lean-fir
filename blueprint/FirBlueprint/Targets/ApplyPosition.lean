import FirBlueprint.Targets.ReturnProjectionCallee
import FirBlueprint.Targets.ReturnKindAt
import FirBlueprint.Targets.ReturnSlot

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {runtime : RuntimeState}
  {site : SaturatedClosureCallSite context decl env}

private theorem fvarId_eq_of_name_eq {a b : FVarId} (h : a.name = b.name) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem getElem?_append_eq_ite {α : Type} (xs ys : Array α) (i : Nat) :
    (xs ++ ys)[i]? = if i < xs.size then xs[i]? else ys[i - xs.size]? := by
  by_cases hLt : i < xs.size <;> simp [Array.getElem?_append, hLt]

private theorem target_parameterIdsUnique
    (r : SaturatedClosureCallResolution context runtime site)
    (supported : WasmSupported context.program) :
    declarationParameterIdsUnique r.target = true := by
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at supported
  obtain ⟨_, j, hj, hGet, _⟩ := Array.find?_eq_some_iff_getElem.mp r.targetFound
  have hDecl : supportedDecl context.program r.target = true := by
    rw [← hGet]
    exact Array.all_eq_true.mp supported.1.1 j hj
  simp only [supportedDecl, Bool.and_eq_true] at hDecl
  exact hDecl.2.1.1

/-- For a resolved saturated closure call whose target declaration is in a
`WasmSupported` program and whose body is a direct `.return id`, every lookup
`lookup r.calleeEnv id = some value` locates the exact parameter index `i` of
`id` in `r.target.params` and identifies `value` as the `i`-th entry of the
capture prefix or supplied semantic arguments. Parameter-ID uniqueness is
derived internally from `WasmSupported context.program`. -/
theorem projection_position
    (r : SaturatedClosureCallResolution context runtime site)
    (supported : WasmSupported context.program)
    {id : FVarId} {value : Value}
    (body : r.calleeCode = .return id)
    (read : lookup r.calleeEnv id = some value) :
    ∃ (i : Nat) (param : LCNF.Param .impure),
      r.target.params[i]? = some param ∧
      param.fvarId = id ∧
      (if i < r.captures.size then
        r.captures[i]?
      else
        site.semanticArgs[i - r.captures.size]?) = some value := by
  have declaration := r.bodyEq.trans (congrArg LCNF.DeclValue.code body)
  obtain ⟨_, _, added, found, _⟩ :=
    supported_return_parameter supported r.targetFound declaration r.targetResult
  rw [validated_semantic_parameters added r.parametersKnown] at found
  obtain ⟨i, param, atIndex, nameEq, _⟩ := findLocalKind?_semanticParameterLocalKinds_inv found
  have paramId : param.fvarId = id := fvarId_eq_of_name_eq nameEq
  have nd := declarationParameterNamesNodup (target_parameterIdsUnique r supported)
  have slot := saturated_parameter_value_at_index r nd atIndex
  rw [paramId, read] at slot
  exact ⟨i, param, atIndex, paramId, slot.symm⟩

/-- Converse for reads from the concatenated argument array
`r.captures ++ site.semanticArgs`: whenever `r.target.params[i]? = some param`
with `param.fvarId = id` in a `WasmSupported` program, reading `some value` at
index `i` of `r.captures ++ site.semanticArgs` yields
`lookup r.calleeEnv id = some value`. -/
theorem projection_lookup_of_concat
    (r : SaturatedClosureCallResolution context runtime site)
    (supported : WasmSupported context.program)
    {i : Nat} {param : LCNF.Param .impure} {id : FVarId} {value : Value}
    (atIndex : r.target.params[i]? = some param)
    (paramId : param.fvarId = id)
    (read : (r.captures ++ site.semanticArgs)[i]? = some value) :
    lookup r.calleeEnv id = some value := by
  have nd := declarationParameterNamesNodup (target_parameterIdsUnique r supported)
  rw [← paramId]
  exact parameter_value_at_index r.parametersBound nd atIndex read

/-- Biconditional characterization of `lookup r.calleeEnv id = some value` for
a projection callee in terms of positional reads from the concatenated array
`r.captures ++ site.semanticArgs`. -/
theorem projection_position_concat_iff
    (r : SaturatedClosureCallResolution context runtime site)
    (supported : WasmSupported context.program)
    {id : FVarId} {value : Value}
    (body : r.calleeCode = .return id) :
    lookup r.calleeEnv id = some value ↔
      ∃ (i : Nat) (param : LCNF.Param .impure),
        r.target.params[i]? = some param ∧
        param.fvarId = id ∧
        (r.captures ++ site.semanticArgs)[i]? = some value := by
  constructor
  · intro read
    obtain ⟨i, param, atIndex, paramId, slot⟩ := projection_position r supported body read
    exact ⟨i, param, atIndex, paramId, by rwa [getElem?_append_eq_ite]⟩
  · rintro ⟨i, param, atIndex, paramId, read⟩
    exact projection_lookup_of_concat r supported atIndex paramId read

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
