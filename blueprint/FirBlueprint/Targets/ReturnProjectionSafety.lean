import FirBlueprint.Targets.DispatchSaturated

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

variable {context : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure}
  {env : Env} {runtime consumed : RuntimeState}
  {site : SaturatedClosureCallSite context decl env}
  {sm : Fir.Wasm.Module} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- The compiler's weaker compatibility test inside the callee is
sufficient if the caller accepts the full object family. For a more
specific result, a known precise return kind also suffices. -/
theorem projection_result_refines
    {actual result expected : AbiKind}
    (inside : actual.leanCompatible result = true)
    (outside : result.refines expected = true)
    (safe : actual.refines result = true ∨
      (expected.isObjectLike = true → expected = .tobject)) :
    actual.refines expected = true := by
  rcases safe with precise | broad
  · exact AbiKind.refines_trans precise outside
  by_cases precise : actual.refines result = true
  · exact AbiKind.refines_trans precise outside
  obtain ⟨obj, middle, _, _⟩ :=
    (abiKind_leanCompatible_and_not_refines_iff actual result).mp
      ⟨inside, Bool.eq_false_iff.mpr precise⟩
  have expectedObj : expected.isObjectLike = true := by
    simp only [AbiKind.refines, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true] at outside
    rcases outside with rfl | ⟨rfl, _⟩
    · exact middle
    · rfl
  rw [broad expectedObj]
  cases actual <;> first | rfl | contradiction

/-- A return use is safe when the parameter kind weakens to the
callee result, when the caller accepts the full object family, or
when this parameter value itself has the required representation. -/
def ProjectionSafe (r : SaturatedClosureCallResolution context runtime site)
    (id : FVarId) : Prop :=
  ∀ kind, findLocalKind? (semanticParameterLocalKinds r.target.params.toList
      r.parameterKinds.toList) id = some kind →
    kind.refines r.targetResultKind = true ∨
    (site.resultKind.isObjectLike = true → site.resultKind = .tobject) ∨
    SemanticBindingAtAbi r.calleeEnv id site.resultKind

theorem projection_value_at_result
    (r : SaturatedClosureCallResolution context runtime site)
    {id : FVarId} {kind : AbiKind}
    (safe : ProjectionSafe r id)
    (found : findLocalKind? (semanticParameterLocalKinds r.target.params.toList
      r.parameterKinds.toList) id = some kind)
    (compatible : kind.leanCompatible r.targetResultKind = true)
    (typed : SemanticEnvAtLocalKinds (semanticParameterLocalKinds r.target.params.toList
      r.parameterKinds.toList) r.calleeEnv) :
    SemanticBindingAtAbi r.calleeEnv id site.resultKind := by
  rcases safe kind found with precise | broad | exactValue
  · exact SemanticBindingAtAbi.ofRefines (typed.binding found)
      (projection_result_refines compatible r.targetResultRefines (.inl precise))
  · exact SemanticBindingAtAbi.ofRefines (typed.binding found)
      (projection_result_refines compatible r.targetResultRefines (.inr broad))
  · exact exactValue

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
