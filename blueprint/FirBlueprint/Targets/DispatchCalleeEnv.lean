import FirTalos.ConcreteReuseCapacityCacheCorrectness
import FirTalos.ConcreteFinalLcnfTyping

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Erase physical lanes and refinement witnesses from a related argument row to
obtain source-semantic typing at the same ABI kinds. This covers every ABI kind
uniformly, including `.erased`, because `PhysicalValueRel` at `.erased` already
witnesses the semantic `.erased` value. -/
theorem semanticValuesAtAbi_of_constructorArgumentsRelated
    {witness : RefinementWitness}
    {kinds : List AbiKind}
    {physicals : List Wasm.Value}
    {semanticValues : List Value}
    (related :
      ConstructorArgumentsRelated witness kinds physicals semanticValues) :
    SemanticValuesAtAbi kinds semanticValues := by
  induction related with
  | nil => exact .nil
  | cons head _ ih => exact .cons head.semanticValueAtAbi ih

/-- A related physical argument row for a resolved saturated closure call
establishes the callee's canonical parameter-typing environment and fixes the
physical operand count to the callee's parameter arity. -/
theorem saturated_arguments_env
    {context : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {sourceEnv : Env}
    {sourceRuntime : RuntimeState}
    {site : SaturatedClosureCallSite context decl sourceEnv}
    {witness : RefinementWitness}
    {physicalArgs : List Wasm.Value}
    (r : SaturatedClosureCallResolution context sourceRuntime site)
    (related :
      ConstructorArgumentsRelated witness r.parameterKinds.toList
        physicalArgs (r.captures ++ site.semanticArgs).toList) :
    SemanticEnvAtLocalKinds
        (semanticParameterLocalKinds r.target.params.toList r.parameterKinds.toList)
        r.calleeEnv ∧
      physicalArgs.length = r.parameterKinds.size := by
  have typedValues :
      SemanticValuesAtAbi r.parameterKinds.toList
        (r.captures ++ site.semanticArgs).toList :=
    semanticValuesAtAbi_of_constructorArgumentsRelated related
  have sizes : r.target.params.size = r.parameterKinds.toList.length := by
    simpa using r.parameterKinds_size.symm
  refine ⟨typedValues.semanticEnv_of_bindParams sizes r.parametersBound, ?_⟩
  simpa using related.physicalLength

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
