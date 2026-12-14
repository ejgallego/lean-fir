import FirBlueprint.Targets.ApplyEntryLayout
import FirBlueprint.Targets.UnifiedFragmentFunctions
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- The entry locals, lengths and target arity follow from related
arguments when the selected target is at the adapted function index. -/
theorem supportedExport_entry
    {program : Fir.LeanIR.ImpureProgram}
    {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure}
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {module : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {label : String}
    {kinds : Array AbiKind}
    {actuals : Array Value}
    {env : Env}
    {inputs : List Wasm.Value}
    (spec : ConcreteSupportedExport program context code sm sf module hosts label)
    (indexEq : spec.targetFunctionIndex = sm.imports.size + spec.sourceFunctionIndex)
    (known : declarationParameterKinds? program spec.sourceDeclaration = some kinds)
    (bound : bindParams spec.sourceDeclaration.params actuals = .ok env)
    (argsRel : ConstructorArgumentsRelated
      (initialWitness sm.closureDispatch sm.closureDescriptors)
      kinds.toList inputs.reverse actuals.toList) :
    EnvLocalsRelated (initialWitness sm.closureDispatch sm.closureDescriptors)
        (functionBindings sf) env (spec.targetFunction.toLocals inputs.reverse) ∧
      (functionBindings sf).length =
        (spec.targetFunction.toLocals inputs.reverse).params.length +
        (spec.targetFunction.toLocals inputs.reverse).locals.length ∧
      inputs.length = spec.targetFunction.numParams := by
  obtain ⟨lower⟩ := spec.toConcreteSupportedFunction.loweredInternalDeclaration
  obtain ⟨row⟩ :=
    ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipelineAtLoweredSingleResult
      (caller := lower.context) rfl rfl spec.programNamesUnique spec.lowered spec.adapted
      spec.sourceDeclarationFound lower (lower.singleResult_of_effectiveResult spec.sourceResultSelected)
  have sameFn : row.targetFunction = spec.targetFunction :=
    Except.ok.inj (row.functionAdapted.symm.trans
      (supportedFunction_functionAdapted spec.toConcreteSupportedFunction indexEq))
  obtain ⟨frame, arity⟩ := generatedEntryFrame row known bound argsRel
  rw [sameFn] at frame arity
  exact ⟨frame.related, frame.slots.symm, by simpa using arity.symm⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
