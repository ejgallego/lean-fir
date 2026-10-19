import FirTalos.ConcreteRootedTerminal

/-!
Named statements for the existing final-impure-LCNF to Wasm contract.
These definitions package the current endpoint's premises and conclusion;
they do not construct compiler admission or change the production semantics.
-/
set_option autoImplicit false

namespace FirBlueprint.Contracts

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Correctness
open FirTalos.Concrete

/-- The current endpoint's parameter count and related entry frame, unchanged. -/
def LCNFEntryCondition
    {program : Fir.LeanIR.ImpureProgram} {context : Context}
    {code : Lean.Compiler.LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {targetModule : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    (spec : ConcreteSupportedExport program context code sourceModule
      sourceFunction targetModule hosts exportName)
    (externals : ExternalImpl) (facts : ReuseCapacityFacts) (remainingBytes : Nat)
    (sourceRuntime : RuntimeState) (sourceEnv : Env) (initial : Wasm.Store Host)
    (initialWitness : RefinementWitness) (parameters : List Wasm.Value) : Prop :=
  parameters.length = spec.targetFunction.numParams ∧
    ConcreteReuseCapacityCacheAbiFrame context sourceModule sourceFunction externals
      facts remainingBytes sourceRuntime sourceEnv initial
      (spec.targetFunction.toLocals parameters.reverse) initialWitness

/-- The existing successful-return property, for an explicit external contract.
All invocation data remain universally quantified. Compiler admission is an
obligation used to prove this property, not part of the entry condition. The
source starts at `sourceCodeState`, the selected code body with empty joins
and frames; a named `initialState` invocation needs its separate entry argument. -/
def P_success
    {program : Fir.LeanIR.ImpureProgram} {context : Context}
    {code : Lean.Compiler.LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {targetModule : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    (spec : ConcreteSupportedExport program context code sourceModule
      sourceFunction targetModule hosts exportName)
    (actualExternalSpec : ExternalSpec) (externals : ExternalImpl) : Prop :=
  externals.Implements actualExternalSpec →
    ConcreteStructuredCurrentStepFiniteRuntimeSafety program sourceModule
      targetModule hosts externals →
    ConcreteStructuredCurrentStepAddressSpaceSafety program sourceModule
      targetModule hosts externals →
    context.cachedDeclarations = Fir.Wasm.cachedDeclarationNames program →
    ∀ (facts : ReuseCapacityFacts) (remainingBytes : Nat)
      (sourceRuntime : RuntimeState) (sourceEnv : Env) (initial : Wasm.Store Host)
      (initialWitness : RefinementWitness) (parameters : List Wasm.Value),
      LCNFEntryCondition spec externals facts remainingBytes sourceRuntime sourceEnv
        initial initialWitness parameters →
      ∀ (observation : Observation) (value : Value),
        ExecEvaluates externals
          (sourceCodeState context sourceRuntime sourceEnv code) observation →
        observation.outcome = .returned value →
        ∃ resultRuntime,
          observation = ReturnedObservation resultRuntime value ∧
          ConcreteExportTerminatesWith hosts.env targetModule.wasmModule exportName
            initial parameters
            (RefinedReturnPost resultRuntime value spec.sourceResultKind [])

/-- Repackage the production consumer from explicit uniform compiler admission.
This constructs no admission or new compiler-preservation result. -/
theorem P_success_of_currentStepAdmission
    {program : Fir.LeanIR.ImpureProgram} {context : Context}
    {code : Lean.Compiler.LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {targetModule : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    (spec : ConcreteSupportedExport program context code sourceModule
      sourceFunction targetModule hosts exportName)
    (actualExternalSpec : ExternalSpec) (externals : ExternalImpl)
    (admission : ConcreteStructuredCompilerCurrentStepAdmission program
      sourceModule targetModule hosts externals) :
    P_success spec actualExternalSpec externals := by
  intro _externalContract _finiteRuntimeSafety addressSpaceSafety contextCaches
    facts remainingBytes sourceRuntime sourceEnv initial initialWitness parameters
    entry observation value evaluation success
  exact spec.terminatesWith_of_rootedExecEvaluates admission addressSpaceSafety
    contextCaches entry.1 entry.2 evaluation success

end FirBlueprint.Contracts
