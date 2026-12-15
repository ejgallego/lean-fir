import FirTalos.ConcreteRootedTerminal
import FirBlueprint.Contracts.SuccessfulExport

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Exact-root export termination preserving the actual terminal source runtime
and an arbitrary caller operand stack tail. Production rooted entry natively
supports any caller tail because `StructuredWasmState.functionEntry` slices the
exact parameter prefix `parameters` from `parameters ++ tail`. -/
theorem terminatesWith_of_rootedExecSteps_tail
    {program : Fir.LeanIR.ImpureProgram} {context : Fir.Wasm.Context}
    {code : LCNF.Code .impure} {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function} {targetModule : FirTalos.AdaptedModule}
    {hosts : ResolvedHosts} {exportName : String}
    (spec : ConcreteSupportedExport program context code sourceModule
      sourceFunction targetModule hosts exportName)
    {externals : ExternalImpl}
    (admission : ConcreteStructuredCompilerCurrentStepAdmission program
      sourceModule targetModule hosts externals)
    (addressSpaceSafety : ConcreteStructuredCurrentStepAddressSpaceSafety program
      sourceModule targetModule hosts externals)
    (contextCaches : context.cachedDeclarations = cachedDeclarationNames program)
    {facts : ReuseCapacityFacts} {remainingBytes : Nat}
    {runtime : RuntimeState} {env : Env}
    {initial : Wasm.Store Host} {initialWitness : RefinementWitness}
    {parameters tail : List Wasm.Value}
    (entry : LCNFEntryCondition spec externals facts remainingBytes
      runtime env initial initialWitness parameters)
    {n : Nat} {last : MachineState} {obs : Observation} {value : Value}
    (steps : ExecSteps externals n
      (sourceCodeState context runtime env code) last)
    (done : executeStep externals last = .done obs)
    (returned : obs.outcome = .returned value) :
    ConcreteExportTerminatesWith hosts.env targetModule.wasmModule exportName
      initial (parameters ++ tail)
      (RefinedReturnPost last.runtime value spec.sourceResultKind tail) := by
  have initialRelated : ConcreteStructuredRootedPreciseCodeGlobalOutcomeAt program
      sourceModule targetModule hosts externals spec.sourceResultKind initialWitness
      (sourceCodeState context runtime env code)
      (StructuredWasmState.functionEntry spec.targetFunction initial
        (parameters ++ tail)) := by
    simpa only [StructuredWasmState.functionEntry, concreteStructuredFunctionEntry,
      ← entry.1, List.take_left] using
      spec.rootedPreciseCodeGlobalRoot contextCaches entry.2
  exact ⟨spec.targetFunctionIndex, spec.exported,
    spec.toConcreteSupportedFunction.terminatesWith_of_rootedExecSteps
      admission addressSpaceSafety entry.1 initialRelated steps done returned⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
