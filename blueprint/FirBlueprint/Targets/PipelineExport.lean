import FirTalos.ConcreteSupportedPipeline

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos.Concrete FirTalos.Correctness
open FirTalos (AdaptedModule adapt)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Production pipeline export constructor retaining the exact unfiltered
declaration-local context (`closureCandidates? = none`) and the canonical
adapter function-index offset (`sourceModule.imports.size + spec.sourceFunctionIndex`). -/
theorem canonical_projection_export
    {program : Fir.LeanIR.ImpureProgram}
    {sourceModule : Fir.Wasm.Module}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {declaration : LCNF.Decl .impure}
    {code : LCNF.Code .impure}
    {resultKind : AbiKind}
    (closureFlow : Fir.Wasm.closureFlowSafeProgram program = true)
    (lowered : Fir.Wasm.lowerSupported program = .ok sourceModule)
    (adapted : adapt sourceModule = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    (found : program.findDecl? declaration.name = some declaration)
    (body : declaration.value = .code code)
    (classified :
      Fir.Wasm.abiKind? declaration.type = .ok (some resultKind)) :
    ∃ context sourceFunction,
      ∃ spec : ConcreteSupportedExport program context code sourceModule
          sourceFunction target hosts declaration.name.toString,
      context.cachedDeclarations = Fir.Wasm.cachedDeclarationNames program ∧
        spec.sourceDeclaration = declaration ∧
        context.closureCandidates? = none ∧
        spec.targetFunctionIndex = sourceModule.imports.size + spec.sourceFunctionIndex := by
  have namesUnique := namesUnique_of_supportedPipeline lowered adapted
  have ordinaryLowering : Fir.Wasm.lower program = .ok sourceModule :=
    LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  obtain ⟨_, sourceFunction, _, ⟨loweredRow⟩⟩ :=
    LoweredInternalDeclaration.exists_of_lower ordinaryLowering found body
  let caller : Fir.Wasm.Context := {
    program
    localKinds := []
    cachedDeclarations := Fir.Wasm.cachedDeclarationNames program }
  obtain ⟨row⟩ :=
    ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipelineAtLoweredSingleResult
      (caller := caller) rfl rfl namesUnique lowered adapted found loweredRow
      (loweredRow.singleResult_of_abiKind classified)
  let spec : ConcreteSupportedExport program loweredRow.context code sourceModule
      sourceFunction target hosts declaration.name.toString := {
    row with
    programSupported :=
      (wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mpr closureFlow
    programNamesUnique := namesUnique
    lowered
    sourceDeclaration := declaration
    sourceDeclarationFound := row.declarationFound
    sourceDeclarationBody := row.declarationBody
    adapted
    hostsResolved := resolved
    hostsAligned := resolveHosts_aligned_of_adapt adapted resolved
    runtimeCallsAligned := concreteRuntimeCallsAligned_ofPipeline adapted resolved
    externalCallsAligned :=
      concreteExternalCallsAligned_ofPipeline namesUnique lowered adapted resolved
    exported := row.canonicalExport namesUnique lowered adapted }
  exact ⟨loweredRow.context, sourceFunction, spec, row.contextCaches, rfl, rfl,
    row.targetFunctionIndex_eq⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
