import FirTalos.ConcreteSupportedPipeline

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos.Concrete FirTalos.Correctness
open FirTalos (AdaptedModule adapt)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Ordinary lowering and adaptation identify the declaration, unfiltered
context and exported index before host resolution or any flow check.
The row carries the parameter bindings and the effective result kind. -/
theorem canonical_generated_row
    {program : Fir.LeanIR.ImpureProgram}
    {sourceModule : Fir.Wasm.Module}
    {target : AdaptedModule}
    {name : Name} {declaration : LCNF.Decl .impure}
    {code : LCNF.Code .impure}
    {resultKind : AbiKind}
    (lowered : Fir.Wasm.lowerSupported program = .ok sourceModule)
    (adapted : adapt sourceModule = .ok target)
    (found : program.findDecl? name = some declaration)
    (body : declaration.value = .code code)
    (classified :
      Fir.Wasm.abiKind? declaration.type = .ok (some resultKind)) :
    program.NamesUnique ∧ ∃ context sourceFunction,
      ∃ row : ConcreteGeneratedInternalDeclaration program declaration context code
          sourceModule sourceFunction target,
        context = {
          program
          localKinds := functionBindings sourceFunction
          cachedDeclarations := Fir.Wasm.cachedDeclarationNames program } ∧
        target.wasmModule.findExport name.toString = some row.targetFunctionIndex ∧
        declaration.name = name := by
  have named : declaration.name = name := by
    have matching := (Array.find?_eq_some_iff_getElem.mp found).1
    simpa [Fir.LeanIR.Program.findDecl?] using matching
  subst name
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
  refine ⟨namesUnique, loweredRow.context, sourceFunction, row, ?_,
    row.canonicalExport namesUnique lowered adapted, rfl⟩
  exact congrArg (fun ks => {
    program
    localKinds := ks
    cachedDeclarations := Fir.Wasm.cachedDeclarationNames program : Fir.Wasm.Context })
    row.localKindsExact

/-- Retain the generated row when packaging an ordinary export. The exact
declaration context records the function bindings, empty join environment,
cache and absence of closure filtering. The selected result on the row may
be more precise than the ABI classification of the declaration. -/
theorem canonical_generated_export
    {program : Fir.LeanIR.ImpureProgram}
    {sourceModule : Fir.Wasm.Module}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {name : Name} {declaration : LCNF.Decl .impure}
    {code : LCNF.Code .impure}
    {resultKind : AbiKind}
    (closureFlow : Fir.Wasm.closureFlowSafeProgram program = true)
    (lowered : Fir.Wasm.lowerSupported program = .ok sourceModule)
    (adapted : adapt sourceModule = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sourceModule = .ok hosts)
    (found : program.findDecl? name = some declaration)
    (body : declaration.value = .code code)
    (classified :
      Fir.Wasm.abiKind? declaration.type = .ok (some resultKind)) :
    ∃ context sourceFunction,
      ∃ row : ConcreteGeneratedInternalDeclaration program declaration context code
          sourceModule sourceFunction target,
      ∃ spec : ConcreteSupportedExport program context code sourceModule
          sourceFunction target hosts name.toString,
        spec.sourceDeclaration = declaration ∧
        spec.targetFunction = row.targetFunction ∧
        spec.sourceResultKind = row.sourceResultKind ∧
        context = {
          program
          localKinds := functionBindings sourceFunction
          cachedDeclarations := Fir.Wasm.cachedDeclarationNames program } ∧
        spec.targetFunctionIndex = sourceModule.imports.size + spec.sourceFunctionIndex ∧
        declaration.name = name := by
  obtain ⟨namesUnique, context, sourceFunction, row, layout, exported, named⟩ :=
    canonical_generated_row lowered adapted found body classified
  let spec : ConcreteSupportedExport program context code sourceModule
      sourceFunction target hosts name.toString := {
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
    exported }
  exact ⟨context, sourceFunction, row, spec, rfl, rfl, rfl, layout, row.targetFunctionIndex_eq, named⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
