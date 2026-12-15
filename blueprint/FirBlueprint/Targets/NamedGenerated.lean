import FirBlueprint.Targets.UnifiedReuseClosureExtension
import FirBlueprint.Targets.PipelineExport

/-! Named-entry generalization of `PipelineExport.canonical_projection_export`.
From a checked unified compilation and any named code declaration with a
classified ABI result, construct both the generated internal declaration row
and the canonical supported export package without extra admission hypotheses. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

open private compilationEquations from FirBlueprint.Targets.UnifiedReuseClosureExtension

private theorem declName_of_findDecl?
    {p : Fir.LeanIR.ImpureProgram} {name : Name} {d : LCNF.Decl .impure}
    (found : p.findDecl? name = some d) :
    d.name = name := by
  have matching := (Array.find?_eq_some_iff_getElem.mp found).1
  simpa [Fir.LeanIR.Program.findDecl?] using matching

/-- Generalized production pipeline export constructor for any named code
declaration in a checked unified compilation. Retains both the generated
internal declaration witness `row` and the canonical supported export `spec`,
the unfiltered declaration-local context (`closureCandidates? = none`), the
canonical adapter function-index offset, and the recovered declaration name. -/
theorem named_generated_export
    {p : Fir.LeanIR.ImpureProgram}
    {compiled : UnifiedCompilation}
    {name : Name}
    {d : LCNF.Decl .impure}
    {body : LCNF.Code .impure}
    {declared : AbiKind}
    (closureFlow : Fir.Wasm.closureFlowSafeProgram p = true)
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d)
    (bodyEq : d.value = .code body)
    (classified : Fir.Wasm.abiKind? d.type = .ok (some declared)) :
    ∃ ctx fn,
      ∃ row : ConcreteGeneratedInternalDeclaration p d ctx body
          compiled.symbolic fn compiled.target,
      ∃ spec : ConcreteSupportedExport p ctx body
          compiled.symbolic fn compiled.target compiled.hosts name.toString,
        spec.sourceDeclaration = d ∧
        spec.targetFunction = row.targetFunction ∧
        spec.sourceResultKind = row.sourceResultKind ∧
        ctx.closureCandidates? = none ∧
        spec.targetFunctionIndex = compiled.symbolic.imports.size + spec.sourceFunctionIndex ∧
        d.name = name := by
  have declName := declName_of_findDecl? found
  cases declName
  obtain ⟨lowered, _, adapted, resolved⟩ := compilationEquations checked
  have namesUnique := namesUnique_of_supportedPipeline lowered adapted
  have ordinaryLowering : Fir.Wasm.lower p = .ok compiled.symbolic :=
    LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  obtain ⟨_, fn, _, ⟨loweredRow⟩⟩ :=
    LoweredInternalDeclaration.exists_of_lower ordinaryLowering found bodyEq
  let caller : Fir.Wasm.Context := {
    program := p
    localKinds := []
    cachedDeclarations := Fir.Wasm.cachedDeclarationNames p }
  obtain ⟨row⟩ :=
    ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipelineAtLoweredSingleResult
      (caller := caller) rfl rfl namesUnique lowered adapted found loweredRow
      (loweredRow.singleResult_of_abiKind classified)
  let spec : ConcreteSupportedExport p loweredRow.context body compiled.symbolic
      fn compiled.target compiled.hosts d.name.toString := {
    row with
    programSupported :=
      (wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mpr closureFlow
    programNamesUnique := namesUnique
    lowered
    sourceDeclaration := d
    sourceDeclarationFound := row.declarationFound
    sourceDeclarationBody := row.declarationBody
    adapted
    hostsResolved := resolved
    hostsAligned := resolveHosts_aligned_of_adapt adapted resolved
    runtimeCallsAligned := concreteRuntimeCallsAligned_ofPipeline adapted resolved
    externalCallsAligned :=
      concreteExternalCallsAligned_ofPipeline namesUnique lowered adapted resolved
    exported := row.canonicalExport namesUnique lowered adapted }
  exact ⟨loweredRow.context, fn, row, spec, rfl, rfl, rfl, rfl,
    row.targetFunctionIndex_eq, rfl⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
