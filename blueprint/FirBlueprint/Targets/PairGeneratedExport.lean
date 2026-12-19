import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.PairAdaptation
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairCoverage
import FirBlueprint.Targets.PairSupportedRows
import FirTalos.ConcreteSupportedPipeline

/-! Production-pipeline export construction for `PairProgram.Invocation`,
retaining both the generated internal declaration witness and the supported
export package for the `main` entry point without assuming `ctx.joins`. -/

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open FirBlueprint.Targets.ClosureExportNames (mainPrinted)

variable (q : Invocation)

/-- From successful supported lowering, Talos adaptation, and concrete host
resolution of `q.source`, construct both the generated internal declaration
witness `row` and the supported `"main"` export package `spec` for `entry q.steps`. -/
theorem generated_export
    {sym : Fir.Wasm.Module}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (lowered : Fir.Wasm.lowerSupported q.source = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sym = .ok hosts) :
    ∃ ctx fn,
      ∃ row : ConcreteGeneratedInternalDeclaration q.source (entry q.steps) ctx
        (body q.steps) sym fn target,
      ∃ spec : ConcreteSupportedExport q.source ctx (body q.steps) sym fn target hosts "main",
        spec.targetFunction = row.targetFunction ∧
        spec.sourceDeclaration = entry q.steps ∧
        spec.sourceResultKind = .tobject ∧
        ctx.closureCandidates? = none ∧
        fn = entryRow q.steps := by
  have namesUnique := namesUnique_of_supportedPipeline lowered adapted
  have ordinaryLowering : Fir.Wasm.lower q.source = .ok sym :=
    LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  have found : q.source.findDecl? (entry q.steps).name = some (entry q.steps) := rfl
  have bodyEq : (entry q.steps).value = .code (body q.steps) := rfl
  have classified : Fir.Wasm.abiKind? (entry q.steps).type = .ok (some .tobject) :=
    abiKind?_tobject
  obtain ⟨_, fn, _, ⟨loweredRow⟩⟩ :=
    LoweredInternalDeclaration.exists_of_lower ordinaryLowering found bodyEq
  let caller : Fir.Wasm.Context := {
    program := q.source
    localKinds := []
    cachedDeclarations := Fir.Wasm.cachedDeclarationNames q.source }
  obtain ⟨row⟩ :=
    ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipelineAtLoweredSingleResult
      (caller := caller) rfl rfl namesUnique lowered adapted found loweredRow
      (loweredRow.singleResult_of_abiKind classified)
  have entryNameStr : (entry q.steps).name.toString = "main" := mainPrinted
  let spec : ConcreteSupportedExport q.source loweredRow.context (body q.steps) sym fn target
      hosts "main" := {
    row with
    programSupported := q.supported
    programNamesUnique := namesUnique
    lowered
    sourceDeclaration := entry q.steps
    sourceDeclarationFound := row.declarationFound
    sourceDeclarationBody := row.declarationBody
    adapted
    hostsResolved := resolved
    hostsAligned := resolveHosts_aligned_of_adapt adapted resolved
    runtimeCallsAligned := concreteRuntimeCallsAligned_ofPipeline adapted resolved
    externalCallsAligned :=
      concreteExternalCallsAligned_ofPipeline namesUnique lowered adapted resolved
    exported := by
      simpa [entryNameStr] using row.canonicalExport namesUnique lowered adapted }
  obtain ⟨hRes, hRows⟩ := q.supported_rows spec.toConcreteSupportedFunction
  have hFn : fn = entryRow q.steps := by
    rcases hRows with ⟨hProj, _, _, _⟩ | ⟨_, _, hEntryFn, _⟩
    · have hName : (entry q.steps).name = (project q.first).name :=
        congrArg (·.name) hProj
      change (`main : Name) = `project at hName
      exact absurd hName (by decide)
    · exact hEntryFn
  exact ⟨loweredRow.context, fn, row, spec, rfl, rfl, hRes, rfl, hFn⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
