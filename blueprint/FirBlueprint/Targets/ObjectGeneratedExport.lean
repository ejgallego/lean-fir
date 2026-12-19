import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.PairAdaptation
import FirTalos.ConcreteSupportedPipeline

/-! Production-pipeline export construction for `ObjectBoundary.Shape`,
retaining both the generated internal declaration witness and the supported
export package for the `main` entry point. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open FirBlueprint.Targets.ClosureExportNames (mainPrinted)

variable (s : Shape)

/-- From successful supported lowering, Talos adaptation, and concrete host
resolution of `s.source`, construct both the generated internal declaration
witness `row` and the supported `"main"` export package `spec` for `s.caller`. -/
theorem generated_export
    {sym : Fir.Wasm.Module}
    {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (lowered : Fir.Wasm.lowerSupported s.source = .ok sym)
    (adapted : FirTalos.adapt sym = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts sym = .ok hosts) :
    ∃ ctx fn,
      ∃ row : ConcreteGeneratedInternalDeclaration s.source s.caller ctx
        s.code sym fn target,
      ∃ spec : ConcreteSupportedExport s.source ctx s.code sym fn target hosts "main",
        spec.targetFunction = row.targetFunction ∧
        spec.sourceDeclaration = s.caller ∧
        spec.sourceResultKind = kind s.taggedBinder ∧
        ctx.closureCandidates? = none ∧
        ctx = s.ctx ∧
        fn = s.callerRow := by
  have namesUnique := namesUnique_of_supportedPipeline lowered adapted
  have ordinaryLowering : Fir.Wasm.lower s.source = .ok sym :=
    LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  have found : s.source.findDecl? s.caller.name = some s.caller := s.findDecl?_main
  have bodyEq : s.caller.value = .code s.code := rfl
  have classified : Fir.Wasm.abiKind? s.caller.type = .ok (some .tobject) :=
    abiKind?_tobject
  obtain ⟨_, fn, _, ⟨loweredRow⟩⟩ :=
    LoweredInternalDeclaration.exists_of_lower ordinaryLowering found bodyEq
  let callerCtx : Fir.Wasm.Context := {
    program := s.source
    localKinds := []
    cachedDeclarations := Fir.Wasm.cachedDeclarationNames s.source }
  obtain ⟨row⟩ :=
    ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipelineAtLoweredSingleResult
      (caller := callerCtx) rfl rfl namesUnique lowered adapted found loweredRow
      (loweredRow.singleResult_of_abiKind classified)
  have entryNameStr : s.caller.name.toString = "main" := mainPrinted
  let spec : ConcreteSupportedExport s.source loweredRow.context s.code sym fn target
      hosts "main" := {
    row with
    programSupported := s.supported
    programNamesUnique := namesUnique
    lowered
    sourceDeclaration := s.caller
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
  have hSym : sym = s.symbolic := Except.ok.inj (lowered.symm.trans s.lowered)
  have hFn : fn = s.callerRow := by
    have hFnMem : fn ∈ sym.functions := by
      obtain ⟨inBounds, eq⟩ := Array.getElem?_eq_some_iff.mp spec.sourceFunctionFound
      rw [← eq]
      exact Array.getElem_mem inBounds
    rw [hSym] at hFnMem
    have hFnCases : fn = s.targetRow ∨ fn = s.callerRow := by
      simpa [symbolic] using hFnMem
    rcases hFnCases with hTarget | hCaller
    · have hName : fn.name = s.caller.name := spec.sourceFunctionName
      rw [hTarget] at hName
      change (`project : Name) = `main at hName
      exact absurd hName (by decide)
    · exact hCaller
  have hRes : spec.sourceResultKind = kind s.taggedBinder := by
    have hResSel := spec.sourceResultSelected
    change effectiveDeclarationResultKind? s.caller = some spec.sourceResultKind at hResSel
    rw [s.caller_effectiveDeclarationResultKind?] at hResSel
    exact (Option.some.inj hResSel).symm
  have hCtx : loweredRow.context = s.ctx := by
    rw [s.generated_context, ← hFn]
    have hProg : loweredRow.context.program = s.source := spec.contextProgram
    have hLoc : loweredRow.context.localKinds = functionBindings fn := spec.localKindsExact
    have hJoins : loweredRow.context.joins = [] := rfl
    have hCache : loweredRow.context.cachedDeclarations = cachedDeclarationNames s.source :=
      row.contextCaches
    have hCands : loweredRow.context.closureCandidates? = none := rfl
    cases h : loweredRow.context
    simp only [h] at hProg hLoc hJoins hCache hCands
    simp only [hProg, hLoc, hJoins, hCache, hCands]
  exact ⟨loweredRow.context, fn, row, spec, rfl, rfl, hRes, rfl, hCtx, hFn⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
