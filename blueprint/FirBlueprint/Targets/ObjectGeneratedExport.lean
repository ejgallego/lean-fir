import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.ObjectBoundaryReached
import FirBlueprint.Targets.PairAdaptation
import FirBlueprint.Targets.PipelineExport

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
  have found : s.source.findDecl? s.caller.name = some s.caller := s.findDecl?_main
  have bodyEq : s.caller.value = .code s.code := rfl
  have classified : Fir.Wasm.abiKind? s.caller.type = .ok (some .tobject) :=
    abiKind?_tobject
  have entryNameStr : s.caller.name.toString = "main" := mainPrinted
  rw [← entryNameStr]
  obtain ⟨ctx, fn, row, spec, selected, sameFn, _, layout, _⟩ :=
    canonical_generated_export
      ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mp s.supported)
      lowered adapted resolved found bodyEq classified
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
    · have hName : fn.name = s.caller.name :=
        spec.sourceFunctionName.trans (congrArg (·.name) selected)
      rw [hTarget] at hName
      change (`project : Name) = `main at hName
      exact absurd hName (by decide)
    · exact hCaller
  have hRes : spec.sourceResultKind = kind s.taggedBinder := by
    have hResSel := spec.sourceResultSelected
    rw [selected, s.caller_effectiveDeclarationResultKind?] at hResSel
    exact (Option.some.inj hResSel).symm
  have hCtx : ctx = s.ctx := by
    rw [s.generated_context, ← hFn]
    exact layout
  exact ⟨ctx, fn, row, spec, sameFn, selected, hRes, by rw [layout], hCtx, hFn⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
