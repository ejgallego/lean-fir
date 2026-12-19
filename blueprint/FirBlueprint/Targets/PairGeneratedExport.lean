import FirBlueprint.Targets.ClosureExportNames
import FirBlueprint.Targets.PairAdaptation
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairCoverage
import FirBlueprint.Targets.PairSupportedRows
import FirBlueprint.Targets.PipelineExport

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
  have found : q.source.findDecl? (entry q.steps).name = some (entry q.steps) := rfl
  have bodyEq : (entry q.steps).value = .code (body q.steps) := rfl
  have classified : Fir.Wasm.abiKind? (entry q.steps).type = .ok (some .tobject) :=
    abiKind?_tobject
  have entryNameStr : (entry q.steps).name.toString = "main" := mainPrinted
  rw [← entryNameStr]
  obtain ⟨ctx, fn, row, spec, selected, sameFn, _, layout, _⟩ :=
    canonical_generated_export
      ((wasmSupported_iff_closureFlowSafe_of_lowerSupported lowered).mp q.supported)
      lowered adapted resolved found bodyEq classified
  obtain ⟨hRes, hRows⟩ := q.supported_rows spec.toConcreteSupportedFunction
  have hFn : fn = entryRow q.steps := by
    rcases hRows with ⟨hProj, _, _, _⟩ | ⟨_, _, hEntryFn, _⟩
    · have hName : (entry q.steps).name = (project q.first).name :=
        congrArg (·.name) (selected.symm.trans hProj)
      change (`main : Name) = `project at hName
      exact absurd hName (by decide)
    · exact hEntryFn
  exact ⟨ctx, fn, row, spec, sameFn, selected, hRes, by rw [layout], hFn⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
