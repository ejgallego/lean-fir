import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairValidation
import FirBlueprint.Targets.PairProjectRow
import FirBlueprint.Targets.PairCallerLowering

/-! Parametric symbolic lowering for the pair-program family across arbitrary
reference-count schedules. -/

open Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- Symbolic Wasm module produced by lowering `q.source`, parameterized by the
collected runtime operations for `q.first` and `q.steps`. -/
def symbolicModule : Fir.Wasm.Module :=
  let ops := collectRuntimeOps #[projectRow q.first, entryRow q.steps]
  { functions := #[projectRow q.first, entryRow q.steps]
    exports := #[`project, `main]
    initializers := #[]
    imports := ops.mapIdx runtimeImport
    runtimeOperations := ops
    closureDispatch := collectClosureDispatch ops
    closureDescriptors := collectClosureDescriptors ops }

/-- Lowering `q.source` produces `q.symbolicModule` for arbitrary `q.steps`
whenever the collected runtime operations satisfy the ABI well-formedness check. -/
theorem lowered
    (hAbi : (collectRuntimeOps #[projectRow q.first, entryRow q.steps]).all
      RuntimeOp.abiWellFormed = true) :
    lowerSupported q.source = .ok q.symbolicModule := by
  have hValid : validateSupported q.source = .ok () :=
    pair_validated q.first q.steps
  have hCached : cachedDeclarationNames q.source = #[] :=
    pair_cache q.first q.steps
  have hProject :
      lowerDeclWithClosureCandidates q.source #[] none (project q.first) =
        .ok (some (projectRow q.first)) :=
    pair_project_lowered_steps q.first q.steps
  have hEntry :
      lowerDeclWithClosureCandidates q.source #[] none (entry q.steps) =
        .ok (some (entryRow q.steps)) :=
    pair_entry_lowered_steps q.first q.steps
  rw [lowerSupported, hValid]
  simp only [lower, lowerWithClosureTargetFilter, hCached, Option.map_none]
  have hDecls :
      q.source.decls.filterMapM
          (lowerDeclWithClosureCandidates q.source #[] none) =
        .ok #[projectRow q.first, entryRow q.steps] := by
    change ([project q.first, entry q.steps].toArray.filterMapM _) = _
    rw [List.filterMapM_toArray]
    simp only [List.filterMapM_cons, List.filterMapM_nil, hProject, hEntry,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  rw [hDecls]
  simp only [Bind.bind, Except.bind]
  simp only [hAbi, ↓reduceIte, source, program, List.filterMapM_toArray, List.filterMapM_cons,
    List.filterMapM_nil, project, entry, Fir.LeanIR.InterpreterExamples.decl,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]
  have hExports :
      (#[projectRow q.first, entryRow q.steps]).map (·.name) = #[`project, `main] := by
    simp [projectRow, entryRow]
  rw [hExports]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
