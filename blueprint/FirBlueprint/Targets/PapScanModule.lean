import FirBlueprint.Targets.PapScanCount
import FirBlueprint.Targets.PapScanPair
import FirBlueprint.Targets.PapScanLower
import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.PairProjectRow
import FirBlueprint.Targets.PairModuleFamily

/-! Filtered whole-module lowering for the `PairProgram` family when closure
dispatch targets are restricted to `#[`project]`. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR.InterpreterExamples

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Lowering `project first` in `program first steps` produces `projectRow first`
for any closure-candidate list, since its body is a direct parameter return. -/
theorem pair_project_lowered_with_candidates
    (first : Bool) (steps : List (Bool × Nat))
    (closureCandidates? : Option (Array (LCNF.Decl .impure))) :
    lowerDeclWithClosureCandidates (program first steps) #[] closureCandidates? (project first) =
      .ok (some (projectRow first)) := by
  have hcode :
      compileCode
        { program := program first steps
          localKinds := [(x, .tobject), (y, .tobject)]
          cachedDeclarations := #[]
          closureCandidates? := closureCandidates? }
        (.return (if first then x else y)) =
      .ok [.localGet (if first then x else y), .ret] := by
    apply compileCode_return (kind := .tobject)
    cases first <;> rfl
  have code : (project first).value = .code (.return (if first then x else y)) := rfl
  unfold lowerDeclWithClosureCandidates
  rw [code]
  simp only [project_addDeclarationParams, collectLocals, collectLocalKindInsertions,
    applyLocalKindInsertions, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
    applyEffectiveLocalKindUpdates, List.foldl_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_nil, Bind.bind, Except.bind,
    pure, Except.pure]
  rw [hcode, project_effective_result]
  rfl

/-- Filtered supported lowering of `q.source` with the computed target list. -/
theorem pairModule_lowered (q : PairProgram.Invocation) :
    lowerSupportedWithClosureTargets q.source (targets q.source) = .ok (pairModule q) := by
  rw [targets_pairInvocation]
  have hEntry := pair_entry_lowered_filtered q
  have hWf := pairModule_runtimeOperations_abiWellFormed q
  have hValid : validateSupported q.source = .ok () :=
    pair_validated q.first q.steps
  have hCached : cachedDeclarationNames q.source = #[] :=
    pair_cache q.first q.steps
  have hCandidates :
      (q.source.decls.filter fun target => (#[`project] : Array Name).contains target.name) =
        #[project q.first] :=
    by simpa only [candidates, targets_pairInvocation] using candidates_pairInvocation q
  have hProject :
      lowerDeclWithClosureCandidates q.source #[] (some #[project q.first]) (project q.first) =
        .ok (some (projectRow q.first)) :=
    pair_project_lowered_with_candidates q.first q.steps (some #[project q.first])
  have hDecls :
      q.source.decls.filterMapM
          (lowerDeclWithClosureCandidates q.source #[] (some #[project q.first])) =
        .ok #[projectRow q.first, pairRow q.steps] := by
    change ([project q.first, entry q.steps].toArray.filterMapM _) = _
    rw [List.filterMapM_toArray]
    simp only [List.filterMapM_cons, List.filterMapM_nil, hProject, hEntry,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hAbi :
      (collectRuntimeOps #[projectRow q.first, pairRow q.steps]).all
        RuntimeOp.abiWellFormed = true := hWf
  have hExports :
      (#[projectRow q.first, pairRow q.steps]).map (·.name) = #[`project, `main] := by
    simp [projectRow, pairRow, entryRow]
  rw [lowerSupportedWithClosureTargets, hValid]
  simp only [lowerWithClosureTargets, lowerWithClosureTargetFilter, hCached,
    Option.map_some, hCandidates, hDecls, Bind.bind, Except.bind]
  simp only [hAbi, ↓reduceIte, source, program, List.filterMapM_toArray, List.filterMapM_cons,
    List.filterMapM_nil, project, entry, Fir.LeanIR.InterpreterExamples.decl,
    Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]
  rw [hExports]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
