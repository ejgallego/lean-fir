import FirBlueprint.Targets.PairCallReady
import FirBlueprint.Targets.PairCoverage
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairProgramReturn
import FirTalos.ConcreteResumableWasm

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

/-- The site and the live cell force the target, independent of how the
compiler selected candidate declarations. -/
theorem resolution_target {ctx : Fir.Wasm.Context} (same : ctx.program = q.source)
    {site : SaturatedClosureCallSite ctx applyPair q.callerEnv}
    (resolution : SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site) :
    resolution.target = project q.first := by
  have shape := site.valueEq
  change LCNF.LetValue.fvar c #[.fvar p] =
    (LCNF.LetValue.fvar site.closureId site.args : LCNF.LetValue .impure) at shape
  have found := site.sourceLookup
  rw [← (LCNF.LetValue.fvar.inj shape).1, resolution.sourceClosureEq] at found
  have self : lookup q.callerEnv c = some (.object (.heap 0)) := rfl
  rw [self] at found
  have zero : resolution.location = 0 := by
    exact ObjectRef.heap.inj (Value.object.inj (Option.some.inj found.symm))
  have cell := resolution.cellFound
  rw [zero] at cell
  have cellEq : resolution.cell =
      { semanticClosureCell `project 2 #[q.left] with rc := q.owners } :=
    (Option.some.inj cell).symm
  have obj := resolution.cellObjectEq
  rw [cellEq] at obj
  have name : resolution.function = `project :=
    (HeapObject.closure.inj obj).1.symm
  have target := resolution.targetFound
  rw [name, same] at target
  exact Option.some.inj (target.symm.trans rfl)

/-- Restrict candidates exactly as in filtered lowering. -/
def selectedContext (names : Array Name) : Fir.Wasm.Context :=
  { q.callerContext with
    closureCandidates? := some (q.source.decls.filter fun d => names.contains d.name) }

private theorem selected_member (names : Array Name) :
    project q.first ∈
        ((q.selectedContext names).closureCandidates?.getD q.source.decls).toList ↔
      `project ∈ names := by
  change project q.first ∈ (q.source.decls.filter fun d => names.contains d.name).toList ↔ _
  rw [Array.mem_toList_iff, Array.mem_filter]
  have member : project q.first ∈ q.source.decls := by simp [source, program]
  simp only [member, true_and, show (project q.first).name = `project from rfl, Array.contains_iff_mem]

/-- For an arbitrary declaration table, both the provenance of its rows
and membership of the actual target are necessary. -/
theorem resolution_iff {ctx : Fir.Wasm.Context}
    (same : ctx.program = q.source)
    (locals : ctx.localKinds = functionBindings (entryRow q.steps)) :
    (∃ site : SaturatedClosureCallSite ctx applyPair q.callerEnv,
      Nonempty (SaturatedClosureCallResolution ctx (q.liveHeap q.owners) site)) ↔
      (∀ d ∈ (ctx.closureCandidates?.getD ctx.program.decls).toList,
        d ∈ ctx.program.decls.toList) ∧
      project q.first ∈ (ctx.closureCandidates?.getD ctx.program.decls).toList := by
  constructor
  · rintro ⟨site, ⟨resolution⟩⟩
    exact ⟨fun _ h => site.selectedTargetsFromProgram h,
      q.resolution_target same resolution ▸ resolution.closedIngressTarget⟩
  · rintro ⟨subset, member⟩
    cases ctx
    simp only at same locals
    subst same locals
    obtain ⟨site, ⟨resolution⟩⟩ := q.callReady
    refine ⟨{ site with selectedTargetsFromProgram := fun h => subset _ h }, ⟨?_⟩⟩
    exact { resolution with
      closedIngressTarget := by
        rw [q.resolution_target rfl resolution]
        exact member }

theorem selected_resolution (names : Array Name) :
    (∃ site : SaturatedClosureCallSite (q.selectedContext names) applyPair q.callerEnv,
      Nonempty (SaturatedClosureCallResolution (q.selectedContext names)
        (q.liveHeap q.owners) site)) ↔ PapCoverage q.source (some names) := by
  rw [q.resolution_iff rfl rfl, q.coverage_iff, ← q.selected_member names]
  refine and_iff_right ?_
  intro d mem
  change d ∈ (q.source.decls.filter fun d => names.contains d.name).toList at mem
  exact Array.mem_toList_iff.mpr (Array.mem_filter.mp (Array.mem_toList_iff.mp mem)).1

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
