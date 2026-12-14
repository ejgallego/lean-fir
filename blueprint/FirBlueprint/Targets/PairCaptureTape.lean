import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairScheduleLowered
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairCollectionSplit
import FirBlueprint.Targets.PairRuntimeMembers

/-! Exact capture-prefix adaptation and runtime import index for any pair-program
invocation, parametric over arbitrary reference-count schedules. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

private theorem getElem?_collectInstruction_runtime
    (st : Array RuntimeOp × Std.HashSet RuntimeOp) (op0 : RuntimeOp)
    {i : Nat} {op : RuntimeOp} (h : st.1[i]? = some op) :
    (collectInstruction st (.call (.runtime op0))).1[i]? = some op := by
  unfold collectInstruction
  split
  · exact h
  · obtain ⟨hlt, hval⟩ := Array.getElem?_eq_some_iff.mp h
    rw [Array.getElem?_push_lt hlt, hval]

private theorem getElem?_foldl_countCode
    (steps : List (Bool × Nat)) (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    {i : Nat} {op : RuntimeOp} (h : st.1[i]? = some op) :
    ((countCode steps).foldl collectInstruction st).1[i]? = some op := by
  induction steps generalizing st with
  | nil =>
      exact h
  | cons step _ ih =>
      rcases step with ⟨_, _⟩
      simp only [countCode, List.flatMap_cons, List.cons_append, List.nil_append,
        List.foldl_cons]
      have hGet : collectInstruction st (.localGet c) = st := by
        simp [collectInstruction]
      rw [hGet]
      exact ih _ (getElem?_collectInstruction_runtime st _ h)

private theorem getElem?_foldl_dispatchTail
    (st : Array RuntimeOp × Std.HashSet RuntimeOp)
    {i : Nat} {op : RuntimeOp} (h : st.1[i]? = some op) :
    ((PairProgram.dispatch ++ ([.localSet r, .localGet r, .ret] : List Fir.Wasm.Instruction)).foldl
      collectInstruction st).1[i]? = some op := by
  have hFold :
      (PairProgram.dispatch ++ ([.localSet r, .localGet r, .ret] : List Fir.Wasm.Instruction)).foldl
          collectInstruction st =
        [RuntimeOp.closureMatches `project 2 0, partialOp `project,
         .closureMatches `project 2 1, fieldOp `project,
         .closureMatches `main 2 0, partialOp `main,
         .closureMatches `main 2 1, fieldOp `main].foldl
          (fun s rop => collectInstruction s (.call (.runtime rop))) st := by
    simp only [PairProgram.dispatch, PairProgram.branches,
      List.foldl_append, List.foldl_cons, List.foldl_nil, collectInstruction]
  rw [hFold]
  have hStep :
      ∀ (ops : List RuntimeOp) (s : Array RuntimeOp × Std.HashSet RuntimeOp),
        s.1[i]? = some op →
        (ops.foldl (fun s rop => collectInstruction s (.call (.runtime rop))) s).1[i]? = some op := by
    intro ops
    induction ops with
    | nil =>
        intro s hs
        exact hs
    | cons rop _ ih =>
        intro s hs
        exact ih _ (getElem?_collectInstruction_runtime s rop hs)
  exact hStep _ st h

variable (q : Invocation)

/-- The leading capture operation stays at index `0` of the collected runtime
operation table for every reference-count schedule. -/
theorem collectRuntimeOps_head :
    (collectRuntimeOps #[projectRow q.first, entryRow q.steps])[0]? =
      some (partialOp `project) := by
  obtain ⟨st, hInit, hWhole⟩ := q.collection_split
  rw [hWhole]
  have h0 : st.1[0]? = some (partialOp `project) := by
    rw [hInit]
    rfl
  exact getElem?_foldl_dispatchTail _ (getElem?_foldl_countCode q.steps st h0)

/-- The lowered symbolic module resolves the pair-capture runtime operation to
import index `0` for every reference-count schedule. -/
theorem callIndex_capture_symbolicModule :
    FirTalos.callIndex? q.symbolicModule (.runtime (partialOp `project)) = some 0 := by
  have hHead := q.collectRuntimeOps_head
  obtain ⟨hPos, hAt0⟩ := Array.getElem?_eq_some_iff.mp hHead
  apply Array.findIdx?_eq_some_iff_getElem.mpr
  refine ⟨by simpa [symbolicModule] using hPos, ?_, ?_⟩
  · simp only [symbolicModule, Array.getElem_mapIdx, hAt0, runtimeImport, Import.operation?]
    rfl
  · intro _ hj
    omega

/-- Any `ConcreteSupportedFunction` for `q.source` agrees with `q.symbolicModule`
and resolves the pair-capture runtime call to import index `0`. -/
theorem callIndex_capture
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (spec : ConcreteSupportedFunction q.source ctx (body q.steps) sym (entryRow q.steps)
      target hosts) :
    FirTalos.callIndex? sym (.runtime (partialOp `project)) = some 0 := by
  have hLowered : lowerSupported q.source = .ok sym := spec.lowered
  rw [q.lowered_schedule.1] at hLowered
  cases hLowered
  exact q.callIndex_capture_symbolicModule

/-- Adapting the pair-capture prefix in `entryRow q.steps` produces the exact
two-instruction Wasm tape `[.localGet 0, .call 0]` together with runtime import
index `0` for `partialOp `project`. -/
theorem capture_tape
    {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    {labels : LabelContext} {tape : List Wasm.Instruction}
    (spec : ConcreteSupportedFunction q.source ctx (body q.steps) sym (entryRow q.steps)
      target hosts)
    (adapted :
      instructions sym (entryRow q.steps) labels
        [Fir.Wasm.Instruction.localGet u, .call (.runtime (partialOp `project))] = .ok tape) :
    tape = [Wasm.Instruction.localGet 0, .call 0] ∧
      FirTalos.callIndex? sym (.runtime (partialOp `project)) = some 0 := by
  have hCall : FirTalos.callIndex? sym (.runtime (partialOp `project)) = some 0 :=
    q.callIndex_capture spec
  have hLocal :
      instruction sym (entryRow q.steps) labels (Fir.Wasm.Instruction.localGet u) =
        .ok (Wasm.Instruction.localGet 0) := by
    simp [instruction, entryRow, findFVar?, pure, Except.pure]
  have hRuntime :
      instruction sym (entryRow q.steps) labels (.call (.runtime (partialOp `project))) =
        .ok (.call 0) := by
    simp [instruction, hCall, pure, Except.pure]
  have hExact :
      instructions sym (entryRow q.steps) labels
        [Fir.Wasm.Instruction.localGet u, .call (.runtime (partialOp `project))] =
        .ok [Wasm.Instruction.localGet 0, .call 0] := by
    simp [instructions, hLocal, hRuntime, Bind.bind, Except.bind, pure, Except.pure]
  rw [hExact] at adapted
  cases adapted
  exact ⟨rfl, hCall⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
