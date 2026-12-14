import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteRuntimeAlignment
import Std.Data.HashSet.Lemmas

open Fir.Wasm
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private def stepOp (step : Bool × Nat) : RuntimeOp :=
  if step.1 then .inc step.2 true else .dec step.2 true none

private def dispatchOps : List RuntimeOp :=
  [.closureMatches `project 2 0, partialOp `project,
   .closureMatches `project 2 1, fieldOp `project,
   .closureMatches `main 2 0, partialOp `main,
   .closureMatches `main 2 1, fieldOp `main]

private def collectRuntimeList (ops : List RuntimeOp)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
    Array RuntimeOp × Std.HashSet RuntimeOp :=
  ops.foldl (fun s r => collectInstruction s (.call (.runtime r))) state

private def CollectorAligned (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  ∀ op, state.2.contains op = true → op ∈ state.1

private theorem mem_collectInstruction_runtime
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) (r op : RuntimeOp)
    (h : op ∈ (collectInstruction state (.call (.runtime r))).1) :
    op ∈ state.1 ∨ op = r := by
  unfold collectInstruction at h
  by_cases hc : state.2.contains r = true
  · rw [ite_eq_left hc] at h
    exact Or.inl h
  · rw [ite_eq_right hc] at h
    exact Array.mem_push.mp h

private theorem mem_collectInstruction_runtime_of_mem
    {state : Array RuntimeOp × Std.HashSet RuntimeOp} {r op : RuntimeOp}
    (h : op ∈ state.1) :
    op ∈ (collectInstruction state (.call (.runtime r))).1 := by
  unfold collectInstruction
  by_cases hc : state.2.contains r = true
  · rw [ite_eq_left hc]
    exact h
  · rw [ite_eq_right hc]
    exact Array.mem_push_of_mem r h

private theorem collectorAligned_collectInstruction_runtime
    {state : Array RuntimeOp × Std.HashSet RuntimeOp} {r : RuntimeOp}
    (hAligned : CollectorAligned state) :
    CollectorAligned (collectInstruction state (.call (.runtime r))) := by
  unfold collectInstruction
  by_cases hc : state.2.contains r = true
  · rw [ite_eq_left hc]
    exact hAligned
  · rw [ite_eq_right hc]
    intro op hop
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hop
    rcases hop with rfl | hOld
    · exact Array.mem_push_self
    · exact Array.mem_push_of_mem r (hAligned op hOld)

private theorem mem_collectInstruction_runtime_self
    {state : Array RuntimeOp × Std.HashSet RuntimeOp} {r : RuntimeOp}
    (hAligned : CollectorAligned state) :
    r ∈ (collectInstruction state (.call (.runtime r))).1 := by
  unfold collectInstruction
  by_cases hc : state.2.contains r = true
  · rw [ite_eq_left hc]
    exact hAligned r hc
  · rw [ite_eq_right hc]
    exact Array.mem_push_self

private theorem mem_collectRuntimeList
    (ops : List RuntimeOp) (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    {op : RuntimeOp} (h : op ∈ (collectRuntimeList ops state).1) :
    op ∈ state.1 ∨ op ∈ ops := by
  induction ops generalizing state with
  | nil => exact Or.inl h
  | cons r rest ih =>
      rcases ih (collectInstruction state (.call (.runtime r))) h with hMid | hRest
      · rcases mem_collectInstruction_runtime state r op hMid with hOld | rfl
        · exact Or.inl hOld
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem r hRest)

private theorem mem_collectRuntimeList_of_mem
    (ops : List RuntimeOp) (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    {op : RuntimeOp} (h : op ∈ state.1) :
    op ∈ (collectRuntimeList ops state).1 := by
  induction ops generalizing state with
  | nil => exact h
  | cons r rest ih =>
      exact ih (collectInstruction state (.call (.runtime r)))
        (mem_collectInstruction_runtime_of_mem h)

private theorem mem_collectRuntimeList_of_op
    (ops : List RuntimeOp) {state : Array RuntimeOp × Std.HashSet RuntimeOp}
    (hAligned : CollectorAligned state) {op : RuntimeOp} (hOp : op ∈ ops) :
    op ∈ (collectRuntimeList ops state).1 := by
  induction ops generalizing state with
  | nil => nomatch hOp
  | cons r rest ih =>
      rcases List.mem_cons.mp hOp with rfl | hRest
      · exact mem_collectRuntimeList_of_mem rest _
          (mem_collectInstruction_runtime_self hAligned)
      · exact ih (collectorAligned_collectInstruction_runtime hAligned) hRest

private theorem collectInstruction_localGet
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) (v : Lean.FVarId) :
    collectInstruction s (.localGet v) = s := by
  simp [collectInstruction]

private theorem collectInstruction_localSet
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) (v : Lean.FVarId) :
    collectInstruction s (.localSet v) = s := by
  simp [collectInstruction]

private theorem collectInstruction_ret
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) :
    collectInstruction s .ret = s := by
  simp [collectInstruction]

private theorem collectInstruction_unreachable
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) :
    collectInstruction s .unreachable = s := by
  simp [collectInstruction]

private theorem collectInstruction_decl
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) (name : Lean.Name) :
    collectInstruction s (.call (.declaration name)) = s := by
  simp [collectInstruction]

private theorem collectInstruction_ifElse
    (s : Array RuntimeOp × Std.HashSet RuntimeOp) (t e : List Instruction) :
    collectInstruction s (.ifElse t e) =
      e.foldl collectInstruction (t.foldl collectInstruction s) := by
  simp [collectInstruction]

private theorem foldl_countCode_eq
    (steps : List (Bool × Nat)) (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
    (countCode steps).foldl collectInstruction state =
      collectRuntimeList (steps.map stepOp) state := by
  induction steps generalizing state with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨flag, n⟩
      simp only [countCode, List.flatMap_cons, List.cons_append, List.nil_append,
        List.foldl_cons, collectInstruction_localGet, List.map_cons, collectRuntimeList, stepOp]
      exact ih _

private theorem foldl_dispatch_eq
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
    dispatch.foldl collectInstruction state = collectRuntimeList dispatchOps state := by
  simp only [dispatch, branches, dispatchOps, collectRuntimeList,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    collectInstruction_localGet, collectInstruction_localSet, collectInstruction_decl,
    collectInstruction_unreachable, collectInstruction_ifElse]

/-- Collector accumulator provenance over `countCode`. -/
theorem mem_foldl_countCode
    (steps : List (Bool × Nat)) (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    {op : RuntimeOp}
    (h : op ∈ ((countCode steps).foldl collectInstruction state).1) :
    op ∈ state.1 ∨
      ∃ flag n, (flag, n) ∈ steps ∧
        op = (if flag then RuntimeOp.inc n true else RuntimeOp.dec n true none) := by
  rw [foldl_countCode_eq] at h
  rcases mem_collectRuntimeList (steps.map stepOp) state h with hOld | hMap
  · exact Or.inl hOld
  · rcases List.mem_map.mp hMap with ⟨⟨flag, n⟩, hMem, rfl⟩
    exact Or.inr ⟨flag, n, hMem, rfl⟩

private theorem mem_dispatchOps_iff (op : RuntimeOp) :
    op ∈ dispatchOps ↔ op ∈ operations ∧ op ≠ .inc 1 true ∧ op ≠ .dec 1 true none := by
  constructor
  · intro h
    simp only [dispatchOps, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by simp [operations], by simp, by simp⟩
    · exact ⟨by simp [operations], by simp [partialOp], by simp [partialOp]⟩
    · exact ⟨by simp [operations], by simp, by simp⟩
    · exact ⟨by simp [operations], by simp [fieldOp], by simp [fieldOp]⟩
    · exact ⟨by simp [operations], by simp, by simp⟩
    · exact ⟨by simp [operations], by simp [partialOp], by simp [partialOp]⟩
    · exact ⟨by simp [operations], by simp, by simp⟩
    · exact ⟨by simp [operations], by simp [fieldOp], by simp [fieldOp]⟩
  · rintro ⟨hOp, hInc, hDec⟩
    simp only [operations, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hOp
    rcases hOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [dispatchOps]
    · exact absurd rfl hInc
    · exact absurd rfl hDec
    · simp [dispatchOps]
    · simp [dispatchOps]
    · simp [dispatchOps]
    · simp [dispatchOps]
    · simp [dispatchOps]
    · simp [dispatchOps]
    · simp [dispatchOps]

/-- Collector accumulator provenance over `dispatch`. -/
theorem mem_foldl_dispatch
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) {op : RuntimeOp}
    (h : op ∈ (dispatch.foldl collectInstruction state).1) :
    op ∈ state.1 ∨ (op ∈ operations ∧ op ≠ .inc 1 true ∧ op ≠ .dec 1 true none) := by
  rw [foldl_dispatch_eq] at h
  rcases mem_collectRuntimeList dispatchOps state h with hOld | hDisp
  · exact Or.inl hOld
  · exact Or.inr ((mem_dispatchOps_iff op).mp hDisp)

private theorem collectRuntimeOps_pair_eq (first : Bool) (steps : List (Bool × Nat)) :
    collectRuntimeOps #[projectRow first, entryRow steps] =
      (collectRuntimeList (partialOp `project :: (steps.map stepOp ++ dispatchOps))
        (#[], Std.HashSet.emptyWithCapacity 2)).1 := by
  have hProj : ∀ s, (projectRow first).body.foldl collectInstruction s = s := by
    intro s
    simp only [projectRow, List.foldl_cons, List.foldl_nil,
      collectInstruction_localGet, collectInstruction_ret]
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, hProj, entryRow, List.foldl_append,
    collectInstruction_localGet, collectInstruction_localSet, collectInstruction_ret,
    foldl_countCode_eq, foldl_dispatch_eq, collectRuntimeList]
  rfl

/-- Exact characterization of runtime operations collected for any `Invocation`. -/
theorem mem_collectRuntimeOps_iff (q : Invocation) (op : RuntimeOp) :
    op ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ↔
      (op ∈ operations ∧ op ≠ .inc 1 true ∧ op ≠ .dec 1 true none) ∨
        ∃ flag n, (flag, n) ∈ q.steps ∧
          op = (if flag then RuntimeOp.inc n true else RuntimeOp.dec n true none) := by
  rw [collectRuntimeOps_pair_eq]
  constructor
  · intro h
    rcases mem_collectRuntimeList _ _ h with hEmpty | hMem
    · simp at hEmpty
    · rcases List.mem_cons.mp hMem with rfl | hRest
      · exact Or.inl (by simp [operations, partialOp])
      · rcases List.mem_append.mp hRest with hStep | hDisp
        · rcases List.mem_map.mp hStep with ⟨⟨flag, n⟩, hIn, rfl⟩
          exact Or.inr ⟨flag, n, hIn, rfl⟩
        · exact Or.inl ((mem_dispatchOps_iff op).mp hDisp)
  · intro h
    have hInit : CollectorAligned (#[], Std.HashSet.emptyWithCapacity 2) := by
      intro x hx
      simp [Std.HashSet.contains_emptyWithCapacity] at hx
    apply mem_collectRuntimeList_of_op _ hInit
    rcases h with hBranch | ⟨flag, n, hIn, rfl⟩
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ ((mem_dispatchOps_iff op).mpr hBranch))
    · exact List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨(flag, n), hIn, rfl⟩))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
