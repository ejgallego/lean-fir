import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.PairRuntimeMembers
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram PairProgram.Invocation

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open private stepOp collectRuntimeList CollectorAligned
  mem_collectRuntimeList mem_collectRuntimeList_of_op
  collectInstruction_localGet collectInstruction_localSet collectInstruction_ret
  collectInstruction_unreachable collectInstruction_decl collectInstruction_ifElse
  foldl_countCode_eq
  from FirBlueprint.Targets.PairRuntimeMembers

private def pairDispatchOps : List RuntimeOp :=
  [.closureMatches `project 2 0, partialOp `project,
   .closureMatches `project 2 1, fieldOp `project]

private theorem foldl_pairDispatch_eq
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) :
    pairDispatch.foldl collectInstruction state = collectRuntimeList pairDispatchOps state := by
  simp only [pairDispatch, branches, pairDispatchOps, collectRuntimeList,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
    collectInstruction_localGet, collectInstruction_localSet, collectInstruction_decl,
    collectInstruction_unreachable, collectInstruction_ifElse]

private theorem collectRuntimeOps_pairModule_eq (first : Bool) (steps : List (Bool × Nat)) :
    collectRuntimeOps #[projectRow first, pairRow steps] =
      (collectRuntimeList (partialOp `project :: (steps.map stepOp ++ pairDispatchOps))
        (#[], Std.HashSet.emptyWithCapacity 2)).1 := by
  have hProj : ∀ s, (projectRow first).body.foldl collectInstruction s = s := by
    intro s
    simp only [projectRow, List.foldl_cons, List.foldl_nil,
      collectInstruction_localGet, collectInstruction_ret]
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList,
    List.foldl_cons, List.foldl_nil, hProj, pairRow, List.foldl_append,
    collectInstruction_localGet, collectInstruction_localSet, collectInstruction_ret,
    foldl_countCode_eq, foldl_pairDispatch_eq, collectRuntimeList]
  rfl

/-- Exact unconditioned characterization of the runtime operations collected
for `pairModule q` for any invocation `q`. -/
theorem mem_pairModule_runtimeOperations_iff (q : PairProgram.Invocation) :
    ∀ op, op ∈ (pairModule q).runtimeOperations ↔
      op ∈ [partialOp `project, .closureMatches `project 2 0,
            .closureMatches `project 2 1, fieldOp `project] ∨
      ∃ s ∈ q.steps,
        (if s.1 then RuntimeOp.inc s.2 true else RuntimeOp.dec s.2 true none) = op := by
  intro op
  change op ∈ collectRuntimeOps #[projectRow q.first, pairRow q.steps] ↔ _
  rw [collectRuntimeOps_pairModule_eq]
  constructor
  · intro h
    rcases mem_collectRuntimeList _ _ h with hEmpty | hMem
    · simp at hEmpty
    · rcases List.mem_cons.mp hMem with rfl | hRest
      · exact Or.inl (by simp)
      · rcases List.mem_append.mp hRest with hStep | hDisp
        · rcases List.mem_map.mp hStep with ⟨s, hIn, rfl⟩
          exact Or.inr ⟨s, hIn, rfl⟩
        · simp only [pairDispatchOps, List.mem_cons, List.not_mem_nil, or_false] at hDisp
          rcases hDisp with rfl | rfl | rfl | rfl <;> exact Or.inl (by simp)
  · intro h
    have hInit : CollectorAligned (#[], Std.HashSet.emptyWithCapacity 2) := by
      intro x hx
      simp [Std.HashSet.contains_emptyWithCapacity] at hx
    apply mem_collectRuntimeList_of_op _ hInit
    rcases h with hBase | ⟨s, hIn, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with rfl | rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [pairDispatchOps]))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [pairDispatchOps]))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp [pairDispatchOps]))
    · exact List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨s, hIn, rfl⟩))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
