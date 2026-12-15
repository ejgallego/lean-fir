import FirBlueprint.Targets.PapCheckIndices
import FirBlueprint.Targets.PapCheckTable
import FirBlueprint.Targets.PairNumericCheck

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- The physical slot of every retained runtime operation is unchanged. -/
theorem retained_callIndex (q : Invocation) {op : RuntimeOp}
    (mem : op ∈ (pairModule q).runtimeOperations) :
    callIndex? (pairModule q) (.runtime op) = callIndex? q.symbolicModule (.runtime op) := by
  obtain ⟨index, _, _, found, _⟩ := pairModule_runtimeOp_callIndex q mem
  obtain ⟨tail, ht⟩ := pairModule_imports_isPrefix q
  have eq : q.symbolicModule.imports = (pairModule q).imports ++ tail.toArray := by
    apply Array.toList_inj.mp
    simpa using ht.symm
  simp only [callIndex?, findImportTarget?] at found ⊢
  rw [eq, Array.findIdx?_append, found]
  rfl

/-- Count updates keep their physical slots, including repeated uses. -/
theorem retained_counts (q : Invocation) (i : ScheduleIndices q) :
    List.Forall₂
      (fun step id => callIndex? (pairModule q)
        (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
      q.steps i.counts := by
  have aux : ∀ (steps : List (Bool × Nat)) (ids : List Nat), steps ⊆ q.steps →
      List.Forall₂
        (fun step id => callIndex? q.symbolicModule
          (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
        steps ids →
      List.Forall₂
        (fun step id => callIndex? (pairModule q)
          (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
        steps ids := by
    intro steps ids sub h
    induction h with
    | nil => exact .nil
    | @cons s id ss ids head _ ih =>
      refine .cons ?_ (ih (fun _ mem => sub (List.mem_cons_of_mem _ mem)))
      rw [retained_callIndex q ((mem_pairModule_runtimeOperations_iff q _).mpr
        (.inr ⟨s, sub List.mem_cons_self, rfl⟩))]
      exact head
  exact aux _ _ (by simp) i.paired

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
