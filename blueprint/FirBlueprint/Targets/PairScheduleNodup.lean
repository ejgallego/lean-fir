import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairRuntimeMembers
import FirBlueprint.Targets.NatFragmentAcceptance

/-! Distinctness of collected runtime operations and runtime import keys for
arbitrary reference-count schedules in the pair-program family. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)
open private collectRuntimeOps_pair_eq collectRuntimeList from FirBlueprint.Targets.PairRuntimeMembers
open private firstDuplicateIndexed? from Fir.Wasm.Validate
open private noDuplicate importKeysNodup from FirBlueprint.Targets.NatFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

variable (q : Invocation)

private theorem collectRuntimeList_nodup
    (ops : List RuntimeOp) (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (unique : state.1.toList.Nodup)
    (indexed : ∀ op, state.2.contains op = true ↔ op ∈ state.1) :
    (collectRuntimeList ops state).1.toList.Nodup := by
  induction ops generalizing state with
  | nil => exact unique
  | cons r rest ih =>
      change (collectRuntimeList rest (collectInstruction state (.call (.runtime r)))).1.toList.Nodup
      unfold collectInstruction
      by_cases hc : state.2.contains r = true
      · rw [ite_eq_left hc]
        exact ih state unique indexed
      · rw [ite_eq_right hc]
        let added : Array RuntimeOp × Std.HashSet RuntimeOp :=
          (state.1.push r, state.2.insert r)
        have fresh : r ∉ state.1 := fun member => hc ((indexed r).mpr member)
        have addedUnique : added.1.toList.Nodup := by
          rw [show added.1.toList = state.1.toList ++ [r] from Array.toList_push]
          apply List.nodup_append.mpr
          refine ⟨unique, List.nodup_singleton r, ?_⟩
          intro other member last lastMember equal
          have same : last = r := by simpa using lastMember
          subst same
          subst equal
          exact fresh (Array.mem_toList_iff.mp member)
        have addedIndexed : ∀ op, added.2.contains op = true ↔ op ∈ added.1 := by
          intro op
          change (state.2.insert r).contains op = true ↔ op ∈ state.1.push r
          rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, indexed, Array.mem_push]
          exact or_comm.trans (or_congr Iff.rfl eq_comm)
        exact ih added addedUnique addedIndexed

/-- Runtime operation collection over any `Invocation` produces no duplicates. -/
theorem collected_nodup :
    (collectRuntimeOps #[projectRow q.first, entryRow q.steps]).toList.Nodup := by
  rw [collectRuntimeOps_pair_eq]
  apply collectRuntimeList_nodup
  · simp
  · intro op
    simp [Std.HashSet.contains_emptyWithCapacity]

/-- The runtime import keys of `q.symbolicModule` contain no duplicates. -/
theorem importKeys_nodup :
    (q.symbolicModule.imports.map (·.key)).toList.Nodup := by
  have h := importKeysNodup
    (collectRuntimeOps #[projectRow q.first, entryRow q.steps])
    q.collected_nodup
  rw [Array.map_append, Array.toList_append, List.nodup_append] at h
  exact h.1

/-- The validator's indexed duplicate scan finds no duplicate import key on
`q.symbolicModule`. -/
theorem noDuplicate_importKeys :
    firstDuplicateIndexed? (q.symbolicModule.imports.map (·.key)) = none :=
  noDuplicate (q.symbolicModule.imports.map (·.key)) q.importKeys_nodup

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
