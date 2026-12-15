import FirBlueprint.Targets.PairPhysicalDepth
import FirBlueprint.Targets.PairPhysicalCountRefs
import FirBlueprint.Targets.PairPhysicalBranchRefs
import FirBlueprint.Targets.PairPhysicalValidation
import FirBlueprint.Targets.PairPhysicalProjection
import FirBlueprint.Targets.PairPhysicalLabels
import FirBlueprint.Targets.PairPhysicalEntryTypes
import FirBlueprint.Targets.PairNumericCheck
import Batteries.Tactic.OpenPrivate

open Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open private PhysicalRef PhysicalRef.get PhysicalRef.set PhysicalRef.ret PhysicalRef.call
  numericTape from FirBlueprint.Targets.CoreFragmentAcceptance

/-- All indices used by the physical entry are in scope. This includes
the nested alternatives which the selected projection will not take. -/
theorem physical_entry_refs (q : Invocation) (i : ScheduleIndices q) :
    ∀ x ∈ i.body.allInstrs, PhysicalRef (q.physicalModule i.body) 4 x := by
  let m := q.physicalModule i.body
  have counts := (q.physical_step_sigs i (m := m)
    (fun _ _ h => q.physical_runtime_sig i.body h)).1
  change ∀ x ∈ Program.allInstrs (([_ , _, _] ++ i.counts.flatMap _) ++
    dispatchTape _ _ _ _ _ _ _ _ _ ++ [.localSet 3,.localGet 3,.ret]), PhysicalRef m 4 x
  refine physical_refs_append (physical_refs_append (physical_refs_append ?_
    (physical_count_refs fun j h => ⟨_, counts j h⟩)) ?_) ?_
  · intro x hx
    rw [numericTape] at hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact PhysicalRef.get (by decide)
    · exact PhysicalRef.call (q.physical_runtime_sig i.body i.hProjPartial)
    · exact PhysicalRef.set (by decide)
  · apply physical_dispatch_refs
    intro j h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, q.physical_runtime_sig i.body i.hProjMatch0⟩
    · exact ⟨_, q.physical_runtime_sig i.body i.hProjPartial⟩
    · exact ⟨_, q.physical_runtime_sig i.body i.hProjMatch1⟩
    · exact ⟨_, q.physical_runtime_sig i.body i.hProjField⟩
    · exact ⟨_, q.physical_runtime_sig i.body i.hMainMatch0⟩
    · exact ⟨_, q.physical_runtime_sig i.body i.hMainPartial⟩
    · exact ⟨_, q.physical_runtime_sig i.body i.hMainMatch1⟩
    · exact ⟨_, q.physical_runtime_sig i.body i.hMainField⟩
    · exact ⟨_, q.physical_project_sig i.body⟩
    · exact ⟨_, q.physical_main_sig i.body⟩
  · intro x hx
    rw [numericTape] at hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact PhysicalRef.set (by decide)
    · exact PhysicalRef.get (by decide)
    · exact PhysicalRef.ret

/-- Talos accepts the generated two-function module for every assignment
of indices satisfying the compiler's lookups. -/
theorem physical_schedule_valid (q : Invocation) (i : ScheduleIndices q) :
    (q.physicalModule i.body).validate = .ok () := by
  let m := q.physicalModule i.body
  refine q.physical_validate i.body (q.physical_interface i.body) ?_ ?_ ?_
  all_goals
    intro f hf
    simp only [physicalModule, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
  · exact projectionFunc_physicalRefs m q.first
  · exact q.physical_entry_refs i
  · exact projectionFunc_checkBranchDepth q.first
  · exact q.physical_depth i
  · exact projectionFunc_checkFuncStraight m q.first
  · exact q.physical_entry_straight m i.body (q.physical_entry_types i) rfl rfl
end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
