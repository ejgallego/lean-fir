import FirBlueprint.Targets.PapPhysicalTypes
import FirBlueprint.Targets.PapCheckRelocation
import FirBlueprint.Targets.PapCheckImports
import FirBlueprint.Targets.PairPhysicalCountRefs
import FirBlueprint.Targets.PairPhysicalBranchRefs
import Batteries.Tactic.OpenPrivate

/-! Physical reference admissibility (`PhysicalRef`) for the filtered pair-program
caller `filteredBody q i` inside `filteredPhysical q (filteredBody q i)`. -/

open Fir.Wasm FirTalos
open private PhysicalRef PhysicalRef.get PhysicalRef.set PhysicalRef.ret PhysicalRef.call
  numericTape from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

/-- Every instruction in `pairDispatchTape` satisfies `PhysicalRef m 4` whenever the
four projection runtime helper indices and the projection declaration index resolve in `m`. -/
theorem filtered_pairDispatch_refs
    (m : _root_.Wasm.Module)
    (projMatch0 projPartial projMatch1 projField projDecl : Nat)
    (hCalls : ∀ j ∈ [projMatch0, projPartial, projMatch1, projField, projDecl],
      ∃ s, m.funcSig? j = some s) :
    ∀ x ∈ (pairDispatchTape projMatch0 projPartial projMatch1 projField projDecl).allInstrs,
      PhysicalRef m 4 x := by
  unfold pairDispatchTape
  refine physical_refs_append
    (physical_branch_refs m projMatch0 projPartial projMatch1 projField projDecl
      [.unreachable] hCalls (physical_unreachable_refs m 4)) ?_
  intro x hx
  rw [numericTape] at hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hx
  rw [hx]
  exact PhysicalRef.get (by decide)

/-- All local and function indices referenced by the filtered physical caller
`filteredBody q i` are in scope inside `filteredPhysical q (filteredBody q i)`. -/
theorem filtered_entry_refs (q : Invocation) (i : ScheduleIndices q)
    (hProject :
      (filteredPhysical q (filteredBody q i)).funcSig? (pairModule q).imports.size =
        some { params := [.i32, .i32], results := [.i32] })
    (hCounts :
      ∀ id ∈ i.counts,
        (filteredPhysical q (filteredBody q i)).funcSig? id =
          some { params := [.i32], results := [] }) :
    ∀ x ∈ (filteredBody q i).allInstrs,
      PhysicalRef (filteredPhysical q (filteredBody q i)) 4 x := by
  let m := filteredPhysical q (filteredBody q i)
  obtain ⟨hMatch0, hPartial, hMatch1, hField⟩ :=
    filteredPhysical_proj_sigs q i (filteredBody q i)
  change ∀ x ∈ _root_.Wasm.Program.allInstrs
      ((([_ , _, _] ++ i.counts.flatMap _) ++
        pairDispatchTape i.projMatch0 i.projPartial i.projMatch1 i.projField
          (pairModule q).imports.size) ++ [.localSet 3, .localGet 3, .ret]),
    PhysicalRef m 4 x
  refine physical_refs_append (physical_refs_append (physical_refs_append ?_
    (physical_count_refs fun j hj => ⟨_, hCounts j hj⟩)) ?_) ?_
  · intro x hx
    rw [numericTape] at hx
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact PhysicalRef.get (by decide)
    · exact PhysicalRef.call hPartial
    · exact PhysicalRef.set (by decide)
  · apply filtered_pairDispatch_refs
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hMatch0⟩
    · exact ⟨_, hPartial⟩
    · exact ⟨_, hMatch1⟩
    · exact ⟨_, hField⟩
    · exact ⟨_, hProject⟩
  · intro x hx
    rw [numericTape] at hx
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact PhysicalRef.set (by decide)
    · exact PhysicalRef.get (by decide)
    · exact PhysicalRef.ret

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
