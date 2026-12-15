import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PapPhysicalCounts
import FirBlueprint.Targets.PapPhysicalLayout
import FirBlueprint.Targets.PapCheckRelocation
import FirBlueprint.Targets.PapCheckIndices
import FirBlueprint.Targets.PapScanImports
import FirBlueprint.Targets.PapScanCount

/-! Exact domain coverage for the filtered pair module: for every invocation `q`
and ordinary schedule witness `i : ScheduleIndices q`, the visited runtime
operation call indices cover precisely the import slots `j < (pairModule q).imports.size`
(and identically the import slots of `filteredPhysical q b`). -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

open private pairFixedOps pairModule_runtimeOperations_nodup from FirBlueprint.Targets.PapScanCount
open private stepOp from FirBlueprint.Targets.PairRuntimeMembers
open private forall₂_mem_right from FirBlueprint.Targets.PapPhysicalCounts

private theorem forall₂_exists_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := ih htl
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

private theorem pairModule_callIndex_at (q : Invocation) {j : Nat}
    (hj : j < (pairModule q).imports.size) :
    callIndex? (pairModule q) (.runtime ((pairModule q).runtimeOperations[j]'(by
      simpa [pairModule] using hj))) = some j := by
  have hjOps : j < (pairModule q).runtimeOperations.size := by
    simpa [pairModule] using hj
  have hMem : (pairModule q).runtimeOperations[j] ∈ (pairModule q).runtimeOperations :=
    Array.getElem_mem hjOps
  obtain ⟨id, _, hLt, hCall, hOpAt, _⟩ := pairModule_runtimeOp_callIndex q hMem
  have hLtOps : id < (pairModule q).runtimeOperations.size := by
    simpa [pairModule] using hLt
  rw [Array.getElem?_eq_getElem hLtOps] at hOpAt
  have hValEq : (pairModule q).runtimeOperations[id] = (pairModule q).runtimeOperations[j] :=
    Option.some.inj hOpAt
  have hListEq :
      (pairModule q).runtimeOperations.toList[id]'(by simpa using hLtOps) =
        (pairModule q).runtimeOperations.toList[j]'(by simpa using hjOps) := by
    simpa using hValEq
  have hIdxEq : id = j :=
    (List.Nodup.getElem_inj_iff (pairModule_runtimeOperations_nodup q)).mp hListEq
  simpa [hIdxEq] using hCall

private theorem pairModule_callIndex_fixed (q : Invocation) (i : ScheduleIndices q) :
    callIndex? (pairModule q) (.runtime (partialOp `project)) = some i.projPartial ∧
    callIndex? (pairModule q) (.runtime (.closureMatches `project 2 0)) = some i.projMatch0 ∧
    callIndex? (pairModule q) (.runtime (.closureMatches `project 2 1)) = some i.projMatch1 ∧
    callIndex? (pairModule q) (.runtime (fieldOp `project)) = some i.projField := by
  have keep : ∀ op ∈ pairFixedOps,
      callIndex? (pairModule q) (.runtime op) = callIndex? q.symbolicModule (.runtime op) :=
    fun op mem => retained_callIndex q ((mem_pairModule_runtimeOperations_iff q op).mpr (.inl mem))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (keep (partialOp `project) (by simp [pairFixedOps])).trans i.hProjPartial
  · exact (keep (.closureMatches `project 2 0) (by simp [pairFixedOps])).trans i.hProjMatch0
  · exact (keep (.closureMatches `project 2 1) (by simp [pairFixedOps])).trans i.hProjMatch1
  · exact (keep (fieldOp `project) (by simp [pairFixedOps])).trans i.hProjField

/-- The visited runtime-operation call indices of any schedule precisely cover
every import slot of `pairModule q`. -/
theorem pairModule_import_slot_iff_mem_visited (q : Invocation) (i : ScheduleIndices q) :
    ∀ j : Nat,
      j < (pairModule q).imports.size ↔
        j ∈ [i.projPartial, i.projMatch0, i.projMatch1, i.projField] ++ i.counts := by
  intro j
  obtain ⟨hPartial, hMatch0, hMatch1, hField⟩ := pairModule_callIndex_fixed q i
  have hCounts := retained_counts q i
  constructor
  · intro hj
    have hjOps : j < (pairModule q).runtimeOperations.size := by
      simpa [pairModule] using hj
    have hCallJ : callIndex? (pairModule q) (.runtime (pairModule q).runtimeOperations[j]) = some j :=
      pairModule_callIndex_at q hj
    have hMem := (mem_pairModule_runtimeOperations_iff q (pairModule q).runtimeOperations[j]).mp
      (Array.getElem_mem hjOps)
    rcases hMem with hFixed | ⟨s, hs, hOpEq⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hFixed
      rcases hFixed with hEq | hEq | hEq | hEq
      · rw [hEq, hPartial] at hCallJ
        have := Option.some.inj hCallJ
        simp [this]
      · rw [hEq, hMatch0] at hCallJ
        have := Option.some.inj hCallJ
        simp [this]
      · rw [hEq, hMatch1] at hCallJ
        have := Option.some.inj hCallJ
        simp [this]
      · rw [hEq, hField] at hCallJ
        have := Option.some.inj hCallJ
        simp [this]
    · obtain ⟨id, hIdMem, hIdCall⟩ := forall₂_exists_right hCounts hs
      rw [hOpEq] at hIdCall
      have hEq : id = j := Option.some.inj (hIdCall.symm.trans hCallJ)
      subst hEq
      exact List.mem_append_right _ hIdMem
  · intro hj
    have hCallOfMem : ∃ op ∈ (pairModule q).runtimeOperations,
        callIndex? (pairModule q) (.runtime op) = some j := by
      rcases List.mem_append.mp hj with hFixed | hCount
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hFixed
        rcases hFixed with rfl | rfl | rfl | rfl
        · exact ⟨partialOp `project,
            (mem_pairModule_runtimeOperations_iff q _).mpr (.inl (by simp)), hPartial⟩
        · exact ⟨.closureMatches `project 2 0,
            (mem_pairModule_runtimeOperations_iff q _).mpr (.inl (by simp)), hMatch0⟩
        · exact ⟨.closureMatches `project 2 1,
            (mem_pairModule_runtimeOperations_iff q _).mpr (.inl (by simp)), hMatch1⟩
        · exact ⟨fieldOp `project,
            (mem_pairModule_runtimeOperations_iff q _).mpr (.inl (by simp)), hField⟩
      · obtain ⟨s, hs, hCall⟩ := forall₂_mem_right hCounts hCount
        exact ⟨stepOp s,
          (mem_pairModule_runtimeOperations_iff q _).mpr (.inr ⟨s, hs, rfl⟩), hCall⟩
    obtain ⟨op, hOpMem, hCall⟩ := hCallOfMem
    obtain ⟨id, _, hLt, hIdCall, _⟩ := pairModule_runtimeOp_callIndex q hOpMem
    have hEq : id = j := Option.some.inj (hIdCall.symm.trans hCall)
    exact hEq ▸ hLt

/-- The visited runtime-operation call indices of any schedule precisely cover
every import slot of `filteredPhysical q b`. -/
theorem filteredPhysical_import_slot_iff_mem_visited
    (q : Invocation) (i : ScheduleIndices q) (b : Wasm.Program) :
    ∀ j : Nat,
      j < (filteredPhysical q b).imports.length ↔
        j ∈ [i.projPartial, i.projMatch0, i.projMatch1, i.projField] ++ i.counts := by
  intro j
  simpa [filteredPhysical] using pairModule_import_slot_iff_mem_visited q i j

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
