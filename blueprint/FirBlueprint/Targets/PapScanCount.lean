import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PapScanImports
import FirBlueprint.Targets.PairRuntimeMembers
import FirBlueprint.Targets.PairScheduleMultiplicity
import FirBlueprint.Targets.PairScheduleNodup

/-! ABI well-formedness and exact runtime-operation / import counts for the
filtered pair module `pairModule q`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

open private stepOp collectRuntimeList from FirBlueprint.Targets.PairRuntimeMembers
open private collectRuntimeOps_pairModule_eq from FirBlueprint.Targets.PapScanImports
open private stepOp_injective from FirBlueprint.Targets.PairScheduleMultiplicity
open private collectRuntimeList_nodup from FirBlueprint.Targets.PairScheduleNodup

private def pairFixedOps : List RuntimeOp :=
  [partialOp `project, .closureMatches `project 2 0,
   .closureMatches `project 2 1, fieldOp `project]

private theorem pairFixedOps_nodup : pairFixedOps.Nodup := by
  simp only [pairFixedOps, partialOp, fieldOp, List.nodup_cons, List.nodup_nil,
    List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true,
    reduceCtorEq, RuntimeOp.closureMatches.injEq, Nat.zero_ne_one, and_false]

private theorem pairFixedOps_disjoint_stepOp (s : Bool × Nat) : stepOp s ∉ pairFixedOps := by
  rcases s with ⟨f, n⟩
  cases f <;> simp [stepOp, pairFixedOps, partialOp, fieldOp]

private theorem pairModule_runtimeOperations_nodup (q : PairProgram.Invocation) :
    (pairModule q).runtimeOperations.toList.Nodup := by
  change (collectRuntimeOps #[projectRow q.first, pairRow q.steps]).toList.Nodup
  rw [collectRuntimeOps_pairModule_eq]
  apply collectRuntimeList_nodup
  · simp
  · intro op
    simp [Std.HashSet.contains_emptyWithCapacity]

/-- Every runtime operation collected in `pairModule q` satisfies the semantic ABI
well-formedness predicate. -/
theorem pairModule_runtimeOperations_abiWellFormed (q : PairProgram.Invocation) :
    (pairModule q).runtimeOperations.all RuntimeOp.abiWellFormed = true := by
  rw [Array.all_eq_true]
  intro i hi
  have hop := (mem_pairModule_runtimeOperations_iff q ((pairModule q).runtimeOperations[i])).mp (Array.getElem_mem hi)
  rcases hop with hFixed | ⟨⟨flag, n⟩, _, hEq⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hFixed
    rcases hFixed with h | h | h | h <;> rw [h] <;> decide
  · rw [← hEq]
    cases flag <;> rfl

/-- Exact count of collected runtime operations in `pairModule q`:
the 4 fixed projection-dispatch operations plus one operation per distinct
scheduled `(Bool × Nat)` step. -/
theorem pairModule_runtimeOperations_size_eq (q : PairProgram.Invocation) :
    (pairModule q).runtimeOperations.size = 4 + q.steps.eraseDups.length := by
  let target : List RuntimeOp := pairFixedOps ++ q.steps.eraseDups.map stepOp
  have hTargetNodup : target.Nodup := by
    refine List.nodup_append.mpr ⟨pairFixedOps_nodup, ?_, ?_⟩
    · exact List.nodup_eraseDups.map stepOp_injective
    · intro x hx y hy hxy
      rcases List.mem_map.mp hy with ⟨s, _, rfl⟩
      subst hxy
      exact pairFixedOps_disjoint_stepOp s hx
  have hMemTarget : ∀ op : RuntimeOp,
      op ∈ (pairModule q).runtimeOperations.toList ↔ op ∈ target := by
    intro op
    rw [Array.mem_toList_iff, mem_pairModule_runtimeOperations_iff q op]
    change op ∈ pairFixedOps ∨ (∃ s ∈ q.steps, stepOp s = op) ↔
      op ∈ pairFixedOps ++ q.steps.eraseDups.map stepOp
    rw [List.mem_append]
    constructor
    · rintro (hFixed | ⟨s, hIn, rfl⟩)
      · exact Or.inl hFixed
      · exact Or.inr (List.mem_map.mpr ⟨s, List.mem_eraseDups.mpr hIn, rfl⟩)
    · rintro (hFixed | hStep)
      · exact Or.inl hFixed
      · rcases List.mem_map.mp hStep with ⟨s, hIn, rfl⟩
        exact Or.inr ⟨s, List.mem_eraseDups.mp hIn, rfl⟩
  have hNodup : (pairModule q).runtimeOperations.toList.Nodup :=
    pairModule_runtimeOperations_nodup q
  have hLen := ((List.perm_ext_iff_of_nodup hNodup hTargetNodup).mpr hMemTarget).length_eq
  have hTargetLen : target.length = 4 + q.steps.eraseDups.length := by
    simp [target, pairFixedOps]
    omega
  rw [← Array.length_toList, hLen, hTargetLen]

/-- Exact import count of `pairModule q`: the 4 fixed projection-dispatch
imports plus one import per distinct scheduled `(Bool × Nat)` step. -/
theorem pairModule_imports_size_eq (q : PairProgram.Invocation) :
    (pairModule q).imports.size = 4 + q.steps.eraseDups.length := by
  simpa [pairModule] using pairModule_runtimeOperations_size_eq q

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
