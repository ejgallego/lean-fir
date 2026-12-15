import FirBlueprint.Targets.PairInvariant
import FirBlueprint.Targets.PairModuleFamily
import FirBlueprint.Targets.PairRuntimeMembers
import FirBlueprint.Targets.PairScheduleLowered
import FirBlueprint.Targets.PairScheduleNodup
import Batteries.Tactic.OpenPrivate

/-! Exact runtime-operation multiplicity for arbitrary pair-program invocations.

Using the exact membership characterization from `PairRuntimeMembers` and
deduplication of the production collector, `q.symbolicModule.runtimeOperations`
contains the 8 distinct fixed dispatch operations together with one distinct
reference-count operation per distinct `(Bool × Nat)` pair in `q.steps`.
This gives
- `q.symbolicModule.runtimeOperations.size = 8 + q.steps.eraseDups.length`,
- for any unit-step schedule (`∀ s ∈ q.steps, s.2 = 1`) of arbitrary length,
  `q.symbolicModule.runtimeOperations.size ≤ 10`,
- and `= 10` when both `(true, 1)` and `(false, 1)` occur. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

open private stepOp dispatchOps mem_dispatchOps_iff from FirBlueprint.Targets.PairRuntimeMembers

private theorem stepOp_injective : Function.Injective stepOp := by
  rintro ⟨f1, n1⟩ ⟨f2, n2⟩ h
  cases f1 <;> cases f2 <;> simp [stepOp] at h
  · subst h; rfl
  · subst h; rfl

private theorem dispatchOps_nodup : dispatchOps.Nodup := by
  have hpm : (`project : Lean.Name) ≠ `main := by decide
  simp only [dispatchOps, partialOp, fieldOp, List.nodup_cons, List.nodup_nil,
    List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true,
    reduceCtorEq, RuntimeOp.closureMatches.injEq, RuntimeOp.partialApply.injEq,
    RuntimeOp.closureProj.injEq, hpm, Nat.zero_ne_one, and_false]

private theorem dispatchOps_disjoint_stepOp (s : Bool × Nat) : stepOp s ∉ dispatchOps := by
  rcases s with ⟨f, n⟩
  cases f <;> simp [stepOp, dispatchOps, partialOp, fieldOp]

/-- Exact count of collected runtime operations in `q.symbolicModule`:
the 8 fixed dispatch operations plus one operation per distinct scheduled
`(Bool × Nat)` step, independent of repetition or total schedule length. -/
theorem runtimeOperations_size_eq (q : Invocation) :
    q.symbolicModule.runtimeOperations.size = 8 + q.steps.eraseDups.length := by
  let target : List RuntimeOp := dispatchOps ++ q.steps.eraseDups.map stepOp
  have hTargetNodup : target.Nodup := by
    refine List.nodup_append.mpr ⟨dispatchOps_nodup, ?_, ?_⟩
    · exact (List.nodup_eraseDups).map stepOp_injective
    · intro x hx y hy hxy
      rcases List.mem_map.mp hy with ⟨s, _, rfl⟩
      subst hxy
      exact dispatchOps_disjoint_stepOp s hx
  have hMem : ∀ op : RuntimeOp,
      op ∈ q.symbolicModule.runtimeOperations.toList ↔ op ∈ target := by
    intro op
    rw [Array.mem_toList_iff]
    change op ∈ collectRuntimeOps #[projectRow q.first, entryRow q.steps] ↔
      op ∈ dispatchOps ++ q.steps.eraseDups.map stepOp
    rw [mem_collectRuntimeOps_iff q op, List.mem_append, mem_dispatchOps_iff op]
    constructor
    · rintro (hDisp | ⟨flag, n, hIn, rfl⟩)
      · exact Or.inl hDisp
      · exact Or.inr (List.mem_map.mpr ⟨(flag, n), List.mem_eraseDups.mpr hIn, rfl⟩)
    · rintro (hDisp | hStep)
      · exact Or.inl hDisp
      · rcases List.mem_map.mp hStep with ⟨⟨flag, n⟩, hIn, rfl⟩
        exact Or.inr ⟨flag, n, List.mem_eraseDups.mp hIn, rfl⟩
  have unique : q.symbolicModule.runtimeOperations.toList.Nodup := q.collected_nodup
  have hLen := ((List.perm_ext_iff_of_nodup unique hTargetNodup).mpr hMem).length_eq
  have hTargetLen : target.length = 8 + q.steps.eraseDups.length := by
    simp [target, dispatchOps]
    omega
  rw [← Array.length_toList, hLen, hTargetLen]

/-- Exact import count of `q.symbolicModule`, tightening the coarse `steps.length + 9`
bound in `PairScheduleLowered.lowered_schedule`. -/
theorem imports_size_eq (q : Invocation) :
    q.symbolicModule.imports.size = 8 + q.steps.eraseDups.length := by
  simpa [symbolicModule] using runtimeOperations_size_eq q

/-- Lowering `q.source` yields `q.symbolicModule` with the exact deduplicated
import count `8 + q.steps.eraseDups.length`. -/
theorem lowered_schedule_exact (q : Invocation) :
    lowerSupported q.source = .ok q.symbolicModule ∧
      q.symbolicModule.imports.size = 8 + q.steps.eraseDups.length :=
  ⟨q.lowered_schedule.1, imports_size_eq q⟩

/-- Any schedule whose steps all have unit amount (`amount = 1`) collects at most
10 runtime operations, regardless of schedule length. -/
theorem runtimeOperations_size_le_unit (q : Invocation)
    (hUnit : ∀ s ∈ q.steps, s.2 = 1) :
    q.symbolicModule.runtimeOperations.size ≤ 10 := by
  have hSub : ∀ s, s ∈ q.steps.eraseDups → s ∈ [(true, 1), (false, 1)] := by
    intro s hs
    have hIn : s ∈ q.steps := List.mem_eraseDups.mp hs
    have hAmt : s.2 = 1 := hUnit s hIn
    rcases s with ⟨b, n⟩
    dsimp only at hAmt
    subst hAmt
    cases b <;> simp
  have hLe : q.steps.eraseDups.length ≤ ([(true, 1), (false, 1)] : List (Bool × Nat)).length :=
    List.nodup_eraseDups.length_le_of_subset (fun {_} => hSub _)
  rw [runtimeOperations_size_eq q]
  simp only [List.length_cons, List.length_nil] at hLe
  omega

/-- Any unit-step schedule using both `(true, 1)` and `(false, 1)` collects
exact 10 runtime operations, regardless of schedule length. -/
theorem runtimeOperations_size_eq_ten_of_unit_both (q : Invocation)
    (hUnit : ∀ s ∈ q.steps, s.2 = 1)
    (hInc : (true, 1) ∈ q.steps)
    (hDec : (false, 1) ∈ q.steps) :
    q.symbolicModule.runtimeOperations.size = 10 := by
  have hUpper : q.symbolicModule.runtimeOperations.size ≤ 10 :=
    runtimeOperations_size_le_unit q hUnit
  have hPairNodup : ([(true, 1), (false, 1)] : List (Bool × Nat)).Nodup := by
    decide
  have hPairSub : ∀ s, s ∈ ([(true, 1), (false, 1)] : List (Bool × Nat)) →
      s ∈ q.steps.eraseDups := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact List.mem_eraseDups.mpr hInc
    · exact List.mem_eraseDups.mpr hDec
  have hGe : ([(true, 1), (false, 1)] : List (Bool × Nat)).length ≤ q.steps.eraseDups.length :=
    hPairNodup.length_le_of_subset (fun {_} => hPairSub _)
  rw [runtimeOperations_size_eq q] at hUpper ⊢
  simp only [List.length_cons, List.length_nil] at hGe
  omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
