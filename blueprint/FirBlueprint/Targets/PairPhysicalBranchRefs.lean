import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.CoreFragmentAcceptance
import FirBlueprint.Targets.PairNumericCheck

open private PhysicalRef PhysicalRef.get PhysicalRef.set PhysicalRef.call
  PhysicalRef.iff PhysicalRef.unreachable numericTape
  from FirBlueprint.Targets.CoreFragmentAcceptance

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem allInstrs_append (a b : _root_.Wasm.Program) :
    (a ++ b).allInstrs = a.allInstrs ++ b.allInstrs := by
  rw [numericTape (a ++ b), List.flatMap_append, ← numericTape a, ← numericTape b]

/-- Every instruction in `[.unreachable]` satisfies `PhysicalRef` for any module and local count. -/
theorem physical_unreachable_refs
    (m : _root_.Wasm.Module) (locals : Nat) :
    ∀ x ∈ _root_.Wasm.Program.allInstrs [.unreachable],
      PhysicalRef m locals x := by
  rw [numericTape]
  intro x hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hx
  rw [hx]
  exact PhysicalRef.unreachable

/-- Every instruction in a closure-dispatch branch tape (including both nested
arms and `rest`) satisfies `PhysicalRef m 4` whenever the five callee indices
resolve in `m` and `rest` already satisfies `PhysicalRef m 4`. -/
theorem physical_branch_refs
    (m : _root_.Wasm.Module)
    (match0 partialIdx match1 fieldIdx declIdx : Nat)
    (rest : _root_.Wasm.Program)
    (hCalls : ∀ j ∈ [match0, partialIdx, match1, fieldIdx, declIdx], ∃ s, m.funcSig? j = some s)
    (hRest : ∀ x ∈ rest.allInstrs, PhysicalRef m 4 x) :
    ∀ x ∈ (dispatchBranchTape match0 partialIdx match1 fieldIdx declIdx rest).allInstrs,
      PhysicalRef m 4 x := by
  obtain ⟨sMatch0, hMatch0⟩ := hCalls match0 (by simp)
  obtain ⟨sPartial, hPartial⟩ := hCalls partialIdx (by simp)
  obtain ⟨sMatch1, hMatch1⟩ := hCalls match1 (by simp)
  obtain ⟨sField, hField⟩ := hCalls fieldIdx (by simp)
  obtain ⟨sDecl, hDecl⟩ := hCalls declIdx (by simp)
  intro x hx
  unfold dispatchBranchTape at hx
  rw [numericTape] at hx
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.append_nil, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | rfl | hxThen1 | hxElse1
  · exact PhysicalRef.get (by decide)
  · exact PhysicalRef.call hMatch0
  · exact PhysicalRef.iff _ _
  · rw [numericTape] at hxThen1
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hxThen1
    rcases hxThen1 with rfl | rfl | rfl
    · exact PhysicalRef.get (by decide)
    · exact PhysicalRef.call hPartial
    · exact PhysicalRef.set (by decide)
  · rw [numericTape] at hxElse1
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.mem_append] at hxElse1
    rcases hxElse1 with rfl | rfl | rfl | hxThen2 | hxRest
    · exact PhysicalRef.get (by decide)
    · exact PhysicalRef.call hMatch1
    · exact PhysicalRef.iff _ _
    · rw [numericTape] at hxThen2
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hxThen2
      rcases hxThen2 with rfl | rfl | rfl | rfl | rfl
      · exact PhysicalRef.get (by decide)
      · exact PhysicalRef.call hField
      · exact PhysicalRef.get (by decide)
      · exact PhysicalRef.call hDecl
      · exact PhysicalRef.set (by decide)
    · exact hRest x hxRest

/-- Every instruction in `dispatchTape` satisfies `PhysicalRef m 4` whenever all
eight runtime helper indices and the two internal declaration indices resolve in `m`. -/
theorem physical_dispatch_refs
    (m : _root_.Wasm.Module)
    (projMatch0 projPartial projMatch1 projField
     mainMatch0 mainPartial mainMatch1 mainField importCount : Nat)
    (hCalls : ∀ j ∈ [projMatch0, projPartial, projMatch1, projField,
        mainMatch0, mainPartial, mainMatch1, mainField, importCount, importCount + 1],
      ∃ s, m.funcSig? j = some s) :
    ∀ x ∈ (dispatchTape projMatch0 projPartial projMatch1 projField
      mainMatch0 mainPartial mainMatch1 mainField importCount).allInstrs,
      PhysicalRef m 4 x := by
  have hMain :
      ∀ x ∈ (dispatchBranchTape mainMatch0 mainPartial mainMatch1 mainField (importCount + 1)
        [.unreachable]).allInstrs, PhysicalRef m 4 x := by
    apply physical_branch_refs
    · intro j hj
      apply hCalls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp
    · exact physical_unreachable_refs m 4
  have hProj :
      ∀ x ∈ (dispatchBranchTape projMatch0 projPartial projMatch1 projField importCount
        (dispatchBranchTape mainMatch0 mainPartial mainMatch1 mainField (importCount + 1)
          [.unreachable])).allInstrs, PhysicalRef m 4 x := by
    apply physical_branch_refs
    · intro j hj
      apply hCalls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp
    · exact hMain
  intro x hx
  unfold dispatchTape at hx
  rw [allInstrs_append] at hx
  rcases List.mem_append.mp hx with hxBranches | hxTail
  · exact hProj x hxBranches
  · rw [numericTape] at hxTail
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at hxTail
    rw [hxTail]
    exact PhysicalRef.get (by decide)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
