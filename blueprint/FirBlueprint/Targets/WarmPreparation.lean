import FirBlueprint.Targets.WarmPlan
import FirBlueprint.Targets.WarmPromote
import FirBlueprint.Targets.InputReadback
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

open NamedEntry

/-- Both parameters survive sequential encoding. Equal large payloads
produce equal words exactly when the caller chose to share them. -/
theorem prepare_tags {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {st : Wasm.Store Host} {w : RefinementWitness} {reserve : Nat}
    (share : Bool) (a b : UInt64)
    (state : ExecutionState provider runtime st w (inputBytes share a b + reserve)) :
    ∃ (heap : MemoryState) (x y : Word32) (w' : RefinementWitness),
      prepareTags st.host.runtime.heap share a b = .ok (heap, x, y) ∧
      heap.heapCursor = st.host.runtime.heap.heapCursor + inputBytes share a b ∧
      (x = y ↔ a = b ∧ (share = true ∨ a.toNat ≤ maxImmediatePayload)) ∧
      w.Extends w' ∧ ClosureAllocationsPersistent w w' ∧
      ExecutionState provider runtime (replaceHeap st heap) w' reserve ∧
      PhysicalValueRel w' .tobject (.i32 (UInt32.ofNat x.value)) (.object (.tagged a)) ∧
      PhysicalValueRel w' .tobject (.i32 (UInt32.ofNat y.value)) (.object (.tagged b)) := by
  let second := if share && a == b then 0 else tagBytes b
  have space : st.host.runtime.heap.AddressSpaceBudget (tagBytes a + (second + reserve)) := by
    rw [← Nat.add_assoc]
    exact state.budget
  obtain ⟨mid, x, first, cursor, left, small, large⟩ :=
    encode_total_cost st.host.runtime.heap a (second + reserve) state.related.heap.frontier space
  obtain ⟨w₁, ext, keep, middle, ax, _⟩ := warm_promote state first left
  by_cases both : (share && a == b) = true
  · have eq := (Bool.and_eq_true _ _).mp both
    have same := beq_iff_eq.mp eq.2
    subst b
    have rest : second = 0 := ite_eq_left both
    rw [rest, Nat.zero_add] at middle
    refine ⟨mid, x, x, w₁, ?_, ?_, by simp [eq.1], ext, keep, middle, ax, ax⟩
    · simp [prepareTags, first, eq.1]
    · simpa [inputBytes, tagBytes, eq.1] using cursor
  · have rest : second = tagBytes b := ite_eq_right both
    rw [rest] at middle
    obtain ⟨heap, y, next, nextCursor, budget, small', large'⟩ :=
      encode_total_cost mid b reserve middle.related.heap.frontier middle.budget
    obtain ⟨w₂, ext', keep', done, by', _⟩ := warm_promote middle next budget
    have ax' := PhysicalValueRel.witnessExtension ext' ax
    refine ⟨heap, x, y, w₂, ?_, ?_, ?_, ext.trans ext', keep.trans keep', done, ax', by'⟩
    · simp [prepareTags, first, both, Bind.bind, Except.bind, next]
      rfl
    · rw [nextCursor, cursor, Nat.add_assoc]
      simp [inputBytes, both, tagBytes]
    · constructor
      · intro equal
        subst y
        have same : a = b := by
          have semantic := physicalValueRel_semantic_unique done.related.heap.witnessWellFormed ax' by'
          simpa using semantic
        subst b
        refine ⟨rfl, .inr ?_⟩
        by_contra tooBig
        have above := Nat.lt_of_not_ge tooBig
        rw [ite_eq_right tooBig] at cursor
        have one := large above
        have two := large' above
        have positive : 0 < align8 (headerBytes + 8) := by decide
        omega
      · rintro ⟨rfl, yes | fits⟩
        · exact absurd (by simp [yes]) both
        · exact (small fits).1.trans (small' fits).1.symm

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
