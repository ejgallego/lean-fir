import FirBlueprint.Targets.EmbedTotal
import FirBlueprint.Targets.EmbedRuntime
open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Private heap allocations during input preparation preserve the
semantic runtime and the representation of every preceding argument. -/
theorem embedRow?_of_typed {provider : ConcreteExternalImpl} {runtime : RuntimeState}
    {st : Wasm.Store Host} {w : RefinementWitness} {reserve : Nat}
    {ks : List AbiKind} {vs : List Value}
    (typed : SemanticValuesAtAbi ks vs) (portable : ∀ v ∈ vs, Portable v)
    (state : ExecutionState provider runtime st w (rowBytes vs + reserve)) :
    ∃ (heap : MemoryState) (inputs : List Wasm.Value) (w' : RefinementWitness),
      embedRow? st.host.runtime.heap ks vs [] = some (heap, inputs) ∧
      heap.heapCursor = st.host.runtime.heap.heapCursor + rowBytes vs ∧
      w.Extends w' ∧ ClosureAllocationsPersistent w w' ∧
      ExecutionState provider runtime (replaceHeap st heap) w' reserve ∧
      ConstructorArgumentsRelated w' ks inputs.reverse vs := by
  induction typed generalizing st w with
  | nil =>
    have unchanged : replaceHeap st st.host.runtime.heap = st := by
      have clear := state.clear
      cases st
      cases ‹Host›
      dsimp only at clear
      subst clear
      rfl
    refine ⟨st.host.runtime.heap, [], w, rfl, rfl, RefinementWitness.Extends.refl w,
      ClosureAllocationsPersistent.refl w, ?_, .nil⟩
    rw [unchanged]
    simpa [rowBytes] using state
  | @cons k v ks vs head tail ih =>
    have space : st.host.runtime.heap.AddressSpaceBudget
        (argumentBytes v + (rowBytes vs + reserve)) := by
      rw [← Nat.add_assoc, ← rowBytes_cons]
      exact state.budget
    obtain ⟨mid, x, first, cursor, left, _⟩ :=
      embedLane?_total head (portable v (by simp)) state.related.heap.frontier space
    obtain ⟨w₁, ext, keep, ready, repr⟩ := embedLane?_runtime state first left
    obtain ⟨heap, inputs, w₂, rest, size, ext', keep', done, related⟩ :=
      ih (fun u hu => portable u (List.mem_cons_of_mem _ hu)) ready
    refine ⟨heap, inputs ++ [x], w₂, ?_, ?_, ext.trans ext', keep.trans keep', done, ?_⟩
    · simp only [embedRow?, first]
      have suffix := embedRow?_suffix mid ks vs [x]
      change embedRow? mid ks vs [] = some (heap, inputs) at rest
      rw [rest] at suffix
      exact suffix
    · change heap.heapCursor = mid.heapCursor + rowBytes vs at size
      rw [size, cursor, Nat.add_assoc, rowBytes_cons]
    · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      exact .cons (PhysicalValueRel.witnessExtension ext' repr) related

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
