import FirBlueprint.Targets.EmbedBase
import FirBlueprint.Targets.WarmPromote

/-! Runtime preservation for a single `embedLane?` step across an arbitrary warm
`ExecutionState`. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Any successful `embedLane?` step on a store satisfying `ExecutionState`
extends the refinement witness, keeps closure allocations persistent, preserves
`ExecutionState` on the updated heap with the given remaining budget, and
establishes `PhysicalValueRel` for the produced Wasm value. -/
theorem embedLane?_runtime
    {provider : ConcreteExternalImpl} {rt : RuntimeState}
    {st : Wasm.Store Host} {w : RefinementWitness} {before reserve : Nat}
    {k : AbiKind} {v : Value} {heap : MemoryState} {x : Wasm.Value}
    (state : ExecutionState provider rt st w before)
    (embedded : embedLane? st.host.runtime.heap k v = some (heap, x))
    (budget : heap.AddressSpaceBudget reserve) :
    ∃ w',
      w.Extends w' ∧
      ClosureAllocationsPersistent w w' ∧
      ExecutionState provider rt (replaceHeap st heap) w' reserve ∧
      PhysicalValueRel w' k x v := by
  unfold embedLane? at embedded
  split at embedded
  · rename_i n
    cases hEnc : encodeTagged st.host.runtime.heap n with
    | error _ =>
      rw [hEnc] at embedded
      cases embedded
    | ok pair =>
      obtain ⟨next, word⟩ := pair
      rw [hEnc] at embedded
      cases embedded
      obtain ⟨w', ext, persist, nextState, _, tagRel⟩ :=
        ObjectBoundary.Shape.warm_promote state hEnc budget
      exact ⟨w', ext, persist, nextState, tagRel⟩
  · rename_i n
    cases hEnc : encodeTagged st.host.runtime.heap n with
    | error _ =>
      rw [hEnc] at embedded
      cases embedded
    | ok pair =>
      obtain ⟨next, word⟩ := pair
      rw [hEnc] at embedded
      cases embedded
      obtain ⟨w', ext, persist, nextState, tobjRel, _⟩ :=
        ObjectBoundary.Shape.warm_promote state hEnc budget
      exact ⟨w', ext, persist, nextState, tobjRel⟩
  · obtain ⟨lane, found, hPair⟩ := Option.map_eq_some_iff.mp embedded
    cases hPair
    refine ⟨w, .refl w, fun h => h, ?_, physicalOfLane_related (basicLane?_sound found)⟩
    exact {
      related := state.related
      objects := state.objects
      installed := state.installed
      clear := rfl
      tables := ⟨state.tables.dispatch, state.tables.descriptors⟩
      budget }

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
