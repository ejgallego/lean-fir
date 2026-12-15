import FirBlueprint.Targets.EmbedBase

open Fir.Wasm.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem allocatePromotedTag_success_extent
    {state heap : MemoryState} {n : UInt64} {word : Word32}
    (valid : state.FrontierInvariant)
    (allocated : allocatePromotedTag state n = .ok (heap, word)) :
    heap.heapCursor = state.heapCursor + align8 (headerBytes + 8) ∧
      heap.FrontierInvariant ∧
      heap.heapCursor ≤ wordModulus := by
  obtain ⟨middle, objectAllocation, _, cursorEq⟩ :=
    allocatePromotedTag_decompose state heap n word allocated
  have freshAddress : word.value = state.heapCursor :=
    valid.allocateObject_address objectAllocation
  have middleExtent : middle.heapCursor = word.value + align8 (headerBytes + 8) :=
    MemoryState.allocateObject_extent objectAllocation
  obtain ⟨raw, rawAlloc, _, _, _⟩ :=
    MemoryState.allocateObject_header state middle .natural 8 true
      promotedTagMarker 1 0 0 word objectAllocation
  have rawPost :=
    MemoryState.allocate_spec state raw (align8 (headerBytes + 8)) word rawAlloc
  have heapValid :=
    (allocatePromotedTag_objectRel state heap (initialWitness #[] #[]) n word valid allocated).1
  have heapCursorEq : heap.heapCursor = state.heapCursor + align8 (headerBytes + 8) := by
    rw [cursorEq, middleExtent, freshAddress]
  have withinAddressSpace : heap.heapCursor ≤ wordModulus := by
    rw [cursorEq, middleExtent]
    simpa [align8_align8] using rawPost.endWithinAddressSpace
  exact ⟨heapCursorEq, heapValid, withinAddressSpace⟩

/-- A successful `encodeTagged` advances the heap cursor by exactly
`ObjectBoundary.Shape.tagBytes n`, preserves `FrontierInvariant`, and keeps the
resulting cursor within `wordModulus`. In the promoted branch all three follow
from `FrontierInvariant` alone. The zero-byte budget supplies
the initial `state.heapCursor ≤ wordModulus` bound for the unallocated immediate
branch. -/
theorem encodeTagged_success_extent
    {state heap : MemoryState} {n : UInt64} {word : Word32}
    (valid : state.FrontierInvariant)
    (budget0 : state.AddressSpaceBudget 0)
    (encoded : encodeTagged state n = .ok (heap, word)) :
    heap.heapCursor = state.heapCursor + ObjectBoundary.Shape.tagBytes n ∧
      heap.FrontierInvariant ∧
      heap.heapCursor ≤ wordModulus := by
  by_cases fits : n.toNat ≤ maxImmediatePayload
  · simp only [encodeTagged, fits, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at encoded
    obtain ⟨stateEq, _⟩ := encoded
    subst stateEq
    refine ⟨?_, valid, ?_⟩
    · simp only [ObjectBoundary.Shape.tagBytes, fits, ↓reduceIte, Nat.add_zero]
    · simpa only [Nat.add_zero] using budget0.endWithinAddressSpace
  · simp only [encodeTagged, fits, ↓reduceDIte] at encoded
    obtain ⟨cursorEq, heapValid, withinAddressSpace⟩ :=
      allocatePromotedTag_success_extent valid encoded
    refine ⟨?_, heapValid, withinAddressSpace⟩
    simp only [ObjectBoundary.Shape.tagBytes, fits, ↓reduceIte]
    exact cursorEq

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
