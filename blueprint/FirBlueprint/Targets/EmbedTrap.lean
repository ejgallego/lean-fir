import FirBlueprint.Targets.EmbedBase

open Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

/-- Encoding an oversized semantic tagged payload when fewer than 40 bytes of
wasm32 address space remain fails specifically with
`MemoryError.addressSpaceExhausted (align8 state.heapCursor + 40)`. -/
theorem encodeTagged_error_addressSpaceExhausted
    (state : MemoryState) (n : UInt64)
    (large : maxImmediatePayload < n.toNat)
    (insufficient : wordModulus < state.heapCursor + 40) :
    encodeTagged state n =
      .error (.target (.addressSpaceExhausted (align8 state.heapCursor + 40))) := by
  have hExceed : wordModulus < align8 state.heapCursor + 40 := by
    have hGe := align8_ge state.heapCursor
    omega
  have hAlloc40 :
      state.allocate 40 =
        .error (.addressSpaceExhausted (align8 state.heapCursor + 40)) := by
    unfold MemoryState.allocate
    have hMin : ¬ (40 < headerBytes) := by decide
    have hAlign40 : align8 40 = 40 := rfl
    simp only [hMin, ↓reduceIte, hAlign40, hExceed, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  have hAllocObj :
      state.allocateObject .natural 8 true promotedTagMarker 1 =
        .error (.addressSpaceExhausted (align8 state.heapCursor + 40)) := by
    unfold MemoryState.allocateObject
    have hBytes : align8 (headerBytes + 8) = 40 := rfl
    simp only [hBytes, Bind.bind, Except.bind]
    rw [hAlloc40]
  have hNotFits : ¬ (n.toNat ≤ maxImmediatePayload) := Nat.not_le.mpr large
  unfold encodeTagged allocatePromotedTag
  simp only [hNotFits, ↓reduceDIte, hAllocObj, liftMemory, ConcreteError.ofMemory,
    Bind.bind, Except.bind]

/-- Embedding an oversized tagged payload into a `.tagged` lane fails when
fewer than 40 bytes of wasm32 address space remain. -/
theorem embedLane?_tagged_none_of_addressSpaceExhausted
    (state : MemoryState) (n : UInt64)
    (large : maxImmediatePayload < n.toNat)
    (insufficient : wordModulus < state.heapCursor + 40) :
    embedLane? state .tagged (.object (.tagged n)) = none := by
  simp only [embedLane?, encodeTagged_error_addressSpaceExhausted state n large insufficient]

/-- Embedding an oversized tagged payload into a `.tobject` lane fails when
fewer than 40 bytes of wasm32 address space remain. -/
theorem embedLane?_tobject_none_of_addressSpaceExhausted
    (state : MemoryState) (n : UInt64)
    (large : maxImmediatePayload < n.toNat)
    (insufficient : wordModulus < state.heapCursor + 40) :
    embedLane? state .tobject (.object (.tagged n)) = none := by
  simp only [embedLane?, encodeTagged_error_addressSpaceExhausted state n large insufficient]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
