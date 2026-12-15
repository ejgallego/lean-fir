import FirTalos.ConcreteRuntime

/-! Heap-cursor exhaustion bound for concrete `partialApplyStep` on `project`.

Production `allocateClosure` reserves `(ClosureLayout.ofCaptures #[.tobject]).allocationBytes`,
which evaluates to `align8 (headerBytes + 8) = 40` bytes, and `MemoryState.allocate`
requires `align8 heapCursor + 40 ≤ wordModulus` (equivalent to `heapCursor + 40 ≤ wordModulus`
since both `40` and `wordModulus` are multiples of `8`). Any concrete store whose heap cursor
lacks 40 bytes of wasm32 address-space headroom therefore fails `partialApplyStep` without
returning, trapping with `MemoryError.addressSpaceExhausted` once argument decoding and closure
table lookups pass. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

private theorem allocateClosure_heapCursor_le
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {function : Name} {arity : Nat}
    {fields : Array AbiKind} {captures : Array LaneValue}
    {word : Word32}
    (allocated : allocateClosure state dispatch descriptors function arity fields captures =
      .ok (heap, word)) :
    state.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes ≤ wordModulus := by
  unfold allocateClosure at allocated
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at allocated
  split at allocated <;> try contradiction
  split at allocated <;> try contradiction
  cases hTarget : closureTargetId dispatch function <;> rw [hTarget] at allocated <;>
    try contradiction
  cases hDesc : closureDescriptorId descriptors fields <;> rw [hDesc] at allocated <;>
    try contradiction
  cases hArity : uint32Field "closure arity" arity <;> rw [hArity] at allocated <;>
    try contradiction
  cases hFixed : uint32Field "closure fixed count" captures.size <;> rw [hFixed] at allocated <;>
    try contradiction
  dsimp only at allocated
  cases hObj : state.allocateObject .closure
      ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) false
      _ _ _ _ with
  | error _ =>
      rw [hObj] at allocated
      simp [liftMemory] at allocated
  | ok pair =>
      rcases pair with ⟨middle, address⟩
      obtain ⟨raw, hAlloc, _, _, _⟩ :=
        MemoryState.allocateObject_header state middle .closure
          ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) false
          _ _ _ _ address hObj
      have post := MemoryState.allocate_spec state raw _ address hAlloc
      have hMin : headerBytes ≤ (ClosureLayout.ofCaptures fields).allocationBytes :=
        Nat.le_trans (Nat.le_add_right _ _) (align8_ge _)
      have hSub :
          headerBytes + ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) =
            (ClosureLayout.ofCaptures fields).allocationBytes :=
        Nat.add_sub_of_le hMin
      have hEnd := post.endWithinAddressSpace
      rw [post.addressValue, hSub, align8_align8] at hEnd
      have hCursor := align8_ge state.heapCursor
      have hBytes := align8_ge (ClosureLayout.ofCaptures fields).allocationBytes
      omega

/-- Any successful concrete `partialApplyStep` for `project` capturing one
`.tobject` requires at least 40 bytes of wasm32 address-space headroom at
`st.host.runtime.heap.heapCursor`. -/
theorem partialApplyStep_project_return_heapCursor_le
    {st live : Wasm.Store Host} {ax : Wasm.Value} {result : List Wasm.Value}
    (returned : partialApplyStep `project 2 1 #[.tobject] .tobject st [ax] =
      .Return result live) :
    st.host.runtime.heap.heapCursor + 40 ≤ wordModulus := by
  unfold partialApplyStep at returned
  simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte] at returned
  cases hDecode : decodePhysicalLanes 0 #[.tobject].toList [ax] with
  | error _ =>
      rw [hDecode] at returned
      simp [trap] at returned
  | ok captures =>
      rw [hDecode] at returned
      dsimp only at returned
      cases hAlloc : allocateClosure (clearFailure st).host.runtime.heap
          (clearFailure st).host.closureDispatch
          (clearFailure st).host.closureDescriptors `project 2 #[.tobject]
          captures.toArray with
      | error _ =>
          rw [hAlloc] at returned
          simp [trap] at returned
      | ok pair =>
          rcases pair with ⟨_, _⟩
          have hLe := allocateClosure_heapCursor_le hAlloc
          simpa [clearFailure, ClosureLayout.ofCaptures, headerBytes, target, align8] using hLe

/-- When the captured operand is an `i32` lane and the closure tables resolve
`project` and `#[.tobject]`, a heap cursor lacking 40 bytes traps specifically
with `MemoryError.addressSpaceExhausted (align8 heapCursor + 40)`. -/
theorem partialApplyStep_project_trap_addressSpaceExhausted
    {st : Wasm.Store Host} (bits : UInt32) {targetId descriptorId : UInt32}
    (hasTarget : closureTargetId st.host.closureDispatch `project = .ok targetId)
    (hasDescriptor :
      closureDescriptorId st.host.closureDescriptors #[.tobject] = .ok descriptorId)
    (insufficient : wordModulus < st.host.runtime.heap.heapCursor + 40) :
    partialApplyStep `project 2 1 #[.tobject] .tobject st [.i32 bits] =
      trap (clearFailure st)
        (.runtime (.target (.memory
          (.addressSpaceExhausted (align8 st.host.runtime.heap.heapCursor + 40))))) := by
  have hExceed : wordModulus < align8 st.host.runtime.heap.heapCursor + 40 := by
    have hGe := align8_ge st.host.runtime.heap.heapCursor
    omega
  have hArity : uint32Field "closure arity" 2 = .ok (UInt32.ofNat 2) := by
    unfold uint32Field
    rw [ite_eq_left (by decide)]
  have hFixed : uint32Field "closure fixed count" 1 = .ok (UInt32.ofNat 1) := by
    unfold uint32Field
    rw [ite_eq_left (by decide)]
  have hAlloc40 :
      st.host.runtime.heap.allocate 40 =
        .error (.addressSpaceExhausted (align8 st.host.runtime.heap.heapCursor + 40)) := by
    unfold MemoryState.allocate
    have hMin : ¬ (40 < headerBytes) := by decide
    have hAlign40 : align8 40 = 40 := rfl
    simp only [hMin, ↓reduceIte, hAlign40, hExceed, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  have hAllocObj :
      st.host.runtime.heap.allocateObject .closure 8 false
          targetId (UInt32.ofNat 2) (UInt32.ofNat 1) descriptorId =
        .error (.addressSpaceExhausted (align8 st.host.runtime.heap.heapCursor + 40)) := by
    unfold MemoryState.allocateObject
    have hBytes : align8 (headerBytes + 8) = 40 := rfl
    simp only [hBytes, Bind.bind, Except.bind]
    rw [hAlloc40]
  have hAllocClosure :
      allocateClosure (clearFailure st).host.runtime.heap
          (clearFailure st).host.closureDispatch
          (clearFailure st).host.closureDescriptors `project 2 #[.tobject]
          #[.word32 (Word32.ofUInt32 bits)] =
        .error (.target (.addressSpaceExhausted (align8 st.host.runtime.heap.heapCursor + 40))) := by
    unfold allocateClosure
    have hLayout : (ClosureLayout.ofCaptures #[.tobject]).allocationBytes - headerBytes = 8 := rfl
    have hSize1 : (#[.tobject] : Array AbiKind).size = 1 := rfl
    have hSize2 : (#[LaneValue.word32 (Word32.ofUInt32 bits)] : Array LaneValue).size = 1 := rfl
    simp only [clearFailure, Bind.bind, Except.bind,
      hSize1, hSize2, ↓reduceIte, hasTarget, hasDescriptor, hArity, hFixed,
      show (1 : Nat) < 2 by decide, hLayout, hAllocObj, liftMemory, ConcreteError.ofMemory]
  unfold partialApplyStep
  simp only [List.length_cons, List.length_nil, Nat.zero_add, ↓reduceIte]
  have hDecode :
      decodePhysicalLanes 0 #[.tobject].toList [.i32 bits] =
        .ok [.word32 (Word32.ofUInt32 bits)] := rfl
  rw [hDecode]
  dsimp only
  rw [hAllocClosure]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
