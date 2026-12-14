import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteRuntime

/-! Store-frame and heap-cursor properties for any successful concrete
`partialApplyFn` host invocation. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem replaceHeap_clearFailure (store : Wasm.Store Host) (heap : MemoryState) :
    replaceHeap (clearFailure store) heap = replaceHeap store heap := by
  simp [replaceHeap, clearFailure]

private theorem partialApplyFn_return_decompose
    {function : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {result : AbiKind}
    {initial next : Wasm.Store Host}
    {args : List Wasm.Value} {v : UInt32}
    (invoked : (partialApplyFn function arity fixed fields result).invoke
      initial args = .Return [.i32 v] next) :
    ∃ captures heap word,
      args.length = fixed ∧
      decodePhysicalLanes 0 fields.toList args = .ok captures ∧
      allocateClosure initial.host.runtime.heap initial.host.closureDispatch
        initial.host.closureDescriptors function arity fields captures.toArray =
        .ok (heap, word) ∧
      v = UInt32.ofNat word.value ∧
      next = replaceHeap initial heap := by
  change partialApplyStep function arity fixed fields result initial args =
    .Return [.i32 v] next at invoked
  unfold partialApplyStep at invoked
  dsimp only at invoked
  split at invoked
  · rename_i hLen
    cases hDecode : decodePhysicalLanes 0 fields.toList args with
    | error _ =>
        rw [hDecode] at invoked
        simp [trap] at invoked
    | ok captures =>
        rw [hDecode] at invoked
        dsimp only at invoked
        cases hAlloc : allocateClosure (clearFailure initial).host.runtime.heap
            (clearFailure initial).host.closureDispatch
            (clearFailure initial).host.closureDescriptors function arity fields
            captures.toArray with
        | error _ =>
            rw [hAlloc] at invoked
            simp [trap] at invoked
        | ok pair =>
            rcases pair with ⟨heap, word⟩
            rw [hAlloc] at invoked
            simp only [Wasm.HostResult.Return.injEq, List.cons.injEq, Wasm.Value.i32.injEq,
              and_true] at invoked
            rcases invoked with ⟨hv, hNext⟩
            have hAlloc' : allocateClosure initial.host.runtime.heap
                initial.host.closureDispatch initial.host.closureDescriptors
                function arity fields captures.toArray = .ok (heap, word) := by
              simpa [clearFailure] using hAlloc
            refine ⟨captures, heap, word, hLen, rfl, hAlloc', hv.symm, ?_⟩
            rw [← hNext, replaceHeap_clearFailure]
  · simp [trap] at invoked

private theorem allocateClosure_heapCursor_of_frontier
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {function : Name} {arity : Nat}
    {fields : Array AbiKind} {captures : Array LaneValue}
    {word : Word32}
    (frontier : state.FrontierInvariant)
    (allocated : allocateClosure state dispatch descriptors function arity fields captures =
      .ok (heap, word)) :
    word.value = state.heapCursor ∧
    heap.heapCursor = state.heapCursor + (ClosureLayout.ofCaptures fields).allocationBytes := by
  unfold allocateClosure at allocated
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at allocated
  split at allocated <;> try contradiction
  split at allocated <;> try contradiction
  cases hTarget : closureTargetId dispatch function <;> rw [hTarget] at allocated <;>
    try contradiction
  rename_i targetId
  cases hDesc : closureDescriptorId descriptors fields <;> rw [hDesc] at allocated <;>
    try contradiction
  rename_i descriptorId
  cases hArity : uint32Field "closure arity" arity <;> rw [hArity] at allocated <;>
    try contradiction
  rename_i arityField
  cases hFixed : uint32Field "closure fixed count" captures.size <;> rw [hFixed] at allocated <;>
    try contradiction
  rename_i fixedField
  dsimp only at allocated
  cases hObj : state.allocateObject .closure
      ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) false
      targetId arityField fixedField descriptorId with
  | error => rw [hObj] at allocated; contradiction
  | ok pair =>
    rcases pair with ⟨middle, address⟩
    rw [hObj] at allocated
    simp only [liftMemory] at allocated
    cases written : middle.memory.writeClosureCaptures address.value 0
        (fields.toList.zip captures.toList) with
    | error => rw [written] at allocated; contradiction
    | ok =>
      rw [written] at allocated
      cases allocated
      have base := frontier.allocateObject_address hObj
      have min : headerBytes ≤ (ClosureLayout.ofCaptures fields).allocationBytes :=
        Nat.le_trans (Nat.le_add_right _ _) (align8_ge _)
      have aligned := align8_eq_of_mod_eq_zero _ (ClosureLayout.ofCaptures_aligned fields)
      refine ⟨base, ?_⟩
      change middle.heapCursor = _
      rw [MemoryState.allocateObject_extent hObj, base, Nat.add_sub_of_le min, aligned]

/-- Any successful concrete `partialApplyFn` host invocation only updates the
heap (via `replaceHeap`), leaving concrete runtime globals, Wasm globals, and
the installed external implementation unchanged. -/
theorem partialApplyFn_return_replaceHeap
    {function : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {result : AbiKind}
    {initial next : Wasm.Store Host}
    {args : List Wasm.Value} {v : UInt32}
    (invoked : (partialApplyFn function arity fixed fields result).invoke
      initial args = .Return [.i32 v] next) :
    (∃ heap, next = replaceHeap initial heap) ∧
    next.host.runtime.globals = initial.host.runtime.globals ∧
    next.globals = initial.globals ∧
    next.host.externals = initial.host.externals := by
  obtain ⟨_, heap, _, _, _, _, _, hNext⟩ := partialApplyFn_return_decompose invoked
  subst hNext
  exact ⟨⟨heap, rfl⟩, rfl, rfl, rfl⟩

/-- Under `initial.host.runtime.heap.FrontierInvariant`, any successful concrete
`partialApplyFn` host invocation replaces only the heap, preserves concrete
runtime globals, Wasm globals, and externals, returns the old frontier word, and
advances the heap cursor by exactly `(ClosureLayout.ofCaptures fields).allocationBytes`. -/
theorem partialApplyFn_return_store_and_cursor
    {function : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {result : AbiKind}
    {initial next : Wasm.Store Host}
    {args : List Wasm.Value} {v : UInt32}
    (frontier : initial.host.runtime.heap.FrontierInvariant)
    (invoked : (partialApplyFn function arity fixed fields result).invoke
      initial args = .Return [.i32 v] next) :
    (∃ heap,
      next = replaceHeap initial heap ∧
      heap.heapCursor =
        initial.host.runtime.heap.heapCursor +
          (ClosureLayout.ofCaptures fields).allocationBytes) ∧
    next.host.runtime.globals = initial.host.runtime.globals ∧
    next.globals = initial.globals ∧
    next.host.externals = initial.host.externals ∧
    next.host.runtime.heap.heapCursor =
      initial.host.runtime.heap.heapCursor +
        (ClosureLayout.ofCaptures fields).allocationBytes ∧
    v = UInt32.ofNat initial.host.runtime.heap.heapCursor := by
  obtain ⟨_, heap, word, _, _, hAlloc, hv, hNext⟩ := partialApplyFn_return_decompose invoked
  obtain ⟨hWord, hCursor⟩ := allocateClosure_heapCursor_of_frontier frontier hAlloc
  subst hNext
  refine ⟨⟨heap, rfl, hCursor⟩, rfl, rfl, rfl, hCursor, ?_⟩
  rw [hv, hWord]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
