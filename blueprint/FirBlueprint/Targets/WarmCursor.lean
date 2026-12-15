import FirBlueprint.Targets.PairCaptureStore

/-! Generalized closure-capture cursor and witness-extension theorem for an
arbitrary warm concrete store and refinement witness. -/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

open PairProgram

private theorem allocateClosure_cursor_lt_wordModulus
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {function : Name} {arity : Nat}
    {fields : Array AbiKind} {captures : Array LaneValue}
    {address : Word32}
    (allocated : allocateClosure state dispatch descriptors function arity fields captures =
      .ok (heap, address)) :
    state.heapCursor < wordModulus := by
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
  | error => rw [hObj] at allocated; contradiction
  | ok pair =>
    rcases pair with ⟨middle, objAddr⟩
    obtain ⟨raw, hRaw, _, _, _⟩ :=
      MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ hObj
    have post := MemoryState.allocate_spec _ _ _ _ hRaw
    exact Nat.lt_of_le_of_lt (align8_ge _) (post.addressValue ▸ objAddr.isLt)

private theorem cursor_lt_wordModulus_of_partialApplyStep
    {function : Name} {arity fixed : Nat}
    {fields : Array AbiKind} {result : AbiKind}
    {initial next : Wasm.Store Host}
    {args : List Wasm.Value} {v : UInt32}
    (invoked : partialApplyStep function arity fixed fields result initial args =
      .Return [.i32 v] next) :
    initial.host.runtime.heap.heapCursor < wordModulus := by
  unfold partialApplyStep at invoked
  dsimp only at invoked
  split at invoked
  · cases hDecode : decodePhysicalLanes 0 fields.toList args with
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
            rcases pair with ⟨heap, address⟩
            have hAlloc' : allocateClosure initial.host.runtime.heap
                initial.host.closureDispatch initial.host.closureDescriptors
                function arity fields captures.toArray = .ok (heap, address) := by
              simpa [clearFailure] using hAlloc
            exact allocateClosure_cursor_lt_wordModulus hAlloc'
  · simp [trap] at invoked

private theorem word32_value_eq_of_uint32_eq {word : Word32} {n : Nat}
    (hn : n < wordModulus)
    (h : UInt32.ofNat word.value = UInt32.ofNat n) :
    word.value = n := by
  have hval : (Word32.ofUInt32 (UInt32.ofNat word.value)).value =
      (Word32.ofUInt32 (UInt32.ofNat n)).value :=
    congrArg (fun u => (Word32.ofUInt32 u).value) h
  rw [Word32.ofUInt32_ofNat_value] at hval
  have hlt : n < 4294967296 := by simpa [wordModulus] using hn
  simpa [Word32.ofUInt32, Nat.mod_eq_of_lt hlt] using hval

/-- Any successful capture invocation of `partialApplyStep `project 2 1 #[.tobject] .tobject`
on an arbitrary store satisfying `FrontierInvariant` returns the concrete word at
`initial.host.runtime.heap.heapCursor`, advances the heap cursor by `40` bytes,
and yields exact location-`0` and closure-descriptor lookups in the extended
refinement witness. -/
theorem warm_cursor
    (w : RefinementWitness)
    {initial live : Wasm.Store Host} {args : List Wasm.Value} {word : Word32}
    (frontier : initial.host.runtime.heap.FrontierInvariant)
    (invoked :
      partialApplyStep `project 2 1 #[.tobject] .tobject initial args =
        .Return [.i32 (UInt32.ofNat word.value)] live) :
    let w' := w.bindClosure 0 word `project 2 #[.tobject]
    word.value = initial.host.runtime.heap.heapCursor ∧
    live.host.runtime.heap.heapCursor = initial.host.runtime.heap.heapCursor + 40 ∧
    w'.locations.lookup? 0 = some word ∧
    w'.descriptors.lookup? word = some (.closure `project 2 #[.tobject]) := by
  dsimp only
  obtain ⟨_, _, _, _, hCursor, hWord⟩ :=
    Invocation.partialApplyFn_return_store_and_cursor (result := .tobject) frontier invoked
  have hLt := cursor_lt_wordModulus_of_partialApplyStep invoked
  have hAllocBytes : (ClosureLayout.ofCaptures #[.tobject]).allocationBytes = 40 := rfl
  rw [hAllocBytes] at hCursor
  exact ⟨word32_value_eq_of_uint32_eq hLt hWord, hCursor,
    RefinementWitness.lookup_bindClosure_location _ _ _ _ _ _,
    RefinementWitness.lookup_bindClosure_descriptor _ _ _ _ _ _⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
