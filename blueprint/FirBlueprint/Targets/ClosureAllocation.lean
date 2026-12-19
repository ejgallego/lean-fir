import Fir.Wasm.Concrete.ClosureRuntime
import Fir.Wasm.Concrete.NaturalAllocationCorrectness
import FirTalos.ConcreteRuntime
import Fir.Wasm.Concrete.ClosureAllocationCorrectness

/-!
# Successful closure allocation

Recover the encoded metadata, address and extent from allocation itself.
The host equation also identifies the returned word and the updated store.
-/

open Lean Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A successful allocation found both IDs and encoded the arity without
truncation. The tables themselves need no global size bound. -/
theorem allocateClosure_guards
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {function : Name} {arity : Nat}
    {fields : Array AbiKind} {captures : Array LaneValue} {addr : Word32}
    (allocated : allocateClosure state dispatch descriptors function arity fields captures =
      .ok (heap, addr)) :
    ∃ targetId descriptorId,
      fields.size = captures.size ∧ captures.size < arity ∧
      closureTargetId dispatch function = .ok targetId ∧
      closureDescriptorId descriptors fields = .ok descriptorId ∧
      arity < UInt32.size := by
  unfold allocateClosure at allocated
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at allocated
  split at allocated <;> try contradiction
  split at allocated <;> try contradiction
  rename_i count short
  cases target : closureTargetId dispatch function <;> rw [target] at allocated <;>
    try contradiction
  cases layout : closureDescriptorId descriptors fields <;> rw [layout] at allocated <;>
    try contradiction
  cases size : uint32Field "closure arity" arity <;> rw [size] at allocated <;>
    try contradiction
  exact ⟨_, _, count, short, rfl, rfl, (uint32Field_success _ _ _ size).1⟩

/-- A successful closure allocation starts at the aligned cursor. Its
extent is the size of its static layout, even in a store without a
frontier invariant. -/
theorem allocateClosure_extent
    {state heap : MemoryState} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable} {function : Name} {arity : Nat}
    {fields : Array AbiKind} {captures : Array LaneValue} {word : Word32}
    (allocated : allocateClosure state dispatch descriptors function arity fields captures =
      .ok (heap, word)) :
    word.value = align8 state.heapCursor ∧
    heap.heapCursor = word.value + (ClosureLayout.ofCaptures fields).allocationBytes ∧
    heap.heapCursor ≤ wordModulus := by
  obtain ⟨tid, did, count, short, target, descriptor, width⟩ :=
    allocateClosure_guards allocated
  obtain ⟨middle, header, _, cursor⟩ := allocateClosure_decompose state heap dispatch descriptors
    function arity fields captures word tid did count short target descriptor width
    (short.trans width) allocated
  obtain ⟨raw, mem, _, _, _⟩ := MemoryState.allocateObject_header state middle .closure
    ((ClosureLayout.ofCaptures fields).allocationBytes - headerBytes) false _ _ _ _ word header
  have h := MemoryState.allocate_spec state raw _ word mem
  have min : headerBytes ≤ (ClosureLayout.ofCaptures fields).allocationBytes :=
    Nat.le_trans (Nat.le_add_right _ _) (align8_ge _)
  have aligned := align8_eq_of_mod_eq_zero _ (ClosureLayout.ofCaptures_aligned fields)
  rw [cursor, MemoryState.allocateObject_extent header, Nat.add_sub_of_le min, aligned]
  refine ⟨h.addressValue, rfl, ?_⟩
  have bound := h.endWithinAddressSpace
  rw [Nat.add_sub_of_le min, aligned, aligned] at bound
  exact bound

/-- Exact normal form for a returning partial application. The host
clears the failure channel and changes only the heap. -/
theorem partialApplyStep_return_iff
    {fn : Name} {arity fixed : Nat} {fields : Array AbiKind} {kind : AbiKind}
    {st next : Wasm.Store Host} {args res : List Wasm.Value} :
    partialApplyStep fn arity fixed fields kind st args = .Return res next ↔
      ∃ captures heap word, args.length = fixed ∧
        decodePhysicalLanes 0 fields.toList args = .ok captures ∧
        allocateClosure st.host.runtime.heap st.host.closureDispatch
          st.host.closureDescriptors fn arity fields captures.toArray = .ok (heap, word) ∧
        res = [.i32 (UInt32.ofNat word.value)] ∧ next = replaceHeap st heap := by
  unfold partialApplyStep
  simp only [clearFailure]
  constructor
  · intro step
    split at step
    · rename_i len
      cases decoded : decodePhysicalLanes 0 fields.toList args with
      | error _ => simp [decoded, trap] at step
      | ok caps =>
        simp only [decoded] at step
        cases alloc : allocateClosure st.host.runtime.heap st.host.closureDispatch
            st.host.closureDescriptors fn arity fields caps.toArray with
        | error _ => simp [alloc, trap] at step
        | ok pair =>
          obtain ⟨heap, addr⟩ := pair
          rw [alloc] at step
          cases step
          exact ⟨caps, heap, addr, len, rfl, alloc, rfl, rfl⟩
    · simp [trap] at step
  · rintro ⟨caps, heap, addr, len, decoded, alloc, rfl, rfl⟩
    simp only [len, ↓reduceIte, decoded, alloc]
    rfl

/-- With an encoded word as the result, the allocator returns that
exact address. No invariant on the input store is required. -/
theorem partialApplyStep_return_word
    {fn : Name} {arity fixed : Nat} {fields : Array AbiKind} {kind : AbiKind}
    {st next : Wasm.Store Host} {args : List Wasm.Value} {addr : Word32}
    (step : partialApplyStep fn arity fixed fields kind st args =
      .Return [.i32 (UInt32.ofNat addr.value)] next) :
    ∃ captures heap, decodePhysicalLanes 0 fields.toList args = .ok captures ∧
      allocateClosure st.host.runtime.heap st.host.closureDispatch
        st.host.closureDescriptors fn arity fields captures.toArray = .ok (heap, addr) ∧
      next = replaceHeap st heap := by
  obtain ⟨caps, heap, word, _, decoded, alloc, result, state⟩ :=
    partialApplyStep_return_iff.mp step
  have eq := congrArg Word32.ofUInt32 (Wasm.Value.i32.inj (List.cons.inj result).1)
  rw [Word32.ofUInt32_ofNat_value, Word32.ofUInt32_ofNat_value] at eq
  exact ⟨caps, heap, decoded, eq.symm ▸ alloc, state⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
