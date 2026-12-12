import FirBlueprint.Targets.UnifiedGetRepeated
import FirBlueprint.Targets.UnifiedNaturalAllocation

/-! Build a resident Array directly from its elements. Its logical
length may be smaller than the physical capacity. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Targets (NatArgument)


open private mappedObject from FirBlueprint.Targets.ArrayFragmentPreservation
open private natWord natValue immediateRelated from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.RetainedRead

theorem allocate {state : MemoryState} (valid : state.FrontierInvariant)
    (words : Array Word32) {capacity : Nat} (space : words.size ≤ capacity)
    (budget : state.AddressSpaceBudget (residentArrayAllocationBytes capacity)) :
    capacity < UInt32.size ∧ ∃ result address,
      allocateResidentArray state words capacity = .ok (result, address) ∧
      address.value = state.heapCursor ∧
      result.heapCursor = state.heapCursor + residentArrayAllocationBytes capacity := by
  have cap := (emptyArrayAllocation_of_budget valid capacity _ budget (Nat.le_refl _)).1
  have size := Nat.lt_of_le_of_lt space cap
  obtain ⟨mid, address, made⟩ :=
    state.allocateObject_eq_ok_of_capacity .opaque
      (target.semanticSlotBytes * capacity) false residentArrayMarker (UInt32.ofNat words.size)
      (UInt32.ofNat capacity) 0 valid.cursorAligned
      (budget.allocationCapacity (by simp [residentArrayAllocationBytes]))
  have extent := MemoryState.allocateObject_extent made
  have room : objectFieldAddress address.value (0 + words.toList.length) ≤ mid.memory.size := by
    refine Nat.le_trans ?_ (valid.allocateObject made).cursorInBounds
    rw [extent, objectFieldAddress, Array.length_toList, Nat.zero_add, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ space) _) (align8_ge _)) _
  obtain ⟨mem, written, _⟩ := writeObjectFields_spec mid.memory address.value 0 words.toList room
  refine ⟨cap, {mid with memory := mem}, address, ?_, valid.allocateObject_address made, ?_⟩
  · simp [allocateResidentArray, space, uint32Field, cap, size, made,
      liftMemory, written, Bind.bind, Except.bind, pure, Except.pure]
  · change mid.heapCursor = _
    rw [extent, valid.allocateObject_address made]
    rfl

abbrev Small := Fin (maxImmediatePayload + 1)

def encode (x : Small) : Word32 := natWord x.val (Nat.le_of_lt_succ x.isLt)
def elements (xs : Array Small) := xs.map fun x => natValue x.val

/-- Use the receiver itself as the out-of-range fallback. Preload
the count by retaining the newly allocated array an additional number
of times with a single actual host operation. -/
def prepare (c : UnifiedCompilation) (xs : Array Small) (capacity extra : Nat) :
    Option (Wasm.Store Host × Word32) := do
  let st := initialStore c.symbolic c.target.wasmModule unifiedProvider
  let (heap, address) ← (allocateResidentArray st.host.runtime.heap (xs.map encode) capacity).toOption
  let final ← (incrementReference heap address extra true).toOption
  return (replaceHeap st final, address)

def source (xs : Array Small) (capacity extra : Nat) : RuntimeState :=
  {heap := [(0, {semanticArrayCell (elements xs) capacity with rc := 1 + extra})],
   nextLocation := 1}

private theorem each (xs : Array Small) (w : RefinementWitness) (i : Nat) (v : Value)
    (found : (elements xs)[i]? = some v) :
    ∃ word, (xs.map encode)[i]? = some word ∧ ValueRel w .tobject (.word32 word) v := by
  cases item : xs[i]? with
  | none => simp [elements, Array.getElem?_map, item] at found
  | some x =>
    simp [elements, Array.getElem?_map, item] at found
    subst v
    exact ⟨encode x, by simp [Array.getElem?_map, item], immediateRelated w (Nat.le_of_lt_succ x.isLt)⟩

theorem prepare_ok (c : UnifiedCompilation) (xs : Array Small) {capacity extra : Nat}
    (size : xs.size ≤ capacity) (room : heapBase + residentArrayAllocationBytes capacity ≤ wordModulus)
    (count : 1 + extra < UInt32.size) :
    ∃ st address w, prepare c xs capacity extra = some (st, address) ∧
      st.host.externals = unifiedProvider ∧
      LiveHeapRel st.host.runtime.heap w (source xs capacity extra) ∧
      ValueRel w .tobject (.word32 address) (.object (.heap 0)) ∧
      w.promotedTags = [] ∧ w.locations.lookup? 0 = some address ∧ address.value = heapBase ∧
      st.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes capacity ∧
      st.host.runtime.trace.size = 0 := by
  let start := initialStore c.symbolic c.target.wasmModule unifiedProvider
  have state := UnifiedFragment.fresh c.symbolic c.target.wasmModule room
  obtain ⟨cap, heap, address, alloc, base, cursor⟩ :=
    allocate state.related.heap.frontier (xs.map encode) (by simpa) state.budget
  obtain ⟨_, _, post, repr, _⟩ := allocateResidentArray_liveHeapRel _ _ _ _ _ (elements xs)
    capacity _ state.related.heap (by simp [elements]) (by simpa [elements])
      (by simpa [elements] using size.trans_lt cap) cap (each xs _) alloc
  have receiver := repr.object_to_tobject
  have mapped := mappedObject receiver
  obtain ⟨final, t, inc, semantic, result, used, _⟩ :=
    post.incrementReference_refines_with_capacity (cell := semanticArrayCell (elements xs) capacity)
      mapped rfl rfl extra count true
  have eq : incValue (semanticArrayResult {} (elements xs) capacity) (.object (.heap 0)) extra true =
      .ok (source xs capacity extra) := by rfl
  cases Except.ok.inj (eq.symm.trans semantic)
  refine ⟨replaceHeap start final, address, _, ?_, rfl, result, receiver, rfl, mapped, base, ?_, rfl⟩
  · simp only [prepare, alloc, inc, Except.toOption, Bind.bind, Option.bind_some]; rfl
  · exact used.trans cursor

def selectedValue (xs : Array Small) (index : Small) : Value :=
  (elements xs)[index.val]?.getD (.object (.heap 0))

def allowance (xs : Array Small) (index : Small) (extra : Nat) : Option Nat :=
  if index.val < xs.size then none else some (UInt32.size - 2 - extra)

theorem selection {xs : Array Small} {capacity extra : Nat}
    {w : RefinementWitness} {addr : Word32} (index : Small)
    (size : xs.size ≤ capacity) (count : 1 + extra < UInt32.size)
    (receiver : ValueRel w .tobject (.word32 addr) (.object (.heap 0))) :
    Selected (source xs capacity extra) w (request addr addr (encode index)) (selectedValue xs index) ∧
      Credits (source xs capacity extra) (selectedValue xs index) (allowance xs index extra) := by
  constructor
  · have arg : NatArgument (source xs capacity extra) (natValue index.val) index.val := by
      have small := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ index.isLt)
        (by decide : maxImmediatePayload < UInt64.size)
      simpa only [UInt64.toNat_ofNat_of_lt' small] using
        (NatArgument.tagged (before := source xs capacity extra) (UInt64.ofNat index.val))
    have arr : LiveArray (source xs capacity extra) 0
        {semanticArrayCell (elements xs) capacity with rc := 1 + extra} (elements xs) capacity :=
      ⟨rfl, rfl, rfl, by simpa [elements]⟩
    exact .read arr arg receiver receiver (immediateRelated w (Nat.le_of_lt_succ index.isLt))
      rfl rfl rfl
  · unfold selectedValue allowance
    split
    · rename_i inside
      rw [elements, Array.getElem?_map, Array.getElem?_eq_getElem inside]
      exact .tagged
    · rename_i outside
      rw [elements, Array.getElem?_map, Array.getElem?_eq_none (Nat.le_of_not_gt outside)]
      exact .ordinary {semanticArrayCell (elements xs) capacity with rc := 1 + extra}
        rfl rfl rfl (by change 1 + extra + (UInt32.size - 2 - extra) + 1 = UInt32.size; omega)

theorem ready (c : UnifiedCompilation) (xs : Array Small) (index : Small) {capacity extra : Nat}
    (size : xs.size ≤ capacity) (room : heapBase + residentArrayAllocationBytes capacity ≤ wordModulus)
    (count : 1 + extra < UInt32.size) :
    ∃ st address w, prepare c xs capacity extra = some (st, address) ∧
      Ready st w (request address address (encode index)) (selectedValue xs index)
        (allowance xs index extra) ∧
      w.promotedTags = [] ∧ w.locations.lookup? 0 = some address ∧ address.value = heapBase ∧
      st.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes capacity ∧
      st.host.runtime.trace.size = 0 := by
  obtain ⟨st, addr, w, made, installed, related, receiver, tags, mapped, base, cursor, events⟩ :=
    prepare_ok c xs size room count
  obtain ⟨read, credit⟩ := selection index size count receiver
  exact ⟨st, addr, w, made, ⟨installed, _, related, read, credit⟩, tags, mapped, base, cursor, events⟩


end FirBlueprint.Targets.UnifiedFragment.RetainedRead
