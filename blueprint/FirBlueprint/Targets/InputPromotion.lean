import Fir.Wasm.Concrete.PromotedTagCorrectness
import FirTalos.ConcreteRuntime

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem encodeTagged_promoted_of_capacity
    (state : MemoryState) (payload : UInt64) (remainingBytes : Nat)
    (valid : state.FrontierInvariant)
    (tooLarge : maxImmediatePayload < payload.toNat)
    (budget : state.AddressSpaceBudget remainingBytes)
    (fits : align8 (headerBytes + 8) ≤ remainingBytes) :
    ∃ result word,
      encodeTagged state payload = .ok (result, word) ∧
      word.value = state.heapCursor ∧
      result.heapCursor = state.heapCursor + align8 (headerBytes + 8) ∧
      result.AddressSpaceBudget (remainingBytes - align8 (headerBytes + 8)) := by
  have capacity : state.AllocationCapacity (align8 (headerBytes + 8)) := by
    exact budget.allocationCapacity (by simpa using fits)
  obtain ⟨middle, address, objectAllocation⟩ :=
    state.allocateObject_eq_ok_of_capacity .natural 8 true promotedTagMarker 1 0 0
      valid.cursorAligned capacity
  have middleValid := valid.allocateObject objectAllocation
  have freshAddress := valid.allocateObject_address objectAllocation
  have middleExtent := MemoryState.allocateObject_extent objectAllocation
  have middleBudget :
      middle.AddressSpaceBudget (remainingBytes - align8 (headerBytes + 8)) :=
    budget.allocateObject valid.cursorAligned fits objectAllocation
  have payloadInBounds : address.value + headerBytes + 7 < middle.memory.size := by
    have cursorInBounds := middleValid.cursorInBounds
    rw [middleExtent] at cursorInBounds
    simp [headerBytes, align8] at cursorInBounds ⊢
    omega
  obtain ⟨lowMemory, lowWrite, lowSize, _, _, _, _, _⟩ :=
    LinearMemory.writeUInt32_spec middle.memory (address.value + headerBytes)
      payload.toUInt32 (by omega)
  obtain ⟨finalMemory, highWrite, _, _, _, _, _, _⟩ :=
    LinearMemory.writeUInt32_spec lowMemory (address.value + headerBytes + 4)
      (payload >>> (32 : UInt64)).toUInt32 (by omega)
  have payloadWrite :
      middle.memory.writeUInt64 (address.value + headerBytes) payload =
        .ok finalMemory := by
    unfold LinearMemory.writeUInt64
    rw [lowWrite]
    exact highWrite
  let result : MemoryState := { middle with memory := finalMemory }
  have promoted : allocatePromotedTag state payload = .ok (result, address) := by
    unfold allocatePromotedTag
    rw [objectAllocation]
    change (do
      let memory ← liftMemory <|
        middle.memory.writeUInt64 (address.value + headerBytes) payload
      return ({ middle with memory }, address)) = .ok (result, address)
    rw [payloadWrite]
    rfl
  have notFits : ¬ payload.toNat ≤ maxImmediatePayload := Nat.not_le.mpr tooLarge
  have encoded : encodeTagged state payload = .ok (result, address) := by
    unfold encodeTagged
    rw [dite_eq_right notFits]
    exact promoted
  refine ⟨result, address, encoded, freshAddress, ?_, ?_⟩
  · change middle.heapCursor = state.heapCursor + align8 (headerBytes + 8)
    rw [middleExtent, freshAddress]
  · exact middleBudget.of_heapCursor_eq rfl

private theorem wasm_i32_ne_of_word32_ne
    {word₁ word₂ : Word32} (different : word₁ ≠ word₂) :
    Wasm.Value.i32 (UInt32.ofNat word₁.value) ≠
      Wasm.Value.i32 (UInt32.ofNat word₂.value) := by
  intro equal
  have uintEq : UInt32.ofNat word₁.value = UInt32.ofNat word₂.value :=
    Wasm.Value.i32.inj equal
  have wordEq : word₁ = word₂ := by
    have lifted := congrArg Word32.ofUInt32 uintEq
    simpa [Word32.ofUInt32_ofNat_value] using lifted
  exact different wordEq

/-- Two successive production `encodeTagged` calls for any out-of-range tagged
payload allocate two distinct concrete heap words that both refine the same
semantic tagged value under a common well-formed final witness and live-heap
refinement to the unchanged semantic runtime. -/
theorem encodeTagged_nonunique_physical_representations
    {heap₀ : MemoryState} {w₀ : RefinementWitness} {rt : RuntimeState}
    (payload : UInt64)
    (tooLarge : maxImmediatePayload < payload.toNat)
    (related₀ : LiveHeapRel heap₀ w₀ rt)
    (budget₀ : heap₀.AddressSpaceBudget (2 * align8 (headerBytes + 8))) :
    ∃ heap₁ heap₂ word₁ word₂ w₂,
      encodeTagged heap₀ payload = .ok (heap₁, word₁) ∧
      encodeTagged heap₁ payload = .ok (heap₂, word₂) ∧
      word₁ ≠ word₂ ∧
      Wasm.Value.i32 (UInt32.ofNat word₁.value) ≠
        Wasm.Value.i32 (UInt32.ofNat word₂.value) ∧
      w₀.Extends w₂ ∧
      ClosureAllocationsPersistent w₀ w₂ ∧
      w₂.WellFormed ∧
      LiveHeapRel heap₂ w₂ rt ∧
      PhysicalValueRel w₂ .tobject (.i32 (UInt32.ofNat word₁.value))
        (.object (.tagged payload)) ∧
      PhysicalValueRel w₂ .tobject (.i32 (UInt32.ofNat word₂.value))
        (.object (.tagged payload)) ∧
      PhysicalValueRel w₂ .tagged (.i32 (UInt32.ofNat word₁.value))
        (.object (.tagged payload)) ∧
      PhysicalValueRel w₂ .tagged (.i32 (UInt32.ofNat word₂.value))
        (.object (.tagged payload)) := by
  obtain ⟨heap₁, word₁, encoded₁, addr₁, cursor₁, budget₁⟩ :=
    encodeTagged_promoted_of_capacity heap₀ payload (2 * align8 (headerBytes + 8))
      related₀.frontier tooLarge budget₀ (by omega)
  obtain ⟨w₁, ext₁, persist₁, related₁, val₁⟩ :=
    encodeTagged_liveHeapRel_extends heap₀ heap₁ w₀ rt payload word₁
      related₀ encoded₁
  have budget₁' : heap₁.AddressSpaceBudget (align8 (headerBytes + 8)) := by
    have eqRem : 2 * align8 (headerBytes + 8) - align8 (headerBytes + 8) =
        align8 (headerBytes + 8) := by omega
    simpa [eqRem] using budget₁
  obtain ⟨heap₂, word₂, encoded₂, addr₂, _, _⟩ :=
    encodeTagged_promoted_of_capacity heap₁ payload (align8 (headerBytes + 8))
      related₁.frontier tooLarge budget₁' (Nat.le_refl _)
  obtain ⟨w₂, ext₂, persist₂, related₂, val₂⟩ :=
    encodeTagged_liveHeapRel_extends heap₁ heap₂ w₁ rt payload word₂
      related₁ encoded₂
  have wordsNe : word₁ ≠ word₂ := by
    intro equal
    have valEq : word₁.value = word₂.value := congrArg Word32.value equal
    rw [addr₁, addr₂, cursor₁] at valEq
    simp [headerBytes, align8] at valEq
  have val₁Final :
      ValueRel w₂ .tobject (.word32 word₁) (.object (.tagged payload)) :=
    val₁.witnessExtension ext₂
  exact ⟨heap₁, heap₂, word₁, word₂, w₂,
    encoded₁, encoded₂, wordsNe, wasm_i32_ne_of_word32_ne wordsNe,
    ext₁.trans ext₂, persist₁.trans persist₂, related₂.witnessWellFormed,
    related₂,
    .word32 val₁Final,
    .word32 val₂,
    .word32 val₁Final.tobject_tagged_to_tagged,
    .word32 val₂.tobject_tagged_to_tagged⟩

/-- Starting from the initial empty concrete and semantic heaps, any tagged
payload above `maxImmediatePayload` immediately admits two distinct physical
representations constructed solely via production `encodeTagged`. -/
theorem encodeTagged_nonunique_physical_representations_initial
    (dispatch : ClosureDispatchTable) (descriptors : ClosureDescriptorTable)
    (payload : UInt64)
    (tooLarge : maxImmediatePayload < payload.toNat) :
    ∃ heap₁ heap₂ word₁ word₂ w₂,
      encodeTagged MemoryState.initial payload = .ok (heap₁, word₁) ∧
      encodeTagged heap₁ payload = .ok (heap₂, word₂) ∧
      word₁ ≠ word₂ ∧
      Wasm.Value.i32 (UInt32.ofNat word₁.value) ≠
        Wasm.Value.i32 (UInt32.ofNat word₂.value) ∧
      (initialWitness dispatch descriptors).Extends w₂ ∧
      ClosureAllocationsPersistent (initialWitness dispatch descriptors) w₂ ∧
      w₂.WellFormed ∧
      LiveHeapRel heap₂ w₂ ({} : RuntimeState) ∧
      PhysicalValueRel w₂ .tobject (.i32 (UInt32.ofNat word₁.value))
        (.object (.tagged payload)) ∧
      PhysicalValueRel w₂ .tobject (.i32 (UInt32.ofNat word₂.value))
        (.object (.tagged payload)) ∧
      PhysicalValueRel w₂ .tagged (.i32 (UInt32.ofNat word₁.value))
        (.object (.tagged payload)) ∧
      PhysicalValueRel w₂ .tagged (.i32 (UInt32.ofNat word₂.value))
        (.object (.tagged payload)) := by
  have initialBudget :
      MemoryState.initial.AddressSpaceBudget (2 * align8 (headerBytes + 8)) := {
    cursorPositive := by decide
    endWithinAddressSpace := by decide }
  exact encodeTagged_nonunique_physical_representations payload tooLarge
    (LiveHeapRel.initial dispatch descriptors) initialBudget

/-- Physical representations under `PhysicalValueRel` are not unique for either
`.tobject` or `.tagged` carriers, even under a well-formed witness related to a
live heap. -/
theorem physicalValueRel_not_unique_for_promoted_tag
    (kind : AbiKind)
    (isTagCarrier : kind = .tobject ∨ kind = .tagged) :
    ¬ ∀ (heap : MemoryState) (w : RefinementWitness) (rt : RuntimeState)
        (v₁ v₂ : Wasm.Value) (s : Value),
      w.WellFormed →
      LiveHeapRel heap w rt →
      PhysicalValueRel w kind v₁ s →
      PhysicalValueRel w kind v₂ s →
      v₁ = v₂ := by
  intro unique
  let payload : UInt64 := UInt64.ofNat (maxImmediatePayload + 1)
  have tooLarge : maxImmediatePayload < payload.toNat := by decide
  obtain ⟨_, heap₂, _, _, w₂, _, _, _, wasmNe, _, _, wf₂, rel₂,
      tobj₁, tobj₂, tag₁, tag₂⟩ :=
    encodeTagged_nonunique_physical_representations_initial #[] #[] payload tooLarge
  rcases isTagCarrier with rfl | rfl
  · exact wasmNe (unique heap₂ w₂ ({} : RuntimeState) _ _ _ wf₂ rel₂ tobj₁ tobj₂)
  · exact wasmNe (unique heap₂ w₂ ({} : RuntimeState) _ _ _ wf₂ rel₂ tag₁ tag₂)

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
