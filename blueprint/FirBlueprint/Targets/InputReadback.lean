import FirTalos.ConcreteCompilerCorrectness

/-! Semantic input readback uniqueness for well-formed concrete refinement
witnesses.

At any fixed ABI kind and well-formed `RefinementWitness`, a concrete Wasm
value determines at most one semantic `Value`, and a list of physical actuals
determines at most one semantic argument list. The converse is intentionally
not claimed: a single semantic tagged payload may have multiple promoted heap
addresses (or both an immediate word and a promoted address). -/

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

private theorem heapReferenceRel_unique
    {w : RefinementWitness} {word : Word32} {loc₁ loc₂ : Location}
    (wf : w.WellFormed)
    (h₁ : HeapReferenceRel w word loc₁)
    (h₂ : HeapReferenceRel w word loc₂) :
    loc₁ = loc₂ := by
  cases h₁ with
  | mapped found₁ =>
      cases h₂ with
      | mapped found₂ =>
          exact wf.locationInjective loc₁ loc₂ word found₁ found₂

private theorem taggedReferenceRel_unique
    {w : RefinementWitness} {word : Word32} {p₁ p₂ : UInt64}
    (wf : w.WellFormed)
    (h₁ : TaggedReferenceRel w word p₁)
    (h₂ : TaggedReferenceRel w word p₂) :
    p₁ = p₂ := by
  cases h₁ with
  | immediate p₁ fits₁ =>
      generalize hword : Word32.encodeImmediate p₁.toNat fits₁ = word at h₂
      cases h₂ with
      | immediate p₂ fits₂ =>
          have hval : (Word32.encodeImmediate p₁.toNat fits₁).value =
              (Word32.encodeImmediate p₂.toNat fits₂).value :=
            congrArg Word32.value hword
          have hnat : p₁.toNat = p₂.toNat := by
            simp only [Word32.encodeImmediate] at hval
            omega
          exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)
      | promoted found₂ =>
          have himm : word.classify = .immediate := by
            rw [← hword]
            exact Word32.classify_encodeImmediate p₁.toNat fits₁
          have hheap : word.classify = .heap :=
            wf.promotedHeap p₂ word found₂
          rw [himm] at hheap
          cases hheap
  | promoted found₁ =>
      cases h₂ with
      | immediate p₂ fits₂ =>
          have himm : (Word32.encodeImmediate p₂.toNat fits₂).classify = .immediate :=
            Word32.classify_encodeImmediate p₂.toNat fits₂
          have hheap : (Word32.encodeImmediate p₂.toNat fits₂).classify = .heap :=
            wf.promotedHeap p₁ _ found₁
          rw [himm] at hheap
          cases hheap
      | promoted found₂ =>
          exact wf.promotedInjective p₁ p₂ word found₁ found₂

private theorem objectReferenceRel_unique
    {w : RefinementWitness} {word : Word32} {ref₁ ref₂ : ObjectRef}
    (wf : w.WellFormed)
    (h₁ : ObjectReferenceRel w word ref₁)
    (h₂ : ObjectReferenceRel w word ref₂) :
    ref₁ = ref₂ := by
  cases h₁ with
  | heap heap₁ =>
      cases h₂ with
      | heap heap₂ =>
          exact congrArg ObjectRef.heap (heapReferenceRel_unique wf heap₁ heap₂)
      | tagged tagged₂ =>
          cases heap₁ with
          | mapped found₁ =>
              cases tagged₂ with
              | immediate _ fits₂ =>
                  have himm := Word32.classify_encodeImmediate _ fits₂
                  have hheap := wf.locationHeap _ _ found₁
                  rw [himm] at hheap
                  cases hheap
              | promoted found₂ =>
                  exact False.elim
                    (wf.locationPromotionDisjoint _ _ word word found₁ found₂ rfl)
  | tagged tagged₁ =>
      cases h₂ with
      | heap heap₂ =>
          cases heap₂ with
          | mapped found₂ =>
              cases tagged₁ with
              | immediate _ fits₁ =>
                  have himm := Word32.classify_encodeImmediate _ fits₁
                  have hheap := wf.locationHeap _ _ found₂
                  rw [himm] at hheap
                  cases hheap
              | promoted found₁ =>
                  exact False.elim
                    (wf.locationPromotionDisjoint _ _ word word found₂ found₁ rfl)
      | tagged tagged₂ =>
          exact congrArg ObjectRef.tagged (taggedReferenceRel_unique wf tagged₁ tagged₂)

private theorem word32_zero_not_heap
    {w : RefinementWitness} {loc : Location}
    (wf : w.WellFormed)
    (h : HeapReferenceRel w Word32.zero loc) :
    False := by
  have hheap : Word32.zero.classify = .heap := h.is_heap wf
  have hsent : Word32.zero.classify = .sentinel := by
    simp [Word32.classify, Word32.zero]
  rw [hsent] at hheap
  cases hheap

private theorem valueRel_semantic_unique
    {w : RefinementWitness} {k : AbiKind} {lane : LaneValue} {a b : Value}
    (wf : w.WellFormed)
    (ha : ValueRel w k lane a)
    (hb : ValueRel w k lane b) :
    a = b := by
  cases ha with
  | object h₁ =>
      cases hb with
      | object h₂ =>
          rw [heapReferenceRel_unique wf h₁ h₂]
  | tagged h₁ =>
      cases hb with
      | tagged h₂ =>
          rw [taggedReferenceRel_unique wf h₁ h₂]
  | tobject h₁ =>
      cases hb with
      | tobject h₂ =>
          rw [objectReferenceRel_unique wf h₁ h₂]
  | erased =>
      cases hb
      rfl
  | reuseNone =>
      cases hb with
      | reuseNone => rfl
      | reuseSome h₂ => exact False.elim (word32_zero_not_heap wf h₂)
  | reuseSome h₁ =>
      cases hb with
      | reuseNone => exact False.elim (word32_zero_not_heap wf h₁)
      | reuseSome h₂ => rw [heapReferenceRel_unique wf h₁ h₂]
  | uint8 enc₁ =>
      cases hb with
      | uint8 enc₂ =>
          have hnat : _ = _ := enc₁.symm.trans enc₂
          rw [UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)]
  | uint16 enc₁ =>
      cases hb with
      | uint16 enc₂ =>
          have hnat : _ = _ := enc₁.symm.trans enc₂
          rw [UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)]
  | uint32 enc₁ =>
      cases hb with
      | uint32 enc₂ =>
          have hnat : _ = _ := enc₁.symm.trans enc₂
          rw [UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat)]
  | uint64 =>
      cases hb
      rfl
  | float32Bits =>
      cases hb
      rfl
  | float64Bits =>
      cases hb
      rfl
  | usize =>
      cases hb
      rfl

/-- Under a well-formed refinement witness, one physical Wasm value at a fixed
ABI kind determines at most one semantic `Value`. -/
theorem physicalValueRel_semantic_unique
    {w : RefinementWitness} {k : AbiKind} {word : Wasm.Value} {a b : Value}
    (wf : w.WellFormed)
    (ha : PhysicalValueRel w k word a)
    (hb : PhysicalValueRel w k word b) :
    a = b := by
  obtain ⟨lane₁, dec₁, rel₁⟩ := decodePhysicalLane_of_related ha
  obtain ⟨lane₂, dec₂, rel₂⟩ := decodePhysicalLane_of_related hb
  have hlane : lane₁ = lane₂ := Except.ok.inj (dec₁.symm.trans dec₂)
  subst hlane
  exact valueRel_semantic_unique wf rel₁ rel₂

/-- Under a well-formed refinement witness, one physical argument list at fixed
ABI kinds determines at most one semantic argument list. -/
theorem constructorArgumentsRelated_semantic_unique
    {w : RefinementWitness} {kinds : List AbiKind}
    {physicals : List Wasm.Value} {args₁ args₂ : List Value}
    (wf : w.WellFormed)
    (h₁ : ConstructorArgumentsRelated w kinds physicals args₁)
    (h₂ : ConstructorArgumentsRelated w kinds physicals args₂) :
    args₁ = args₂ := by
  induction h₁ generalizing args₂ with
  | nil =>
      cases h₂
      rfl
  | cons head₁ rest₁ ih =>
      cases h₂ with
      | cons head₂ rest₂ =>
          rw [physicalValueRel_semantic_unique wf head₁ head₂, ih rest₂]

/-- Array-level corollary of `constructorArgumentsRelated_semantic_unique` for
entry-boundary argument rows. -/
theorem constructorArgumentsRelated_array_unique
    {w : RefinementWitness} {kinds : List AbiKind}
    {physicals : List Wasm.Value} {args₁ args₂ : Array Value}
    (wf : w.WellFormed)
    (h₁ : ConstructorArgumentsRelated w kinds physicals args₁.toList)
    (h₂ : ConstructorArgumentsRelated w kinds physicals args₂.toList) :
    args₁ = args₂ := by
  have hlist : args₁.toList = args₂.toList :=
    constructorArgumentsRelated_semantic_unique wf h₁ h₂
  cases args₁
  cases args₂
  simpa using hlist

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
