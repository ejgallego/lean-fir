import Fir.Wasm.Concrete.HeapRefinement

namespace Fir.Wasm.Concrete

open Lean.Compiler
open Fir.LeanIR.Impure

/-- A successful immediate encoding preserves all mapped header capacities. -/
theorem MappedHeaderCapacityTransport.immediateEncoding
    (state result : MemoryState) (witness : RefinementWitness)
    (payload : UInt64) (word : Word32)
    (encoded : encodeTagged state payload = .ok (result, word)) :
    MappedHeaderCapacityTransport state result witness := by
  have fits : payload.toNat ≤ maxImmediatePayload := by
    by_cases fit : payload.toNat ≤ maxImmediatePayload
    · exact fit
    · simp [encodeTagged, fit] at encoded
  rw [encodeTagged_immediate state payload fits] at encoded
  have pairEq := Except.ok.inj encoded
  rcases Prod.mk.inj pairEq with ⟨stateEq, _⟩
  subst result
  exact MappedHeaderCapacityTransport.refl state witness

/-- Every successful tagged encoding is an immediate encoding and leaves the
concrete heap unchanged. -/
theorem encodeTagged_immediate_liveHeapRel
    (state result : MemoryState) (witness : RefinementWitness)
    (runtime : Fir.LeanIR.Impure.RuntimeState)
    (payload : UInt64) (word : Word32)
    (related : LiveHeapRel state witness runtime)
    (encoded : encodeTagged state payload = .ok (result, word)) :
    ∃ nextWitness,
      LiveHeapRel result nextWitness runtime ∧
      ValueRel nextWitness .tobject (.word32 word)
        (.object (.tagged payload)) := by
  have fits : payload.toNat ≤ maxImmediatePayload := by
    by_cases fit : payload.toNat ≤ maxImmediatePayload
    · exact fit
    · simp [encodeTagged, fit] at encoded
  rw [encodeTagged_immediate state payload fits] at encoded
  have pairEq := Except.ok.inj encoded
  rcases Prod.mk.inj pairEq with ⟨stateEq, wordEq⟩
  subst result
  subst word
  exact ⟨witness, related, encodeTagged_immediate_refines witness payload fits⟩

/-- Successful tagged encoding leaves both proof metadata and the concrete
heap fixed, so all existing locals and closure allocations remain related. -/
theorem encodeTagged_immediate_liveHeapRel_extends
    (state result : MemoryState) (witness : RefinementWitness)
    (runtime : Fir.LeanIR.Impure.RuntimeState)
    (payload : UInt64) (word : Word32)
    (related : LiveHeapRel state witness runtime)
    (encoded : encodeTagged state payload = .ok (result, word)) :
    ∃ nextWitness,
      witness.Extends nextWitness ∧
      ClosureAllocationsPersistent witness nextWitness ∧
      LiveHeapRel result nextWitness runtime ∧
      ValueRel nextWitness .tobject (.word32 word)
        (.object (.tagged payload)) := by
  have fits : payload.toNat ≤ maxImmediatePayload := by
    by_cases fit : payload.toNat ≤ maxImmediatePayload
    · exact fit
    · simp [encodeTagged, fit] at encoded
  rw [encodeTagged_immediate state payload fits] at encoded
  have pairEq := Except.ok.inj encoded
  rcases Prod.mk.inj pairEq with ⟨stateEq, wordEq⟩
  subst result
  subst word
  exact ⟨witness, RefinementWitness.Extends.refl witness,
    ClosureAllocationsPersistent.refl witness, related,
    encodeTagged_immediate_refines witness payload fits⟩

/-- Immediate encoding cannot reduce any retained allocation extent. -/
theorem encodeTagged_immediate_liveHeapRel_extends_with_capacity
    (state result : MemoryState) (witness : RefinementWitness)
    (runtime : Fir.LeanIR.Impure.RuntimeState)
    (payload : UInt64) (word : Word32)
    (related : LiveHeapRel state witness runtime)
    (encoded : encodeTagged state payload = .ok (result, word)) :
    ∃ nextWitness,
      witness.Extends nextWitness ∧
      ClosureAllocationsPersistent witness nextWitness ∧
      LiveHeapRel result nextWitness runtime ∧
      ValueRel nextWitness .tobject (.word32 word)
        (.object (.tagged payload)) ∧
      MappedHeaderCapacityTransport state result witness := by
  have fits : payload.toNat ≤ maxImmediatePayload := by
    by_cases fit : payload.toNat ≤ maxImmediatePayload
    · exact fit
    · simp [encodeTagged, fit] at encoded
  rw [encodeTagged_immediate state payload fits] at encoded
  have pairEq := Except.ok.inj encoded
  rcases Prod.mk.inj pairEq with ⟨stateEq, wordEq⟩
  subst result
  subst word
  exact ⟨witness, RefinementWitness.Extends.refl witness,
    ClosureAllocationsPersistent.refl witness, related,
    encodeTagged_immediate_refines witness payload fits,
    .refl state witness⟩

end Fir.Wasm.Concrete
