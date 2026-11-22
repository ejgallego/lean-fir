import FirBlueprint.Targets.NatAddProvider
import FirTalos.ConcreteResolver

/-!
# Inhabited immediate-input invocation domain

These constructions establish the dynamic entry premises of Nat-add
preservation in the empty source runtime and a matching target initial store.
They are independent of static lowering, adaptation and host resolution.
The provider is a public parameter; instantiate it with `natAddProvider` when
applying the preservation theorem for that installed implementation.
-/
set_option autoImplicit false

namespace FirBlueprint.Targets

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos.Concrete

/-- The source value represented by the canonical immediate encoding of a
bounded natural. The bound is required by the correctness lemma, rather than
hidden in this executable value constructor. -/
def immediateNaturalValue (natural : Nat) : Value :=
  .object (.tagged (UInt64.ofNat natural))

/-- Every immediate natural has a concrete checked encoding, the object ABI
relation, and membership in the actual source validation decoder's domain.
The construction works in any heap/runtime and with any refinement witness. -/
theorem immediateNaturalInput
    (heap : MemoryState) (runtime : RuntimeState) (witness : RefinementWitness)
    (natural : Nat) (fits : natural ≤ maxImmediatePayload) :
    ∃ word,
      allocateNatural heap natural = .ok (heap, word) ∧
      ValueRel witness .tobject (.word32 word) (immediateNaturalValue natural) ∧
      NatArgument runtime (immediateNaturalValue natural) natural := by
  have sourceFits : natural ≤ maxTaggedPayload :=
    Nat.le_trans fits (by decide : maxImmediatePayload ≤ maxTaggedPayload)
  have payload : (UInt64.ofNat natural).toNat = natural :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt fits
      (by decide : maxImmediatePayload < UInt64.size))
  have payloadFits : (UInt64.ofNat natural).toNat ≤ maxImmediatePayload := by
    simpa [payload] using fits
  refine ⟨Word32.encodeImmediate natural fits, ?_, ?_, ?_⟩
  · simp [allocateNatural, sourceFits, encodeTagged, payload, fits]
  · simpa only [immediateNaturalValue, payload] using
      (ValueRel.tobject (.tagged
        (TaggedReferenceRel.immediate (witness := witness) (UInt64.ofNat natural)
          payloadFits)))
  · simpa only [immediateNaturalValue, payload] using
      (NatArgument.tagged (before := runtime) (UInt64.ofNat natural))

/-- The empty allocator has a valid zero-byte reservation. Immediate results
need no memory growth, but still use the explicit public budget interface. -/
theorem initialHeap_zeroBudget : MemoryState.initial.AddressSpaceBudget 0 := by
  constructor <;> decide

/-- Every pair whose sum fits the immediate payload range inhabits all dynamic
representation, source-domain and resource premises of Nat-add preservation.
Both operand encodings are obtained from the checked allocator with unchanged
heap. The source and target modules, and the installed provider, are arbitrary:
this theorem supplies no compilation or resolution witness. -/
theorem natAddImmediateEntry
    (source : Fir.Wasm.Module) (target : Wasm.Module)
    (provider : ConcreteExternalImpl) (left right : Nat)
    (sumFits : left + right ≤ maxImmediatePayload) :
    let initial := initialStore source target provider
    let witness := initialWitness (closureDispatch source) (closureDescriptors source)
    ∃ leftWord rightWord,
      ConcreteRuntimeRel initial.host.runtime witness ({} : RuntimeState) ∧
      initial.host.externals = provider ∧
      initial.host.failure? = none ∧
      allocateNatural initial.host.runtime.heap left =
        .ok (initial.host.runtime.heap, leftWord) ∧
      allocateNatural initial.host.runtime.heap right =
        .ok (initial.host.runtime.heap, rightWord) ∧
      ValueRel witness .tobject (.word32 leftWord) (immediateNaturalValue left) ∧
      ValueRel witness .tobject (.word32 rightWord) (immediateNaturalValue right) ∧
      NatArgument ({} : RuntimeState) (immediateNaturalValue left) left ∧
      NatArgument ({} : RuntimeState) (immediateNaturalValue right) right ∧
      initial.host.runtime.heap.AddressSpaceBudget 0 ∧
      naturalAllocationBytes (left + right) = 0 := by
  have leftFits : left ≤ maxImmediatePayload := by omega
  have rightFits : right ≤ maxImmediatePayload := by omega
  have sumSourceFits : left + right ≤ maxTaggedPayload :=
    Nat.le_trans sumFits (by decide : maxImmediatePayload ≤ maxTaggedPayload)
  dsimp only
  obtain ⟨leftWord, leftAllocated, leftRelated, leftArgument⟩ :=
    immediateNaturalInput MemoryState.initial ({} : RuntimeState)
      (initialWitness (closureDispatch source) (closureDescriptors source)) left leftFits
  obtain ⟨rightWord, rightAllocated, rightRelated, rightArgument⟩ :=
    immediateNaturalInput MemoryState.initial ({} : RuntimeState)
      (initialWitness (closureDispatch source) (closureDescriptors source)) right rightFits
  refine ⟨leftWord, rightWord, ?_, rfl, rfl, leftAllocated, rightAllocated,
    leftRelated, rightRelated, leftArgument, rightArgument, initialHeap_zeroBudget, ?_⟩
  · simpa [initialStore, initialHost, MemoryState.initial] using
      ConcreteRuntimeRel.moduleInitial (closureDispatch source)
        (closureDescriptors source) (cacheDeclarations source)
  · simp [naturalAllocationBytes, sumSourceFits, sumFits]

end FirBlueprint.Targets
