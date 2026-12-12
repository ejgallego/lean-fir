import FirBlueprint.Targets.CapturedListAddition

/-! Host steps used to follow a natural computation up to its first
unpaid allocation. A successful call can change the trace and install
new words, but it preserves the provider and closure descriptors. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
open private clearFailure_eq from FirBlueprint.Targets.CoreFragmentUniversal

namespace FirBlueprint.Targets.CapturedRealAlgorithms.NaturalHost

variable {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
  {word : Word32}

structure Ready (rt : RuntimeState) (w : RefinementWitness) (st : Wasm.Store Host) : Prop where
  related : ConcreteRuntimeRel st.host.runtime w rt
  clean : st.host.failure? = none
  installed : st.host.externals = unifiedProvider
  descriptors : st.host.closureDescriptors = w.closureDescriptors
  budget : st.host.runtime.heap.AddressSpaceBudget 0

theorem immediate (state : Ready rt w st) (n : Nat) (small : n ≤ maxImmediatePayload) :
    (naturalLiteralFn n).invoke st [] =
      .Return [physicalOfLane (.word32 (Word32.encodeImmediate n small))] st := by
  have same := clearFailure_eq state.clean
  have tag : n ≤ maxTaggedPayload := Nat.le_trans small (by decide)
  have size := Nat.lt_of_le_of_lt tag (show maxTaggedPayload < UInt64.size by decide)
  have allocated : allocateNatural st.host.runtime.heap n =
      .ok (st.host.runtime.heap, Word32.encodeImmediate n small) := by
    simp [allocateNatural, tag, encodeTagged, UInt64.toNat_ofNat_of_lt' size, small]
  simp only [naturalLiteralFn, naturalLiteralStep, same, allocated, replaceHeap]
  rfl

theorem release {v rt'} (state : Ready rt w st) (obj : ValueRel w .tobject (.word32 word) v)
    (dec : decValue rt v 1 true = .ok rt') :
    ∃ after, (decrementFn 1 true none).invoke st [physicalOfLane (.word32 word)] =
      .Return [] after ∧ Ready rt' w after ∧
        after.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
        after.host.runtime.trace = st.host.runtime.trace := by
  obtain ⟨heap, invoked, related, cursor, _⟩ :=
    decrementStep_of_refines_with_capacity (objectFields? := none) state.related obj
      state.descriptors dec
  refine ⟨_, invoked, ⟨related, rfl, state.installed, state.descriptors, ?_⟩, cursor, rfl⟩
  exact ⟨cursor ▸ state.budget.cursorPositive, cursor ▸ state.budget.endWithinAddressSpace⟩

theorem adds :
  ∀ {rt w st a b x y u v}, Ready rt w st →
    NatArgument rt x a → NatArgument rt y b →
    ValueRel w .tobject (.word32 u) x → ValueRel w .tobject (.word32 v) y →
    let call := (externalFn natAddExternalOperation .tobject).invoke st
      [physicalOfLane (.word32 u), physicalOfLane (.word32 v)]
    (∃ next last ans, call = .Return [physicalOfLane (.word32 ans)] last ∧
      w.Extends next ∧ Ready (NatFragment.additionRuntime rt x y (a + b)) next last ∧
      ValueRel next .tobject (.word32 ans) (literal rt (.nat (a + b))).2 ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor +
        naturalAllocationBytes (a + b) ∧
      last.host.runtime.trace.size = st.host.runtime.trace.size + 1) ∨
    (∃ last msg, call = .Trap last msg ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
      last.host.runtime.trace = st.host.runtime.trace ∧
      let requested := st.host.runtime.heap.heapCursor + naturalAllocationBytes (a + b)
      wordModulus < requested ∧
      last.host.failure? = some (.runtime (.target (.memory (.addressSpaceExhausted requested))))) := by
  intro rt w st a b x y u v ready left right ru rv
  rcases additionHostDichotomy ready.related ready.installed ru rv left right ready.budget with
    ⟨unpaid, trapEq⟩ | ⟨last, ans, next, call, cursor, bound, related, grows, val, clean, installed, desc⟩
  · have short : wordModulus < st.host.runtime.heap.heapCursor + naturalAllocationBytes (a + b) :=
      Nat.lt_of_not_ge (fun h => unpaid ⟨ready.budget.cursorPositive, h⟩)
    exact .inr ⟨_, _, trapEq, rfl, rfl, short, rfl⟩
  · have budget : last.host.runtime.heap.AddressSpaceBudget 0 := by
      have := ready.budget.cursorPositive
      exact ⟨by omega, bound⟩
    refine .inl ⟨next, last, ans, call, grows,
      ⟨related, clean, installed, desc.trans (ready.descriptors.trans grows.closureDescriptors.symm),
       budget⟩, val, cursor, ?_⟩
    rw [related.trace.size, ready.related.trace.size]
    exact Array.size_push _

end FirBlueprint.Targets.CapturedRealAlgorithms.NaturalHost
