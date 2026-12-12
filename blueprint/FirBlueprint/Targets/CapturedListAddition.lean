import FirBlueprint.Targets.CapturedListReads
import FirBlueprint.Targets.NatAddSpace
import FirBlueprint.Targets.NatFragmentExecution
import FirBlueprint.Targets.UnifiedFragmentExecution

/-! Executable unified-provider behavior for the captured sum's additions.
The result allocation is the only resource-sensitive part of the call. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.NatFragment
open FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.CapturedRealAlgorithms
open private binaryNaturalRequestRelated from FirBlueprint.Targets.NatAddPreservation

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

private abbrev additionRequest (left right : Value) : ExternalRequest :=
  natAddExternalOperation.request #[left, right]

private abbrev additionConcreteRequest (left right : Word32) : ConcreteExternalRequest :=
  concreteExternalRequest natAddExternalOperation .tobject #[.word32 left, .word32 right]

private theorem unifiedPrimitive {st : Wasm.Store Host} {w : RefinementWitness}
    {runtime : RuntimeState} {leftValue rightValue : Value} {left right : Nat}
    {leftWord rightWord : Word32}
    (related : ConcreteRuntimeRel st.host.runtime w runtime)
    (installed : st.host.externals = unifiedProvider)
    (leftRelated : ValueRel w .tobject (.word32 leftWord) leftValue)
    (rightRelated : ValueRel w .tobject (.word32 rightWord) rightValue)
    (leftArg : NatArgument runtime leftValue left)
    (rightArg : NatArgument runtime rightValue right) :
    (externalFn natAddExternalOperation .tobject).invoke st
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
      match allocateNatural st.host.runtime.heap (left + right) with
      | .error error => trap (clearFailure st) (.runtime error.toTrap)
      | .ok (heap, resultWord) =>
          .Return [physicalOfLane (.word32 resultWord)]
            (replaceRuntime st (st.host.runtime.applyExternalResponse
              (additionConcreteRequest leftWord rightWord)
              (concreteNaturalExternalResponse st.host.runtime heap resultWord))) := by
  have decoded : decodePhysicalLanes 0 natAddExternalOperation.signature.params.toList
      [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
      .ok [.word32 leftWord, .word32 rightWord] := by
    simp [natAddExternalOperation, decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      AbiKind.valueType, Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have first := decodeNaturalLane_refines related.heap leftRelated leftArg
  have second := decodeNaturalLane_refines related.heap rightRelated rightArg
  let request := additionConcreteRequest leftWord rightWord
  have accepted : (request.paramKinds == #[.tobject, .tobject] &&
      request.resultKind == .tobject) = true := by rfl
  have naturalName : NatOperation.ofName request.name = some .add := by rfl
  have providerNat : natProvider.call request st.host.runtime = (do
      let (heap, word) ← allocateNatural st.host.runtime.heap (left + right)
      pure (concreteNaturalExternalResponse st.host.runtime heap word)) := by
    simp [natProvider, naturalName, accepted, NatOperation.resultKind,
      show request.args.toList = [.word32 leftWord, .word32 rightWord] by rfl,
      first, second, NatOperation.evaluate, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have provider : unifiedProvider.call request st.host.runtime = (do
      let (heap, word) ← allocateNatural st.host.runtime.heap (left + right)
      pure (concreteNaturalExternalResponse st.host.runtime heap word)) := by
    simp [unifiedProvider, naturalName, providerNat]
  simp only [externalFn, externalStep, decoded, installed, ConcreteExternalImpl.invoke,
    show concreteExternalRequest natAddExternalOperation .tobject
      [.word32 leftWord, .word32 rightWord].toArray = request by rfl, provider]
  cases allocated : allocateNatural st.host.runtime.heap (left + right) with
  | error error => rfl
  | ok pair => cases pair; rfl

set_option maxRecDepth 8192 in
/-- One actual `Nat.add` import through `unifiedProvider`. If the result
allocation is unpaid, the target trap records the exact exhausted end address.
If it is paid, the returned word, cursor, source runtime, and extended witness
all agree with the semantic addition. -/
theorem additionHostDichotomy {st : Wasm.Store Host} {w : RefinementWitness}
    {runtime : RuntimeState} {leftValue rightValue : Value} {left right : Nat}
    {leftWord rightWord : Word32}
    (related : ConcreteRuntimeRel st.host.runtime w runtime)
    (installed : st.host.externals = unifiedProvider)
    (leftRelated : ValueRel w .tobject (.word32 leftWord) leftValue)
    (rightRelated : ValueRel w .tobject (.word32 rightWord) rightValue)
    (leftArg : NatArgument runtime leftValue left)
    (rightArg : NatArgument runtime rightValue right)
    (valid : st.host.runtime.heap.AddressSpaceBudget 0) :
    (¬ st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (left + right)) ∧
      (externalFn natAddExternalOperation .tobject).invoke st
        [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
        trap (clearFailure st) (.runtime (.target (.memory
          (.addressSpaceExhausted
            (st.host.runtime.heap.heapCursor + naturalAllocationBytes (left + right))))))) ∨
    ∃ after resultWord nextWitness,
      (externalFn natAddExternalOperation .tobject).invoke st
        [physicalOfLane (.word32 leftWord), physicalOfLane (.word32 rightWord)] =
        .Return [physicalOfLane (.word32 resultWord)] after ∧
      after.host.runtime.heap.heapCursor =
        st.host.runtime.heap.heapCursor + naturalAllocationBytes (left + right) ∧
      after.host.runtime.heap.heapCursor ≤ wordModulus ∧
      ConcreteRuntimeRel after.host.runtime nextWitness
        (NatFragment.additionRuntime runtime leftValue rightValue (left + right)) ∧
      w.Extends nextWitness ∧
      ValueRel nextWitness .tobject (.word32 resultWord)
        (literal runtime (.nat (left + right))).2 ∧
      after.host.failure? = none ∧
      after.host.externals = unifiedProvider ∧
      after.host.closureDescriptors = st.host.closureDescriptors := by
  have primitive := unifiedPrimitive related installed leftRelated rightRelated leftArg rightArg
  by_cases paid : st.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (left + right))
  · obtain ⟨heap, resultWord, allocated, _⟩ :=
      related.heap.frontier.allocateNatural_eq_ok_of_budget (left + right) paid (Nat.le_refl _)
    obtain ⟨nextWitness, responseRelated, _persistent⟩ :=
      FirTalos.Concrete.ConcreteRuntimeRel.naturalExternalResponse related
        (additionRequest leftValue rightValue) heap resultWord (left + right) allocated
    have requestRelated : ConcreteExternalRequestRel w
        (concreteExternalRequest natAddExternalOperation .tobject
          #[.word32 leftWord, .word32 rightWord]) (additionRequest leftValue rightValue) :=
      binaryNaturalRequestRelated natAddExternalOperation w leftWord rightWord
        leftValue rightValue rfl rfl leftRelated rightRelated
    obtain ⟨runtimePost, valuePost⟩ :=
      related.applyExternalResponse requestRelated responseRelated
    have cursor := NatAddRun.cursor related.heap.frontier allocated
    rw [primitive, allocated]
    refine .inr ⟨_, resultWord, nextWitness, rfl, cursor, ?_, runtimePost,
      responseRelated.witnessExtension, valuePost, rfl, installed, rfl⟩
    change heap.heapCursor ≤ wordModulus
    rw [cursor]
    exact paid.endWithinAddressSpace
  · left
    have exhausted := FirBlueprint.Targets.NatAddRun.overflow related.heap leftRelated
      rightRelated leftArg rightArg valid paid
    refine ⟨paid, ?_⟩
    rw [primitive, exhausted]
    simp [ConcreteError.toTrap]

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
