import FirTalos.ConcreteRuntime

/-!
A request-local deployment law for a pure natural-producing import. The law
only concerns the selected request, runtime, and natural result. Its consumer
constructs allocation success from explicit headroom and then reuses the
production response and invocation refinement lemmas.
-/
set_option autoImplicit false

namespace FirBlueprint.Contracts.NaturalImport

open Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos
open FirTalos.Concrete

/-- The installed handler returns the canonical natural response whenever the
selected result's allocation succeeds. No other request or operation is
constrained. Allocation success is derived from a budget by the consumer. -/
def HandlerAt (implementation : ConcreteExternalImpl)
    (request : ConcreteExternalRequest) (before : ConcreteRuntimeState)
    (value : Nat) : Prop :=
  ∀ {result : MemoryState} {word : Word32},
    allocateNatural before.heap value = .ok (result, word) →
      implementation.call request before =
        .ok (concreteNaturalExternalResponse before result word)

/-- The existing global natural-result law implies the smaller deployment law
for this related request and successful source call. -/
theorem HandlerAt.of_naturalResultRefines
    {implementation : ConcreteExternalImpl} {externals : ExternalImpl}
    {before : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {request : ConcreteExternalRequest}
    {sourceRequest : ExternalRequest} {value : Nat}
    (implementationRelated :
      FirTalos.Concrete.ConcreteExternalImpl.NaturalResultRefines
        implementation externals)
    (related : ConcreteRuntimeRel before witness runtime)
    (requestRelated : ConcreteExternalRequestRel witness request sourceRequest)
    (semanticCalled : externals.call sourceRequest runtime =
      .ok (semanticNaturalExternalResponse runtime value)) :
    HandlerAt implementation request before value := by
  intro result word allocated
  exact implementationRelated related requestRelated semanticCalled allocated

/-- Construct a natural-producing import's actual call, response relation,
pure continuation postcondition, and exact Talos return from its local handler
law and allocation budget. In particular, the caller supplies no successful
allocation, post-witness, response relation, or target execution. The existing
pure postcondition records unchanged worlds and each side's exact single event;
the response relation is also exposed for source/target let composition. -/
theorem externalStep_of_budget
    (operation : ExternalOperation) (initial : Wasm.Store Host)
    (physicalArgs : List Wasm.Value) (concreteArgs : List LaneValue)
    (semanticArgs : Array Value) (witness : RefinementWitness)
    (runtime : RuntimeState) (externals : ExternalImpl)
    (value remainingBytes : Nat)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList
      physicalArgs = .ok concreteArgs)
    (related : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (requestRelated : ConcreteExternalRequestRel witness
      (concreteExternalRequest operation .tobject concreteArgs.toArray)
      (operation.request semanticArgs))
    (handler : HandlerAt initial.host.externals
      (concreteExternalRequest operation .tobject concreteArgs.toArray)
      initial.host.runtime value)
    (semanticCalled : externals.call (operation.request semanticArgs) runtime =
      .ok (semanticNaturalExternalResponse runtime value))
    (budget : initial.host.runtime.heap.AddressSpaceBudget remainingBytes)
    (fits : naturalAllocationBytes value ≤ remainingBytes) :
    ∃ result word afterWitness,
      allocateNatural initial.host.runtime.heap value = .ok (result, word) ∧
      initial.host.externals.call
          (concreteExternalRequest operation .tobject concreteArgs.toArray)
          initial.host.runtime =
        .ok (concreteNaturalExternalResponse initial.host.runtime result word) ∧
      ConcreteExternalResponseRel witness afterWitness
        (operation.request semanticArgs) runtime .tobject
        (concreteNaturalExternalResponse initial.host.runtime result word)
        (semanticNaturalExternalResponse runtime value) ∧
      ConcretePureExternalPost initial.host.runtime witness afterWitness runtime
        (concreteExternalRequest operation .tobject concreteArgs.toArray)
        (operation.request semanticArgs)
        (concreteNaturalExternalResponse initial.host.runtime result word)
        (semanticNaturalExternalResponse runtime value) ∧
      externalStep operation .tobject initial physicalArgs =
        .Return
          [physicalOfLane
            (concreteNaturalExternalResponse initial.host.runtime result word).value]
          (replaceRuntime initial
            (initial.host.runtime.applyExternalResponse
              (concreteExternalRequest operation .tobject concreteArgs.toArray)
              (concreteNaturalExternalResponse initial.host.runtime result word))) ∧
      (replaceRuntime initial
        (initial.host.runtime.applyExternalResponse
          (concreteExternalRequest operation .tobject concreteArgs.toArray)
          (concreteNaturalExternalResponse initial.host.runtime result word))).host.failure? =
        none ∧
      result.AddressSpaceBudget
        (remainingBytes - naturalAllocationBytes value) ∧
      ClosureAllocationsPersistent witness afterWitness := by
  obtain ⟨result, word, allocated, residualBudget⟩ :=
    related.heap.frontier.allocateNatural_eq_ok_of_budget value budget fits
  have concreteCalled := handler allocated
  obtain ⟨afterWitness, responseRelated, persistent⟩ :=
    FirTalos.Concrete.ConcreteRuntimeRel.naturalExternalResponse related
      (operation.request semanticArgs)
      result word value allocated
  obtain ⟨_, _, post⟩ :=
    ConcreteExternalImpl.invoke_pure_result_refines related requestRelated
      concreteCalled semanticCalled responseRelated rfl
  obtain ⟨operationStep, _, _, _⟩ :=
    externalStep_of_refines operation .tobject initial physicalArgs concreteArgs
      semanticArgs witness runtime externals afterWitness
      (concreteNaturalExternalResponse initial.host.runtime result word)
      (semanticNaturalExternalResponse runtime value)
      decoded related requestRelated concreteCalled semanticCalled responseRelated
  exact ⟨result, word, afterWitness, allocated, concreteCalled, responseRelated,
    post, operationStep, by simp [replaceRuntime, clearFailure], residualBudget,
    persistent⟩

end FirBlueprint.Contracts.NaturalImport
