import FirBlueprint.Targets.UnifiedCapacity
import FirBlueprint.Targets.UnifiedPushDomain

/-! At zero capacity, the first host call creates a real empty resident Array.
The next request is the exact `Array.push` import used by `Capacity.program`.
The installed in-place-only provider rejects that reachable request. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private emptyDecl pushDecl sizeDecl arrayDecl param arrayOperation arrayRequest
  from FirBlueprint.Targets.ArrayFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.Capacity

private def emptyOperation := arrayOperation ``Array.emptyWithCapacity emptyDecl
private def pushOperation := arrayOperation ``Array.push pushDecl

private def zeroPayloadWord : Word32 :=
  Word32.encodeImmediate (0 : UInt64).toNat (by decide)

private def emptySourceRequest : ExternalRequest :=
  { name := emptyOperation.name
    paramTypes := emptyOperation.paramTypes
    resultType := emptyOperation.resultType
    args := #[.erased, .object (.tagged 0)] }

private def emptyConcreteRequest : ConcreteExternalRequest :=
  { name := ``Array.emptyWithCapacity
    paramTypes := emptyOperation.paramTypes
    resultType := emptyOperation.resultType
    paramKinds := #[.erased, .tobject]
    resultKind := .tobject
    args := #[.word32 Word32.zero, .word32 zeroPayloadWord] }

private def pushConcreteRequest (receiver : Word32) : ConcreteExternalRequest :=
  { name := ``Array.push
    paramTypes := pushOperation.paramTypes
    resultType := pushOperation.resultType
    paramKinds := #[.erased, .tobject, .tobject]
    resultKind := .tobject
    args := #[.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord] }

private theorem emptyKinds :
    emptyOperation.signature.params = #[.erased, .tobject] := by
  have typed : FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl emptyDecl := by decide
  have shape := arrayImportLaneShape (decl := emptyDecl) typed
  change (arrayImport emptyDecl).signature.params = _
  apply Array.toList_inj.mp
  simpa [emptyDecl, arrayDecl, param, FirBlueprint.Contracts.ArrayFragment.arrayArity?] using shape

private theorem pushKinds :
    pushOperation.signature.params = #[.erased, .tobject, .tobject] := by
  have typed : FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl pushDecl := by decide
  have shape := arrayImportLaneShape (decl := pushDecl) typed
  change (arrayImport pushDecl).signature.params = _
  apply Array.toList_inj.mp
  simpa [pushDecl, arrayDecl, param, FirBlueprint.Contracts.ArrayFragment.arrayArity?] using shape

private theorem initialRelated :
    ConcreteRuntimeRel initial.host.runtime (initialWitness #[] #[]) ({} : RuntimeState) :=
  ConcreteRuntimeRel.moduleInitial #[] #[] []

private theorem zeroAllocationBudget :
    initial.host.runtime.heap.AddressSpaceBudget (residentArrayAllocationBytes 0) := by
  exact (budget_iff 0).mpr (by omega)

private theorem zeroArrayArguments :
    ArrayArguments (initialWitness #[] #[]) true
      [LaneValue.word32 Word32.zero, LaneValue.word32 zeroPayloadWord]
      [Value.erased, Value.object (.tagged 0)] := by
  have fits : (0 : UInt64).toNat ≤ maxImmediatePayload := by decide
  exact .erased (.cons (.tobject (.tagged (.immediate 0 fits))) .nil)

/-- The successful first call leaves the empty capacity-zero object at the
frontier selected by the concrete allocator. Its response relation gives the
actual host heap and the address that the next imported call receives. -/
theorem zeroPushProviderRejects :
    runProgram 12 validationExternals program entry (args 0) {} =
        .done (ReturnedObservation grown (.object (.tagged 1))) ∧
    ∃ (emptyResponse : ConcreteExternalResponse) (afterWitness : RefinementWitness)
      (receiver : Word32),
      unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok emptyResponse ∧
      emptyResponse.value = .word32 receiver ∧
      emptyConcreteRequest.paramKinds = emptyOperation.signature.params ∧
      (pushConcreteRequest receiver).paramKinds = pushOperation.signature.params ∧
      ConcreteExternalResponseRel (initialWitness #[] #[]) afterWitness
        emptySourceRequest {} .tobject emptyResponse (semanticEmptyArrayResponse {} 0) ∧
      unifiedProvider.call (pushConcreteRequest receiver)
        (initial.host.runtime.applyExternalResponse emptyConcreteRequest emptyResponse) =
          .error (.source (.objectFieldOutOfBounds 0 0)) := by
  refine ⟨zeroReturns, ?_⟩
  have concreteBudget : initial.host.runtime.heap.AddressSpaceBudget
      (residentArrayAllocationBytes 0) := zeroAllocationBudget
  obtain ⟨emptyResponse, afterWitness, receiver, _, concreteCall,
      responseRelated, receiverEq, _⟩ :=
    ArrayExternalBudget.refines
      (step := .empty (.tagged 0))
      (related := initialRelated)
      (arguments := zeroArrayArguments)
      (types := emptyOperation.paramTypes)
      (type := emptyOperation.resultType)
      (kinds := #[.erased, .tobject])
      (natKinds := by intro name; contradiction)
      (budget := concreteBudget)
      (fits := Nat.le_refl _)
  have installedCall : unifiedProvider.call emptyConcreteRequest initial.host.runtime =
      .ok emptyResponse := by
    simpa [unifiedProvider, NatOperation.ofName, emptyConcreteRequest, arrayRequest,
      emptyOperation, arrayOperation, emptyDecl] using concreteCall
  have actualEmptyImport : emptyConcreteRequest.paramKinds = emptyOperation.signature.params := by
    simp [emptyConcreteRequest, emptyKinds]
  have actualPushImport : (pushConcreteRequest receiver).paramKinds = pushOperation.signature.params := by
    simp [pushConcreteRequest, pushKinds]
  have responseRelated' : ConcreteExternalResponseRel (initialWitness #[] #[]) afterWitness
      emptySourceRequest {} .tobject emptyResponse (semanticEmptyArrayResponse {} 0) := by
    simpa [emptySourceRequest, emptyOperation, arrayOperation, emptyDecl,
      semanticEmptyArrayResponse, semanticEmptyArrayResponse, arrayExternalResponse,
      semanticArrayResult] using responseRelated
  let sourceAfter : RuntimeState :=
    semanticExternalRuntimeAfter emptySourceRequest {} (semanticEmptyArrayResponse {} 0)
  have emptyArray : LiveArray sourceAfter 0 (semanticArrayCell #[] 0) #[] 0 := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · simp [sourceAfter, emptySourceRequest, semanticExternalRuntimeAfter,
        semanticEmptyArrayResponse, arrayExternalResponse, semanticArrayResult,
        semanticArrayCell, findCell?]
    · simp
  have receiverRelated :
      ValueRel afterWitness .tobject (.word32 receiver) (.object (.heap 0)) := by
    simpa [receiverEq, semanticEmptyArrayResponse, arrayExternalResponse,
      semanticArrayResult] using responseRelated'.value
  have rejected := Diagnostic.pushCapacityFault
      (request := pushConcreteRequest receiver)
      (before := initial.host.runtime.applyExternalResponse emptyConcreteRequest emptyResponse)
      (receiver := receiver) (word := zeroPayloadWord)
      responseRelated'.heap receiverRelated emptyArray rfl rfl rfl rfl rfl rfl
  refine ⟨emptyResponse, afterWitness, receiver, installedCall, receiverEq,
    actualEmptyImport, actualPushImport, responseRelated', ?_⟩
  simpa [pushConcreteRequest, pushOperation, arrayOperation, pushDecl,
    arrayRequest, unifiedProvider, NatOperation.ofName] using rejected

end FirBlueprint.Targets.UnifiedFragment.Capacity
