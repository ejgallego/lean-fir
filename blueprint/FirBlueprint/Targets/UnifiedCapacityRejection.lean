import FirBlueprint.Targets.UnifiedCapacity
import FirBlueprint.Targets.UnifiedPushDomain
import FirTalos.ConcreteFaultCorrectness

/-! At zero capacity, the first host call creates a real empty resident Array.
The next request is the exact `Array.push` import used by `Capacity.program`.
The installed in-place-only provider rejects that reachable request. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.ArrayFragment
open FirBlueprint.Contracts.UnifiedFragment
open private validationExternals from Fir.Validation.LCNF
open private emptyDecl pushDecl sizeDecl arrayDecl param arrayOperation arrayRequest
  erasedWord
  from FirBlueprint.Targets.ArrayFragmentPreservation
open private emptyStore from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.UnifiedFragment.Capacity

private def emptyOperation := arrayOperation ``Array.emptyWithCapacity emptyDecl
private def pushOperation := arrayOperation ``Array.push pushDecl
private def sizeOperation := arrayOperation ``Array.size sizeDecl

private def zeroPayloadWord : Word32 :=
  Word32.encodeImmediate (0 : UInt64).toNat (by decide)
private def onePayloadWord : Word32 := Word32.encodeImmediate 1 (by decide)

private theorem Word32.eq_of_value_eq {left right : Word32}
    (same : left.value = right.value) : left = right := by
  cases left with
  | mk leftValue leftBound =>
    cases right with
    | mk rightValue rightBound =>
      simp_all

private theorem encodeImmediateOfNat (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload)
    (small : (UInt64.ofNat capacity).toNat ≤ maxImmediatePayload)
    (payloadToNat : (UInt64.ofNat capacity).toNat = capacity) :
    Word32.encodeImmediate (UInt64.ofNat capacity).toNat small =
      Word32.encodeImmediate capacity fits := by
  apply Word32.eq_of_value_eq
  simp [Word32.encodeImmediate, payloadToNat]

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

private def capacityEmptyRequest (capacity : Word32) : ConcreteExternalRequest :=
  { name := ``Array.emptyWithCapacity
    paramTypes := emptyOperation.paramTypes
    resultType := emptyOperation.resultType
    paramKinds := #[.erased, .tobject]
    resultKind := .tobject
    args := #[.word32 Word32.zero, .word32 capacity] }

def firstTooLargeCapacity : Nat := 536870781

def allocationHostFailure (requestedEnd : Nat) : HostFailure :=
  .runtime (.target (.memory (.addressSpaceExhausted requestedEnd)))

def allocationFailureMessage (requestedEnd : Nat) : String :=
  s!"FIR concrete host failure: {repr (allocationHostFailure requestedEnd)}"

private theorem residentArrayBytes_formula (capacity : Nat) :
    residentArrayAllocationBytes capacity = 32 + 8 * capacity := by
  unfold residentArrayAllocationBytes
  have slotBytes : target.semanticSlotBytes = 8 := by decide
  rw [slotBytes]
  have header : headerBytes = 32 := rfl
  rw [header]
  exact align8_eq_of_mod_eq_zero (32 + 8 * capacity) (by omega)

theorem firstTooLargeCapacity_fitsImmediate :
    firstTooLargeCapacity ≤ maxImmediatePayload := by decide

private theorem residentArrayEnd_tooLarge_of_minimum {capacity : Nat}
    (minimum : firstTooLargeCapacity ≤ capacity) :
    wordModulus < heapBase + residentArrayAllocationBytes capacity := by
  rw [residentArrayBytes_formula]
  norm_num [firstTooLargeCapacity, wordModulus, heapBase] at minimum ⊢
  omega

private theorem residentArrayEnd_fits_below_first {capacity : Nat}
    (below : capacity < firstTooLargeCapacity) :
    heapBase + residentArrayAllocationBytes capacity ≤ wordModulus := by
  rw [residentArrayBytes_formula]
  norm_num [firstTooLargeCapacity, wordModulus, heapBase] at below ⊢
  omega

private theorem firstTooLargeCapacity_requestEnd :
    heapBase + residentArrayAllocationBytes firstTooLargeCapacity = wordModulus + 8 := by
  rw [residentArrayBytes_formula]
  norm_num [firstTooLargeCapacity, wordModulus, heapBase]

private def pushConcreteRequest (receiver : Word32) : ConcreteExternalRequest :=
  { name := ``Array.push
    paramTypes := pushOperation.paramTypes
    resultType := pushOperation.resultType
    paramKinds := #[.erased, .tobject, .tobject]
    resultKind := .tobject
    args := #[.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord] }

private def capacityPushConcreteRequest (receiver value : Word32) : ConcreteExternalRequest :=
  { name := ``Array.push
    paramTypes := pushOperation.paramTypes
    resultType := pushOperation.resultType
    paramKinds := #[.erased, .tobject, .tobject]
    resultKind := .tobject
    args := #[.word32 Word32.zero, .word32 receiver, .word32 value] }

private def sizeConcreteRequest (receiver : Word32) : ConcreteExternalRequest :=
  { name := ``Array.size
    paramTypes := sizeOperation.paramTypes
    resultType := sizeOperation.resultType
    paramKinds := #[.erased, .tobject]
    resultKind := .tobject
    args := #[.word32 Word32.zero, .word32 receiver] }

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

private theorem sizeKinds :
    sizeOperation.signature.params = #[.erased, .tobject] := by
  have typed : FirBlueprint.Contracts.ArrayFragment.CanonicalArrayDecl sizeDecl := by decide
  have shape := arrayImportLaneShape (decl := sizeDecl) typed
  change (arrayImport sizeDecl).signature.params = _
  apply Array.toList_inj.mp
  simpa [sizeDecl, arrayDecl, param, FirBlueprint.Contracts.ArrayFragment.arrayArity?] using shape

private theorem initialRelated :
    ConcreteRuntimeRel initial.host.runtime (initialWitness #[] #[]) ({} : RuntimeState) :=
  ConcreteRuntimeRel.moduleInitial #[] #[] []

private theorem zeroAllocationBudget :
    initial.host.runtime.heap.AddressSpaceBudget (residentArrayAllocationBytes 0) := by
  exact (budget_iff 0).mpr (by omega)

private theorem initialConcreteHeap : initial.host.runtime.heap = MemoryState.initial := by
  rfl

private theorem tooLargeResidentArrayAllocation (capacity : Nat)
    (capacityFits : capacity < UInt32.size)
    (tooLarge : wordModulus < heapBase + residentArrayAllocationBytes capacity) :
    allocateResidentArray initial.host.runtime.heap #[] capacity =
      .error (.target (.addressSpaceExhausted
        (heapBase + residentArrayAllocationBytes capacity))) := by
  rw [initialConcreteHeap]
  have heapAligned : align8 MemoryState.initial.heapCursor = heapBase := by
    apply align8_eq_of_mod_eq_zero
    simp [MemoryState.initial, heapBase]
  have requestedBytes :
      align8 (headerBytes + target.semanticSlotBytes * capacity) =
        residentArrayAllocationBytes capacity := rfl
  have requestAligned :
      align8 (residentArrayAllocationBytes capacity) =
        residentArrayAllocationBytes capacity :=
    align8_eq_of_mod_eq_zero _ (align8_mod _)
  have requestLarge :
      wordModulus < align8 MemoryState.initial.heapCursor +
        align8 (align8 (headerBytes + target.semanticSlotBytes * capacity)) := by
    rw [heapAligned, requestedBytes, requestAligned]
    exact tooLarge
  have notSmall :
      ¬ align8 (headerBytes + target.semanticSlotBytes * capacity) < headerBytes := by
    have minimum := align8_ge (headerBytes + target.semanticSlotBytes * capacity)
    rw [requestedBytes] at minimum
    omega
  have notSmallAllocation : ¬ residentArrayAllocationBytes capacity < headerBytes := by
    rw [← requestedBytes]
    exact notSmall
  have memoryAllocation :
      MemoryState.initial.allocate (residentArrayAllocationBytes capacity) =
        .error (.addressSpaceExhausted
          (heapBase + residentArrayAllocationBytes capacity)) := by
    unfold MemoryState.allocate
    rw [ite_eq_right notSmallAllocation]
    simp only [requestAligned, heapAligned]
    rw [ite_eq_left tooLarge]
    rfl
  have allocationError :
      MemoryState.initial.allocateObject .opaque
        (target.semanticSlotBytes * capacity) false residentArrayMarker
          0 (UInt32.ofNat capacity) 0 =
        .error (.addressSpaceExhausted
          (heapBase + residentArrayAllocationBytes capacity)) := by
    unfold MemoryState.allocateObject
    dsimp only
    rw [requestedBytes, memoryAllocation]
    rfl
  unfold allocateResidentArray
  have logicalSize : uint32Field "Array logical size" 0 = .ok (UInt32.ofNat 0) := by
    simp [uint32Field]
  have physicalCapacity :
      uint32Field "Array capacity" capacity = .ok (UInt32.ofNat capacity) := by
    simp [uint32Field, capacityFits]
  simp only [Array.size_empty, Nat.zero_le, logicalSize, physicalCapacity, ite_true,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [allocationError, liftMemory, ConcreteError.ofMemory]

private theorem immediateCapacityFitsUInt32 (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload) : capacity < UInt32.size := by
  norm_num [maxImmediatePayload, UInt32.size] at fits ⊢
  omega

private theorem emptyTooLargeProviderRejects (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload)
    (minimum : firstTooLargeCapacity ≤ capacity) :
    unifiedProvider.call
      (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) initial.host.runtime =
        .error (.target (.addressSpaceExhausted
          (heapBase + residentArrayAllocationBytes capacity))) := by
  have tooLarge := residentArrayEnd_tooLarge_of_minimum minimum
  have payloadToNat : (UInt64.ofNat capacity).toNat = capacity := by
    apply UInt64.toNat_ofNat_of_lt'
    norm_num [maxImmediatePayload, UInt64.size] at fits ⊢
    omega
  have payloadFits : (UInt64.ofNat capacity).toNat ≤ maxImmediatePayload := by
    simpa [payloadToNat] using fits
  have decodedCapacity : decodeNaturalLane initial.host.runtime.heap
      (.word32 (Word32.encodeImmediate capacity fits)) = .ok capacity := by
    simpa [Word32.encodeImmediate, payloadToNat] using
      (decodeNaturalLane_refines initialRelated.heap
        (.tobject (.tagged (.immediate (UInt64.ofNat capacity) payloadFits)))
        (.tagged (UInt64.ofNat capacity)))
  have arrayCall : arrayExternalProvider.call
      (arrayRequest ``Array.emptyWithCapacity emptyOperation.paramTypes
        emptyOperation.resultType #[.erased, .tobject]
        [.word32 Word32.zero, .word32 (Word32.encodeImmediate capacity fits)])
      initial.host.runtime =
        .error (.target (.addressSpaceExhausted
          (heapBase + residentArrayAllocationBytes capacity))) := by
    simp [arrayExternalProvider, arrayRequest, decodedCapacity,
      tooLargeResidentArrayAllocation, tooLarge, immediateCapacityFitsUInt32 capacity fits,
      emptyOperation, arrayOperation, emptyDecl, param, arrayDecl,
      Word32.zero, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simpa [unifiedProvider, NatOperation.ofName, capacityEmptyRequest,
    arrayRequest, emptyOperation, arrayOperation, emptyDecl] using arrayCall

private theorem zeroArrayArguments :
    ArrayArguments (initialWitness #[] #[]) true
      [LaneValue.word32 Word32.zero, LaneValue.word32 zeroPayloadWord]
      [Value.erased, Value.object (.tagged 0)] := by
  have fits : (0 : UInt64).toNat ≤ maxImmediatePayload := by decide
  exact .erased (.cons (.tobject (.tagged (.immediate 0 fits))) .nil)

private theorem capacityArrayArguments (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload) :
    ArrayArguments (initialWitness #[] #[]) true
      [LaneValue.word32 Word32.zero,
        LaneValue.word32 (Word32.encodeImmediate capacity fits)]
      [Value.erased, Value.object (.tagged (UInt64.ofNat capacity))] := by
  have payloadToNat : (UInt64.ofNat capacity).toNat = capacity := by
    apply UInt64.toNat_ofNat_of_lt'
    norm_num [maxImmediatePayload, UInt64.size] at fits ⊢
    omega
  have payloadFits : (UInt64.ofNat capacity).toNat ≤ maxImmediatePayload := by
    simpa [payloadToNat] using fits
  have encoded :
      Word32.encodeImmediate (UInt64.ofNat capacity).toNat payloadFits =
        Word32.encodeImmediate capacity fits := by
    simp [Word32.encodeImmediate, payloadToNat]
  rw [← encoded]
  exact .erased (.cons (.tobject (.tagged (.immediate (UInt64.ofNat capacity) payloadFits))) .nil)

private theorem positiveEmptyProviderReturns (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload)
    (budgeted : capacity ≤ 536870780) :
    ∃ (response : ConcreteExternalResponse) (witness : RefinementWitness)
      (receiver : Word32),
      unifiedProvider.call
        (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) initial.host.runtime =
          .ok response ∧
      response.value = .word32 receiver ∧
      ConcreteExternalResponseRel (initialWitness #[] #[]) witness
        (emptyOperation.request
          #[.erased, .object (.tagged (UInt64.ofNat capacity))]) {} .tobject response
        (semanticEmptyArrayResponse {} capacity) ∧
      response.heap.AddressSpaceBudget 0 := by
  have allocationBudget :
      initial.host.runtime.heap.AddressSpaceBudget
        (residentArrayAllocationBytes capacity) := by
    exact (budget_iff capacity).mpr budgeted
  have payloadToNat : (UInt64.ofNat capacity).toNat = capacity := by
    apply UInt64.toNat_ofNat_of_lt'
    norm_num [maxImmediatePayload, UInt64.size] at fits ⊢
    omega
  obtain ⟨response, witness, receiver, sourceCall, concreteCall,
      responseRelated, responseValue, residualBudget⟩ :=
    ArrayExternalBudget.refines
      (step := .empty (.tagged (UInt64.ofNat capacity)))
      (related := initialRelated)
      (arguments := capacityArrayArguments capacity fits)
      (types := emptyOperation.paramTypes) (type := emptyOperation.resultType)
      (kinds := #[.erased, .tobject])
      (natKinds := by intro name; contradiction)
      (budget := allocationBudget) (fits := by rw [payloadToNat])
  have installedCall : unifiedProvider.call
      (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) initial.host.runtime =
        .ok response := by
    simpa [unifiedProvider, NatOperation.ofName, capacityEmptyRequest, arrayRequest,
      emptyOperation, arrayOperation, emptyDecl] using concreteCall
  have responseRelated' : ConcreteExternalResponseRel (initialWitness #[] #[]) witness
      (emptyOperation.request #[.erased, .object (.tagged (UInt64.ofNat capacity))])
      {} .tobject response (semanticEmptyArrayResponse {} capacity) := by
    simpa [payloadToNat, FirTalos.ExternalOperation.request,
      emptyOperation, arrayOperation, emptyDecl, param, arrayDecl]
      using responseRelated
  have remainingBudget : response.heap.AddressSpaceBudget 0 := by
    rw [payloadToNat] at residualBudget
    simpa using residualBudget
  exact ⟨response, witness, receiver, installedCall, responseValue,
    responseRelated', remainingBudget⟩

private theorem positiveEmptyPushProviderReturns (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload)
    (budgeted : capacity ≤ 536870780) (positive : 0 < capacity) :
    ∃ (emptyResponse pushResponse sizeResponse : ConcreteExternalResponse)
      (emptyWitness pushWitness sizeWitness : RefinementWitness)
      (receiver pushed length : Word32),
      unifiedProvider.call
        (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) initial.host.runtime =
          .ok emptyResponse ∧
      emptyResponse.value = .word32 receiver ∧
      unifiedProvider.call (capacityPushConcreteRequest receiver
        (Word32.encodeImmediate capacity fits))
        (initial.host.runtime.applyExternalResponse
          (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse) =
            .ok pushResponse ∧
      pushResponse.value = .word32 pushed ∧
      unifiedProvider.call (sizeConcreteRequest pushed)
        ((initial.host.runtime.applyExternalResponse
          (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse).applyExternalResponse
            (capacityPushConcreteRequest receiver (Word32.encodeImmediate capacity fits)) pushResponse) =
          .ok sizeResponse ∧
      sizeResponse.value = .word32 length ∧
      length = onePayloadWord ∧
      ConcreteRuntimeRel
        (initial.host.runtime.applyExternalResponse
          (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse)
        emptyWitness
        (semanticExternalRuntimeAfter
          (emptyOperation.request #[.erased, .object (.tagged (UInt64.ofNat capacity))])
          {} (semanticEmptyArrayResponse {} capacity)) ∧
      ConcreteExternalResponseRel emptyWitness pushWitness
        (pushOperation.request #[.erased, .object (.heap 0),
          .object (.tagged (UInt64.ofNat capacity))])
        (semanticExternalRuntimeAfter
          (emptyOperation.request #[.erased, .object (.tagged (UInt64.ofNat capacity))])
          {} (semanticEmptyArrayResponse {} capacity)) .tobject pushResponse
        (arrayExternalResponse
          { semanticExternalRuntimeAfter
              (emptyOperation.request #[.erased, .object (.tagged (UInt64.ofNat capacity))])
              {} (semanticEmptyArrayResponse {} capacity) with
            heap := [(0, semanticArrayCell #[.object (.tagged (UInt64.ofNat capacity))] capacity)] }
          (.object (.heap 0))) ∧
      ConcreteExternalResponseRel pushWitness sizeWitness
        (sizeOperation.request #[.erased, .object (.heap 0)])
        (semanticExternalRuntimeAfter
          (pushOperation.request #[.erased, .object (.heap 0),
            .object (.tagged (UInt64.ofNat capacity))])
          (semanticExternalRuntimeAfter
            (emptyOperation.request #[.erased, .object (.tagged (UInt64.ofNat capacity))])
            {} (semanticEmptyArrayResponse {} capacity))
          (arrayExternalResponse
            { semanticExternalRuntimeAfter
                (emptyOperation.request #[.erased, .object (.tagged (UInt64.ofNat capacity))])
                {} (semanticEmptyArrayResponse {} capacity) with
              heap := [(0, semanticArrayCell #[.object (.tagged (UInt64.ofNat capacity))] capacity)] }
            (.object (.heap 0)))) .tobject sizeResponse
        (semanticNaturalExternalResponse
          (semanticExternalRuntimeAfter
            (pushOperation.request #[.erased, .object (.heap 0),
              .object (.tagged (UInt64.ofNat capacity))])
            (semanticExternalRuntimeAfter
              (emptyOperation.request #[.erased, .object (.tagged (UInt64.ofNat capacity))])
              {} (semanticEmptyArrayResponse {} capacity))
            (arrayExternalResponse
              { semanticExternalRuntimeAfter
                  (emptyOperation.request #[.erased, .object (.tagged (UInt64.ofNat capacity))])
                  {} (semanticEmptyArrayResponse {} capacity) with
                heap := [(0, semanticArrayCell #[.object (.tagged (UInt64.ofNat capacity))] capacity)] }
              (.object (.heap 0)))) 1) ∧
      sizeResponse.heap.AddressSpaceBudget 0 := by
  obtain ⟨emptyResponse, emptyWitness, receiver, emptyCall, emptyValue,
      emptyResponseRel, emptyBudget⟩ :=
    positiveEmptyProviderReturns capacity fits budgeted
  let item : Value := .object (.tagged (UInt64.ofNat capacity))
  let sourceEmptyRequest := emptyOperation.request #[.erased, item]
  let sourceEmptyRuntime := semanticExternalRuntimeAfter sourceEmptyRequest {}
    (semanticEmptyArrayResponse {} capacity)
  let sourcePushRequest := pushOperation.request #[.erased, .object (.heap 0), item]
  let sourceAfterPush : RuntimeState := { sourceEmptyRuntime with
    heap := [(0, semanticArrayCell #[item] capacity)] }
  let sourcePushResponse := arrayExternalResponse sourceAfterPush (.object (.heap 0))
  let sourceAfterPushCall := semanticExternalRuntimeAfter sourcePushRequest
    sourceEmptyRuntime sourcePushResponse
  have payloadToNat : (UInt64.ofNat capacity).toNat = capacity := by
    apply UInt64.toNat_ofNat_of_lt'
    norm_num [maxImmediatePayload, UInt64.size] at fits ⊢
    omega
  have small : (UInt64.ofNat capacity).toNat ≤ maxImmediatePayload := by
    simpa [payloadToNat] using fits
  have encodedEq := encodeImmediateOfNat capacity fits small payloadToNat
  have emptyRequestRelated : ConcreteExternalRequestRel (initialWitness #[] #[])
      (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) sourceEmptyRequest := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [capacityEmptyRequest, emptyOperation, arrayOperation,
        emptyDecl, param, arrayDecl]
    · simp [capacityEmptyRequest, sourceEmptyRequest,
        FirTalos.ExternalOperation.request, emptyOperation]
    · simp [capacityEmptyRequest, sourceEmptyRequest,
        FirTalos.ExternalOperation.request, emptyOperation]
    · intro i kind lane value hk hl hv
      have bound : i < 2 := by
        have := (Array.getElem?_eq_some_iff.mp hk).1
        simpa [capacityEmptyRequest] using this
      interval_cases i
      · simp [capacityEmptyRequest, sourceEmptyRequest, item,
          FirTalos.ExternalOperation.request, emptyOperation] at hk hl hv
        subst kind
        subst lane
        subst value
        exact .erased
      · simp [capacityEmptyRequest, sourceEmptyRequest, item,
          FirTalos.ExternalOperation.request, emptyOperation] at hk hl hv
        subst kind
        subst lane
        subst value
        rw [← encodedEq]
        exact .tobject (.tagged (.immediate (UInt64.ofNat capacity) small))
  have afterEmptyRelated := initialRelated.applyExternalResponse emptyRequestRelated
    emptyResponseRel
  have emptyArray : LiveArray sourceEmptyRuntime 0 (semanticArrayCell #[] capacity) #[] capacity := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · simp [sourceEmptyRuntime, sourceEmptyRequest, item,
        semanticExternalRuntimeAfter, semanticEmptyArrayResponse, arrayExternalResponse,
        semanticArrayResult, semanticArrayCell, findCell?]
    · simp
  have receiverRelated : ValueRel emptyWitness .tobject (.word32 receiver)
      (.object (.heap 0)) := by
    simpa [capacityEmptyRequest, emptyValue, semanticEmptyArrayResponse, arrayExternalResponse,
      semanticArrayResult] using afterEmptyRelated.2
  have payloadFits : (UInt64.ofNat capacity).toNat ≤ maxImmediatePayload := by
    exact small
  have payloadWordRel : ValueRel emptyWitness .tobject
      (.word32 (Word32.encodeImmediate capacity fits)) item := by
    rw [← encodedEq]
    exact .tobject (.tagged (.immediate (UInt64.ofNat capacity) payloadFits))
  have pushArgs : ArrayArguments emptyWitness true
      [.word32 Word32.zero, .word32 receiver,
        .word32 (Word32.encodeImmediate capacity fits)]
      [.erased, .object (.heap 0), item] :=
    .erased (.cons receiverRelated (.cons payloadWordRel .nil))
  have pushRequestRelated : ConcreteExternalRequestRel emptyWitness
      (capacityPushConcreteRequest receiver (Word32.encodeImmediate capacity fits))
      sourcePushRequest := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [capacityPushConcreteRequest, pushOperation, arrayOperation,
        pushDecl, param, arrayDecl]
    · simp [capacityPushConcreteRequest, sourcePushRequest,
        FirTalos.ExternalOperation.request, pushOperation]
    · simp [capacityPushConcreteRequest, sourcePushRequest,
        FirTalos.ExternalOperation.request, pushOperation]
    · intro i kind lane value hk hl hv
      have bound : i < 3 := by
        have := (Array.getElem?_eq_some_iff.mp hk).1
        simpa [capacityPushConcreteRequest] using this
      interval_cases i
      · simp [capacityPushConcreteRequest, sourcePushRequest, item,
          FirTalos.ExternalOperation.request, pushOperation] at hk hl hv
        subst kind
        subst lane
        subst value
        exact .erased
      · simp [capacityPushConcreteRequest, sourcePushRequest, item,
          FirTalos.ExternalOperation.request, pushOperation] at hk hl hv
        subst kind
        subst lane
        subst value
        exact receiverRelated
      · simp [capacityPushConcreteRequest, sourcePushRequest, item,
          FirTalos.ExternalOperation.request, pushOperation] at hk hl hv
        subst kind
        subst lane
        subst value
        rw [← encodedEq]
        exact .tobject (.tagged (.immediate (UInt64.ofNat capacity) payloadFits))
  have changed : setCell sourceEmptyRuntime 0
      { semanticArrayCell #[] capacity with object := .array #[item] capacity } =
        .ok sourceAfterPush := by
    simp [sourceAfterPush, sourceEmptyRuntime, sourceEmptyRequest, item, setCell,
      replaceCell, semanticExternalRuntimeAfter, semanticEmptyArrayResponse,
      arrayExternalResponse, semanticArrayResult, semanticArrayCell]
  have pushStep : ArrayExternalBudget sourceEmptyRuntime ``Array.push
      #[.erased, .object (.heap 0), item] sourcePushResponse 0 := by
    exact .push emptyArray rfl rfl (by simpa using positive) changed
  obtain ⟨pushResponse, pushWitness, pushed, _, concretePushCall,
      pushResponseRel, pushValue, pushBudget⟩ :=
    ArrayExternalBudget.refines pushStep afterEmptyRelated.1
      pushArgs pushOperation.paramTypes pushOperation.resultType #[.erased, .tobject, .tobject]
      (by intro name; contradiction) emptyBudget (by omega)
  have installedPushCall : unifiedProvider.call
      (capacityPushConcreteRequest receiver (Word32.encodeImmediate capacity fits))
      (initial.host.runtime.applyExternalResponse
        (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse) =
        .ok pushResponse := by
    simpa [unifiedProvider, NatOperation.ofName, capacityPushConcreteRequest,
      pushOperation, arrayOperation, pushDecl, param, arrayDecl, arrayRequest] using concretePushCall
  have pushResponseRel' : ConcreteExternalResponseRel emptyWitness pushWitness
      sourcePushRequest sourceEmptyRuntime .tobject pushResponse sourcePushResponse := by
    simpa [sourcePushRequest, sourceEmptyRuntime, item, pushOperation, arrayOperation,
      FirTalos.ExternalOperation.request, pushDecl, param, arrayDecl] using pushResponseRel
  have afterPushRelated := afterEmptyRelated.1.applyExternalResponse pushRequestRelated
    pushResponseRel'
  have pushedRelated : ValueRel pushWitness .tobject (.word32 pushed)
      (.object (.heap 0)) := by
    simpa [pushValue, capacityPushConcreteRequest, sourcePushResponse,
      arrayExternalResponse] using afterPushRelated.2
  have sizeArray : LiveArray sourceAfterPushCall 0
      (semanticArrayCell #[item] capacity) #[item] capacity := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · simp [sourceAfterPushCall, sourceAfterPush, sourcePushRequest, sourceEmptyRuntime,
        sourcePushResponse, sourceEmptyRequest, item, semanticExternalRuntimeAfter,
        semanticEmptyArrayResponse, arrayExternalResponse, semanticArrayResult,
        semanticArrayCell, findCell?]
    · simpa only [Array.size_singleton] using (Nat.succ_le_iff.mpr positive)
  have sizeRequestRelated : ConcreteExternalRequestRel pushWitness (sizeConcreteRequest pushed)
      (sizeOperation.request #[.erased, .object (.heap 0)]) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [sizeConcreteRequest, sizeOperation, arrayOperation, sizeDecl, param, arrayDecl]
    · simp [sizeConcreteRequest, sizeOperation, arrayOperation, sizeDecl, param, arrayDecl,
        sizeOperation, FirTalos.ExternalOperation.request]
    · simp [sizeConcreteRequest, sizeOperation, arrayOperation, sizeDecl, param, arrayDecl,
        FirTalos.ExternalOperation.request]
    · intro i kind lane value hk hl hv
      have bound : i < 2 := by
        have := (Array.getElem?_eq_some_iff.mp hk).1
        simpa [sizeConcreteRequest] using this
      interval_cases i
      · simp [sizeConcreteRequest, FirTalos.ExternalOperation.request] at hk hl hv
        subst kind
        subst lane
        subst value
        exact .erased
      · simp [sizeConcreteRequest, FirTalos.ExternalOperation.request] at hk hl hv
        subst kind
        subst lane
        subst value
        exact pushedRelated
  let sourceSizeRequest := sizeOperation.request #[.erased, .object (.heap 0)]
  let sourceSizeResponse := semanticNaturalExternalResponse sourceAfterPushCall 1
  have sizeStep : ArrayExternalBudget sourceAfterPushCall ``Array.size
      #[.erased, .object (.heap 0)] sourceSizeResponse (naturalAllocationBytes 1) := by
    simpa [sourceSizeResponse, Array.size_singleton] using
      (ArrayExternalBudget.size sizeArray)
  have zeroSizeCost : naturalAllocationBytes 1 = 0 := by
    simp [naturalAllocationBytes, maxImmediatePayload, maxTaggedPayload]
  have sizeBudget :
      (ConcreteRuntimeState.applyExternalResponse
        (capacityPushConcreteRequest receiver (Word32.encodeImmediate capacity fits))
        (initial.host.runtime.applyExternalResponse
          (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse)
        pushResponse).heap.AddressSpaceBudget 0 := by
    change pushResponse.heap.AddressSpaceBudget 0
    simpa using pushBudget
  obtain ⟨sizeResponse, sizeWitness, length, _, concreteSizeCall,
      sizeResponseRel, sizeValue, sizeResidual⟩ :=
    ArrayExternalBudget.refines sizeStep afterPushRelated.1
      (.erased (.cons pushedRelated .nil)) sizeOperation.paramTypes sizeOperation.resultType
      #[.erased, .tobject] (by intro name; contradiction) sizeBudget
      (by rw [zeroSizeCost])
  have installedSizeCall : unifiedProvider.call (sizeConcreteRequest pushed)
      ((initial.host.runtime.applyExternalResponse
        (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse).applyExternalResponse
        (capacityPushConcreteRequest receiver (Word32.encodeImmediate capacity fits)) pushResponse) =
        .ok sizeResponse := by
    simpa [unifiedProvider, NatOperation.ofName, sizeConcreteRequest, sizeOperation,
      erasedWord, Word32.ofUInt32, Word32.zero,
      arrayOperation, sizeDecl, param, arrayDecl, arrayRequest] using concreteSizeCall
  have sizeResponseRel' : ConcreteExternalResponseRel pushWitness sizeWitness
      (sizeOperation.request #[.erased, .object (.heap 0)]) sourceAfterPushCall .tobject
      sizeResponse sourceSizeResponse := by
    simpa [sourceAfterPushCall, sourceSizeRequest, sourceSizeResponse, sourcePushRequest,
      sourceEmptyRuntime, sourcePushResponse, sourceAfterPush, sourceEmptyRequest, item,
      sizeOperation, pushOperation, emptyOperation, arrayOperation,
      FirTalos.ExternalOperation.request, semanticExternalRuntimeAfter,
      semanticEmptyArrayResponse, arrayExternalResponse, semanticArrayResult,
      semanticArrayCell, semanticNaturalExternalResponse, sizeDecl, pushDecl, emptyDecl,
      param, arrayDecl] using sizeResponseRel
  let concreteAfterPush :=
    (initial.host.runtime.applyExternalResponse
      (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse).applyExternalResponse
      (capacityPushConcreteRequest receiver (Word32.encodeImmediate capacity fits)) pushResponse
  have pushedAddress : pushWitness.locations.lookup? 0 = some pushed := by
    cases pushedRelated with
    | tobject objectRel =>
      cases objectRel with
      | heap heapRel =>
        cases heapRel with
        | mapped found => exact found
  have readSize : readResidentArraySize concreteAfterPush.heap pushed = .ok 1 := by
    simpa only [Array.size_singleton] using
      (afterPushRelated.1.heap.readResidentArraySize_refines pushedAddress
        sizeArray.found sizeArray.live sizeArray.shape)
  have allocatedOne : allocateNatural concreteAfterPush.heap 1 =
      .ok (concreteAfterPush.heap, onePayloadWord) := by
    simp [allocateNatural, encodeTagged, onePayloadWord, Word32.encodeImmediate,
      maxImmediatePayload, maxTaggedPayload]
  have exactConcreteSizeCall :
      arrayExternalProvider.call
        (arrayRequest ``Array.size sizeOperation.paramTypes sizeOperation.resultType
          #[.erased, .tobject] [.word32 erasedWord, .word32 pushed]) concreteAfterPush =
        .ok (concreteNaturalExternalResponse concreteAfterPush concreteAfterPush.heap onePayloadWord) := by
    simp [arrayExternalProvider, arrayRequest, sizeOperation, arrayOperation,
      readSize, allocatedOne, erasedWord, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have concreteResponseEq : sizeResponse =
      concreteNaturalExternalResponse concreteAfterPush concreteAfterPush.heap onePayloadWord := by
    exact Except.ok.inj (concreteSizeCall.symm.trans exactConcreteSizeCall)
  have exactSizeValue : sizeResponse.value = .word32 onePayloadWord := by
    rw [concreteResponseEq]
    rfl
  have exactLength : length = onePayloadWord := by
    have same := sizeValue.symm.trans exactSizeValue
    cases same
    rfl
  exact ⟨emptyResponse, pushResponse, sizeResponse, emptyWitness, pushWitness,
    sizeWitness, receiver, pushed, length, emptyCall, emptyValue, installedPushCall,
    pushValue, installedSizeCall, sizeValue, exactLength, afterEmptyRelated.1,
    pushResponseRel', sizeResponseRel', by simpa using sizeResidual⟩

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
      emptyResponse.heap.heapCursor = heapBase + residentArrayAllocationBytes 0 ∧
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
  have fitsWord : (0 : Nat) < UInt32.size := by decide
  obtain ⟨_, allocatedHeap, address, allocated, _⟩ :=
    emptyArrayAllocation_of_budget initialRelated.heap.frontier 0
      (residentArrayAllocationBytes 0) concreteBudget (Nat.le_refl _)
  have decodedCapacity : decodeNaturalLane initial.host.runtime.heap
      (.word32 zeroPayloadWord) = .ok 0 := by
    have fits : (0 : UInt64).toNat ≤ maxImmediatePayload := by decide
    simpa [zeroPayloadWord] using
      (decodeNaturalLane_refines initialRelated.heap
        (.tobject (.tagged (.immediate 0 fits))) (.tagged 0))
  let exactResponse := concreteEmptyArrayResponse initial.host.runtime allocatedHeap address
  have exactCall : arrayExternalProvider.call
      (arrayRequest ``Array.emptyWithCapacity emptyOperation.paramTypes
        emptyOperation.resultType #[.erased, .tobject]
        [.word32 Word32.zero, .word32 zeroPayloadWord]) initial.host.runtime =
      .ok exactResponse := by
    simp [arrayExternalProvider, arrayRequest, decodedCapacity, allocated,
      exactResponse, emptyOperation, arrayOperation, emptyDecl, param, arrayDecl,
      Word32.zero, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have responseEq : exactResponse = emptyResponse := by
    exact Except.ok.inj (exactCall.symm.trans concreteCall)
  have cursorEq : allocatedHeap.heapCursor = heapBase + residentArrayAllocationBytes 0 := by
    obtain ⟨middle, objectAllocated, _, cursor⟩ :=
      allocateResidentArray_decompose initial.host.runtime.heap allocatedHeap #[] 0 address
        (by simp) (by decide) fitsWord allocated
    have addressEq := initialRelated.heap.frontier.allocateObject_address objectAllocated
    have initialCursor : initial.host.runtime.heap.heapCursor = heapBase := by
      simp [initial, emptyStore]
    rw [cursor, MemoryState.allocateObject_extent objectAllocated, addressEq, initialCursor]
    simp [residentArrayAllocationBytes, align8, headerBytes, target, heapBase]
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
  have responseCursor : emptyResponse.heap.heapCursor =
      heapBase + residentArrayAllocationBytes 0 := by
    rw [← responseEq]
    exact cursorEq
  refine ⟨emptyResponse, afterWitness, receiver, installedCall, receiverEq,
    actualEmptyImport, actualPushImport, responseRelated', responseCursor, ?_⟩
  simpa [pushConcreteRequest, pushOperation, arrayOperation, pushDecl,
    arrayRequest, unifiedProvider, NatOperation.ofName] using rejected

def zeroCapacityPushFailure : HostFailure :=
  .runtime (.source (.runtime (.objectFieldOutOfBounds 0 0)))

set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

private def generated : { symbolic : Fir.Wasm.Module // lowerSupported program = .ok symbolic } := by
  exact ⟨_, by conv_lhs => cbv⟩

private theorem generatedStages :
    ∃ target hosts, FirTalos.adapt generated.val = .ok target ∧
      resolveHosts generated.val = .ok hosts := by
  obtain ⟨_, _, _, _, symbolic, target, hosts, lowered, _, adapted, resolved⟩ :=
    unifiedCompilerAcceptance_sourceOnly admitted
  have symbolEq : symbolic = generated.val := Except.ok.inj (lowered.symm.trans generated.property)
  cases symbolEq
  exact ⟨target, hosts, adapted, resolved⟩

private def compiledTarget : FirTalos.AdaptedModule :=
  match FirTalos.adapt generated.val with
  | .ok target => target
  | .error _ => FirTalos.AdaptedModule.mk
      ({ funcs := [], imports := [], exports := [] } : Wasm.Module)
      ⟨#[]⟩

private theorem compiledTarget_ok : FirTalos.adapt generated.val = .ok compiledTarget := by
  obtain ⟨target, _, adapted, _⟩ := generatedStages
  cases h : FirTalos.adapt generated.val with
  | error error => simp [h] at adapted
  | ok result =>
    have same : target = result := Except.ok.inj (adapted.symm.trans h)
    subst target
    simp [compiledTarget, h]

private def compiledHosts : ResolvedHosts :=
  match resolveHosts generated.val with
  | .ok hosts => hosts
  | .error _ => ⟨[]⟩

private theorem compiledHosts_ok : resolveHosts generated.val = .ok compiledHosts := by
  obtain ⟨_, hosts, _, resolved⟩ := generatedStages
  cases h : resolveHosts generated.val with
  | error error => simp [h] at resolved
  | ok result =>
    have same : hosts = result := Except.ok.inj (resolved.symm.trans h)
    subst hosts
    simp [compiledHosts, h]

private def compiled : UnifiedCompilation :=
  ⟨generated.val, compiledTarget, compiledHosts⟩

private theorem compiled_ok : checkUnifiedCompilation program = .ok compiled := by
  simp [checkUnifiedCompilation, generated.property, compiledTarget_ok, compiledHosts_ok,
    compiled, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def symbolicFunction : Fir.Wasm.Function :=
  { name := entry
    params := #[(⟨`capacity⟩, .tobject)]
    locals := #[(⟨`empty⟩, .tobject), (⟨`pushed⟩, .tobject), (⟨`length⟩, .tobject)]
    results := #[.tobject]
    body := [.i32Const .erased 0, .localGet ⟨`capacity⟩,
      .call (.declaration ``Array.emptyWithCapacity), .localSet ⟨`empty⟩,
      .i32Const .erased 0, .localGet ⟨`empty⟩, .localGet ⟨`capacity⟩,
      .call (.declaration ``Array.push), .localSet ⟨`pushed⟩,
      .i32Const .erased 0, .localGet ⟨`pushed⟩,
      .call (.declaration ``Array.size), .localSet ⟨`length⟩,
      .localGet ⟨`length⟩, .ret] }

private def compiledFunction : Wasm.Function :=
  { params := [.i32]
    locals := [.i32, .i32, .i32]
    body := [.const 0, .localGet 0, .call 0, .localSet 1,
      .const 0, .localGet 1, .localGet 0, .call 1, .localSet 2,
      .const 0, .localGet 2, .call 2, .localSet 3, .localGet 3, .ret]
    results := [.i32] }

private def compiledImports : List Wasm.ImportDecl := [
  { module := "lean.extern", name := "Array.emptyWithCapacity",
    params := [.i32, .i32], results := [.i32] },
  { module := "lean.extern", name := "Array.push",
    params := [.i32, .i32, .i32], results := [.i32] },
  { module := "lean.extern", name := "Array.size",
    params := [.i32, .i32], results := [.i32] }]

private theorem generatedFunctionsExact :
    generated.val.functions.toList = [symbolicFunction] := by
  conv_lhs => cbv
  rfl

private theorem generatedExportsExact : generated.val.exports = #[entry] := by
  conv_lhs => cbv
  rfl

private theorem emptyCallIndex :
    FirTalos.callIndex? generated.val (.declaration ``Array.emptyWithCapacity) = some 0 := by
  conv_lhs => cbv

private theorem pushCallIndex :
    FirTalos.callIndex? generated.val (.declaration ``Array.push) = some 1 := by
  conv_lhs => cbv

private theorem sizeCallIndex :
    FirTalos.callIndex? generated.val (.declaration ``Array.size) = some 2 := by
  conv_lhs => cbv

private theorem symbolicInstructions :
    FirTalos.instructions generated.val symbolicFunction [] symbolicFunction.body =
      .ok compiledFunction.body := by
  simp [FirTalos.instructions, FirTalos.instruction, FirTalos.findFVar?,
    emptyCallIndex, pushCallIndex,
    sizeCallIndex, symbolicFunction, compiledFunction, Bind.bind, Except.bind,
    Pure.pure, Except.pure, pure]

private theorem symbolicFunctionTerminal :
    FirTalos.functionTerminal generated.val symbolicFunction = [] := by
  simp only [FirTalos.functionTerminal]
  split <;> simp [symbolicFunction]

private theorem symbolicFunctionAdapted :
    FirTalos.function generated.val symbolicFunction = .ok compiledFunction := by
  unfold FirTalos.function
  rw [symbolicInstructions]
  simp [FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType, symbolicFunction,
    compiledFunction, Bind.bind, Except.bind, Pure.pure, Except.pure]
  simpa [symbolicFunction] using symbolicFunctionTerminal

private theorem adaptedFunctionsExact :
    generated.val.functions.toList.mapM (FirTalos.function generated.val) =
      .ok [compiledFunction] := by
  rw [generatedFunctionsExact]
  simp [symbolicFunctionAdapted, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem compiledTargetFunctionAt :
    compiledTarget.wasmModule.funcs[0]? = some compiledFunction := by
  obtain ⟨functions, functionsAdapted, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout compiledTarget_ok
  have functionsEq : functions = [compiledFunction] :=
    Except.ok.inj (functionsAdapted.symm.trans adaptedFunctionsExact)
  rw [layout, functionsEq]
  rfl

private theorem compiledTargetImportArity :
    compiledTarget.wasmModule.imports.map (fun import_ => import_.params.length) = [2, 3, 2] := by
  obtain ⟨_, _, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout compiledTarget_ok
  rw [layout]
  conv_lhs => cbv

private theorem compiledTargetImportShape :
    compiledTarget.wasmModule.imports.map
      (fun import_ => (import_.params.length, import_.results.length)) =
      [(2, 1), (3, 1), (2, 1)] := by
  obtain ⟨_, _, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout compiledTarget_ok
  rw [layout]
  conv_lhs => cbv

private theorem generatedImportCount : generated.val.imports.size = 3 := by
  conv_lhs => cbv

private def emptySourceImport : Fir.Wasm.Import :=
  generated.val.imports[0]'(by rw [generatedImportCount]; omega)

private def pushSourceImport : Fir.Wasm.Import :=
  generated.val.imports[1]'(by rw [generatedImportCount]; omega)

private theorem emptySourceImportAt :
    generated.val.imports[0]? = some emptySourceImport := by
  exact Array.getElem?_eq_getElem (by rw [generatedImportCount]; omega)

private theorem pushSourceImportAt :
    generated.val.imports[1]? = some pushSourceImport := by
  exact Array.getElem?_eq_getElem (by rw [generatedImportCount]; omega)

private theorem emptySourceImportKey :
    emptySourceImport.key = .external ``Array.emptyWithCapacity := by
  conv_lhs => cbv

private theorem pushSourceImportKey :
    pushSourceImport.key = .external ``Array.push := by
  conv_lhs => cbv

private theorem emptyHostAt :
    compiledHosts.env.funcs[0]? = some (externalFn emptyOperation .tobject) := by
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at (index := 0) (sourceImport := emptySourceImport)
      compiledHosts_ok emptySourceImportAt emptySourceImportKey
  have metadata : types = (⟨emptyOperation.paramTypes, emptyOperation.resultType⟩ : ExternalTypes) := by
    have typesExact : emptySourceImport.externalTypes? =
        some ⟨emptyOperation.paramTypes, emptyOperation.resultType⟩ := by
      conv_lhs => cbv
      simp [emptyOperation, arrayOperation, emptyDecl, param, arrayDecl,
        LCNF.ImpureType.erased, LCNF.ImpureType.tobject]
    exact Option.some.inj (typesEq.symm.trans typesExact)
  have resultKind : kind = .tobject := by
    have resultsExact : emptySourceImport.signature.results = #[.tobject] := by
      conv_lhs => cbv
    have singleton := resultEq.symm.trans resultsExact
    exact Array.singleton_inj.mp singleton
  have signatureExact : emptySourceImport.signature = emptyOperation.signature := by
    have params : emptySourceImport.signature.params = emptyOperation.signature.params := by
      conv_lhs => cbv
      simpa [emptyOperation, arrayOperation] using emptyKinds.symm
    have results : emptySourceImport.signature.results = emptyOperation.signature.results := by
      conv_lhs => cbv
      simp [emptyOperation, arrayOperation, arrayImport]
    cases h₁ : emptySourceImport.signature with
    | mk sourceParams sourceResults =>
      cases h₂ : emptyOperation.signature with
      | mk operationParams operationResults =>
        simp_all
  subst types
  subst kind
  simp [ResolvedHosts.env, List.getElem?_map, hostAt, functionEq,
    signatureExact, emptyOperation, arrayOperation]

private theorem pushHostAt :
    compiledHosts.env.funcs[1]? = some (externalFn pushOperation .tobject) := by
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at (index := 1) (sourceImport := pushSourceImport)
      compiledHosts_ok pushSourceImportAt pushSourceImportKey
  have metadata : types = (⟨pushOperation.paramTypes, pushOperation.resultType⟩ : ExternalTypes) := by
    have typesExact : pushSourceImport.externalTypes? =
        some ⟨pushOperation.paramTypes, pushOperation.resultType⟩ := by
      conv_lhs => cbv
      simp [pushOperation, arrayOperation, pushDecl, param, arrayDecl,
        LCNF.ImpureType.erased, LCNF.ImpureType.tobject]
    exact Option.some.inj (typesEq.symm.trans typesExact)
  have resultKind : kind = .tobject := by
    have resultsExact : pushSourceImport.signature.results = #[.tobject] := by
      conv_lhs => cbv
    have singleton := resultEq.symm.trans resultsExact
    exact Array.singleton_inj.mp singleton
  have signatureExact : pushSourceImport.signature = pushOperation.signature := by
    have params : pushSourceImport.signature.params = pushOperation.signature.params := by
      conv_lhs => cbv
      simpa [pushOperation, arrayOperation] using pushKinds.symm
    have results : pushSourceImport.signature.results = pushOperation.signature.results := by
      conv_lhs => cbv
      simp [pushOperation, arrayOperation, arrayImport]
    cases h₁ : pushSourceImport.signature with
    | mk sourceParams sourceResults =>
      cases h₂ : pushOperation.signature with
      | mk operationParams operationResults =>
        simp_all
  subst types
  subst kind
  simp [ResolvedHosts.env, List.getElem?_map, hostAt, functionEq,
    signatureExact, pushOperation, arrayOperation]

private def sizeSourceImport : Fir.Wasm.Import :=
  generated.val.imports[2]'(by rw [generatedImportCount]; omega)

private theorem sizeSourceImportAt :
    generated.val.imports[2]? = some sizeSourceImport :=
  Array.getElem?_eq_getElem (by rw [generatedImportCount]; omega)

private theorem sizeSourceImportKey :
    sizeSourceImport.key = .external ``Array.size := by
  conv_lhs => cbv

private theorem sizeHostAt :
    compiledHosts.env.funcs[2]? = some (externalFn sizeOperation .tobject) := by
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at (index := 2) (sourceImport := sizeSourceImport)
      compiledHosts_ok sizeSourceImportAt sizeSourceImportKey
  have metadata : types = (⟨sizeOperation.paramTypes, sizeOperation.resultType⟩ : ExternalTypes) := by
    have typesExact : sizeSourceImport.externalTypes? =
        some ⟨sizeOperation.paramTypes, sizeOperation.resultType⟩ := by
      conv_lhs => cbv
      simp [sizeOperation, arrayOperation, sizeDecl, param, arrayDecl,
        LCNF.ImpureType.erased, LCNF.ImpureType.tobject]
    exact Option.some.inj (typesEq.symm.trans typesExact)
  have resultKind : kind = .tobject := by
    have resultsExact : sizeSourceImport.signature.results = #[.tobject] := by
      conv_lhs => cbv
    have singleton := resultEq.symm.trans resultsExact
    exact Array.singleton_inj.mp singleton
  have signatureExact : sizeSourceImport.signature = sizeOperation.signature := by
    have params : sizeSourceImport.signature.params = sizeOperation.signature.params := by
      conv_lhs => cbv
      simpa [sizeOperation, arrayOperation] using sizeKinds.symm
    have results : sizeSourceImport.signature.results = sizeOperation.signature.results := by
      conv_lhs => cbv
      simp [sizeOperation, arrayOperation, arrayImport]
    cases h₁ : sizeSourceImport.signature with
    | mk sourceParams sourceResults =>
      cases h₂ : sizeOperation.signature with
      | mk operationParams operationResults => simp_all
  subst types
  subst kind
  simp [ResolvedHosts.env, List.getElem?_map, hostAt, functionEq,
    signatureExact, sizeOperation, arrayOperation]

private def compiledStart : Wasm.Store Host :=
  initialStore generated.val compiledTarget.wasmModule unifiedProvider

private theorem compiledStartHeap : compiledStart.host.runtime.heap = initial.host.runtime.heap := by
  simp [compiledStart, FirTalos.Concrete.initialStore, FirTalos.Concrete.initialHost,
    initial, emptyStore]

private theorem compiledStartWorld : compiledStart.host.runtime.world = initial.host.runtime.world := by
  simp [compiledStart, FirTalos.Concrete.initialStore, FirTalos.Concrete.initialHost,
    initial, emptyStore]

private theorem unifiedProvider_globalsIrrelevant
    (request : ConcreteExternalRequest) (left right : ConcreteRuntimeState)
    (heapEq : left.heap = right.heap) (worldEq : left.world = right.world) :
    unifiedProvider.call request left = unifiedProvider.call request right := by
  cases left with
  | mk leftHeap leftGlobals leftWorld leftTrace =>
    cases right with
    | mk rightHeap rightGlobals rightWorld rightTrace =>
      have hHeap : leftHeap = rightHeap := heapEq
      have hWorld : leftWorld = rightWorld := worldEq
      subst rightHeap
      subst rightWorld
      rfl

private theorem compiledTargetImportCount : compiledTarget.wasmModule.imports.length = 3 := by
  have lengths := congrArg List.length compiledTargetImportArity
  simpa using lengths

private theorem emptyTargetImportAt :
    compiledTarget.wasmModule.imports[0]? =
      some (FirTalos.importDecl emptySourceImport) :=
  FirTalos.Concrete.adaptedImport_at compiledTarget_ok emptySourceImportAt

private theorem pushTargetImportAt :
    compiledTarget.wasmModule.imports[1]? =
      some (FirTalos.importDecl pushSourceImport) :=
  FirTalos.Concrete.adaptedImport_at compiledTarget_ok pushSourceImportAt

private theorem sizeTargetImportAt :
    compiledTarget.wasmModule.imports[2]? =
      some (FirTalos.importDecl sizeSourceImport) :=
  FirTalos.Concrete.adaptedImport_at compiledTarget_ok sizeSourceImportAt

private theorem emptySourceImportParameters :
    emptySourceImport.signature.params = #[.erased, .tobject] := by
  conv_lhs => cbv

private theorem pushSourceImportParameters :
    pushSourceImport.signature.params = #[.erased, .tobject, .tobject] := by
  conv_lhs => cbv

private theorem sizeSourceImportParameters :
    sizeSourceImport.signature.params = #[.erased, .tobject] := by
  conv_lhs => cbv

private theorem emptyTargetImportArity :
    (FirTalos.importDecl emptySourceImport).params.length = 2 := by
  simp [FirTalos.importDecl, emptySourceImportParameters, FirTalos.abiKind]

private theorem pushTargetImportArity :
    (FirTalos.importDecl pushSourceImport).params.length = 3 := by
  simp [FirTalos.importDecl, pushSourceImportParameters, FirTalos.abiKind]

private theorem sizeTargetImportArity :
    (FirTalos.importDecl sizeSourceImport).params.length = 2 := by
  simp [FirTalos.importDecl, sizeSourceImportParameters, FirTalos.abiKind]

private theorem emptyTargetImportResults :
    (FirTalos.importDecl emptySourceImport).results.length = 1 := by
  simp [FirTalos.importDecl, emptySourceImport, generated, FirTalos.abiKind]

private theorem sizeTargetImportResults :
    (FirTalos.importDecl sizeSourceImport).results.length = 1 := by
  simp [FirTalos.importDecl, sizeSourceImport, generated, FirTalos.abiKind]

private theorem importedRunReturn {fuel : Nat} {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {index : Nat} {import_ : Wasm.ImportDecl} {host : Wasm.HostFn Host}
    {store final : Wasm.Store Host} {args : List Wasm.Value} {value : Wasm.Value}
    (imported : module.imports[index]? = some import_)
    (installed : env.funcs[index]? = some host)
    (arity : import_.params.length = args.length)
    (resultArity : import_.results.length = 1)
    (invoked : host.invoke store args.reverse = .Return [value] final) :
    Wasm.run fuel module index store args env = .Success [value] final := by
  simp only [Wasm.run.eq_def, imported, installed, arity, List.take_length,
    invoked, resultArity, List.drop_length, List.append_nil]
  rfl

private theorem importedRunTrap {fuel : Nat} {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {index : Nat} {import_ : Wasm.ImportDecl} {host : Wasm.HostFn Host}
    {store final : Wasm.Store Host} {args : List Wasm.Value} {message : String}
    (imported : module.imports[index]? = some import_)
    (installed : env.funcs[index]? = some host)
    (arity : import_.params.length = args.length)
    (invoked : host.invoke store args.reverse = .Trap final message) :
    Wasm.run fuel module index store args env = .Trap final message := by
  simp only [Wasm.run.eq_def, imported, installed, arity, List.take_length,
    invoked]

private def afterEmpty (response : ConcreteExternalResponse) : Wasm.Store Host :=
  replaceRuntime compiledStart
    (compiledStart.host.runtime.applyExternalResponse emptyConcreteRequest response)

private def afterCapacityEmpty (capacity : Word32)
    (response : ConcreteExternalResponse) : Wasm.Store Host :=
  replaceRuntime compiledStart
    (compiledStart.host.runtime.applyExternalResponse (capacityEmptyRequest capacity) response)

private def afterCapacityPush (capacity receiver : Word32)
    (emptyResponse pushResponse : ConcreteExternalResponse) : Wasm.Store Host :=
  replaceRuntime (afterCapacityEmpty capacity emptyResponse)
    ((afterCapacityEmpty capacity emptyResponse).host.runtime.applyExternalResponse
      (capacityPushConcreteRequest receiver capacity) pushResponse)

private def afterCapacitySize (capacity receiver pushed : Word32)
    (emptyResponse pushResponse sizeResponse : ConcreteExternalResponse) : Wasm.Store Host :=
  replaceRuntime (afterCapacityPush capacity receiver emptyResponse pushResponse)
    ((afterCapacityPush capacity receiver emptyResponse pushResponse).host.runtime.applyExternalResponse
      (sizeConcreteRequest pushed) sizeResponse)

private theorem successfulArrayInvocation {st : Wasm.Store Host}
    {operation : FirTalos.ExternalOperation} {request : ConcreteExternalRequest}
    {lanes : List LaneValue} {args : List Wasm.Value}
    {response : ConcreteExternalResponse} {value : Word32}
    (installed : st.host.externals = unifiedProvider)
    (requestEq : concreteExternalRequest operation .tobject lanes.toArray = request)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList args = .ok lanes)
    (called : unifiedProvider.call request st.host.runtime = .ok response)
    (valueEq : response.value = .word32 value) :
    (externalFn operation .tobject).invoke st args =
      .Return [physicalOfLane (.word32 value)]
        (replaceRuntime st (st.host.runtime.applyExternalResponse request response)) := by
  have invoked : st.host.externals.invoke request st.host.runtime =
      .ok (st.host.runtime.applyExternalResponse request response, response.value) := by
    rw [installed]
    change (do
      let actual ← unifiedProvider.call request st.host.runtime
      return (st.host.runtime.applyExternalResponse request actual, actual.value)) = _
    simp [called]
  have kindMatches : (ValueType.i32 == ValueType.i32) = true := by decide
  change externalStep operation .tobject st args = _
  simp only [externalStep, decoded, requestEq, invoked, valueEq,
    AbiKind.valueType, LaneValue.valueType]
  simp [kindMatches]

private theorem capacityEmptyImportInvocation (capacity : Word32)
    {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call (capacityEmptyRequest capacity) initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver) :
    (externalFn emptyOperation .tobject).invoke compiledStart
      [.i32 0, physicalOfLane (.word32 capacity)] =
        .Return [physicalOfLane (.word32 receiver)] (afterCapacityEmpty capacity response) := by
  have providerAtStart : unifiedProvider.call (capacityEmptyRequest capacity)
      compiledStart.host.runtime = .ok response := by
    exact (unifiedProvider_globalsIrrelevant (capacityEmptyRequest capacity)
      compiledStart.host.runtime initial.host.runtime compiledStartHeap compiledStartWorld).trans called
  have requestEq : concreteExternalRequest emptyOperation .tobject
      [.word32 Word32.zero, .word32 capacity].toArray = capacityEmptyRequest capacity := by
    simp only [concreteExternalRequest]
    simp [capacityEmptyRequest, emptyOperation, arrayOperation, emptyDecl, param,
      arrayDecl]
    change emptyOperation.signature.params = #[.erased, .tobject]
    exact emptyKinds
  have params : emptyOperation.signature.params.toList = [.erased, .tobject] := by
    simpa using congrArg Array.toList emptyKinds
  have zeroWord : Word32.ofUInt32 (0 : UInt32) = Word32.zero := by
    simpa [Word32.zero] using Word32.ofUInt32_ofNat_value Word32.zero
  have decoded : decodePhysicalLanes 0 emptyOperation.signature.params.toList
      [.i32 0, physicalOfLane (.word32 capacity)] =
        .ok [.word32 Word32.zero, .word32 capacity] := by
    rw [params]
    simp [decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      zeroWord, Word32.zero, AbiKind.valueType,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have installed : compiledStart.host.externals = unifiedProvider := rfl
  exact successfulArrayInvocation installed requestEq decoded providerAtStart receiverEq

private theorem capacityEmptyImportRun {fuel : Nat} (capacity : Word32)
    {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call (capacityEmptyRequest capacity) initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver) :
    Wasm.run fuel compiledTarget.wasmModule 0 compiledStart
      [physicalOfLane (.word32 capacity), .i32 0] compiledHosts.env =
        .Success [physicalOfLane (.word32 receiver)] (afterCapacityEmpty capacity response) := by
  apply importedRunReturn (imported := emptyTargetImportAt) (installed := emptyHostAt)
    (arity := by simpa using emptyTargetImportArity)
    (resultArity := emptyTargetImportResults)
  simpa [List.reverse_cons] using capacityEmptyImportInvocation capacity called receiverEq

private theorem capacityPushImportInvocation (capacity receiver : Word32)
    {emptyResponse pushResponse : ConcreteExternalResponse} {pushed : Word32}
    (called : unifiedProvider.call (capacityPushConcreteRequest receiver capacity)
      (initial.host.runtime.applyExternalResponse (capacityEmptyRequest capacity) emptyResponse) =
        .ok pushResponse)
    (pushedEq : pushResponse.value = .word32 pushed) :
    (externalFn pushOperation .tobject).invoke (afterCapacityEmpty capacity emptyResponse)
      [.i32 0, physicalOfLane (.word32 receiver), physicalOfLane (.word32 capacity)] =
        .Return [physicalOfLane (.word32 pushed)]
          (afterCapacityPush capacity receiver emptyResponse pushResponse) := by
  have beforeHeap : (afterCapacityEmpty capacity emptyResponse).host.runtime.heap =
      (initial.host.runtime.applyExternalResponse (capacityEmptyRequest capacity) emptyResponse).heap := by
    simp [afterCapacityEmpty, replaceRuntime, ConcreteRuntimeState.applyExternalResponse]
  have beforeWorld : (afterCapacityEmpty capacity emptyResponse).host.runtime.world =
      (initial.host.runtime.applyExternalResponse (capacityEmptyRequest capacity) emptyResponse).world := by
    simp [afterCapacityEmpty, replaceRuntime, ConcreteRuntimeState.applyExternalResponse]
  have providerAtCall : unifiedProvider.call (capacityPushConcreteRequest receiver capacity)
      (afterCapacityEmpty capacity emptyResponse).host.runtime = .ok pushResponse := by
    exact (unifiedProvider_globalsIrrelevant _ _ _ beforeHeap beforeWorld).trans called
  have requestEq : concreteExternalRequest pushOperation .tobject
      [.word32 Word32.zero, .word32 receiver, .word32 capacity].toArray =
        capacityPushConcreteRequest receiver capacity := by
    simp only [concreteExternalRequest]
    simp [capacityPushConcreteRequest, pushOperation, arrayOperation, pushDecl, param,
      arrayDecl]
    change pushOperation.signature.params = #[.erased, .tobject, .tobject]
    exact pushKinds
  have params : pushOperation.signature.params.toList = [.erased, .tobject, .tobject] := by
    simpa using congrArg Array.toList pushKinds
  have zeroWord : Word32.ofUInt32 (0 : UInt32) = Word32.zero := by
    simpa [Word32.zero] using Word32.ofUInt32_ofNat_value Word32.zero
  have decoded : decodePhysicalLanes 0 pushOperation.signature.params.toList
      [.i32 0, physicalOfLane (.word32 receiver), physicalOfLane (.word32 capacity)] =
        .ok [.word32 Word32.zero, .word32 receiver, .word32 capacity] := by
    rw [params]
    simp [decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      zeroWord, Word32.zero, AbiKind.valueType,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have installed : (afterCapacityEmpty capacity emptyResponse).host.externals = unifiedProvider := by
    rfl
  exact successfulArrayInvocation installed requestEq decoded providerAtCall pushedEq

private theorem capacityPushImportRun {fuel : Nat} (capacity receiver : Word32)
    {emptyResponse pushResponse : ConcreteExternalResponse} {pushed : Word32}
    (called : unifiedProvider.call (capacityPushConcreteRequest receiver capacity)
      (initial.host.runtime.applyExternalResponse (capacityEmptyRequest capacity) emptyResponse) =
        .ok pushResponse)
    (pushedEq : pushResponse.value = .word32 pushed) :
    Wasm.run fuel compiledTarget.wasmModule 1 (afterCapacityEmpty capacity emptyResponse)
      [physicalOfLane (.word32 capacity), physicalOfLane (.word32 receiver), .i32 0]
      compiledHosts.env =
        .Success [physicalOfLane (.word32 pushed)]
          (afterCapacityPush capacity receiver emptyResponse pushResponse) := by
  apply importedRunReturn (imported := pushTargetImportAt) (installed := pushHostAt)
    (arity := by simpa using pushTargetImportArity)
    (resultArity := by simp [FirTalos.importDecl, pushSourceImport, generated, FirTalos.abiKind])
  simpa [List.reverse_cons] using
    capacityPushImportInvocation capacity receiver called pushedEq

private theorem capacitySizeImportInvocation (capacity receiver pushed : Word32)
    {emptyResponse pushResponse sizeResponse : ConcreteExternalResponse} {length : Word32}
    (called : unifiedProvider.call (sizeConcreteRequest pushed)
      (ConcreteRuntimeState.applyExternalResponse (capacityPushConcreteRequest receiver capacity)
        (ConcreteRuntimeState.applyExternalResponse (capacityEmptyRequest capacity)
          initial.host.runtime emptyResponse) pushResponse) =
        .ok sizeResponse)
    (lengthEq : sizeResponse.value = .word32 length) :
    (externalFn sizeOperation .tobject).invoke
      (afterCapacityPush capacity receiver emptyResponse pushResponse)
      [.i32 0, physicalOfLane (.word32 pushed)] =
        .Return [physicalOfLane (.word32 length)]
          (afterCapacitySize capacity receiver pushed emptyResponse pushResponse sizeResponse) := by
  let st := afterCapacityPush capacity receiver emptyResponse pushResponse
  have beforeHeap : st.host.runtime.heap =
      (ConcreteRuntimeState.applyExternalResponse (capacityPushConcreteRequest receiver capacity)
        (ConcreteRuntimeState.applyExternalResponse (capacityEmptyRequest capacity)
          initial.host.runtime emptyResponse) pushResponse).heap := by
    simp [st, afterCapacityPush, afterCapacityEmpty, replaceRuntime,
      ConcreteRuntimeState.applyExternalResponse]
  have beforeWorld : st.host.runtime.world =
      (ConcreteRuntimeState.applyExternalResponse (capacityPushConcreteRequest receiver capacity)
        (ConcreteRuntimeState.applyExternalResponse (capacityEmptyRequest capacity)
          initial.host.runtime emptyResponse) pushResponse).world := by
    simp [st, afterCapacityPush, afterCapacityEmpty, replaceRuntime,
      ConcreteRuntimeState.applyExternalResponse]
  have providerAtCall : unifiedProvider.call (sizeConcreteRequest pushed) st.host.runtime =
      .ok sizeResponse := by
    exact (unifiedProvider_globalsIrrelevant _ _ _ beforeHeap beforeWorld).trans called
  have requestEq : concreteExternalRequest sizeOperation .tobject
      [.word32 Word32.zero, .word32 pushed].toArray = sizeConcreteRequest pushed := by
    simp only [concreteExternalRequest]
    simp [sizeConcreteRequest, sizeOperation, arrayOperation, sizeDecl, param, arrayDecl]
    change sizeOperation.signature.params = #[.erased, .tobject]
    exact sizeKinds
  have params : sizeOperation.signature.params.toList = [.erased, .tobject] := by
    simpa using congrArg Array.toList sizeKinds
  have zeroWord : Word32.ofUInt32 (0 : UInt32) = Word32.zero := by
    simpa [Word32.zero] using Word32.ofUInt32_ofNat_value Word32.zero
  have decoded : decodePhysicalLanes 0 sizeOperation.signature.params.toList
      [.i32 0, physicalOfLane (.word32 pushed)] =
        .ok [.word32 Word32.zero, .word32 pushed] := by
    rw [params]
    simp [decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      zeroWord, Word32.zero, AbiKind.valueType,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have installed : st.host.externals = unifiedProvider := by rfl
  exact successfulArrayInvocation installed requestEq decoded providerAtCall lengthEq

private theorem capacitySizeImportRun {fuel : Nat} (capacity receiver pushed : Word32)
    {emptyResponse pushResponse sizeResponse : ConcreteExternalResponse} {length : Word32}
    (called : unifiedProvider.call (sizeConcreteRequest pushed)
      (ConcreteRuntimeState.applyExternalResponse (capacityPushConcreteRequest receiver capacity)
        (ConcreteRuntimeState.applyExternalResponse (capacityEmptyRequest capacity)
          initial.host.runtime emptyResponse) pushResponse) =
        .ok sizeResponse)
    (lengthEq : sizeResponse.value = .word32 length) :
    Wasm.run fuel compiledTarget.wasmModule 2
      (afterCapacityPush capacity receiver emptyResponse pushResponse)
      [physicalOfLane (.word32 pushed), .i32 0] compiledHosts.env =
        .Success [physicalOfLane (.word32 length)]
          (afterCapacitySize capacity receiver pushed emptyResponse pushResponse sizeResponse) := by
  apply importedRunReturn (imported := sizeTargetImportAt) (installed := sizeHostAt)
    (arity := by simpa using sizeTargetImportArity)
    (resultArity := by simpa using sizeTargetImportResults)
  simpa [List.reverse_cons] using
    capacitySizeImportInvocation capacity receiver pushed called lengthEq

/-- For every positive immediate capacity that fits the resident allocator,
the actual compiled module's installed `emptyWithCapacity`, `push`, and `size`
imports all return on their successive concrete stores. The final result is the
one-element array size produced by the same provider sequence. -/
theorem positiveCapacityThreeImportsReturn (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload)
    (budgeted : capacity ≤ 536870780) (positive : 0 < capacity) :
    ∃ (emptyResponse pushResponse sizeResponse : ConcreteExternalResponse)
      (receiver pushed length : Word32),
      unifiedProvider.call
        (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) initial.host.runtime =
          .ok emptyResponse ∧
      emptyResponse.value = .word32 receiver ∧
      unifiedProvider.call (capacityPushConcreteRequest receiver
        (Word32.encodeImmediate capacity fits))
        (initial.host.runtime.applyExternalResponse
          (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse) =
            .ok pushResponse ∧
      pushResponse.value = .word32 pushed ∧
      unifiedProvider.call (sizeConcreteRequest pushed)
        ((initial.host.runtime.applyExternalResponse
          (capacityEmptyRequest (Word32.encodeImmediate capacity fits)) emptyResponse).applyExternalResponse
            (capacityPushConcreteRequest receiver (Word32.encodeImmediate capacity fits)) pushResponse) =
          .ok sizeResponse ∧
      sizeResponse.value = .word32 length ∧
      length = onePayloadWord ∧
      Wasm.run 64 compiledTarget.wasmModule 0 compiledStart
        [physicalOfLane (.word32 (Word32.encodeImmediate capacity fits)), .i32 0]
        compiledHosts.env =
          .Success [physicalOfLane (.word32 receiver)]
            (afterCapacityEmpty (Word32.encodeImmediate capacity fits) emptyResponse) ∧
      Wasm.run 64 compiledTarget.wasmModule 1
        (afterCapacityEmpty (Word32.encodeImmediate capacity fits) emptyResponse)
        [physicalOfLane (.word32 (Word32.encodeImmediate capacity fits)),
          physicalOfLane (.word32 receiver), .i32 0] compiledHosts.env =
          .Success [physicalOfLane (.word32 pushed)]
            (afterCapacityPush (Word32.encodeImmediate capacity fits) receiver
              emptyResponse pushResponse) ∧
      Wasm.run 64 compiledTarget.wasmModule 2
        (afterCapacityPush (Word32.encodeImmediate capacity fits) receiver
          emptyResponse pushResponse)
        [physicalOfLane (.word32 pushed), .i32 0] compiledHosts.env =
          .Success [physicalOfLane (.word32 length)]
            (afterCapacitySize (Word32.encodeImmediate capacity fits) receiver pushed
              emptyResponse pushResponse sizeResponse) := by
  obtain ⟨emptyResponse, pushResponse, sizeResponse, emptyWitness, pushWitness,
      sizeWitness, receiver, pushed, length, emptyCall, emptyValue, pushCall, pushedValue,
      sizeCall, sizeValue, exactLength, _, _, _, _⟩ :=
    positiveEmptyPushProviderReturns capacity fits budgeted positive
  have emptyRun := capacityEmptyImportRun (fuel := 64)
    (Word32.encodeImmediate capacity fits) emptyCall emptyValue
  have pushRun := capacityPushImportRun (fuel := 64)
    (Word32.encodeImmediate capacity fits) receiver pushCall pushedValue
  have sizeRun := capacitySizeImportRun (fuel := 64)
    (Word32.encodeImmediate capacity fits) receiver pushed sizeCall sizeValue
  exact ⟨emptyResponse, pushResponse, sizeResponse, receiver, pushed, length,
    emptyCall, emptyValue, pushCall, pushedValue, sizeCall, sizeValue, exactLength,
    emptyRun, pushRun, sizeRun⟩

private theorem emptyImportInvocation {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver) :
    (externalFn emptyOperation .tobject).invoke compiledStart [.i32 0, .i32 1] =
      .Return [physicalOfLane (.word32 receiver)] (afterEmpty response) := by
  have providerAtStart : unifiedProvider.call emptyConcreteRequest compiledStart.host.runtime =
      .ok response := by
    exact (unifiedProvider_globalsIrrelevant emptyConcreteRequest compiledStart.host.runtime
      initial.host.runtime compiledStartHeap compiledStartWorld).trans called
  have requestEq : concreteExternalRequest emptyOperation .tobject
      [.word32 Word32.zero, .word32 zeroPayloadWord].toArray = emptyConcreteRequest := by
    simp only [concreteExternalRequest]
    simp [emptyConcreteRequest, emptyOperation, arrayOperation]
    exact emptyKinds
  have decoded : decodePhysicalLanes 0 emptyOperation.signature.params.toList
      [.i32 0, .i32 1] =
      .ok [.word32 Word32.zero, .word32 zeroPayloadWord] := by
    have params : emptyOperation.signature.params.toList = [.erased, .tobject] := by
      simpa using congrArg Array.toList emptyKinds
    rw [params]
    simp [decodePhysicalLanes, decodePhysicalLane, Word32.zero, zeroPayloadWord,
      Word32.encodeImmediate, Word32.ofUInt32, AbiKind.valueType,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have invoked : compiledStart.host.externals.invoke emptyConcreteRequest
      compiledStart.host.runtime =
      .ok (compiledStart.host.runtime.applyExternalResponse emptyConcreteRequest response,
        response.value) := by
    change (do
      let actual ← unifiedProvider.call emptyConcreteRequest compiledStart.host.runtime
      return (compiledStart.host.runtime.applyExternalResponse emptyConcreteRequest actual,
        actual.value)) = _
    simp [providerAtStart]
  change externalStep emptyOperation .tobject compiledStart [.i32 0, .i32 1] = _
  have kindMatches : (ValueType.i32 == ValueType.i32) = true := by decide
  simp only [externalStep, decoded, requestEq, invoked, receiverEq, afterEmpty,
    AbiKind.valueType, LaneValue.valueType]
  simp [kindMatches]

private theorem emptyImportRun {fuel : Nat} {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver) :
    Wasm.run fuel compiledTarget.wasmModule 0 compiledStart [.i32 1, .i32 0]
      compiledHosts.env =
      .Success [physicalOfLane (.word32 receiver)] (afterEmpty response) := by
  apply importedRunReturn (imported := emptyTargetImportAt) (installed := emptyHostAt)
    (arity := by simpa using emptyTargetImportArity)
    (resultArity := emptyTargetImportResults)
  simpa [List.reverse_cons] using emptyImportInvocation called receiverEq

private def failedBeforeEmpty (requestedEnd : Nat) : Wasm.Store Host :=
  { clearFailure compiledStart with
      host := { (clearFailure compiledStart).host with
        failure? := some (allocationHostFailure requestedEnd) } }

private theorem tooLargeEmptyImportInvocation (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload)
    (minimum : firstTooLargeCapacity ≤ capacity) :
    (externalFn emptyOperation .tobject).invoke compiledStart
      [.i32 0, physicalOfLane (.word32 (Word32.encodeImmediate capacity fits))] =
        .Trap (failedBeforeEmpty (heapBase + residentArrayAllocationBytes capacity))
          (allocationFailureMessage (heapBase + residentArrayAllocationBytes capacity)) := by
  let word := Word32.encodeImmediate capacity fits
  let requestedEnd := heapBase + residentArrayAllocationBytes capacity
  have rejected := emptyTooLargeProviderRejects capacity fits minimum
  have providerAtStart : unifiedProvider.call (capacityEmptyRequest word)
      compiledStart.host.runtime =
        .error (.target (.addressSpaceExhausted requestedEnd)) := by
    exact (unifiedProvider_globalsIrrelevant (capacityEmptyRequest word)
      compiledStart.host.runtime initial.host.runtime compiledStartHeap compiledStartWorld).trans
      (by simpa [word, requestedEnd] using rejected)
  have requestEq : concreteExternalRequest emptyOperation .tobject
      [.word32 Word32.zero, .word32 word].toArray = capacityEmptyRequest word := by
    simp only [concreteExternalRequest]
    simp [capacityEmptyRequest, emptyOperation, arrayOperation, emptyDecl, param,
      arrayDecl]
    change emptyOperation.signature.params = #[.erased, .tobject]
    exact emptyKinds
  have params : emptyOperation.signature.params.toList = [.erased, .tobject] := by
    simpa using congrArg Array.toList emptyKinds
  have zeroWord : Word32.ofUInt32 (0 : UInt32) = Word32.zero := by
    simpa [Word32.zero] using Word32.ofUInt32_ofNat_value Word32.zero
  have decoded : decodePhysicalLanes 0 emptyOperation.signature.params.toList
      [.i32 0, physicalOfLane (.word32 word)] =
        .ok [.word32 Word32.zero, .word32 word] := by
    rw [params]
    simp [decodePhysicalLanes, decodePhysicalLane, physicalOfLane, zeroWord,
      Word32.zero, AbiKind.valueType,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have invoked : compiledStart.host.externals.invoke (capacityEmptyRequest word)
      compiledStart.host.runtime =
        .error (.target (.addressSpaceExhausted requestedEnd)) := by
    change (do
      let actual ← unifiedProvider.call (capacityEmptyRequest word)
        compiledStart.host.runtime
      return (compiledStart.host.runtime.applyExternalResponse
        (capacityEmptyRequest word) actual, actual.value)) = _
    simp [providerAtStart]
  have failureEq :
      (.runtime ((.target (.addressSpaceExhausted requestedEnd) : ConcreteError).toTrap)) =
        allocationHostFailure requestedEnd := by
    rfl
  change externalStep emptyOperation .tobject compiledStart
    [.i32 0, physicalOfLane (.word32 word)] = _
  simp only [externalStep, decoded, requestEq, invoked, failureEq]
  rfl

private theorem tooLargeEmptyImportRun {fuel capacity : Nat}
    (fits : capacity ≤ maxImmediatePayload)
    (minimum : firstTooLargeCapacity ≤ capacity) :
    Wasm.run fuel compiledTarget.wasmModule 0 compiledStart
      [physicalOfLane (.word32 (Word32.encodeImmediate capacity fits)), .i32 0]
      compiledHosts.env =
        .Trap (failedBeforeEmpty (heapBase + residentArrayAllocationBytes capacity))
          (allocationFailureMessage (heapBase + residentArrayAllocationBytes capacity)) := by
  apply importedRunTrap (imported := emptyTargetImportAt) (installed := emptyHostAt)
    (arity := by simpa using emptyTargetImportArity)
  simpa [List.reverse_cons] using tooLargeEmptyImportInvocation capacity fits minimum

private def failedAfterEmpty (response : ConcreteExternalResponse) : Wasm.Store Host :=
  { clearFailure (afterEmpty response) with
      host := { (clearFailure (afterEmpty response)).host with
        failure? := some zeroCapacityPushFailure } }

private def zeroCapacityFailureMessage : String :=
  s!"FIR concrete host failure: {repr zeroCapacityPushFailure}"

private theorem pushImportInvocation {response : ConcreteExternalResponse} {receiver : Word32}
    (rejected : unifiedProvider.call (pushConcreteRequest receiver)
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response) =
        .error (.source (.objectFieldOutOfBounds 0 0))) :
    (externalFn pushOperation .tobject).invoke (afterEmpty response)
      [.i32 0, physicalOfLane (.word32 receiver), .i32 1] =
        .Trap (failedAfterEmpty response) zeroCapacityFailureMessage := by
  have afterHeap : (afterEmpty response).host.runtime.heap =
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response).heap := by
    simp [afterEmpty, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse]
  have afterWorld : (afterEmpty response).host.runtime.world =
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response).world := by
    simp [afterEmpty, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse]
  have rejectedAfter : unifiedProvider.call (pushConcreteRequest receiver)
      (afterEmpty response).host.runtime =
        .error (.source (.objectFieldOutOfBounds 0 0)) := by
    exact (unifiedProvider_globalsIrrelevant (pushConcreteRequest receiver)
      (afterEmpty response).host.runtime
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response)
      afterHeap afterWorld).trans rejected
  have requestEq : concreteExternalRequest pushOperation .tobject
      [.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord].toArray =
        pushConcreteRequest receiver := by
    simp only [concreteExternalRequest]
    simp [pushConcreteRequest, pushOperation, arrayOperation]
    exact pushKinds
  have params : pushOperation.signature.params.toList = [.erased, .tobject, .tobject] := by
    simpa using congrArg Array.toList pushKinds
  have decoded : decodePhysicalLanes 0 pushOperation.signature.params.toList
      [.i32 0, physicalOfLane (.word32 receiver), .i32 1] =
      .ok [.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord] := by
    rw [params]
    simp only [decodePhysicalLanes, decodePhysicalLane, physicalOfLane,
      Word32.ofUInt32_ofNat_value, AbiKind.valueType,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    simp [Word32.zero, zeroPayloadWord, Word32.encodeImmediate, Word32.ofUInt32]
  have concreteCalled : (afterEmpty response).host.externals.call
      (concreteExternalRequest pushOperation .tobject
        [.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord].toArray)
      (afterEmpty response).host.runtime =
        .error (.source (.objectFieldOutOfBounds 0 0)) := by
    change unifiedProvider.call _ _ = _
    rw [requestEq]
    exact rejectedAfter
  have operationStep := externalStep_sourceFailure pushOperation .tobject
    (afterEmpty response)
    [.i32 0, physicalOfLane (.word32 receiver), .i32 1]
    [.word32 Word32.zero, .word32 receiver, .word32 zeroPayloadWord]
    (.objectFieldOutOfBounds 0 0) decoded concreteCalled
  have failureEq :
      (.runtime ((.source (.objectFieldOutOfBounds 0 0) : ConcreteError).toTrap)) =
        zeroCapacityPushFailure := by
    simp [ConcreteError.toTrap, zeroCapacityPushFailure]
  change externalStep pushOperation .tobject (afterEmpty response)
    [.i32 0, physicalOfLane (.word32 receiver), .i32 1] = _
  rw [operationStep]
  simp [trap, clearFailure, failedAfterEmpty,
    zeroCapacityFailureMessage, failureEq]

private theorem pushImportRun {fuel : Nat} {response : ConcreteExternalResponse} {receiver : Word32}
    (rejected : unifiedProvider.call (pushConcreteRequest receiver)
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response) =
        .error (.source (.objectFieldOutOfBounds 0 0))) :
    Wasm.run fuel compiledTarget.wasmModule 1 (afterEmpty response)
      [.i32 1, physicalOfLane (.word32 receiver), .i32 0] compiledHosts.env =
        .Trap (failedAfterEmpty response) zeroCapacityFailureMessage := by
  apply importedRunTrap (imported := pushTargetImportAt) (installed := pushHostAt)
    (arity := by simpa using pushTargetImportArity)
  simpa [List.reverse_cons] using pushImportInvocation rejected

private theorem execFallthroughStep {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store Host}
    {locals : Wasm.Locals} {inst : Wasm.Instruction} {rest : Wasm.Program}
    {env : Wasm.HostEnv Host} {st' : Wasm.Store Host} {locals' : Wasm.Locals}
    (step : Wasm.execOne fuel m st locals inst env = .Fallthrough st' locals') :
    Wasm.exec fuel m st locals (inst :: rest) env = Wasm.exec fuel m st' locals' rest env := by
  conv_lhs => rw [Wasm.exec.eq_2]
  rw [step]

private theorem execTrapStep {fuel : Nat} {m : Wasm.Module} {st : Wasm.Store Host}
    {locals : Wasm.Locals} {inst : Wasm.Instruction} {rest : Wasm.Program}
    {env : Wasm.HostEnv Host} {final : Wasm.Store Host} {message : String}
    (step : Wasm.execOne fuel m st locals inst env = .Trap final message) :
    Wasm.exec fuel m st locals (inst :: rest) env = .Trap final message := by
  conv_lhs => rw [Wasm.exec.eq_2]
  rw [step]

set_option maxHeartbeats 4500000 in
private theorem compiledRunTooLargeCapacityTraps (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload)
    (minimum : firstTooLargeCapacity ≤ capacity) :
    Wasm.run 64 compiledTarget.wasmModule 3 compiledStart
      [physicalOfLane (.word32 (Word32.encodeImmediate capacity fits))]
      compiledHosts.env =
        .Trap (failedBeforeEmpty (heapBase + residentArrayAllocationBytes capacity))
          (allocationFailureMessage (heapBase + residentArrayAllocationBytes capacity)) := by
  have noImport : compiledTarget.wasmModule.imports[3]? = none := by
    apply List.getElem?_eq_none
    rw [compiledTargetImportCount]
  have firstImportRun := tooLargeEmptyImportRun (fuel := 63) fits minimum
  let startLocals : Wasm.Locals :=
    { params := [physicalOfLane (.word32 (Word32.encodeImmediate capacity fits))]
      locals := [.i32 0, .i32 0, .i32 0], values := [] }
  have localEq : compiledFunction.toLocals
      (([physicalOfLane (.word32 (Word32.encodeImmediate capacity fits))] : List Wasm.Value).take
        compiledFunction.numParams).reverse = startLocals := by
    simp [compiledFunction, startLocals, Wasm.Function.numParams,
      Wasm.Function.toLocals, Wasm.ValueType.zero]
  have bodyTrap : Wasm.exec 64 compiledTarget.wasmModule compiledStart startLocals
      compiledFunction.body compiledHosts.env =
        .Trap (failedBeforeEmpty (heapBase + residentArrayAllocationBytes capacity))
          (allocationFailureMessage (heapBase + residentArrayAllocationBytes capacity)) := by
    change Wasm.exec 64 compiledTarget.wasmModule compiledStart startLocals
      [.const 0, .localGet 0, .call 0, .localSet 1,
        .const 0, .localGet 1, .localGet 0, .call 1,
        .localSet 2, .const 0, .localGet 2, .call 2,
        .localSet 3, .localGet 3, .ret] compiledHosts.env = _
    let afterConst : Wasm.Locals := { startLocals with values := [.i32 0] }
    let firstArgs : Wasm.Locals := { startLocals with
      values := [physicalOfLane (.word32 (Word32.encodeImmediate capacity fits)), .i32 0] }
    rw [execFallthroughStep (st' := compiledStart) (locals' := afterConst)
      (step := by rw [Wasm.execOne.eq_def])]
    rw [execFallthroughStep (st' := compiledStart) (locals' := firstArgs)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.get, firstArgs, afterConst, startLocals])]
    rw [execTrapStep
      (final := failedBeforeEmpty (heapBase + residentArrayAllocationBytes capacity))
      (message := allocationFailureMessage (heapBase + residentArrayAllocationBytes capacity))
      (step := by
        simp only [Wasm.execOne.eq_def, firstArgs, startLocals, firstImportRun])]
  simp only [Wasm.run.eq_def, noImport, compiledTargetImportCount,
    Nat.sub_self, compiledTargetFunctionAt]
  rw [localEq]
  rw [bodyTrap]

set_option maxHeartbeats 4500000 in
private theorem compiledRunTrap {response : ConcreteExternalResponse} {receiver : Word32}
    (called : unifiedProvider.call emptyConcreteRequest initial.host.runtime = .ok response)
    (receiverEq : response.value = .word32 receiver)
    (rejected : unifiedProvider.call (pushConcreteRequest receiver)
      (initial.host.runtime.applyExternalResponse emptyConcreteRequest response) =
        .error (.source (.objectFieldOutOfBounds 0 0))) :
    Wasm.run 64 compiledTarget.wasmModule 3 compiledStart
      [physicalOfLane (.word32 zeroPayloadWord)] compiledHosts.env =
        .Trap (failedAfterEmpty response) zeroCapacityFailureMessage := by
  have noImport : compiledTarget.wasmModule.imports[3]? = none := by
    apply List.getElem?_eq_none
    rw [compiledTargetImportCount]
  have emptyRun := emptyImportRun (fuel := 63) called receiverEq
  have pushRun := pushImportRun (fuel := 63) rejected
  let startLocals : Wasm.Locals :=
    { params := [.i32 1], locals := [.i32 0, .i32 0, .i32 0], values := [] }
  have localEq : compiledFunction.toLocals
      (([physicalOfLane (.word32 zeroPayloadWord)] : List Wasm.Value).take
        compiledFunction.numParams).reverse = startLocals := by
    simp [compiledFunction, startLocals, Wasm.Function.numParams, Wasm.Function.toLocals,
      Wasm.ValueType.zero, physicalOfLane, zeroPayloadWord, Word32.encodeImmediate]
  have bodyTrap : Wasm.exec 64 compiledTarget.wasmModule compiledStart startLocals
      compiledFunction.body compiledHosts.env =
        .Trap (failedAfterEmpty response) zeroCapacityFailureMessage := by
    change Wasm.exec 64 compiledTarget.wasmModule compiledStart startLocals
      [.const 0, .localGet 0, .call 0, .localSet 1,
        .const 0, .localGet 1, .localGet 0, .call 1,
        .localSet 2, .const 0, .localGet 2, .call 2,
        .localSet 3, .localGet 3, .ret] compiledHosts.env = _
    let afterConst : Wasm.Locals := { startLocals with values := [.i32 0] }
    let firstArgs : Wasm.Locals := { startLocals with values := [.i32 1, .i32 0] }
    let afterEmptyCall : Wasm.Locals :=
      { startLocals with values := [physicalOfLane (.word32 receiver)] }
    let afterSet : Wasm.Locals := { startLocals with
      locals := [physicalOfLane (.word32 receiver), .i32 0, .i32 0], values := [] }
    let afterSecondConst : Wasm.Locals := { afterSet with values := [.i32 0] }
    let secondArgs : Wasm.Locals :=
      { afterSet with values := [physicalOfLane (.word32 receiver), .i32 0] }
    let pushArgs : Wasm.Locals :=
      { afterSet with values := [.i32 1, physicalOfLane (.word32 receiver), .i32 0] }
    rw [execFallthroughStep (st' := compiledStart) (locals' := afterConst)
      (step := by rw [Wasm.execOne.eq_def])]
    rw [execFallthroughStep (st' := compiledStart) (locals' := firstArgs)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.get, firstArgs, afterConst, startLocals])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := afterEmptyCall)
      (step := by
        simp only [Wasm.execOne.eq_def, firstArgs, startLocals, emptyRun, afterEmptyCall])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := afterSet)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.set?, afterSet, afterEmptyCall, startLocals])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := afterSecondConst)
      (step := by rw [Wasm.execOne.eq_def])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := secondArgs)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.get, secondArgs, afterSecondConst, afterSet, startLocals])]
    rw [execFallthroughStep (st' := afterEmpty response) (locals' := pushArgs)
      (step := by
        rw [Wasm.execOne.eq_def]
        simp [Wasm.Locals.get, pushArgs, secondArgs, afterSet, startLocals])]
    rw [execTrapStep (final := failedAfterEmpty response)
      (message := zeroCapacityFailureMessage)
      (step := by
        simp only [Wasm.execOne.eq_def, pushArgs, afterSet, startLocals,
          pushRun, zeroCapacityFailureMessage])]
  simp only [Wasm.run.eq_def, noImport, compiledTargetImportCount, Nat.sub_self,
    compiledTargetFunctionAt]
  rw [localEq]
  rw [bodyTrap]

private theorem compiledExportExact :
    compiledTarget.wasmModule.findExport entry.toString = some 3 := by
  obtain ⟨_, _, layout⟩ :=
    FirTalos.Correctness.adapt_preserves_module_layout compiledTarget_ok
  rw [layout]
  conv_lhs => cbv

/-- The production-compiled zero-capacity entry reaches its installed Array
provider and traps with the same bounds failure as the explicit push request.
The run starts from Talos's exact `initialStore`, without a replacement heap. -/
theorem zeroCapacityCompiledExportTraps :
    ∃ compiled index after message,
      checkUnifiedCompilation program = .ok compiled ∧
      compiled.target.wasmModule.findExport entry.toString = some index ∧
      Wasm.run 64 compiled.target.wasmModule index
        (initialStore compiled.symbolic compiled.target.wasmModule unifiedProvider)
        [physicalOfLane (.word32 zeroPayloadWord)] compiled.hosts.env =
          .Trap after message ∧
      after.host.failure? = some zeroCapacityPushFailure ∧
      after.host.runtime.heap.heapCursor = heapBase + residentArrayAllocationBytes 0 := by
  rcases zeroPushProviderRejects with
    ⟨_, response, _, receiver, called, receiverEq, _, _, _, cursorEq, rejected⟩
  have ran := compiledRunTrap called receiverEq rejected
  refine ⟨compiled, 3, failedAfterEmpty response, zeroCapacityFailureMessage,
    compiled_ok, compiledExportExact, ?_, ?_, ?_⟩
  · simpa [compiled, compiledStart] using ran
  · rfl
  · simpa [failedAfterEmpty, afterEmpty, replaceRuntime, clearFailure,
      ConcreteRuntimeState.applyExternalResponse] using cursorEq

/-- Every immediate capacity at or beyond the first address-space overflow is
rejected by the real `Array.emptyWithCapacity` import on the compiled export.
The recorded failure includes the allocator's exact requested end. The trace
and heap frontier remain initial, so execution traps at the first import,
before the generated push call. -/
theorem everyAddressSpaceExhaustingImmediateCompiledExportTraps (capacity : Nat)
    (fits : capacity ≤ maxImmediatePayload)
    (minimum : firstTooLargeCapacity ≤ capacity) :
    ∃ compiled index after message,
      checkUnifiedCompilation program = .ok compiled ∧
      compiled.target.wasmModule.findExport entry.toString = some index ∧
      Wasm.run 64 compiled.target.wasmModule index
        (initialStore compiled.symbolic compiled.target.wasmModule unifiedProvider)
        [physicalOfLane (.word32 (Word32.encodeImmediate capacity fits))]
        compiled.hosts.env = .Trap after message ∧
      message = allocationFailureMessage
        (heapBase + residentArrayAllocationBytes capacity) ∧
      after.host.failure? = some (allocationHostFailure
        (heapBase + residentArrayAllocationBytes capacity)) ∧
      after.host.runtime.heap.heapCursor = heapBase ∧
      after.host.runtime.trace = #[] ∧
      wordModulus < heapBase + residentArrayAllocationBytes capacity := by
  let requestedEnd := heapBase + residentArrayAllocationBytes capacity
  have ran := compiledRunTooLargeCapacityTraps capacity fits minimum
  have cursorStart : compiledStart.host.runtime.heap.heapCursor = heapBase := by
    rw [compiledStartHeap, initialConcreteHeap]
    simp [MemoryState.initial, heapBase]
  have traceStart : compiledStart.host.runtime.trace = #[] := by
    rfl
  have failureAfter : (failedBeforeEmpty requestedEnd).host.failure? =
      some (allocationHostFailure requestedEnd) := rfl
  have cursorAfter : (failedBeforeEmpty requestedEnd).host.runtime.heap.heapCursor =
      heapBase := by
    simpa [failedBeforeEmpty, clearFailure] using cursorStart
  have traceAfter : (failedBeforeEmpty requestedEnd).host.runtime.trace = #[] := by
    simpa [failedBeforeEmpty, clearFailure] using traceStart
  refine ⟨compiled, 3, failedBeforeEmpty requestedEnd,
    allocationFailureMessage requestedEnd, compiled_ok, compiledExportExact,
    ?_, rfl, failureAfter, cursorAfter, traceAfter,
    residentArrayEnd_tooLarge_of_minimum minimum⟩
  simpa [compiled, compiledStart, requestedEnd] using ran

/-- The first failing immediate capacity is positive, fits the source ABI,
and is minimal for this one-push export's initial heap. -/
theorem firstTooLargeCapacityFacts :
    0 < firstTooLargeCapacity ∧
    firstTooLargeCapacity ≤ maxImmediatePayload ∧
    (∀ capacity, capacity < firstTooLargeCapacity →
      heapBase + residentArrayAllocationBytes capacity ≤ wordModulus) ∧
    heapBase + residentArrayAllocationBytes firstTooLargeCapacity = wordModulus + 8 := by
  exact ⟨by decide, firstTooLargeCapacity_fitsImmediate,
    (fun capacity below => residentArrayEnd_fits_below_first below),
    firstTooLargeCapacity_requestEnd⟩

/-- At the boundary, the compiled export reports the first overflowing end:
2^32 + 8 bytes, with no preceding allocation or external trace event. -/
theorem firstTooLargeCapacityCompiledExportTraps :
    ∃ compiled index after message,
      checkUnifiedCompilation program = .ok compiled ∧
      compiled.target.wasmModule.findExport entry.toString = some index ∧
      Wasm.run 64 compiled.target.wasmModule index
        (initialStore compiled.symbolic compiled.target.wasmModule unifiedProvider)
        [physicalOfLane (.word32
          (Word32.encodeImmediate firstTooLargeCapacity firstTooLargeCapacity_fitsImmediate))]
        compiled.hosts.env = .Trap after message ∧
      message = allocationFailureMessage (wordModulus + 8) ∧
      after.host.failure? = some (allocationHostFailure (wordModulus + 8)) ∧
      after.host.runtime.heap.heapCursor = heapBase ∧
      after.host.runtime.trace = #[] := by
  obtain ⟨compiled, index, after, message, checked, exported, ran, messageEq,
      failure, cursor, trace, _⟩ :=
    everyAddressSpaceExhaustingImmediateCompiledExportTraps firstTooLargeCapacity
      firstTooLargeCapacity_fitsImmediate (Nat.le_refl _)
  refine ⟨compiled, index, after, message, checked, exported, ?_, ?_, ?_, cursor, trace⟩
  · simpa only [firstTooLargeCapacity_requestEnd] using ran
  · simpa only [firstTooLargeCapacity_requestEnd] using messageEq
  · simpa only [firstTooLargeCapacity_requestEnd] using failure

end FirBlueprint.Targets.UnifiedFragment.Capacity
