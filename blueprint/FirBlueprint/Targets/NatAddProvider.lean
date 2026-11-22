import FirBlueprint.Targets.NatAdd
import FirBlueprint.Contracts.NaturalImport

open private validationExternals from Fir.Validation.LCNF

/-!
# A concrete provider for the validation Nat.add domain

Operands are decoded from actual memory. The decoder accepts immediate and
promoted semantic tags and canonical heap-backed naturals; constructors and
other heap object kinds are rejected by the checked natural decoder.
-/

namespace FirBlueprint.Targets

open Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete

/-- Decode a natural object word without treating constructor tags as naturals.
The promoted-tag discriminator is checked before the arbitrary-precision
natural decoder, whose marker denotes a different payload layout. -/
def decodeNaturalOperand (heap : MemoryState) (word : Word32) :
    Except ConcreteError Nat := do
  match word.classify with
  | .immediate => return (← readTag heap word).toNat
  | .heap =>
      let header ← liftMemory <| heap.readLiveHeader word
      if header.isPromotedTag then
        return (← readTag heap word).toNat
      else
        readNatural heap word
  | .sentinel | .invalid => throw (.source .expectedObject)

/-- ABI lanes are checked before any object memory is read. -/
def decodeNaturalLane (heap : MemoryState) : LaneValue → Except ConcreteError Nat
  | .word32 word => decodeNaturalOperand heap word
  | _ => .error (.source .expectedObject)

/-- Canonical Natural admission implies the ordinary checked limb decoder,
independently of reference count and persistence. -/
theorem naturalAdmission_readNatural
    {heap : MemoryState} {word : Word32} {natural : Nat} {header : Header}
    (admitted : NaturalValidatorAdmission heap word natural header) :
    readNatural heap word = .ok natural := by
  have addressHeap := (MemoryState.PrefixExtension.readLiveHeader_facts
    heap word header admitted.headerRead).1
  have limbs := readNaturalLimbs_of_limbAt heap.memory word.value 0
    (naturalLimbs natural) (by simpa using admitted.limbAt)
  rw [naturalLimbs_value] at limbs
  unfold readNatural
  simp [addressHeap, admitted.headerRead, admitted.headerKind, admitted.marker,
    admitted.limbCount, limbs, liftMemory, Bind.bind, Except.bind]
  rfl

theorem decodeNaturalOperand_tagged
    {heap : MemoryState} {witness : RefinementWitness} {runtime : RuntimeState}
    {word : Word32} {payload : UInt64}
    (heapRelated : LiveHeapRel heap witness runtime)
    (related : TaggedReferenceRel witness word payload) :
    decodeNaturalOperand heap word = .ok payload.toNat := by
  have decoded := heapRelated.readTaggedReferenceTag_refines related
  cases related with
  | immediate payload fits =>
      simp [decodeNaturalOperand, Word32.classify_encodeImmediate, decoded,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
  | promoted found =>
      obtain ⟨header, headerRead, kind, persistent, _, marker, _, _⟩ :=
        (heapRelated.promoted payload word found).header
      have addressHeap := (MemoryState.PrefixExtension.readLiveHeader_facts
        heap word header headerRead).1
      have naturalSelf : (ObjectKind.natural == ObjectKind.natural) = true := by decide
      simp [decodeNaturalOperand, addressHeap, headerRead, Header.isPromotedTag,
        kind, persistent, marker, naturalSelf, decoded, liftMemory, Bind.bind,
        Except.bind, Pure.pure, Except.pure]

theorem decodeNaturalOperand_natural
    {heap : MemoryState} {word : Word32} {natural : Nat} {header : Header}
    (admitted : NaturalValidatorAdmission heap word natural header) :
    decodeNaturalOperand heap word = .ok natural := by
  have addressHeap := (MemoryState.PrefixExtension.readLiveHeader_facts
    heap word header admitted.headerRead).1
  have markerDifferent : bigNaturalMarker ≠ promotedTagMarker := by decide
  simp [decodeNaturalOperand, addressHeap, admitted.headerRead,
    Header.isPromotedTag, admitted.headerKind, admitted.marker, markerDifferent,
    naturalAdmission_readNatural admitted, liftMemory, Bind.bind, Except.bind]

/-- The actual source Nat domain suffices for concrete operand decoding at
the representation-polymorphic object ABI. No numeric bound is imposed. -/
theorem decodeNaturalLane_refines
    {heap : MemoryState} {witness : RefinementWitness} {runtime : RuntimeState}
    {lane : LaneValue} {value : Value} {natural : Nat}
    (heapRelated : LiveHeapRel heap witness runtime)
    (valueRelated : ValueRel witness .tobject lane value)
    (argument : NatArgument runtime value natural) :
    decodeNaturalLane heap lane = .ok natural := by
  cases argument with
  | tagged payload =>
      cases valueRelated with
      | tobject objectRelated =>
          cases objectRelated with
          | tagged taggedRelated =>
              exact decodeNaturalOperand_tagged heapRelated taggedRelated
  | heap location cell natural live naturalObject =>
      cases valueRelated with
      | tobject objectRelated =>
          cases objectRelated with
          | heap heapReference =>
              cases heapReference with
              | mapped mapped =>
                  obtain ⟨actual, found, cellRelated⟩ :=
                    heapRelated.concreteToSemantic location _ mapped
                  have actualEq : actual = cell ∧ cell.live = true := by
                    cases actualLive : actual.live with
                    | false => simp [getLiveCell, found, actualLive] at live
                    | true =>
                        have equal : actual = cell := by
                          simpa [getLiveCell, found, actualLive] using live
                        exact ⟨equal, equal ▸ actualLive⟩
                  rcases actualEq with ⟨rfl, cellLive⟩
                  have liveRelated := cellRelated.live_of_eq_true cellLive
                  cases liveRelated with
                  | constructor _ objectEq _ _ _ _ _ _ =>
                      rw [naturalObject] at objectEq
                      contradiction
                  | boxed _ objectEq _ _ _ _ =>
                      rw [naturalObject] at objectEq
                      contradiction
                  | natural _ objectEq admitted _ _ _ =>
                      rw [naturalObject] at objectEq
                      cases objectEq
                      exact decodeNaturalOperand_natural admitted
                  | integer _ objectEq _ _ _ _ =>
                      rw [naturalObject] at objectEq
                      contradiction
                  | string _ objectEq _ _ _ _ =>
                      rw [naturalObject] at objectEq
                      contradiction
                  | array _ objectEq _ _ _ _ =>
                      rw [naturalObject] at objectEq
                      contradiction
                  | closure closureRelated =>
                      cases closureRelated with
                      | closure objectEq _ _ _ _ _ _ _ _ _ =>
                          rw [naturalObject] at objectEq
                          contradiction

/-- A checked, metadata-aligned binary natural operation. Decoding is
read-only; its sole memory update is canonical allocation of the result. -/
def binaryNaturalProvider (name : Lean.Name) (operation : Nat → Nat → Nat) :
    ConcreteExternalImpl where
  call request before := do
    unless request.name == name && request.paramKinds == #[.tobject, .tobject] &&
        request.resultKind == .tobject do
      throw (.source (.externalFailure request.name
        "unsupported binary natural import"))
    let [leftLane, rightLane] := request.args.toList |
      throw (.source (.arityMismatch 2 request.args.size))
    let left ← decodeNaturalLane before.heap leftLane
    let right ← decodeNaturalLane before.heap rightLane
    let (heap, word) ← allocateNatural before.heap (operation left right)
    return concreteNaturalExternalResponse before heap word

/-- Installed concrete implementation for the sole Nat.add import. -/
def natAddProvider : ConcreteExternalImpl := binaryNaturalProvider ``Nat.add (· + ·)

/-- A binary natural handler computes from all related source-domain operands.
The successful result allocation remains the sole request-local obligation;
the consumer of `HandlerAt` constructs it from the available memory budget. -/
theorem binaryNaturalProvider_handlerAt
    (symbol : Lean.Name) (operation : Nat → Nat → Nat)
    {before : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {request : ConcreteExternalRequest}
    {sourceRequest : ExternalRequest} {leftValue rightValue : Value}
    {left right : Nat}
    (runtimeRelated : ConcreteRuntimeRel before witness runtime)
    (requestRelated : ConcreteExternalRequestRel witness request sourceRequest)
    (name : sourceRequest.name = symbol)
    (parameterKinds : request.paramKinds = #[.tobject, .tobject])
    (resultKind : request.resultKind = .tobject)
    (arguments : sourceRequest.args = #[leftValue, rightValue])
    (leftArgument : NatArgument runtime leftValue left)
    (rightArgument : NatArgument runtime rightValue right) :
    Contracts.NaturalImport.HandlerAt (binaryNaturalProvider symbol operation)
      request before (operation left right) := by
  have argumentCount : request.args.size = 2 := by
    rw [requestRelated.argsSize, arguments]
    rfl
  have listCount : request.args.toList.length = 2 := by simpa using argumentCount
  obtain ⟨leftLane, rightLane, lanes⟩ :
      ∃ leftLane rightLane, request.args.toList = [leftLane, rightLane] :=
    ⟨_, _, List.eq_getElem_of_length_eq_two _ listCount⟩
  have arrayLanes : request.args = #[leftLane, rightLane] := by
    simpa using congrArg List.toArray lanes
  have leftRelated : ValueRel witness .tobject leftLane leftValue :=
    requestRelated.arguments 0 .tobject leftLane leftValue
      (by simp [parameterKinds]) (by simp [arrayLanes]) (by simp [arguments])
  have rightRelated : ValueRel witness .tobject rightLane rightValue :=
    requestRelated.arguments 1 .tobject rightLane rightValue
      (by simp [parameterKinds]) (by simp [arrayLanes]) (by simp [arguments])
  have leftDecoded := decodeNaturalLane_refines runtimeRelated.heap leftRelated leftArgument
  have rightDecoded := decodeNaturalLane_refines runtimeRelated.heap rightRelated rightArgument
  have concreteName : request.name = symbol := requestRelated.name.trans name
  have accepted :
      (request.name == symbol && request.paramKinds == #[.tobject, .tobject] &&
        request.resultKind == .tobject) = true := by
    rw [concreteName, parameterKinds, resultKind]
    simp only [beq_self_eq_true, Bool.true_and]
  intro result word allocated
  simp [binaryNaturalProvider, accepted, lanes, leftDecoded, rightDecoded,
    allocated, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The installed Nat.add provider satisfies the request-local deployment law
on the exact mathematical domain of the actual validation handler, covering
every related input representation and every canonical sum representation. -/
theorem natAddProvider_handlerAt
    {before : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {request : ConcreteExternalRequest}
    {sourceRequest : ExternalRequest} {left right : Nat}
    (runtimeRelated : ConcreteRuntimeRel before witness runtime)
    (requestRelated : ConcreteExternalRequestRel witness request sourceRequest)
    (parameterKinds : request.paramKinds = #[.tobject, .tobject])
    (resultKind : request.resultKind = .tobject)
    (inputs : NatAddInputs sourceRequest runtime left right) :
    Contracts.NaturalImport.HandlerAt natAddProvider request before (left + right) := by
  obtain ⟨name, leftValue, rightValue, arguments, leftArgument, rightArgument⟩ := inputs
  exact binaryNaturalProvider_handlerAt ``Nat.add (· + ·) runtimeRelated
    requestRelated name parameterKinds resultKind arguments leftArgument rightArgument

/-- A successful actual source Nat.add call recovers its exact operand domain
and sum, then discharges the concrete provider law. The result natural is
recovered without assuming injectivity of source response allocation. -/
theorem natAddProvider_handlerAt_of_call
    {before : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {request : ConcreteExternalRequest}
    {sourceRequest : ExternalRequest} {response : ExternalResponse}
    (runtimeRelated : ConcreteRuntimeRel before witness runtime)
    (requestRelated : ConcreteExternalRequestRel witness request sourceRequest)
    (name : sourceRequest.name = ``Nat.add)
    (parameterKinds : request.paramKinds = #[.tobject, .tobject])
    (resultKind : request.resultKind = .tobject)
    (called : validationExternals.call sourceRequest runtime = .ok response) :
    ∃ left right,
      NatAddInputs sourceRequest runtime left right ∧
      response = semanticNaturalExternalResponse runtime (left + right) ∧
      Contracts.NaturalImport.HandlerAt natAddProvider request before (left + right) := by
  obtain ⟨left, right, inputs, responseEq⟩ := (validation_natAdd_iff name).mp called
  exact ⟨left, right, inputs, responseEq,
    natAddProvider_handlerAt runtimeRelated requestRelated parameterKinds resultKind inputs⟩

end FirBlueprint.Targets
