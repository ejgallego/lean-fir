import FirBlueprint.Targets.ArrayFragmentAcceptance
import FirBlueprint.Targets.CoreFragmentUniversal
import FirTalos.ConcreteArrayPushCall

/-! Concrete host implementations and preservation for the array fragment. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.ArrayFragment FirBlueprint.Contracts.CoreFragment
open FirBlueprint.Targets (NatArgument decodeNaturalLane decodeNaturalLane_refines natAddProvider)
open FirBlueprint.Targets.CoreFragment (AllObjectFields)
open private FirBlueprint.Targets.CoreFragment.findCellMember
  FirBlueprint.Targets.CoreFragment.AllObjectFields.alloc
  FirBlueprint.Targets.CoreFragment.AllObjectFields.literal
  from FirBlueprint.Targets.CoreFragmentUniversal
open private validationExternals externalNat externalArrayCell arrayEmptyWithCapacityExternal
  arrayPushExternal arraySizeExternal arrayGetBangExternal from Fir.Validation.LCNF

namespace FirBlueprint.Targets.ArrayFragment

private def badArrayRequest (request : ConcreteExternalRequest) : ConcreteError :=
  .source (.externalFailure request.name "unsupported Array import or operands")

private def uniqueArrayHeader (heap : MemoryState) (address : Word32) :
    Except ConcreteError Header := do
  let header ← readResidentArrayHeader heap address
  if header.persistent || header.refCount != 1 then
    throw (.source .expectedObject)
  return header

/-- The concrete import provider for the charged array execution fragment.
Array mutation uses the unique receiver branch. The layout checks on the
resident array header and the bounds checks on slots are executable. -/
def arrayExternalProvider : ConcreteExternalImpl where
  call request before := do
    if request.name == ``Nat.add then
      natAddProvider.call request before
    else
      unless request.resultKind == .tobject do throw (badArrayRequest request)
      match request.args.toList with
      | [.word32 zero, capacity] =>
        unless zero.value == 0 do throw (badArrayRequest request)
        if request.name == ``Array.emptyWithCapacity then
          let capacity ← decodeNaturalLane before.heap capacity
          let (heap, word) ← allocateResidentArray before.heap #[] capacity
          return concreteEmptyArrayResponse before heap word
        else if request.name == ``Array.size then
          let .word32 address := capacity | throw (badArrayRequest request)
          let size ← readResidentArraySize before.heap address
          let (heap, word) ← allocateNatural before.heap size
          return concreteNaturalExternalResponse before heap word
        else throw (badArrayRequest request)
      | [.word32 zero, .word32 address, .word32 value] =>
        unless request.name == ``Array.push && zero.value == 0 do
          throw (badArrayRequest request)
        let _ ← uniqueArrayHeader before.heap address
        let heap ← pushResidentArrayElementInPlaceRaw before.heap address value
        return concreteArrayPushResponse before heap address
      | [.word32 zero, .word32 fallback, .word32 address, index] =>
        unless request.name == ``Array.get!Internal && zero.value == 0 do
          throw (badArrayRequest request)
        let index ← decodeNaturalLane before.heap index
        let size ← readResidentArraySize before.heap address
        let word ← if index < size then
          readResidentArrayElementBorrowed before.heap address index
        else pure fallback
        let heap ← incrementReference before.heap word 1 true
        return concreteNaturalExternalResponse before heap word
      | _ => throw (badArrayRequest request)

/-- State of the semantic receiver before a supported array operation. -/
structure LiveArray (runtime : RuntimeState) (location : Location) (cell : HeapCell)
    (elements : Array Value) (capacity : Nat) : Prop where
  found : findCell? runtime.heap location = some cell
  live : cell.live = true
  shape : cell.object = .array elements capacity
  sizeFits : elements.size ≤ capacity

/-- Source reference counts fit the concrete header after a checked retain. -/
def RetainFits (runtime : RuntimeState) (value : Value) : Prop :=
  ∀ location, value = .object (.heap location) →
    ∃ cell, findCell? runtime.heap location = some cell ∧
      cell.live = true ∧ cell.rc + 1 < UInt32.size

private theorem readArrayCell {runtime : RuntimeState} {location : Location} {cell : HeapCell}
    {elements : Array Value} {capacity : Nat}
    (shape : LiveArray runtime location cell elements capacity) (request : ExternalRequest) :
    externalArrayCell request runtime (.object (.heap location)) =
      .ok (location, cell, elements, capacity) := by
  simp [externalArrayCell, getLiveCell, shape.found, shape.live, shape.shape,
    Nat.not_lt_of_ge shape.sizeFits, Bind.bind, Except.bind, pure, Except.pure]

private theorem readNat {runtime : RuntimeState} {value : Value} {n : Nat}
    (arg : NatArgument runtime value n) (request : ExternalRequest) :
    externalNat request runtime value = .ok n := by
  cases arg with
  | tagged => rfl
  | heap _ _ _ found shape =>
    simp [externalNat, found, shape, Bind.bind, Except.bind, pure, Except.pure]

private theorem mappedObject {witness : RefinementWitness} {word : Word32} {location : Location}
    (related : ValueRel witness .tobject (.word32 word) (.object (.heap location))) :
    witness.locations.lookup? location = some word := by
  cases related with
  | tobject repr =>
    cases repr with
    | heap ref => cases ref with | mapped found => exact found

private theorem headerOfLiveArray {heap : MemoryState} {runtime : RuntimeState} {witness : RefinementWitness}
    {location : Location} {address : Word32} {cell : HeapCell} {elements : Array Value} {capacity : Nat}
    (related : LiveHeapRel heap witness runtime)
    (mapped : witness.locations.lookup? location = some address)
    (array : LiveArray runtime location cell elements capacity) :
    ∃ header, ResidentArrayObjectRel heap witness address elements capacity header ∧
      header.refCount.toNat = cell.rc ∧ header.persistent = cell.persistent := by
  obtain ⟨actual, found, cellRel⟩ := related.concreteToSemantic location address mapped
  have eq := Option.some.inj (found.symm.trans array.found)
  subst actual
  cases cellRel.live_of_eq_true array.live with
  | array _ objectEq fields rc persistent _ =>
    rw [array.shape] at objectEq
    obtain ⟨rfl, rfl⟩ := HeapObject.array.inj objectEq
    exact ⟨_, fields, rc, persistent⟩
  | closure closure =>
    obtain ⟨_, _, _, eq⟩ := closure.objectEq
    rw [array.shape] at eq
    contradiction
  | constructor _ eq | boxed _ eq | natural _ eq | integer _ eq | string _ eq =>
    rw [array.shape] at eq
    contradiction

private theorem readUniqueArray {heap : MemoryState} {runtime : RuntimeState} {witness : RefinementWitness}
    {location : Location} {address : Word32} {cell : HeapCell} {elements : Array Value} {capacity : Nat}
    (related : LiveHeapRel heap witness runtime)
    (mapped : witness.locations.lookup? location = some address)
    (array : LiveArray runtime location cell elements capacity)
    (ordinary : cell.persistent = false) (unique : cell.rc = 1) :
    ∃ header, uniqueArrayHeader heap address = .ok header := by
  obtain ⟨header, layout, rc, persistent⟩ := headerOfLiveArray related mapped array
  rw [unique] at rc
  have one : header.refCount = 1 := UInt32.toNat_inj.mp rc
  exact ⟨header, by simp [uniqueArrayHeader, layout.readHeader, one, persistent, ordinary,
    Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem addressBudgetOfCursor {before after : MemoryState}
    {bytes : Nat} (budget : before.AddressSpaceBudget bytes) (cursor : after.heapCursor = before.heapCursor) :
    after.AddressSpaceBudget bytes := by
  exact ⟨by simpa only [cursor] using budget.cursorPositive,
    by simpa only [cursor] using budget.endWithinAddressSpace⟩

/-- A successful array primitive with its allocation charge. A push may
write in place when the receiver is unique and has spare capacity. Lookup
uses the source fallback rule and charges a retain against the 32-bit header. -/
inductive ArrayExternalBudget (runtime : RuntimeState) :
    Name → Array Value → ExternalResponse → Nat → Prop where
  | empty (natural : NatArgument runtime capacityArg capacity) :
      ArrayExternalBudget runtime ``Array.emptyWithCapacity #[.erased, capacityArg]
        (semanticEmptyArrayResponse runtime capacity) (residentArrayAllocationBytes capacity)
  | push (array : LiveArray runtime location cell elements capacity)
      (ordinary : cell.persistent = false) (unique : cell.rc = 1)
      (spare : elements.size < capacity)
      (changed : setCell runtime location
        { cell with object := .array (elements.push item) capacity } = .ok after) :
      ArrayExternalBudget runtime ``Array.push #[.erased, .object (.heap location), item]
        (arrayExternalResponse after (.object (.heap location))) 0
  | size (array : LiveArray runtime location cell elements capacity) :
      ArrayExternalBudget runtime ``Array.size #[.erased, .object (.heap location)]
        (semanticNaturalExternalResponse runtime elements.size) (naturalAllocationBytes elements.size)
  | get (array : LiveArray runtime location cell elements capacity)
      (index : NatArgument runtime indexArg pos)
      (fits : RetainFits runtime (elements[pos]?.getD fallback))
      (retained : incValue runtime (elements[pos]?.getD fallback) 1 true = .ok after) :
      ArrayExternalBudget runtime ``Array.get!Internal
        #[.erased, fallback, .object (.heap location), indexArg]
        (arrayExternalResponse after (elements[pos]?.getD fallback)) 0
  | add (left : NatArgument runtime leftArg a) (right : NatArgument runtime rightArg b) :
      ArrayExternalBudget runtime ``Nat.add #[leftArg, rightArg]
        (semanticNaturalExternalResponse runtime (a + b)) (naturalAllocationBytes (a + b))

/-- The interpreter checks only the requested capacity, which can also
be bounded by the allocation charge of this individual operation. -/
theorem ArrayExternalBudget.sourceCallIf {runtime : RuntimeState} {name : Name}
    {args : Array Value} {response : ExternalResponse} {cost : Nat}
    (step : ArrayExternalBudget runtime name args response cost)
    (types : Array Expr) (resultType : Expr)
    (within : cost < UInt32.size ∨
      (name = ``Array.emptyWithCapacity → ∀ value n, args = #[.erased, value] →
        NatArgument runtime value n → n < UInt32.size)) :
    validationExternals.call { name, args, paramTypes := types, resultType } runtime = .ok response := by
  cases step with
  | @empty _ capacity natural =>
    have budget := align8_ge (headerBytes + target.semanticSlotBytes * capacity)
    have capLe : capacity ≤ 4294967295 := by
      rcases within with within | localBound
      · change align8 (headerBytes + target.semanticSlotBytes * capacity) < 4294967296 at within
        simp only [target] at within budget
        omega
      · exact Nat.le_of_lt_succ (localBound rfl _ _ rfl natural)
    simp (config := { decide := true }) only [validationExternals, ↓reduceIte]
    simp [arrayEmptyWithCapacityExternal, readNat natural, Nat.not_lt_of_ge capLe,
      Bind.bind, Except.bind, pure, Except.pure, semanticEmptyArrayResponse, arrayExternalResponse]
  | push array ordinary unique spare changed =>
    simp (config := { decide := true }) only [validationExternals, ↓reduceIte]
    have write := changed
    rw [ordinary, unique] at write
    simp [arrayPushExternal, readArrayCell array, ordinary, unique, spare, write,
      Bind.bind, Except.bind, pure, Except.pure, arrayExternalResponse]
  | size array =>
    simp (config := { decide := true }) only [validationExternals, ↓reduceIte]
    simp [arraySizeExternal, readArrayCell array, Bind.bind, Except.bind, pure, Except.pure,
      semanticNaturalExternalResponse]
    simp only [literal]
    split <;> rfl
  | get array index fits retained =>
    simp (config := { decide := true }) only [validationExternals, ↓reduceIte]
    simp [arrayGetBangExternal, readArrayCell array, readNat index, retained,
      Bind.bind, Except.bind, pure, Except.pure, arrayExternalResponse]
  | add left right =>
    exact (FirBlueprint.Targets.validation_natAdd ⟨rfl, _, _, rfl, left, right⟩).1

/-- The allocated and read values are specified by the actual validation
interpreter. The capacity premise is obtained from the concrete budget. -/
theorem ArrayExternalBudget.sourceCall {runtime : RuntimeState} {name : Name}
    {args : Array Value} {response : ExternalResponse} {cost : Nat}
    (step : ArrayExternalBudget runtime name args response cost)
    (types : Array Expr) (resultType : Expr) (within : cost < UInt32.size) :
    validationExternals.call { name, args, paramTypes := types, resultType } runtime = .ok response :=
  step.sourceCallIf types resultType (.inl within)

private theorem updateFields {rt after : RuntimeState} {cell : HeapCell} {loc : Location}
    (fields : AllObjectFields rt)
    (newFields : ∀ ctor, cell.object = .ctor ctor → ∀ value ∈ ctor.objectFields,
      ∃ ref, value = .object ref)
    (changed : setCell rt loc cell = .ok after) :
    AllObjectFields after := by
  unfold setCell at changed
  split at changed
  · rename_i next equation
    cases changed
    intro l c ctor member shape
    have frame (heap out : Heap) (equation : replaceCell heap loc cell = some out)
        (present : (l, c) ∈ out) : c = cell ∨ (l, c) ∈ heap := by
      induction heap generalizing out with
      | nil => simp [replaceCell] at equation
      | cons hd tl ih =>
        rcases hd with ⟨address, prior⟩
        simp only [replaceCell] at equation
        split at equation
        · cases equation
          rcases List.mem_cons.mp present with eq | later
          · exact .inl (congrArg Prod.snd eq)
          · exact .inr (List.mem_cons_of_mem _ later)
        · cases eq : replaceCell tl loc cell with
          | none => simp [eq] at equation
          | some rest =>
            simp [eq] at equation
            subst out
            rcases List.mem_cons.mp present with eq' | later
            · exact .inr (by simp [eq'])
            · exact (ih rest eq later).imp id (List.mem_cons_of_mem _)
    rcases frame rt.heap next equation member with rfl | old
    · exact newFields ctor shape
    · exact fields l c ctor old shape
  · contradiction

private theorem retainPreservesFields {rt after : RuntimeState} {value : Value}
    (fields : AllObjectFields rt) (retained : incValue rt value 1 true = .ok after) :
    AllObjectFields after := by
  cases value with
  | object ref =>
    cases ref with
    | tagged =>
      cases retained
      exact fields
    | heap location =>
      unfold incValue incLocation at retained
      cases lookup : getLiveCell rt location with
      | error _ => simp [lookup, Bind.bind, Except.bind] at retained
      | ok cell =>
        by_cases persistent : cell.persistent = true
        · simp [lookup, persistent, Bind.bind, Except.bind, pure, Except.pure] at retained
          subst after
          exact fields
        · simp [lookup, persistent, Bind.bind, Except.bind] at retained
          apply updateFields fields _ retained
          intro ctor shape
          have found : findCell? rt.heap location = some cell := by
            cases status : findCell? rt.heap location with
            | none => simp [getLiveCell, status] at lookup
            | some found =>
              cases live : found.live <;> simp_all [getLiveCell]
          exact fields location cell ctor (FirBlueprint.Targets.CoreFragment.findCellMember found) shape
  | _ => cases retained

private theorem retainWord {before : MemoryState} {runtime after : RuntimeState}
    {witness : RefinementWitness} {word : Word32} {value : Value}
    (heap : LiveHeapRel before witness runtime)
    (valueRel : ValueRel witness .tobject (.word32 word) value)
    (fits : RetainFits runtime value) (retained : incValue runtime value 1 true = .ok after) :
    ∃ result, incrementReference before word 1 true = .ok result ∧
      LiveHeapRel result witness after ∧ result.heapCursor = before.heapCursor := by
  cases valueRel with
  | tobject objectRel =>
    cases objectRel with
    | tagged tag =>
      cases retained
      exact ⟨before, heap.incrementReference_tagged tag 1 true, heap, rfl⟩
    | heap ref =>
      cases ref with
      | mapped mapped =>
        obtain ⟨cell, found, live, bound⟩ := fits _ rfl
        obtain ⟨result, state, inc, semantic, post, cursor, _⟩ :=
          heap.incrementReference_refines_with_capacity mapped found live 1 bound true
        rw [retained] at semantic
        cases semantic
        exact ⟨result, inc, post, cursor⟩

private abbrev erasedWord := Word32.ofUInt32 0

/-- Physical object words in source argument order. -/
inductive ObjectArguments (witness : RefinementWitness) : List LaneValue → List Value → Prop where
  | nil : ObjectArguments witness [] []
  | cons (head : ValueRel witness .tobject (.word32 word) value)
      (tail : ObjectArguments witness lanes args) :
      ObjectArguments witness (.word32 word :: lanes) (value :: args)

/-- The array type argument is represented by the one canonical erased word. -/
inductive ArrayArguments (witness : RefinementWitness) : Bool → List LaneValue → List Value → Prop where
  | erased (tail : ObjectArguments witness lanes args) :
      ArrayArguments witness true (.word32 erasedWord :: lanes) (.erased :: args)
  | objects (arguments : ObjectArguments witness lanes args) :
      ArrayArguments witness false lanes args

def externErases (name : Name) : Bool := name != ``Nat.add

private theorem updateWorld {before after : RuntimeState} {cell : HeapCell} {loc : Location}
    (changed : setCell before loc cell = .ok after) : after.world = before.world := by
  unfold setCell at changed
  split at changed <;> cases changed <;> rfl

private theorem retainWorld {before after : RuntimeState} {value : Value}
    (changed : incValue before value 1 true = .ok after) : after.world = before.world := by
  cases value with
  | object ref =>
    cases ref with
    | tagged => cases changed; rfl
    | heap loc =>
      unfold incValue incLocation at changed
      cases read : getLiveCell before loc with
      | error => simp [read, Bind.bind, Except.bind] at changed
      | ok cell =>
        by_cases persistent : cell.persistent = true
        · simp [read, persistent, Bind.bind, Except.bind, pure, Except.pure] at changed
          cases changed
          rfl
        · simp [read, persistent, Bind.bind, Except.bind] at changed
          exact updateWorld changed
  | _ => cases changed

private def arrayRequest (name : Name) (types : Array Expr) (type : Expr)
    (kinds : Array AbiKind) (lanes : List LaneValue) : ConcreteExternalRequest :=
  { name, paramTypes := types, resultType := type, paramKinds := kinds,
    resultKind := .tobject, args := lanes.toArray }

/-- Allocation and reads operate on the related concrete resident objects.
The full runtime post, including the validation external event, uses the
standard concrete external response relation. -/
theorem ArrayExternalBudget.refines {concrete : ConcreteRuntimeState} {witness : RefinementWitness}
    {runtime : RuntimeState} {name : Name} {args : Array Value}
    {response : ExternalResponse} {cost bytes : Nat}
    (step : ArrayExternalBudget runtime name args response cost)
    (related : ConcreteRuntimeRel concrete witness runtime)
    {lanes : List LaneValue} (arguments : ArrayArguments witness (externErases name) lanes args.toList)
    (types : Array Expr) (type : Expr) (kinds : Array AbiKind)
    (natKinds : name = ``Nat.add → kinds = #[.tobject, .tobject])
    (budget : concrete.heap.AddressSpaceBudget bytes) (fits : cost ≤ bytes) :
    ∃ response' nextWitness word,
      validationExternals.call { name, args, paramTypes := types, resultType := type } runtime = .ok response ∧
      arrayExternalProvider.call (arrayRequest name types type kinds lanes) concrete = .ok response' ∧
      ConcreteExternalResponseRel witness nextWitness
        { name, args, paramTypes := types, resultType := type } runtime .tobject response' response ∧
      response'.value = .word32 word ∧ response'.heap.AddressSpaceBudget (bytes - cost) := by
  have within : cost < UInt32.size := by
    have headroom := budget.endWithinAddressSpace
    have positive := budget.cursorPositive
    change concrete.heap.heapCursor + bytes ≤ 4294967296 at headroom
    change cost < 4294967296
    omega
  cases step with
  | empty natural =>
    change ArrayArguments witness true _ _ at arguments
    cases arguments with
    | erased tail =>
      cases tail with
      | cons represented finished =>
        cases finished
        have dec := decodeNaturalLane_refines related.heap represented natural
        obtain ⟨bound, heap, address, allocated, rest⟩ :=
          emptyArrayAllocation_of_budget related.heap.frontier _ bytes budget fits
        obtain ⟨rsp, _⟩ := FirTalos.Concrete.ConcreteRuntimeRel.emptyArrayExternalResponse related
          { name := ``Array.emptyWithCapacity, args := _, paramTypes := types, resultType := type } heap address _ bound allocated
        refine ⟨concreteEmptyArrayResponse concrete heap address, _, address, ?_, ?_, ⟨rsp.witnessExtension, rsp.heap, rsp.value.object_to_tobject, rsp.world⟩, rfl, rest⟩
        · exact (ArrayExternalBudget.empty natural).sourceCall types type within
        · simp [arrayExternalProvider, arrayRequest, dec, allocated, erasedWord, Word32.ofUInt32,
            Bind.bind, Except.bind, pure, Except.pure]
  | push array ordinary unique spare changed =>
    change ArrayArguments witness true _ _ at arguments
    cases arguments with
    | erased tail =>
      cases tail with
      | cons receiver tail =>
        cases tail with
        | cons value finished =>
          cases finished
          have mapped := mappedObject receiver
          have descriptor := arrayDescriptor_of_mapped related.heap mapped array.found array.live array.shape
          obtain ⟨header, read⟩ := readUniqueArray related.heap mapped array ordinary unique
          obtain ⟨heap, after, applied, sourceUpdate, post, _, cursor⟩ :=
            related.heap.pushResidentArrayElementInPlaceRaw_refines mapped array.found array.live array.shape
              descriptor _ _ spare value
          rw [changed] at sourceUpdate
          cases sourceUpdate
          refine ⟨concreteArrayPushResponse concrete heap _, witness, _,
            (ArrayExternalBudget.push array ordinary unique spare changed).sourceCall types type within,
            ?_, ⟨.refl witness, ?_, receiver, ?_⟩, rfl, ?_⟩
          · simp [arrayExternalProvider, arrayRequest, erasedWord, Word32.ofUInt32, read, applied,
              Bind.bind, Except.bind, pure, Except.pure]
          · apply post.auxiliary <;> rfl
          · simpa [concreteArrayPushResponse, arrayExternalResponse, updateWorld changed] using related.world
          · simpa only [Nat.sub_zero, concreteArrayPushResponse] using addressBudgetOfCursor budget cursor
  | size array =>
    change ArrayArguments witness true _ _ at arguments
    cases arguments with
    | erased tail =>
      cases tail with
      | cons receiver finished =>
        cases finished
        have read := related.heap.readResidentArraySize_refines (mappedObject receiver) array.found array.live array.shape
        obtain ⟨heap, word, allocated, rest⟩ := related.heap.frontier.allocateNatural_eq_ok_of_budget _ budget fits
        obtain ⟨nextWitness, rsp, _⟩ := FirTalos.Concrete.ConcreteRuntimeRel.naturalExternalResponse related _ _ _ _ allocated
        refine ⟨concreteNaturalExternalResponse concrete heap word, nextWitness, word,
          (ArrayExternalBudget.size array).sourceCall types type within, ?_, rsp, rfl, rest⟩
        simp [arrayExternalProvider, arrayRequest, erasedWord, Word32.ofUInt32, read, allocated,
          Bind.bind, Except.bind, pure, Except.pure]
  | @get location cell elements capacity indexArg pos fallback after array index fitRetain retained =>
    change ArrayArguments witness true _ _ at arguments
    cases arguments with
    | erased tail =>
      cases tail with
      | cons fallbackRep tail =>
        cases tail with
        | cons receiver tail =>
          cases tail with
          | cons indexRep finished =>
            cases finished
            have mapped := mappedObject receiver
            have size := related.heap.readResidentArraySize_refines mapped array.found array.live array.shape
            have decoded := decodeNaturalLane_refines related.heap indexRep index
            rename_i fallbackWord receiverWord indexWord
            have element : ∃ word,
                (if pos < elements.size then readResidentArrayElementBorrowed concrete.heap receiverWord pos
                  else .ok fallbackWord) = .ok word ∧ ValueRel witness .tobject (.word32 word) (elements[pos]?.getD fallback) := by
              by_cases inside : pos < elements.size
              · have actual := Array.getElem?_eq_getElem inside
                obtain ⟨word, read, repr, _⟩ :=
                  related.heap.readResidentArrayElementBorrowed_refines mapped array.found array.live array.shape actual
                exact ⟨word, by simpa [inside] using read, by simpa [actual] using repr⟩
              · have absent : elements[pos]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt inside)
                exact ⟨fallbackWord, by simp [inside], by simpa [absent] using fallbackRep⟩
            obtain ⟨word, read, repr⟩ := element
            obtain ⟨heap, inc, post, cursor⟩ := retainWord related.heap repr fitRetain retained
            refine ⟨concreteNaturalExternalResponse concrete heap word, witness, word,
              (ArrayExternalBudget.get array index fitRetain retained).sourceCall types type within,
              ?_, ⟨.refl witness, ?_, repr, ?_⟩, rfl,
              by simpa only [Nat.sub_zero, concreteNaturalExternalResponse] using addressBudgetOfCursor budget cursor⟩
            · by_cases inside : pos < elements.size
              · simp only [inside, ↓reduceIte] at read
                simp [arrayExternalProvider, arrayRequest, erasedWord, Word32.ofUInt32, size, decoded,
                  inside, read, inc, Bind.bind, Except.bind, pure, Except.pure]
              · have eq : fallbackWord = word := by simpa [inside] using read
                subst fallbackWord
                simp [arrayExternalProvider, arrayRequest, erasedWord, Word32.ofUInt32, size, decoded,
                  inside, inc, Bind.bind, Except.bind, pure, Except.pure]
            · apply post.auxiliary <;> rfl
            · simpa [concreteNaturalExternalResponse, arrayExternalResponse, retainWorld retained] using related.world
  | add left right =>
    change ArrayArguments witness false _ _ at arguments
    cases arguments with
    | objects arguments =>
      cases arguments with
      | cons leftRelated tail =>
        cases tail with
        | cons rightRelated finished =>
          cases finished
          have decodedLeft := decodeNaturalLane_refines related.heap leftRelated left
          have decodedRight := decodeNaturalLane_refines related.heap rightRelated right
          obtain ⟨heap, word, allocated, rest⟩ := related.heap.frontier.allocateNatural_eq_ok_of_budget _ budget fits
          obtain ⟨nextWitness, rsp, _⟩ := FirTalos.Concrete.ConcreteRuntimeRel.naturalExternalResponse related _ _ _ _ allocated
          refine ⟨concreteNaturalExternalResponse concrete heap word, nextWitness, word, (ArrayExternalBudget.add left right).sourceCall types type within,
            ?_, rsp, rfl, rest⟩
          rw [natKinds rfl]
          simp [arrayExternalProvider, natAddProvider, FirBlueprint.Targets.binaryNaturalProvider, arrayRequest,
            decodedLeft, decodedRight, allocated, Bind.bind, Except.bind, pure, Except.pure]

open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (codeBinders paramIds)
open FirBlueprint.Targets.CoreFragment (ObjectLocal CoreCasePath CoreReads coreLocalSlot
  readInstructions compileCoreCall compileCoreCtor compileCoreCaseArm compileCoreProj compileCoreReturn compileCoreLiteral)
open FirBlueprint.Targets.NatFragment (objectRows)
open private FirBlueprint.Targets.CoreFragment.targetMember
  FirBlueprint.Targets.CoreFragment.lookupObjectRow
  FirBlueprint.Targets.CoreFragment.altBindersSublist
  FirBlueprint.Targets.CoreFragment.objectArgRows
  FirBlueprint.Targets.CoreFragment.compileArgsFromRows
  FirBlueprint.Targets.CoreFragment.compilerCaseMode
  FirBlueprint.Targets.CoreFragment.parameterKinds from FirBlueprint.Targets.CoreFragmentLowering
open private FirBlueprint.Targets.CoreFragment.declNameOfLookup
  from FirBlueprint.Targets.CoreFragmentAcceptance
open private FirBlueprint.Targets.CoreFragment.filterMapM_member
  FirBlueprint.Targets.CoreFragment.adaptRows
  FirBlueprint.Targets.CoreFragment.chooseAlt_ctor from FirBlueprint.Targets.CoreFragmentUniversalLayout
open private FirTalos.Concrete.lookup_eq_some_mem FirTalos.Concrete.bindParamPairsFold_eq
  FirTalos.Concrete.findFVar?_append_eq_some_of_getElem?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness
open private FirBlueprint.Targets.CoreFragment.bindParams_arity from FirBlueprint.Targets.CoreFragmentExecution
open private FirBlueprint.Targets.CoreFragment.physical FirBlueprint.Targets.CoreFragment.ObjectWords
  FirBlueprint.Targets.CoreFragment.CoreLocals FirBlueprint.Targets.CoreFragment.CoreLocals.read
  FirBlueprint.Targets.CoreFragment.CoreReads.evaluate
  FirBlueprint.Targets.CoreFragment.ObjectWords.objects
  FirBlueprint.Targets.CoreFragment.clearFailure_eq
  FirBlueprint.Targets.CoreFragment.wpDirectLet
  FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor
  FirBlueprint.Targets.CoreFragment.AllObjectFields.projection
  from FirBlueprint.Targets.CoreFragmentUniversal
open private FirBlueprint.Targets.CoreFragment.wpHostLet FirBlueprint.Targets.CoreFragment.wpTagReturn
  FirBlueprint.Targets.CoreFragment.resolvedContracts
  from FirBlueprint.Targets.CoreFragmentPreservation

variable {program : ImpureProgram} {entry : Name} {symbolic : Fir.Wasm.Module}
variable {target : FirTalos.AdaptedModule}

private theorem lowerFunctions (source : ArrayProgram program entry)
    (lowered : lowerSupported program = .ok symbolic) :
    program.decls.filterMapM (lowerDecl program #[]) = .ok symbolic.functions := by
  have lowering : lower program = .ok symbolic := by
    cases checked : validateSupported program <;> cases ran : lower program <;>
      simp_all [lowerSupported, Bind.bind, Except.bind, pure, Except.pure]
  unfold lower lowerWithClosureTargetFilter at lowering
  simp only [arrayCacheEmpty source, Option.map_none, ← show
    lowerDecl program #[] = lowerDeclWithClosureCandidates program #[] none from rfl,
    Bind.bind, Except.bind, pure, Except.pure] at lowering
  split at lowering <;> try contradiction
  rename_i fns collected
  split at lowering <;> try contradiction
  split at lowering <;> try contradiction
  cases lowering
  exact collected

private theorem loweredMember (source : ArrayProgram program entry)
    (lowered : lowerSupported program = .ok symbolic)
    {decl : LCNF.Decl .impure} {fn : Function}
    (member : decl ∈ program.decls.toList)
    (emitted : lowerDecl program #[] decl = .ok (some fn)) :
    fn ∈ symbolic.functions := by
  have ran := lowerFunctions source lowered
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray] at ran
  cases eq : program.decls.toList.filterMapM (lowerDecl program #[]) with
  | error e => simp [eq] at ran
  | ok fns =>
    simp [eq] at ran
    rw [← ran]
    simpa using FirBlueprint.Targets.CoreFragment.filterMapM_member eq member emitted

private theorem functionNamesUnique (source : ArrayProgram program entry)
    (profile : ArrayModule program symbolic) :
    (symbolic.functions.toList.map (·.name)).Nodup := by
  rw [profile.names]
  exact ((List.filter_sublist ..).map _).nodup (FirBlueprint.Targets.ArrayFragment.arrayNamesNodup source)

private theorem findFunction_exact (source : ArrayProgram program entry)
    (profile : ArrayModule program symbolic) {fn : Function} (member : fn ∈ symbolic.functions) :
    ∃ i, symbolic.functions.findIdx? (·.name == fn.name) = some i ∧
      symbolic.functions[i]? = some fn := by
  obtain ⟨index, inBounds, atIndex⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr member)
  have bound : index < symbolic.functions.size := by simpa using inBounds
  have atIndex' : symbolic.functions[index] = fn := atIndex
  have idx : symbolic.functions.findIdx? (·.name == fn.name) = some index := by
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨bound, by simp [atIndex'], ?_⟩
    intro j lt
    have inRange : j < symbolic.functions.size := Nat.lt_trans lt bound
    have names := functionNamesUnique source profile
    by_contra same
    have eq : symbolic.functions[j].name = fn.name := by simpa using same
    have sameIndex : j = index := List.nodup_iff_eq_of_getElem_eq.mp names j index
      (by simpa using inRange) (by simpa using bound) (by simpa [atIndex'] using eq)
    exact (Nat.ne_of_lt lt) sameIndex
  exact ⟨index, idx, (Array.getElem?_eq_getElem bound).trans (congrArg some atIndex')⟩

private theorem codeImportAbsent (source : ArrayProgram program entry)
    (profile : ArrayModule program symbolic) {name : Name} {decl : LCNF.Decl .impure}
    (found : program.findDecl? name = some decl) {body : LCNF.Code .impure}
    (code : decl.value = .code body) :
    findImportTarget? symbolic (.declaration name) = none := by
  have absent := FirBlueprint.Targets.ArrayFragment.noImportForCode source profile (FirBlueprint.Targets.CoreFragment.targetMember found) (by simp [isCodeDecl, code])
  rw [FirBlueprint.Targets.CoreFragment.declNameOfLookup found] at absent
  exact Array.findIdx?_eq_none_iff.mpr fun imp mem =>
    Bool.eq_false_iff.mpr (Array.find?_eq_none.mp absent imp mem)

/-- The compiler and adapter equations at one internal declaration, including
the numeric index used for direct calls and for its public export. -/
structure ArrayDeclarationLayout (program : Fir.LeanIR.ImpureProgram)
    (symbolic : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (name : Name) (decl : LCNF.Decl .impure) (code : LCNF.Code .impure)
    (fn : Function) (wasm : Wasm.Function) (index : Nat) : Prop where
  profile : ArrayFunction program decl fn
  compiled : compileCode { program, localKinds := functionBindings fn } code = .ok fn.body
  adapted : ∃ body, instructions symbolic fn [] fn.body = .ok body ∧
    wasm.body = body ++ functionTerminal symbolic fn
  params : wasm.params = List.replicate fn.params.size .i32
  locals : wasm.locals = List.replicate fn.locals.size .i32
  results : wasm.results = [.i32]
  called : callIndex? symbolic (.declaration name) = some index
  defined : target.wasmModule.imports[index]? = none
  found : target.wasmModule.funcs[index - target.wasmModule.imports.length]? = some wasm
  exported : target.wasmModule.findExport name.toString = some index

theorem arrayDeclarationLayout (source : ArrayProgram program entry)
    (canonical : CanonicalArrayProgram program) (profile : ArrayModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic) (adapted : adapt symbolic = .ok target)
    {name : Name} {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl)
    {code : LCNF.Code .impure} (bodyEq : decl.value = .code code) :
    ∃ fn wasm index, ArrayDeclarationLayout program symbolic target name decl code fn wasm index := by
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  obtain ⟨fn, loweredDecl, fnProfile⟩ :=
    lowerArrayDeclaration source canonical member bodyEq
  have present := loweredMember source lowered member loweredDecl
  obtain ⟨i, idx, atIndex⟩ := findFunction_exact source profile present
  obtain ⟨row⟩ := LoweredInternalDeclaration.exists_of_lowerDecl bodyEq loweredDecl
  have compiled : compileCode { program, localKinds := functionBindings fn } code = .ok fn.body := by
    have eq := row.bodyCompiled
    change compileCode row.context code = .ok row.symbolicBody at eq
    rw [show row.symbolicBody = fn.body from (congrArg Function.body row.sourceFunctionEq).symm] at eq
    change compileCode { program, localKinds := row.localKinds } code = .ok fn.body at eq
    rwa [show row.localKinds = functionBindings fn from row.localKindsExact] at eq
  have named : fn.name = name := fnProfile.name.trans (FirBlueprint.Targets.CoreFragment.declNameOfLookup found)
  rw [named] at idx
  obtain ⟨fns, adaptedFns, targetEq⟩ := adapt_preserves_module_layout adapted
  obtain ⟨fs, selected, aligned⟩ := FirBlueprint.Targets.ArrayFragment.arrayAdaptedFunctions source canonical profile
  have sameFns := Except.ok.inj (selected.symm.trans adaptedFns)
  subst fs
  have bound : i < symbolic.functions.toList.length := by
    simpa using (Array.getElem?_eq_some_iff.mp atIndex).choose
  have wasmBound : i < fns.length := by rwa [← aligned.length_eq]
  let wasm := fns[i]
  obtain ⟨tape, success, _⟩ := FirBlueprint.Targets.ArrayFragment.adaptArrayBody source canonical profile
    (profile.bodies fn present) []
  have actualFn : FirTalos.function symbolic fn = .ok wasm := by
    have mapAt : ∀ {xs : List Function} {ys : List Wasm.Function} {n : Nat} {f : Function} {g : Wasm.Function},
        xs.mapM (FirTalos.function symbolic) = .ok ys →
        xs[n]? = some f → ys[n]? = some g → FirTalos.function symbolic f = .ok g := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ eq; simp at eq
      | cons hd tl ih =>
        intro ys n f g eq atF atG
        cases step : FirTalos.function symbolic hd <;> cases next : tl.mapM (FirTalos.function symbolic) <;>
          simp [List.mapM_cons, step, next, Bind.bind, Except.bind, pure, Except.pure] at eq
        subst ys
        cases n with
        | zero => simpa [Option.some.inj (by simpa using atF : some hd = some f),
            Option.some.inj (by simpa using atG : some _ = some g)] using step
        | succ n => exact ih next (by simpa using atF) (by simpa using atG)
    apply mapAt (n := i) adaptedFns
    · simpa using atIndex
    · exact List.getElem?_eq_getElem wasmBound
  simp [FirTalos.function, success, Bind.bind, Except.bind, pure, Except.pure] at actualFn
  have lane (row : FVarId × AbiKind) (member : row ∈ (fn.params ++ fn.locals).toList) :
      abiKind row.2 = .i32 := by
    have obj := fnProfile.objectLocals row member
    rcases row with ⟨id, kind⟩
    cases kind <;> first | rfl | cases obj
  have params : wasm.params = List.replicate fn.params.size .i32 := by
    rw [← actualFn]
    apply List.map_eq_replicate_iff.mpr
    intro row member
    exact lane row (by simp [Array.toList_append, member])
  have locals : wasm.locals = List.replicate fn.locals.size .i32 := by
    rw [← actualFn]
    apply List.map_eq_replicate_iff.mpr
    intro row member
    exact lane row (by simp [Array.toList_append, member])
  have results : wasm.results = [.i32] := by
    obtain ⟨kind, _, resultEq, object⟩ := fnProfile.result
    have lane : abiKind kind = .i32 := by cases kind <;> first | rfl | cases object
    rw [← actualFn]
    simp [resultEq, lane]
  have body : wasm.body = tape ++ functionTerminal symbolic fn :=
    (congrArg Wasm.Function.body actualFn).symm
  let index := symbolic.imports.size + i
  have lengthImp := adapt_preserves_import_count adapted
  refine ⟨fn, wasm, index, fnProfile, compiled, ⟨tape, success, body⟩,
    params, locals, results, ?_, ?_, ?_, ?_⟩
  · simp [callIndex?, findFunctionTarget?, codeImportAbsent source profile found bodyEq, idx, index]
  · apply List.getElem?_eq_none
    simp [index, lengthImp]
  · rw [lengthImp, show index - symbolic.imports.size = i by simp [index], targetEq]
    exact List.getElem?_eq_getElem wasmBound
  · apply adapt_findExport_of_sourceExport adapted _ idx
    rw [layoutExports profile]
    exact Array.mem_map.mpr ⟨fn, present, named⟩

/-- Static information needed to expose the next instruction sequence in the
production compiler, including the compiler's assignment of local kinds. -/
structure ArrayPrepared (program : Fir.LeanIR.ImpureProgram) (fn : Function)
    (scope : Scope) (code : LCNF.Code .impure) : Prop where
  valid : ArrayCode program scope code
  typed : checkCoreAnnotations code = true
  covers : ∀ id, id.name ∈ scope.vars ++ (codeBinders code).map (·.name) →
    ∃ kind, ObjectLocal (functionBindings fn) (id, kind)

theorem ArrayDeclarationLayout.prepared {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : ArrayDeclarationLayout program symbolic target name decl code fn wasm index)
    (source : ArrayProgram program entry) (canonical : CanonicalArrayProgram program)
    (found : program.findDecl? name = some decl) (bodyEq : decl.value = .code code) :
    ArrayPrepared program fn { vars := (paramIds decl.params).map (·.name) } code := by
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  have valid := (FirBlueprint.Targets.ArrayFragment.codeDeclShape (source.declarations decl member) bodyEq).2
  have typed := (FirBlueprint.Targets.ArrayFragment.codeCanonical (source.declarations decl member)
    (canonical decl member) bodyEq).2.2
  have names : (functionBindings fn).map (·.fst.name) =
      (paramIds decl.params).map (·.name) ++ (codeBinders code).map (·.name) := by
    simp [functionBindings, layout.profile.params, objectRows, List.map_map, Function.comp_def,
      show (fn.locals.toList.map (·.fst.name)) = (codeBinders code).map (·.name) by
        simpa [bodyEq] using layout.profile.locals]
  refine ⟨valid, by simpa [bodyEq] using typed, ?_⟩
  intro id mem
  apply FirBlueprint.Targets.CoreFragment.lookupObjectRow
  · simpa only [functionBindings, Array.toList_append] using layout.profile.objectLocals
  · rwa [names]

theorem ArrayPrepared.compiles {scope : Scope} {code : LCNF.Code .impure} {fn : Function}
    (prepared : ArrayPrepared program fn scope code) (source : ArrayProgram program entry) :
    ∃ body, compileCode { program, localKinds := functionBindings fn } code = .ok body ∧
      ArrayBody program (functionBindings fn) (fun _ => True) body :=
  compileArrayBody source rfl prepared.valid prepared.typed prepared.covers

theorem ArrayPrepared.letParts {scope : Scope} {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} (prepared : ArrayPrepared program fn scope (.let binder tail)) :
    ArrayLet program scope binder.value ∧ binder.type = LCNF.ImpureType.tobject ∧
    ArrayPrepared program fn (scope.bind program binder) tail := by
  obtain ⟨typed, annotated⟩ := coreAnnotations_let prepared.typed
  cases prepared.valid with
  | letBind val next =>
    exact ⟨val, typed, next, annotated, fun id mem =>
      prepared.covers id (by simpa [Scope.bind, codeBinders, or_comm, or_left_comm] using mem)⟩

theorem ArrayPrepared.caseArms {scope : Scope} {fn : Function} {cases : LCNF.Cases .impure}
    (prepared : ArrayPrepared program fn scope (.cases cases)) :
    cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList ∧
      ∀ alt ∈ cases.alts.toList, ArrayPrepared program fn scope alt.getCode := by
  obtain ⟨_, annotated⟩ := coreAnnotations_cases prepared.typed
  cases prepared.valid with
  | cases discr table branches =>
    refine ⟨discr, table, fun alt mem => ⟨branches alt mem, annotated alt mem, ?_⟩⟩
    intro id occurs
    apply prepared.covers id
    rw [codeBinders]
    rcases List.mem_append.mp occurs with old | new
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (((FirBlueprint.Targets.CoreFragment.altBindersSublist mem).map FVarId.name).subset new)

/-- A let prefix uses the named operands and the same call target and result
local as its symbolic instructions. Successful adaptation resolves the
call index and the numeric destination before exposing the continuation. -/
private theorem objectLetNumeric {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program} {targetCall : CallTarget}
    {args : List (LCNF.Arg .impure)} {rows : LocalKinds}
    (prepared : ArrayPrepared program fn scope (.let binder tail))
    (source : ArrayProgram program entry)
    (argRows : args = rows.map (fun row => .fvar row.1))
    (reads : ∀ row ∈ rows, ObjectLocal (functionBindings fn) row)
    (head : compileLetValue { program, localKinds := functionBindings fn } binder =
      .ok (readInstructions rows ++ [.call targetCall]))
    (compiled : compileCode { program, localKinds := functionBindings fn } (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ slots callee dest tailTape tailBody,
      CoreReads fn args slots ∧ callIndex? symbolic targetCall = some callee ∧
      findFVar? (functionBindings fn) binder.fvarId = some dest ∧
      compileCode { program, localKinds := functionBindings fn } tail = .ok tailTape ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = slots.map Wasm.Instruction.localGet ++ .call callee :: .localSet dest :: tailBody := by
  obtain ⟨tailTape, compiledTail, _⟩ := prepared.letParts.2.2.compiles source
  have same := Except.ok.inj (compiled.symm.trans (compileCode_let head compiledTail))
  have expression : tape = readInstructions rows ++ .call targetCall :: .localSet binder.fvarId :: tailTape := by
    simpa [List.append_assoc] using same
  rw [expression, instructions_append] at adapted
  obtain ⟨slots, linked, numeric⟩ := FirBlueprint.Targets.CoreFragment.adaptRows (symbolic := symbolic) rows labels reads
  rw [numeric] at adapted
  obtain ⟨kind, read⟩ := prepared.covers binder.fvarId (by simp [codeBinders])
  obtain ⟨dest, setSlot⟩ := coreLocalSlot read
  have localSet : instruction symbolic fn labels (.localSet binder.fvarId) = .ok (.localSet dest) :=
    instruction_localSet setSlot
  cases called : callIndex? symbolic targetCall with
  | none => simp [instructions, instruction, called, Bind.bind, Except.bind] at adapted
  | some callee =>
    cases adaptedTail : instructions symbolic fn labels tailTape with
    | error err =>
      simp [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
        pure, Except.pure] at adapted
    | ok tailBody =>
      refine ⟨slots, callee, dest, tailTape, tailBody, argRows ▸ linked, rfl, setSlot, compiledTail,
        adaptedTail, ?_⟩
      simpa [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
        pure, Except.pure] using adapted.symm

private theorem arrayConstructorRows {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
    (prepared : ArrayPrepared program fn scope (.let binder tail)) (eq : binder.value = .ctor info args) :
    ∃ rows : LocalKinds, args.toList = rows.map (fun row => .fvar row.1) ∧
      (∀ row ∈ rows, ObjectLocal (functionBindings fn) row) ∧ ObjectConstructor info args.size ∧
      compileLetValue { program, localKinds := functionBindings fn } binder =
        .ok (readInstructions rows ++ [.call (.runtime (.allocCtor info (rows.map Prod.snd).toArray .tobject))]) := by
  obtain ⟨valid, typed, _⟩ := prepared.letParts
  rw [eq] at valid
  cases valid with
  | ctor layout operands =>
    obtain ⟨rows, argRows, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands
      (fun id mem => prepared.covers id (List.mem_append_left _ mem))
    exact ⟨rows, argRows, reads, layout, compileCoreCtor typed eq layout
      (FirBlueprint.Targets.CoreFragment.compileArgsFromRows argRows reads)⟩

theorem arrayCaseNumeric {fn : Function} {scope : Scope} {cases : LCNF.Cases .impure}
    {arm : LCNF.Code .impure} {tag : Nat} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program}
    (prepared : ArrayPrepared program fn scope (.cases cases))
    (source : ArrayProgram program entry)
    (chosen : chooseAlt tag cases.alts.toList = some arm)
    (compiled : compileCode { program, localKinds := functionBindings fn } (.cases cases) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ArrayPrepared program fn scope arm ∧
      CoreCasePath program symbolic fn cases.discr tag arm labels body := by
  obtain ⟨discr, table, branches⟩ := prepared.caseArms
  obtain ⟨kind, read⟩ := prepared.covers cases.discr (List.mem_append_left _ discr)
  let context : Context := { program, localKinds := functionBindings fn }
  have compileArms (alts : List (LCNF.Alt .impure))
      (ready : ∀ alt ∈ alts, ArrayPrepared program fn scope alt.getCode) :
      ∀ alt ∈ alts, ∃ code, compileCode context alt.getCode = .ok code ∧
        ArrayBody program (functionBindings fn) (fun _ => True) code :=
    fun alt mem => (ready alt mem).compiles source
  obtain ⟨fallback, code, fallbackEq, chainEq, _⟩ :=
    FirBlueprint.Targets.ArrayFragment.compileArrayCaseTable (context := context) read table
      (compileArms _ branches)
  have actual := Except.ok.inj (compiled.symm.trans (compileCode_cases fallbackEq chainEq))
  subst tape
  suffices path : ∀ (alts : List (LCNF.Alt .impure)), CoreCaseTable alts →
      (∀ alt ∈ alts, ArrayPrepared program fn scope alt.getCode) →
      ∀ {fallback code : List Instruction} {labels : LabelContext} {body : Wasm.Program},
      compileCaseFallback context alts = .ok fallback →
      compileCaseChain context cases.discr alts fallback = .ok code →
      instructions symbolic fn labels code = .ok body →
      chooseAlt tag alts = some arm →
      ArrayPrepared program fn scope arm ∧ CoreCasePath program symbolic fn cases.discr tag arm labels body by
    exact path _ table branches fallbackEq chainEq adapted chosen
  clear fallbackEq chainEq adapted chosen compiled
  intro alts table ready fallback code labels body fallbackEq chainEq adapted chosen
  induction alts generalizing labels code body fallback with
  | nil => simp [chooseAlt, findCtorAlt, findDefaultAlt] at chosen
  | cons alt rest ih =>
    have head := ready alt (by simp)
    cases alt with
    | default defaultArm =>
      simp only [CoreCaseTable] at table
      subst rest
      have selection : defaultArm = arm := Option.some.inj chosen
      subst defaultArm
      have result : code = fallback := by
        simpa [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure]
          using chainEq.symm
      subst code
      exact ⟨head, .arm (by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode]
          using fallbackEq) adapted⟩
    | ctorAlt info armCode =>
      obtain ⟨fits, tailTable⟩ := table
      have restReady : ∀ alt ∈ rest, ArrayPrepared program fn scope alt.getCode :=
        fun other mem => ready other (List.mem_cons_of_mem _ mem)
      have restFallback : compileCaseFallback context rest = .ok fallback := by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using fallbackEq
      obtain ⟨newFallback, noTape, newFallbackEq, noChain, _⟩ :=
        FirBlueprint.Targets.ArrayFragment.compileArrayCaseTable (context := context) read tailTable
          (compileArms rest restReady)
      have sameFallback := Except.ok.inj (newFallbackEq.symm.trans restFallback)
      subst newFallback
      obtain ⟨yesTape, yesCode, _⟩ := head.compiles source
      have expectedCode := compileCoreCaseArm (FirBlueprint.Targets.CoreFragment.compilerCaseMode
        (context := context) read) fits yesCode noChain
      have expression := Except.ok.inj (chainEq.symm.trans expectedCode)
      subst code
      obtain ⟨slot, indexed⟩ := coreLocalSlot read
      have get : instruction symbolic fn labels (.localGet cases.discr) = .ok (.localGet slot) :=
        instruction_localGet indexed
      cases called : callIndex? symbolic (.runtime .getTag) with
      | none => simp [instructions, get, instruction, called, Bind.bind, Except.bind] at adapted
      | some callee =>
        cases yesAdapted : instructions symbolic fn (none :: labels) yesTape <;>
          cases noAdapted : instructions symbolic fn (none :: labels) noTape <;>
          simp [instructions, get, instruction, called, yesAdapted, noAdapted,
            Bind.bind, Except.bind, pure, Except.pure] at adapted
        rename_i yes no
        subst body
        rw [FirBlueprint.Targets.CoreFragment.chooseAlt_ctor] at chosen
        by_cases hit : tag = info.cidx
        · rw [ite_eq_left hit] at chosen
          have selected := Option.some.inj chosen
          subst armCode
          refine ⟨head, .test indexed called fits ?_⟩
          rw [ite_eq_left hit]
          exact .arm yesCode yesAdapted
        · rw [ite_eq_right hit] at chosen
          obtain ⟨armReady, path⟩ := ih tailTable restReady restFallback noChain noAdapted chosen
          refine ⟨armReady, .test indexed called fits ?_⟩
          rwa [ite_eq_right hit]
    | alt _ _ _ impossible => nomatch impossible

private structure ArrayState (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) (bytes : Nat) : Prop where
  related : ConcreteRuntimeRel store.host.runtime witness runtime
  objects : AllObjectFields runtime
  installed : store.host.externals = arrayExternalProvider
  clear : store.host.failure? = none
  budget : store.host.runtime.heap.AddressSpaceBudget bytes

private structure ArrayFrame (fn : Function) (runtime : RuntimeState) (store : Wasm.Store Host)
    (witness : RefinementWitness) (bytes : Nat) (env : Env) (locals : Wasm.Locals) : Prop where
  state : ArrayState runtime store witness bytes
  related : FirBlueprint.Targets.CoreFragment.CoreLocals fn witness env locals
  slots : locals.params.length + locals.locals.length = (functionBindings fn).length
  empty : locals.values = []

private theorem ArrayFrame.write {fn : Function} {runtime middle : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes restBytes slot : Nat} {env : Env} {locals : Wasm.Locals} {id : FVarId}
    {value : Value} {word : Word32}
    (frame : ArrayFrame fn runtime initial witness bytes env locals)
    (dest : findFVar? (functionBindings fn) id = some slot)
    (extension : witness.Extends nextWitness)
    (state : ArrayState middle after nextWitness restBytes)
    (represented : ValueRel nextWitness .tobject (.word32 word) value) :
    ∃ updated, locals.set? slot (FirBlueprint.Targets.CoreFragment.physical word) = some updated ∧
      ArrayFrame fn middle after nextWitness restBytes (bind env id value) updated := by
  have bounded := findFVar?_lt_length dest
  obtain ⟨updated, stored⟩ := locals_set?_exists (value := FirBlueprint.Targets.CoreFragment.physical word) (by rwa [frame.slots])
  have lengths := locals_lengths_of_set? stored
  have update := localUpdate_of_set? stored
  have stackUnchanged : updated.values = locals.values := by
    unfold Wasm.Locals.set? at stored
    split at stored
    · cases stored; rfl
    · split at stored
      · cases stored; rfl
      · cases stored
  refine ⟨updated, stored, state, ?_, by rw [lengths.1, lengths.2, frame.slots],
    stackUnchanged.trans frame.empty⟩
  intro candidate old found
  by_cases same : id.name = candidate.name
  · have eq : value = old := by simpa [Fir.LeanIR.Impure.bind, lookup, same] using found
    subst old
    refine ⟨slot, word, ?_, update.1, represented⟩
    rwa [← findFVar?_eq_of_name_eq _ same]
  · have oldFound : lookup env candidate = some old := by simpa [Fir.LeanIR.Impure.bind, lookup, same] using found
    obtain ⟨index, raw, foundIndex, loaded, related⟩ := frame.related oldFound
    have different := findFVar?_ne_of_name_ne _ same dest foundIndex
    exact ⟨index, raw, foundIndex, (update.2 different.symm).trans loaded,
      related.witnessExtension extension⟩

private theorem arrayEntryFrame {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : ArrayDeclarationLayout program symbolic target name decl code fn wasm index)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {bytes : Nat} {args : Array Value} {words : List Word32} {env : Env}
    (state : ArrayState runtime initial witness bytes)
    (bound : bindParams decl.params args = .ok env)
    (related : FirBlueprint.Targets.CoreFragment.ObjectWords witness words args.toList) :
    ArrayFrame fn runtime initial witness bytes env (wasm.toLocals (words.map FirBlueprint.Targets.CoreFragment.physical)) := by
  have arity := FirBlueprint.Targets.CoreFragment.bindParams_arity bound
  have wordsSize : words.length = args.size := by simpa using related.length_eq
  have paramsSize : fn.params.size = decl.params.size := by simp [layout.profile.params, objectRows, paramIds]
  have envEq : env = ((decl.params.toList.zip args.toList).map
      (fun pair => (pair.fst.fvarId, pair.snd))).reverse := by
    simp only [bindParams, arity, beq_self_eq_true, ↓reduceIte,
      FirTalos.Concrete.bindParamPairsFold_eq, List.append_nil, Except.ok.injEq] at bound
    exact bound.symm
  refine ⟨state, ?_, by simp [Wasm.Function.toLocals, functionBindings, layout.locals,
    paramsSize, wordsSize, arity], rfl⟩
  intro id value found
  rw [envEq] at found
  obtain ⟨candidate, mem, named⟩ := FirTalos.Concrete.lookup_eq_some_mem found
  rw [List.mem_reverse] at mem
  obtain ⟨i, inBounds, atRow⟩ := List.mem_iff_getElem.mp mem
  have zipBound : i < min decl.params.toList.length args.toList.length := by
    simpa only [List.length_map, List.length_zip] using inBounds
  have paramBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_left ..)
  have semanticBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_right ..)
  have wordBound : i < words.length := by simpa [wordsSize] using semanticBound
  rw [List.getElem_map, List.getElem_zip] at atRow
  have candidateEq : decl.params.toList[i].fvarId = candidate := congrArg Prod.fst atRow
  have valueEq : args.toList[i] = value := congrArg Prod.snd atRow
  have bindingBound : i < fn.params.toList.length := by simpa [paramsSize] using paramBound
  have binding : fn.params.toList[i]? = some (candidate, .tobject) := by
    rw [List.getElem?_eq_getElem bindingBound]
    simpa [layout.profile.params, objectRows, paramIds] using congrArg (fun id => (id, AbiKind.tobject)) candidateEq
  have unique : (fn.params.toList.map (·.fst.name)).Nodup := by
    simpa [Array.toList_append] using (List.nodup_append.mp
      (by simpa [Array.toList_append, List.map_append] using layout.profile.distinctLocals :
        ((fn.params.toList.map (·.fst.name)) ++ fn.locals.toList.map (·.fst.name)).Nodup)).1
  refine ⟨i, words[i], FirTalos.Concrete.findFVar?_append_eq_some_of_getElem? unique binding named, ?_, ?_⟩
  · simp [Wasm.Function.toLocals, Wasm.Locals.get, wordBound]
  · rw [← valueEq]
    exact related.get wordBound semanticBound

private theorem arrayFunctionReturns {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : ArrayDeclarationLayout program symbolic target name decl code fn wasm index)
    {env : Wasm.HostEnv Host} {initial final : Wasm.Store Host}
    {args : List Wasm.Value} {result : Wasm.Value}
    (arity : args.length = decl.params.size)
    (body : Wasm.wp target.wasmModule wasm.body (ExactReturnControlPost final result)
      initial (wasm.toLocals args) env) :
    Wasm.TerminatesWith env target.wasmModule index initial args.reverse
      (ExactReturnPost final result []) := by
  have arityEq : wasm.numParams = args.reverse.length := by
    simp [Wasm.Function.numParams, layout.params, layout.profile.params, objectRows, paramIds, arity]
  apply terminatesWith_of_wp_body_at layout.defined layout.found
  rw [arityEq, List.take_length, List.reverse_reverse]
  apply Wasm.wp.conseq _ body
  intro continuation returned
  change continuation = .Return final [result] at returned
  subst continuation
  simp [FunctionBodyPost, layout.results, ExactReturnPost, arityEq]

private def ArrayRun (module : Wasm.Module) (hosts : FirTalos.Concrete.ResolvedHosts) (code : Wasm.Program)
    (initial : Wasm.Store Host) (locals : Wasm.Locals) (witness : RefinementWitness)
    (final : RuntimeState) (value : Value) (reserve : Nat) : Prop :=
  ∃ after word nextWitness, witness.Extends nextWitness ∧
    ArrayState final after nextWitness reserve ∧ ValueRel nextWitness .tobject (.word32 word) value ∧
    Wasm.wp module code (ExactReturnControlPost after (FirBlueprint.Targets.CoreFragment.physical word)) initial locals hosts.env

private theorem arrayHostLet {module : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    {fn : Function} {runtime middle final : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes pending reserve dest index : Nat} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {boundValue finalValue : Value} {word : Word32} {words : List Word32}
    {slots : List Nat} {rest : Wasm.Program} {imp : Wasm.ImportDecl}
    {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (satisfies : hosts.env.Satisfies module hosts.spec)
    (frame : ArrayFrame fn runtime initial witness bytes env locals)
    (storedAt : findFVar? (functionBindings fn) id = some dest)
    (extension : witness.Extends nextWitness)
    (state : ArrayState middle after nextWitness pending)
    (represented : ValueRel nextWitness .tobject (.word32 word) boundValue)
    (imported : module.imports[index]? = some imp)
    (contract : hosts.spec.contracts[index]? = some (fun s a r => r = step s a))
    (paramCount : imp.params.length = words.length) (resultCount : imp.results.length = 1)
    (loaded : List.Forall₂ (fun i v => locals.get i = some v) slots (words.map FirBlueprint.Targets.CoreFragment.physical))
    (invoked : step initial (words.map FirBlueprint.Targets.CoreFragment.physical) = .Return [FirBlueprint.Targets.CoreFragment.physical word] after)
    (next : ∀ updated, ArrayFrame fn middle after nextWitness pending (bind env id boundValue) updated →
      ArrayRun module hosts rest after updated nextWitness final finalValue reserve) :
    ArrayRun module hosts (slots.map Wasm.Instruction.localGet ++ .call index :: .localSet dest :: rest)
      initial locals witness final finalValue reserve := by
  obtain ⟨updated, stored, nextFrame⟩ := frame.write storedAt extension state represented
  obtain ⟨lastStore, result, lastWitness, growth, lastState, lastValue, continued⟩ := next updated nextFrame
  exact ⟨lastStore, result, lastWitness, extension.trans growth, lastState, lastValue,
    FirBlueprint.Targets.CoreFragment.wpHostLet imported satisfies contract
      (by simpa using paramCount) resultCount loaded frame.empty nextFrame.empty invoked stored continued⟩

private theorem arrayCaseRun {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts} {fn : Function} {id : FVarId}
    {tag : Nat} {arm : LCNF.Code .impure} {labels : LabelContext} {body suffix : Wasm.Program}
    (path : CoreCasePath program symbolic fn id tag arm labels body)
    (aligned : ConcreteRuntimeCallsAligned symbolic target hosts)
    (satisfies : hosts.env.Satisfies target.wasmModule hosts.spec)
    {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {env : Env} {locals : Wasm.Locals} {bytes reserve : Nat} {value discr : Value}
    (frame : ArrayFrame fn runtime initial witness bytes env locals)
    (found : lookup env id = some discr)
    (tagged : getTag runtime discr = .ok tag)
    (onArm : ∀ {labels tape code} (suffix : Wasm.Program),
      compileCode { program, localKinds := functionBindings fn } arm = .ok tape →
      instructions symbolic fn labels tape = .ok code →
      ArrayRun target.wasmModule hosts (code ++ suffix) initial locals witness final value reserve) :
    ArrayRun target.wasmModule hosts (body ++ suffix) initial locals witness final value reserve := by
  induction path generalizing suffix with
  | arm compiled adapted => exact onArm suffix compiled adapted
  | @test labels slot callee expected yes no read called fits _ ih =>
    obtain ⟨word, loaded, operand⟩ := FirBlueprint.Targets.CoreFragment.CoreLocals.read frame.related found read
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨after, result, nextWitness, extension, state, repr, ran⟩ := ih (suffix := [])
    refine ⟨after, result, nextWitness, extension, state, repr, ?_⟩
    simp only [List.cons_append, List.nil_append]
    apply FirBlueprint.Targets.CoreFragment.wpTagReturn imported satisfies contract parameters results
      loaded frame.state.related operand tagged fits
    simpa only [List.append_nil, FirBlueprint.Targets.CoreFragment.clearFailure_eq frame.state.clear] using ran


private abbrev physical := FirBlueprint.Targets.CoreFragment.physical
private abbrev ObjectWords := FirBlueprint.Targets.CoreFragment.ObjectWords
private abbrev CoreLocals := FirBlueprint.Targets.CoreFragment.CoreLocals

/-- Each named argument is tied to the exact emitted operand and ABI slot. -/
private inductive NamedReads (fn : Function) :
    List (LCNF.Arg .impure) → List AbiKind → Wasm.Program → Prop where
  | nil : NamedReads fn [] [] []
  | object {id : FVarId} (indexed : findFVar? (functionBindings fn) id = some slot)
      (rest : NamedReads fn args kinds body) :
      NamedReads fn (.fvar id :: args) (.tobject :: kinds) (.localGet slot :: body)
  | erased (rest : NamedReads fn args kinds body) :
      NamedReads fn (.erased :: args) (.erased :: kinds) (.const 0 :: body)

private theorem adaptNamedReads {fn : Function} (rows : List OperandRead) (labels : LabelContext)
    (reads : ∀ row ∈ rows, row.Valid (functionBindings fn)) :
    ∃ body, NamedReads fn (rows.map OperandRead.sourceArg) (rows.map OperandRead.parameterKind) body ∧
      instructions symbolic fn labels (readOperands rows) = .ok body := by
  induction rows with
  | nil => exact ⟨[], .nil, by simp [readOperands, instructions, pure, Except.pure]⟩
  | cons row rest ih =>
    obtain ⟨body, linked, tail⟩ := ih (fun r mem => reads r (List.mem_cons_of_mem _ mem))
    cases row with
    | erased =>
      refine ⟨.const 0 :: body, .erased linked, ?_⟩
      change instructions symbolic fn labels (.i32Const .erased 0 :: readOperands rest) = _
      simp [instructions, instruction, tail, Bind.bind, Except.bind, pure, Except.pure]
    | object pair =>
      obtain ⟨slot, indexed⟩ := coreLocalSlot (show ObjectLocal (functionBindings fn) pair from reads (.object pair) (by simp))
      refine ⟨.localGet slot :: body, .object indexed linked, ?_⟩
      change instructions symbolic fn labels (.localGet pair.1 :: readOperands rest) = _
      simp [instructions, instruction_localGet indexed, tail, Bind.bind, Except.bind, pure, Except.pure]

/-- Concrete representations at one use of a named signature. -/
private inductive TypedArguments (witness : RefinementWitness) :
    List AbiKind → List LaneValue → List Value → Prop where
  | nil : TypedArguments witness [] [] []
  | object (head : ValueRel witness .tobject (.word32 word) value)
      (rest : TypedArguments witness kinds lanes args) :
      TypedArguments witness (.tobject :: kinds) (.word32 word :: lanes) (value :: args)
  | erased (rest : TypedArguments witness kinds lanes args) :
      TypedArguments witness (.erased :: kinds) (.word32 erasedWord :: lanes) (.erased :: args)

private theorem NamedReads.evaluate {fn : Function} {witness : RefinementWitness} {env : Env}
    {locals : Wasm.Locals} {args : Array (LCNF.Arg .impure)} {kinds : List AbiKind}
    {body : Wasm.Program} {values : Array Value}
    (reads : NamedReads fn args.toList kinds body) (related : CoreLocals fn witness env locals)
    (evaluated : evalArgs env args = .ok values) :
    ∃ lanes, ConstructorArgsReady locals body (lanes.map physicalOfLane) ∧
      TypedArguments witness kinds lanes values.toList := by
  have listEq : args.toList.mapM (evalArg env) = .ok values.toList := by
    rw [← Array.toList_mapM]
    change Array.toList <$> evalArgs env args = _
    rw [evaluated]
    rfl
  clear evaluated
  generalize args.toList = xs at reads listEq
  generalize values.toList = vs at listEq ⊢
  induction reads generalizing vs with
  | nil =>
    simp [List.mapM_nil, pure, Except.pure] at listEq
    subst vs
    exact ⟨[], .nil, .nil⟩
  | @object slot args kinds body id indexed rest ih =>
    cases found : lookup env id with
    | none => simp [List.mapM_cons, evalArg, found, Bind.bind, Except.bind] at listEq
    | some value =>
      cases mapped : args.mapM (evalArg env) with
      | error err => simp [List.mapM_cons, evalArg, found, mapped, Bind.bind, Except.bind] at listEq
      | ok values =>
        simp [List.mapM_cons, evalArg, found, mapped, Bind.bind, Except.bind, pure, Except.pure] at listEq
        subst vs
        obtain ⟨word, loaded, repr⟩ := FirBlueprint.Targets.CoreFragment.CoreLocals.read related found indexed
        obtain ⟨lanes, ready, reprs⟩ := ih values mapped
        exact ⟨.word32 word :: lanes, .localGet loaded ready, .object repr reprs⟩
  | @erased args kinds body rest ih =>
    cases mapped : args.mapM (evalArg env) with
    | error err => simp [List.mapM_cons, evalArg, mapped, Bind.bind, Except.bind, pure, Except.pure] at listEq
    | ok values =>
      simp [List.mapM_cons, evalArg, mapped, Bind.bind, Except.bind, pure, Except.pure] at listEq
      subst vs
      obtain ⟨lanes, ready, reprs⟩ := ih values mapped
      exact ⟨.word32 erasedWord :: lanes, .erased ready, .erased reprs⟩

private theorem TypedArguments.decode {witness : RefinementWitness} {kinds : List AbiKind}
    {lanes : List LaneValue} {args : List Value} (related : TypedArguments witness kinds lanes args)
    (offset : Nat) :
    decodePhysicalLanes offset kinds (lanes.map physicalOfLane) = .ok lanes := by
  induction related generalizing offset with
  | nil => rfl
  | object _ _ ih =>
    simp [decodePhysicalLanes, decodePhysicalLane, physicalOfLane, AbiKind.valueType, ih,
      Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind, pure, Except.pure]
  | erased _ ih =>
    simp [decodePhysicalLanes, decodePhysicalLane, physicalOfLane, AbiKind.valueType, ih,
      Word32.ofUInt32_ofNat_value, Bind.bind, Except.bind, pure, Except.pure]

private theorem TypedArguments.lengths {witness : RefinementWitness} {kinds : List AbiKind}
    {lanes : List LaneValue} {args : List Value} (related : TypedArguments witness kinds lanes args) :
    kinds.length = args.length ∧ lanes.length = args.length := by
  induction related <;> simp_all

private theorem TypedArguments.get {witness : RefinementWitness} {kinds : List AbiKind}
    {lanes : List LaneValue} {args : List Value} (related : TypedArguments witness kinds lanes args)
    {i : Nat} {kind : AbiKind} {lane : LaneValue} {value : Value}
    (atKind : kinds[i]? = some kind) (atLane : lanes[i]? = some lane)
    (atValue : args[i]? = some value) :
    ValueRel witness kind lane value := by
  induction related generalizing i with
  | nil => simp at atKind
  | object head _ ih =>
    cases i with
    | zero => simp at atKind atLane atValue; subst kind lane value; exact head
    | succ i => exact ih (by simpa using atKind) (by simpa using atLane) (by simpa using atValue)
  | erased _ ih =>
    cases i with
    | zero => simp at atKind atLane atValue; subst kind lane value; exact .erased
    | succ i => exact ih (by simpa using atKind) (by simpa using atLane) (by simpa using atValue)

private theorem TypedArguments.objects {witness : RefinementWitness}
    {lanes : List LaneValue} {args : List Value} {n : Nat}
    (related : TypedArguments witness (List.replicate n .tobject) lanes args) :
    ObjectArguments witness lanes args := by
  induction n generalizing lanes args with
  | zero => cases related; exact .nil
  | succ n ih =>
    rw [List.replicate_succ] at related
    cases related with
    | object head rest => exact .cons head (ih rest)

private theorem ObjectArguments.words {witness : RefinementWitness}
    {lanes : List LaneValue} {args : List Value}
    (related : ObjectArguments witness lanes args) :
    ∃ words, lanes = words.map LaneValue.word32 ∧ ObjectWords witness words args := by
  induction related with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons head _ ih =>
    obtain ⟨words, eq, tail⟩ := ih
    exact ⟨_ :: words, by simp [eq], .cons head tail⟩

private theorem TypedArguments.array {witness : RefinementWitness}
    {lanes : List LaneValue} {args : List Value}
    (erased : Bool) (n : Nat)
    (related : TypedArguments witness
      (if erased then .erased :: List.replicate (n - 1) .tobject else List.replicate n .tobject)
      lanes args) :
    ArrayArguments witness erased lanes args := by
  cases erased with
  | false => exact .objects (related.objects)
  | true =>
    cases related with
    | erased tail => exact .erased tail.objects

/-- Invert a named let in the exact source and numeric compiler output. -/
private theorem namedLetNumeric {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program} {name : Name}
    {args : Array (LCNF.Arg .impure)} {decl : LCNF.Decl .impure}
    (prepared : ArrayPrepared program fn scope (.let binder tail))
    (source : ArrayProgram program entry) (eq : binder.value = .fap name args)
    (found : program.findDecl? name = some decl)
    (compiled : compileCode { program, localKinds := functionBindings fn } (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ headArgs kinds callee dest tailTape tailBody,
      NamedReads fn args.toList kinds headArgs ∧
      declarationParameterKinds? program decl = some kinds.toArray ∧
      callIndex? symbolic (.declaration name) = some callee ∧
      findFVar? (functionBindings fn) binder.fvarId = some dest ∧
      compileCode { program, localKinds := functionBindings fn } tail = .ok tailTape ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = headArgs ++ .call callee :: .localSet dest :: tailBody := by
  obtain ⟨valid, typed, next⟩ := prepared.letParts
  rw [eq] at valid
  cases valid with
  | call call operands =>
    have arity : 0 < args.size ∧ args.size = decl.params.size := by simpa [CoreCall, found] using call
    obtain ⟨inputs, kinds, reads, argsEq, kindsEq, _, parameters, _, compiledArgs⟩ :=
      supportedCompiledArgs source (context := { program, localKinds := functionBindings fn }) rfl
        (FirBlueprint.Targets.CoreFragment.targetMember found) (lookupOperands found operands)
        (fun id mem => prepared.covers id (List.mem_append_left _ mem))
    have head := compileCoreCall typed eq found arity.1 compiledArgs
    obtain ⟨tailTape, compiledTail, _⟩ := next.compiles source
    have same := Except.ok.inj (compiled.symm.trans (compileCode_let head compiledTail))
    have expression : tape = readOperands inputs ++ .call (.declaration name) ::
        .localSet binder.fvarId :: tailTape := by simpa [List.append_assoc] using same
    rw [expression, instructions_append] at adapted
    obtain ⟨physicalArgs, linked, numeric⟩ := adaptNamedReads (symbolic := symbolic) inputs labels reads
    rw [numeric] at adapted
    rw [argsEq, kindsEq] at linked
    obtain ⟨kind, read⟩ := prepared.covers binder.fvarId (by simp [codeBinders])
    obtain ⟨dest, setSlot⟩ := coreLocalSlot read
    have localSet : instruction symbolic fn labels (.localSet binder.fvarId) = .ok (.localSet dest) :=
      instruction_localSet setSlot
    cases called : callIndex? symbolic (.declaration name) with
    | none => simp [instructions, instruction, called, Bind.bind, Except.bind] at adapted
    | some callee =>
      cases adaptedTail : instructions symbolic fn labels tailTape with
      | error err =>
        simp [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
          pure, Except.pure] at adapted
      | ok tailBody =>
        refine ⟨physicalArgs, kinds, callee, dest, tailTape, tailBody, linked, parameters, rfl, setSlot,
          compiledTail, adaptedTail, ?_⟩
        simpa [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
          pure, Except.pure] using adapted.symm

private theorem externShape (source : ArrayProgram program entry) (canonical : CanonicalArrayProgram program)
    {name : Name} {decl : LCNF.Decl .impure} {data : ExternAttrData}
    (found : program.findDecl? name = some decl) (external : decl.value = .extern data) :
    (arrayImport decl).signature.params.toList =
      (if externErases name then .erased :: List.replicate (decl.params.size - 1) .tobject
        else List.replicate decl.params.size .tobject) ∧
    (name = ``Nat.add → (arrayImport decl).signature.params = #[.tobject, .tobject]) := by
  have named := FirBlueprint.Targets.CoreFragment.declNameOfLookup found
  subst name
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  have valid := (source.declarations decl member).2.2
  rw [external] at valid
  have lanes := arrayImportLaneShape (canonical decl member)
  rcases valid with ⟨nat, arity⟩ | array
  · rw [nat] at lanes ⊢
    have no : arrayArity? ``Nat.add = none := by decide
    simp only [no, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, arity] at lanes
    have tag : externErases ``Nat.add = false := by decide
    refine ⟨by simpa only [arity, tag, Bool.false_eq_true, ↓reduceIte] using lanes, fun _ => ?_⟩
    exact Array.toList_inj.mp lanes
  · have notNat : decl.name ≠ ``Nat.add := by
      intro eq
      rw [eq, show arrayArity? ``Nat.add = none by decide] at array
      contradiction
    simp only [array, Option.isSome_some, ↓reduceIte] at lanes
    exact ⟨by simpa [externErases, notNat] using lanes, fun eq => (notNat eq).elim⟩

private def arrayOperation (name : Name) (decl : LCNF.Decl .impure) : ExternalOperation :=
  { name, paramTypes := decl.params.map (·.type), resultType := decl.type,
    signature := (arrayImport decl).signature }

private theorem arrayExternalImport (source : ArrayProgram program entry) (profile : ArrayModule program symbolic)
    {hosts : FirTalos.Concrete.ResolvedHosts} (adapted : adapt symbolic = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts symbolic = .ok hosts) {index : Nat}
    {name : Name} (called : callIndex? symbolic (.declaration name) = some index)
    {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl)
    {data : Lean.ExternAttrData} (external : decl.value = .extern data) :
    ∃ imp, target.wasmModule.imports[index]? = some imp ∧
      hosts.spec.contracts[index]? = some (externalContract (arrayOperation name decl) .tobject) ∧
      imp.params.length = (arrayImport decl).signature.params.size ∧ imp.results.length = 1 := by
  have member := FirBlueprint.Targets.CoreFragment.targetMember found
  have named := FirBlueprint.Targets.CoreFragment.declNameOfLookup found
  have ext := importOfExtern profile member (by simp [isCodeDecl, external])
  let pred := fun row : Fir.Wasm.Import => row.declaration? == some name
  let i := symbolic.imports.findIdx pred
  have hi : symbolic.imports.findIdx? pred = some i :=
    Array.findIdx?_eq_some_of_exists ⟨arrayImport decl, ext, by simp [pred, arrayImport, Import.declaration?, named]⟩
  have callEq : callIndex? symbolic (.declaration name) = some i := by
    change (symbolic.imports.findIdx? pred <|> findFunctionTarget? symbolic name) = some i
    rw [hi]
    rfl
  have iEq := Option.some.inj (called.symm.trans callEq)
  rw [← iEq] at hi
  obtain ⟨inRange, matching, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
  obtain ⟨other, otherMember, _, rowEq, otherName⟩ := importedDecl profile
    (Array.getElem_mem inRange) (beq_iff_eq.mp matching)
  have same := sameDeclaration source member otherMember (named.trans otherName)
  subst other
  have impAt : symbolic.imports[index]? = some (arrayImport decl) :=
    (Array.getElem?_eq_getElem inRange).trans (congrArg some rowEq)
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at resolved impAt (show (arrayImport decl).key = .external name by
      simp [arrayImport, named])
  have typesMatch : types = (⟨decl.params.map (·.type), decl.type⟩ : ExternalTypes) :=
    (Option.some.inj typesEq).symm
  have kindMatch : kind = .tobject := by
    have eq := congrArg (·[0]?) resultEq.symm
    exact Option.some.inj eq
  subst types kind
  refine ⟨_, adaptedImport_at adapted impAt, ?_, ?_, rfl⟩
  · simp only [FirTalos.Concrete.ResolvedHosts.spec, List.getElem?_map, hostAt, Option.map_some,
      Option.some.injEq]
    change (fun s a r => r = host.function.invoke s a) = _
    rw [functionEq]
    rfl
  · simp [FirTalos.importDecl]

theorem ArrayExternalBudget.fields {runtime : RuntimeState} {name : Name}
    {args : Array Value} {response : ExternalResponse} {cost : Nat}
    (step : ArrayExternalBudget runtime name args response cost) (objects : AllObjectFields runtime)
    (types : Array Expr) (type : Expr) :
    AllObjectFields (semanticExternalRuntimeAfter { name, args, paramTypes := types, resultType := type } runtime response) := by
  cases step with
  | @empty _ capacity _ =>
    have preserved := FirBlueprint.Targets.CoreFragment.AllObjectFields.alloc objects
      (object := .array #[] capacity) (fun _ impossible => by cases impossible)
    exact preserved
  | push _ _ _ _ changed =>
    have preserved := updateFields objects (changed := changed)
      (fun _ impossible => by cases impossible)
    exact preserved
  | size _ | add _ _ =>
    exact FirBlueprint.Targets.CoreFragment.AllObjectFields.literal objects _
  | get _ _ _ retained =>
    have preserved := retainPreservesFields objects retained
    exact preserved

private theorem TypedArguments.request {args : Array Value} {kinds : List AbiKind}
    {lanes : List LaneValue} {witness : RefinementWitness}
    (typed : TypedArguments witness kinds lanes args.toList)
    (operation : ExternalOperation) (resultKind : AbiKind)
    (arity : operation.paramTypes.size = operation.signature.params.size)
    (kindEq : operation.signature.params = kinds.toArray) :
    ConcreteExternalRequestRel witness
      (concreteExternalRequest operation resultKind lanes.toArray)
      (operation.request args) := by
  have length := typed.lengths
  refine ⟨rfl, rfl, rfl, arity, ?_, ?_, ?_⟩
  · change operation.signature.params.size = args.size
    simpa [kindEq] using length.1
  · simpa [concreteExternalRequest, ExternalOperation.request] using length.2
  · intro i kind lane value atKind atLane atValue
    change operation.signature.params[i]? = some kind at atKind
    rw [kindEq] at atKind
    exact typed.get (by simpa using atKind) (by simpa [concreteExternalRequest] using atLane)
      (by simpa [ExternalOperation.request] using atValue)

private theorem arrayProviderStep {runtime : RuntimeState} {name : Name} {decl : LCNF.Decl .impure}
    {args : Array Value} {response : ExternalResponse} {charge bytes : Nat}
    {initial : Wasm.Store Host} {witness : RefinementWitness} {lanes : List LaneValue} {kinds : List AbiKind}
    (step : ArrayExternalBudget runtime name args response charge)
    (state : ArrayState runtime initial witness bytes)
    (typed : TypedArguments witness kinds lanes args.toList)
    (arrayArgs : ArrayArguments witness (externErases name) lanes args.toList)
    (kindEq : (arrayImport decl).signature.params = kinds.toArray)
    (natKinds : name = ``Nat.add → (arrayImport decl).signature.params = #[.tobject, .tobject])
    (fits : charge ≤ bytes) :
    ∃ after word nextWitness, witness.Extends nextWitness ∧
      ArrayState (semanticExternalRuntimeAfter ((arrayOperation name decl).request args) runtime response)
        after nextWitness (bytes - charge) ∧
      ValueRel nextWitness .tobject (.word32 word) response.value ∧
      externalStep (arrayOperation name decl) .tobject initial (lanes.map physicalOfLane) =
        .Return [physical word] after := by
  let op := arrayOperation name decl
  obtain ⟨rsp, nextWitness, word, semantic, concrete, post, resultLane, rest⟩ :=
    step.refines state.related arrayArgs op.paramTypes op.resultType op.signature.params natKinds state.budget fits
  have installed : initial.host.externals.call (concreteExternalRequest op .tobject lanes.toArray)
      initial.host.runtime = .ok rsp := by
    rw [state.installed]
    exact concrete
  have decoded : decodePhysicalLanes 0 op.signature.params.toList (lanes.map physicalOfLane) = .ok lanes := by
    simpa only [op, arrayOperation, kindEq, List.toList_toArray] using typed.decode 0
  obtain ⟨invoked, _, related, _⟩ := externalStep_of_refines op .tobject initial
    (lanes.map physicalOfLane) lanes args witness runtime validationExternals nextWitness rsp response
    decoded state.related (typed.request op .tobject (by simp [op, arrayOperation, arrayImport]) kindEq) installed semantic post
  let after := replaceRuntime initial (initial.host.runtime.applyExternalResponse
    (concreteExternalRequest op .tobject lanes.toArray) rsp)
  refine ⟨after, word, nextWitness, post.witnessExtension, ⟨related, ?_, ?_, ?_, rest⟩, ?_, ?_⟩
  · exact step.fields state.objects op.paramTypes op.resultType
  · simpa [after, replaceRuntime, clearFailure] using state.installed
  · simp [after, replaceRuntime, clearFailure]
  · simpa only [resultLane] using post.value
  · simpa only [resultLane] using invoked

private theorem emptyFrameStack (locals : Wasm.Locals) (stack : locals.values = []) :
    { locals with values := [] } = locals := by
  cases locals
  cases stack
  rfl

private theorem wpDirectReadyLet {module : Wasm.Module} {hostEnv : Wasm.HostEnv Host}
    {rest reads : Wasm.Program} {post : Wasm.Assertion Host} {initial after : Wasm.Store Host}
    {locals updated : Wasm.Locals} {index dest : Nat} {args : List Wasm.Value} {result : Wasm.Value}
    (ready : ConstructorArgsReady locals reads args)
    (empty : locals.values = []) (stillEmpty : updated.values = [])
    (called : Wasm.TerminatesWith hostEnv module index initial args.reverse (ExactReturnPost after result []))
    (stored : locals.set? dest result = some updated)
    (next : Wasm.wp module rest post after updated hostEnv) :
    Wasm.wp module (reads ++ .call index :: .localSet dest :: rest) post initial locals hostEnv := by
  rw [← emptyFrameStack locals empty]
  apply ready.wp
  simp only [List.append_nil]
  have invoked := wp_directCall_let (tail := []) (physicalArgs := args) (locals := locals)
    (Q := post) (rest := rest) (physicalResult := result)
    (show Wasm.TerminatesWith hostEnv module index initial (args.reverse ++ [])
      (ExactReturnPost after result []) by simpa only [List.append_nil] using called)
    stored (emptyFrameStack updated stillEmpty ▸ next)
  simpa only [List.append_nil] using invoked

open FirBlueprint.Targets.CoreFragment (literalHostStep constructorHostStep objectProjectionHostStep)
open private FirBlueprint.Targets.CoreFragment.relatedWord from FirBlueprint.Targets.CoreFragmentPreservation

/-- The exact frontier reservation of a successful path through a core body.
The call rule charges the callee and the continuation separately, so the
finite derivation can contain any number of recursive calls. -/
inductive ArrayExecutionBudget (program : Fir.LeanIR.ImpureProgram) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Prop where
  | ret {id : FVarId} (found : lookup env id = some value) :
      ArrayExecutionBudget program runtime env (.return id) runtime value 0
  | literal (source : decl.value = .lit (.nat n))
      (next : ArrayExecutionBudget program (literal runtime (.nat n)).1
        (bind env decl.fvarId (literal runtime (.nat n)).2) tail final result bytes) :
      ArrayExecutionBudget program runtime env (.let decl tail) final result
        (naturalAllocationBytes n + bytes)
  | ctor (source : decl.value = .ctor info args)
      (operands : evalArgs env args = .ok fields)
      (allocated : allocCtor runtime info fields = .ok (middle, value))
      (next : ArrayExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      ArrayExecutionBudget program runtime env (.let decl tail) final result
        (constructorAllocationBytes info + bytes)
  | proj {id : FVarId} (source : decl.value = .oproj index id)
      (found : lookup env id = some object)
      (projected : getObjectField runtime object index = .ok value)
      (next : ArrayExecutionBudget program runtime (bind env decl.fvarId value)
        tail final result bytes) :
      ArrayExecutionBudget program runtime env (.let decl tail) final result bytes
  | caseOf (selected : SourceCaseResult runtime env cases arm)
      (next : ArrayExecutionBudget program runtime env arm final value bytes) :
      ArrayExecutionBudget program runtime env (.cases cases) final value bytes
  | call {target : LCNF.Decl .impure} (source : decl.value = .fap name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? name = some target)
      (code : target.value = .code body)
      (nonempty : 0 < target.params.size)
      (bound : bindParams target.params values = .ok calleeEnv)
      (callee : ArrayExecutionBudget program runtime calleeEnv body middle value calleeBytes)
      (next : ArrayExecutionBudget program middle (bind env decl.fvarId value)
        tail final result bytes) :
      ArrayExecutionBudget program runtime env (.let decl tail) final result (calleeBytes + bytes)
  | external {target : LCNF.Decl .impure}
      (source : decl.value = .fap name args) (operands : evalArgs env args = .ok values)
      (found : program.findDecl? name = some target) (external : target.value = .extern metadata)
      (positive : 0 < target.params.size) (bound : bindParams target.params values = .ok calleeEnv)
      (step : ArrayExternalBudget runtime name values response charge)
      (next : ArrayExecutionBudget program
        (semanticExternalRuntimeAfter ((arrayOperation name target).request values) runtime response)
        (bind env decl.fvarId response.value) tail final result bytes) :
      ArrayExecutionBudget program runtime env (.let decl tail) final result (charge + bytes)

open private FirBlueprint.Targets.CoreFragment.codeState FirBlueprint.Targets.CoreFragment.yieldState
  FirBlueprint.Targets.CoreFragment.invokeSaturated FirBlueprint.Targets.CoreFragment.sourceStaged
  FirBlueprint.Targets.CoreFragment.sourceLetStep FirBlueprint.Targets.CoreFragment.sourceCallSteps
  from FirBlueprint.Targets.CoreFragmentExecution

private abbrev codeState := FirBlueprint.Targets.CoreFragment.codeState
private abbrev yieldState := FirBlueprint.Targets.CoreFragment.yieldState

private theorem sourceExternalSteps {runtime final : RuntimeState}
    {env calleeEnv finalEnv : Env} {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    {target : LCNF.Decl .impure} {args : Array (LCNF.Arg .impure)} {values : Array Value}
    {name : Name} {steps charge : Nat} {metadata : ExternAttrData}
    {response : ExternalResponse} {result : Value}
    (source : decl.value = .fap name args)
    (operands : evalArgs env args = .ok values)
    (found : program.findDecl? name = some target) (external : target.value = .extern metadata)
    (positive : 0 < target.params.size) (bound : bindParams target.params values = .ok calleeEnv)
    (primitive : ArrayExternalBudget runtime name values response charge) (within : charge < UInt32.size)
    (next : ExecSteps validationExternals steps
      (codeState program (semanticExternalRuntimeAfter ((arrayOperation name target).request values) runtime response)
        (bind env decl.fvarId response.value) tail)
      (yieldState program final finalEnv result)) :
    ∃ count, ExecSteps validationExternals count (codeState program runtime env (.let decl tail))
      (yieldState program final finalEnv result) := by
  let staged := { pushBindFrame (codeState program runtime env (.let decl tail)) decl tail with
    control := .invokeName name values }
  let waiting := { staged with env := calleeEnv, joins := [] }
  let request := (arrayOperation name target).request values
  have enter := FirBlueprint.Targets.CoreFragment.invokeSaturated (state := staged) rfl found positive bound
  rw [external] at enter
  have classified : coreStep staged = .external request waiting := enter
  have called : validationExternals.call request waiting.runtime = .ok response :=
    primitive.sourceCall _ _ within
  have invoked : executeStep validationExternals staged = .next (resumeExternal request waiting response) := by
    simp only [executeStep, classified, called]
  exact ⟨steps + 1 + 1 + 1, .step (FirBlueprint.Targets.CoreFragment.sourceStaged source operands)
    (.step invoked (.step rfl next))⟩

private theorem ArrayExecutionBudget.yields {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (execution : ArrayExecutionBudget program runtime env code final value bytes)
    (within : bytes < UInt32.size) :
    ∃ steps finalEnv, ExecSteps validationExternals steps (codeState program runtime env code)
      (yieldState program final finalEnv value) := by
  induction execution with
  | ret found =>
    rename_i currentEnv _ _ _
    exact ⟨1, currentEnv, .step
      (by simp [executeStep, coreStep, codeState, yieldState, FirBlueprint.Targets.CoreFragment.codeState, FirBlueprint.Targets.CoreFragment.yieldState, lookupValue, found]) (.refl _)⟩
  | literal source _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih (by omega)
    exact ⟨steps + 1, finalEnv, .step (FirBlueprint.Targets.CoreFragment.sourceLetStep (by
      simp [evalLetValue, codeState, FirBlueprint.Targets.CoreFragment.codeState, source, pure, Except.pure])) continued⟩
  | ctor source operands allocated _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih (by omega)
    exact ⟨steps + 1, finalEnv, .step (FirBlueprint.Targets.CoreFragment.sourceLetStep (by
      simp [evalLetValue, codeState, FirBlueprint.Targets.CoreFragment.codeState, source, operands, allocated,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | proj source found projected _ ih =>
    obtain ⟨steps, finalEnv, continued⟩ := ih (by omega)
    exact ⟨steps + 1, finalEnv, .step (FirBlueprint.Targets.CoreFragment.sourceLetStep (by
      simp [evalLetValue, codeState, FirBlueprint.Targets.CoreFragment.codeState, source, lookupValue, found, projected,
        Bind.bind, Except.bind, pure, Except.pure])) continued⟩
  | caseOf selected _ ih =>
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    obtain ⟨steps, finalEnv, continued⟩ := ih (by omega)
    exact ⟨steps + 1, finalEnv, .step
      (by simp [executeStep, coreStep, codeState, FirBlueprint.Targets.CoreFragment.codeState, lookedUp, tagged, chosen]) continued⟩
  | call source operands found code nonempty bound _ _ callIH nextIH =>
    obtain ⟨_, _, calleeSteps⟩ := callIH (by omega)
    obtain ⟨_, finalEnv, nextSteps⟩ := nextIH (by omega)
    exact ⟨_, finalEnv, FirBlueprint.Targets.CoreFragment.sourceCallSteps source operands found code nonempty bound calleeSteps nextSteps⟩
  | external source operands found external positive bound primitive _ ih =>
    obtain ⟨_, finalEnv, continued⟩ := ih (by omega)
    obtain ⟨steps, executed⟩ := sourceExternalSteps source operands found external positive bound primitive
      (by omega) continued
    exact ⟨steps, finalEnv, executed⟩

/-- The allocation derivation follows the real interpreter to its complete
successful observation, including the trace of array calls. -/
theorem ArrayExecutionBudget.evaluates {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (execution : ArrayExecutionBudget program runtime env code final value bytes)
    (within : bytes < UInt32.size) :
    ExecEvaluates validationExternals (codeState program runtime env code)
      (ReturnedObservation final value) := by
  obtain ⟨steps, finalEnv, stepped⟩ := execution.yields within
  exact ⟨steps, yieldState program final finalEnv value, stepped, rfl⟩

/-- A saturated invocation of a code declaration executes the charged body. -/
theorem ArrayExecutionBudget.entryEvaluates {name : Name} {decl : LCNF.Decl .impure}
    {args : Array Value} {runtime final : RuntimeState} {env : Env}
    {code : LCNF.Code .impure} {value : Value} {bytes : Nat}
    (found : program.findDecl? name = some decl)
    (body : decl.value = .code code) (positive : 0 < decl.params.size)
    (bound : bindParams decl.params args = .ok env)
    (execution : ArrayExecutionBudget program runtime env code final value bytes)
    (within : bytes < UInt32.size) :
    ExecEvaluates validationExternals (initialState program name args runtime)
      (ReturnedObservation final value) := by
  apply NatFragment.prependStep _ (execution.evaluates within)
  rw [executeStep, FirBlueprint.Targets.CoreFragment.invokeSaturated (state := initialState program name args runtime) rfl found positive bound, body]
  rfl

set_option maxHeartbeats 800000 in
private theorem preserveArrayBody {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {symbolic : Fir.Wasm.Module} {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (source : ArrayProgram program entry) (canonical : CanonicalArrayProgram program)
    (profile : ArrayModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic)
    (adaptedModule : FirTalos.adapt symbolic = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts symbolic = .ok hosts)
    {runtime final : RuntimeState} {env : Env} {code : LCNF.Code .impure} {value : Value}
    {bytes : Nat} (execution : ArrayExecutionBudget program runtime env code final value bytes) :
    ∀ {fn : Function} {scope : Scope} {labels : LabelContext} {tape : List Instruction}
      {body suffix : Wasm.Program} {initial : Wasm.Store Host} {locals : Wasm.Locals}
      {witness : RefinementWitness} {reserve : Nat},
      ArrayPrepared program fn scope code →
      compileCode { program, localKinds := functionBindings fn } code = .ok tape →
      instructions symbolic fn labels tape = .ok body →
      ArrayFrame fn runtime initial witness (bytes + reserve) env locals →
      ArrayRun target.wasmModule hosts (body ++ suffix) initial locals witness final value reserve := by
  have satisfies := FirBlueprint.Targets.CoreFragment.resolvedContracts adaptedModule resolved
  have aligned : ConcreteRuntimeCallsAligned symbolic target hosts :=
    concreteRuntimeCallsAligned_ofPipeline adaptedModule resolved
  induction execution with
  | @ret env value runtime id found =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨slot, word, indexed, loaded, repr⟩ := frame.related found
    have inScope : id.name ∈ scope.vars := by cases prepared.valid; assumption
    obtain ⟨kind, read⟩ := prepared.covers id (List.mem_append_left _ inScope)
    have expression := Except.ok.inj (compiled.symm.trans (compileCoreReturn read.1))
    subst tape
    have get : FirTalos.instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
      instruction_localGet indexed
    have numeric : [.localGet slot, Wasm.Instruction.ret] = body := by
      simpa [instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] using adapted
    subst body
    refine ⟨initial, word, witness, .refl _, ?_, repr, ?_⟩
    · simpa using frame.state
    · simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, loaded]
      rw [Wasm.wp_ret_cons]
      simp [frame.empty, ExactReturnControlPost]
  | @literal decl n runtime env tail final sourceValue stepBytes valueEq next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    have head := compileCoreLiteral (context := { program, localKinds := functionBindings fn })
      prepared.letParts.2.1 valueEq
    obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      objectLetNumeric (rows := []) prepared source (args := []) rfl (by simp) head compiled adapted
    cases reads
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨after, word, nextWitness, invoked, post, represented, extension, installed, clear, budget⟩ :=
      literalHostStep (n := n) frame.state.related frame.state.budget (by omega)
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
    simp only [List.map_nil, List.nil_append, List.cons_append]
    apply arrayHostLet (slots := []) (words := []) (step := (naturalLiteralFn _).invoke)
      satisfies frame storedAt extension
      ⟨post, FirBlueprint.Targets.CoreFragment.AllObjectFields.literal frame.state.objects _, installed.trans frame.state.installed, clear, budget⟩
      (FirBlueprint.Targets.CoreFragment.relatedWord represented) imported contract parameters results .nil invoked
    intro updated nextFrame
    exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame
  | ctor valueEq operands allocated next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨rows, argRows, objects, layout, head⟩ := arrayConstructorRows prepared valueEq
    obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      objectLetNumeric prepared source argRows objects head compiled adapted
    obtain ⟨words, loaded, reprs⟩ := FirBlueprint.Targets.CoreFragment.CoreReads.evaluate reads frame.related operands
    let fieldKinds := (rows.map Prod.snd).toArray
    have fieldSize : fieldKinds.size = words.length := by
      have argsSize := congrArg List.length argRows
      have len := reprs.length_eq
      have readsSize : slots.length = rows.length := by
        rw [argRows] at reads
        have eq : ∀ {as ss}, CoreReads fn as ss → ss.length = as.length := by
          intro as ss linked
          induction linked <;> simp_all
        simpa using eq reads
      have loadedSize := loaded.length_eq
      simp only [List.length_map] at loadedSize
      simpa [fieldKinds, readsSize] using loadedSize
    have fieldsSize := reprs.length_eq
    simp only [Array.length_toList] at fieldsSize
    have argsSize : _ = _ := congrArg List.length argRows
    simp only [Array.length_toList, List.length_map] at argsSize
    have fieldCount := fieldSize.trans fieldsSize
    have constructorLayout : ObjectConstructor _ _ :=
      ⟨layout.1, layout.2.1.trans (argsSize.trans (by simpa [fieldKinds] using fieldCount)),
        layout.2.2⟩
    obtain ⟨after, word, nextWitness, middle, boundValue, sourceStep, invoked, post, represented,
      extension, installed, clear, budget⟩ :=
      constructorHostStep frame.state.related constructorLayout fieldCount reprs frame.state.budget (by omega)
    rw [allocated] at sourceStep
    cases sourceStep
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    simp only [List.append_assoc, List.cons_append]
    apply arrayHostLet (step := (allocCtorFn _ fieldKinds .tobject).invoke)
      satisfies frame storedAt extension
      ⟨post, FirBlueprint.Targets.CoreFragment.AllObjectFields.constructor frame.state.objects (fun value mem =>
        FirBlueprint.Targets.CoreFragment.ObjectWords.objects reprs value (Array.mem_toList_iff.mpr mem)) allocated,
        installed.trans frame.state.installed, clear, budget⟩
      (FirBlueprint.Targets.CoreFragment.relatedWord represented) imported contract
      (parameters.trans fieldSize) results loaded invoked
    intro updated nextFrame
    exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame
  | proj valueEq found projected next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨valid, typed, tailReady⟩ := prepared.letParts
    rw [valueEq] at valid
    cases valid with
    | proj _ occurs _ =>
      obtain ⟨kind, read⟩ := prepared.covers _ (List.mem_append_left _ occurs)
      have head := compileCoreProj (context := { program, localKinds := functionBindings fn }) typed valueEq read.1
      obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
        objectLetNumeric (rows := [(_, kind)]) prepared source rfl
          (by simpa using read) head compiled adapted
      cases reads with
      | cons indexed tail =>
        cases tail
        obtain ⟨word, loaded, related⟩ := FirBlueprint.Targets.CoreFragment.CoreLocals.read frame.related found indexed
        obtain ⟨ref, rfl⟩ := FirBlueprint.Targets.CoreFragment.AllObjectFields.projection frame.state.objects projected
        obtain ⟨result, invoked, represented⟩ := objectProjectionHostStep frame.state.related related projected
        rw [FirBlueprint.Targets.CoreFragment.clearFailure_eq frame.state.clear] at invoked
        obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        apply arrayHostLet (slots := [_]) (words := [word]) (step := (objectProjFn _).invoke)
          satisfies frame storedAt (.refl _) frame.state represented imported contract parameters results
          (.cons loaded .nil) invoked
        intro updated nextFrame
        exact ih tailReady compiledTail adaptedTail nextFrame
  | @caseOf runtime env cases arm final value bytes selected next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    have found : lookup env cases.discr = some discr := by
      unfold lookupValue at lookedUp
      split at lookedUp <;> simp_all
    obtain ⟨armReady, path⟩ := arrayCaseNumeric prepared source chosen compiled adapted
    exact arrayCaseRun path aligned satisfies frame found tagged
      (fun _ compiled adapted => ih armReady compiled adapted frame)
  | call valueEq operands found code _ bound _ _ calleeIH nextIH =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨argumentCode, kinds, index, dest, tailTape, tailBody, reads, params, called, storedAt,
      compiledTail, adaptedTail, rfl⟩ :=
      namedLetNumeric prepared source valueEq found compiled adapted
    obtain ⟨lanes, ready, represented⟩ := reads.evaluate frame.related operands
    have parameterKinds := FirBlueprint.Targets.CoreFragment.parameterKinds
      (codeParameterABI source canonical (FirBlueprint.Targets.CoreFragment.targetMember found) code)
    rw [params] at parameterKinds
    have allObjects := congrArg Array.toList (Option.some.inj parameterKinds)
    simp only [List.toList_toArray, Array.toList_replicate] at allObjects
    rw [allObjects] at represented
    obtain ⟨words, rfl, objectWords⟩ := represented.objects.words
    simp only [List.map_map, Function.comp_def] at ready
    obtain ⟨calleeFn, wasm, targetIndex, layout⟩ :=
      arrayDeclarationLayout source canonical profile lowered adaptedModule found code
    have same := Option.some.inj (called.symm.trans layout.called)
    subst targetIndex
    obtain ⟨calleeBody, adaptedCallee, bodyEq⟩ := layout.adapted
    have calleeFrame := arrayEntryFrame layout frame.state bound objectWords
    rw [Nat.add_assoc] at calleeFrame
    obtain ⟨after, word, nextWitness, extension, state, result, ran⟩ :=
      calleeIH (suffix := FirTalos.functionTerminal symbolic calleeFn)
        (layout.prepared source canonical found code) layout.compiled adaptedCallee calleeFrame
    have wordCount := objectWords.length_eq.trans (Array.length_toList.trans
      (FirBlueprint.Targets.CoreFragment.bindParams_arity bound).symm)
    have returned := arrayFunctionReturns layout (initial := initial) (args := words.map physical)
      (by simpa using wordCount) (bodyEq.symm ▸ ran)
    obtain ⟨updated, stored, nextFrame⟩ := frame.write storedAt extension state result
    obtain ⟨lastStore, finalWord, lastWitness, growth, lastState, lastValue, continued⟩ :=
      nextIH prepared.letParts.2.2 compiledTail adaptedTail nextFrame
    refine ⟨lastStore, finalWord, lastWitness, extension.trans growth, lastState, lastValue, ?_⟩
    simpa only [List.append_assoc, List.cons_append] using
      wpDirectReadyLet ready frame.empty nextFrame.empty returned stored continued
  | external valueEq operands found external _ _ step next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame
    obtain ⟨argumentCode, kinds, index, dest, tailTape, tailBody, reads, params, called, storedAt,
      compiledTail, adaptedTail, rfl⟩ :=
      namedLetNumeric prepared source valueEq found compiled adapted
    obtain ⟨lanes, ready, represented⟩ := reads.evaluate frame.related operands
    have kindEq : (arrayImport _).signature.params = kinds.toArray :=
      Option.some.inj ((externalParameterKinds
        (canonical _ (FirBlueprint.Targets.CoreFragment.targetMember found)) external).symm.trans params)
    obtain ⟨shape, natKinds⟩ := externShape source canonical found external
    rw [kindEq, List.toList_toArray] at shape
    have args := TypedArguments.array _ _ (shape ▸ represented)
    obtain ⟨middleStore, word, newWitness, extension, state, result, invoked⟩ :=
      arrayProviderStep step frame.state represented args kindEq natKinds (by omega)
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at state
    obtain ⟨updated, stored, nextFrame⟩ := frame.write storedAt extension state result
    obtain ⟨lastStore, lastWord, lastWitness, growth, lastState, lastValue, continued⟩ :=
      ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame
    obtain ⟨imp, imported, contract, paramCount, resultCount⟩ :=
      arrayExternalImport source profile adaptedModule resolved called found external
    have count : imp.params.length = (lanes.map physicalOfLane).length := by
      rw [paramCount, kindEq, List.length_map, List.size_toArray, represented.lengths.1, represented.lengths.2]
    refine ⟨lastStore, lastWord, lastWitness, extension.trans growth, lastState, lastValue, ?_⟩
    rw [← emptyFrameStack locals frame.empty]
    have readyStep := wp_external_ready_let _ .tobject [] ready imported satisfies
      (List.getElem?_eq_some_iff.mp imported).choose contract count resultCount invoked stored
      (emptyFrameStack updated nextFrame.empty ▸ continued)
    simpa only [List.append_assoc, List.cons_append] using readyStep

/-- Successful entry preservation for inputs with object-valued constructor
fields. A related host starts with a clear failure channel and enough
address space for the source derivation's exact allocation charge. -/
def PreservesWellFormedArrayExecution (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (target : FirTalos.AdaptedModule) (hosts : FirTalos.Concrete.ResolvedHosts) : Prop :=
  ∀ {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {args : Array Value} {argWords : List Word32} {bytes : Nat} {value : Value}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {env : Env},
    ConcreteRuntimeRel initial.host.runtime witness runtime →
    AllObjectFields runtime →
    initial.host.externals = arrayExternalProvider →
    initial.host.failure? = none →
    List.Forall₂ (fun word arg => ValueRel witness .tobject (.word32 word) arg)
      argWords args.toList →
    initial.host.runtime.heap.AddressSpaceBudget bytes →
    program.findDecl? entryName = some decl →
    decl.value = .code code →
    bindParams decl.params args = .ok env →
    ArrayExecutionBudget program runtime env code final value bytes →
    ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
      (argWords.map (fun word => physicalOfLane (.word32 word))).reverse
      (RefinedReturnPost final value .tobject [])

/-- The production array fragment pipeline preserves every charged, successful
execution from related object inputs and an object-field heap. -/
theorem arrayFragmentUniversalPreservation
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (source : ArrayProgram program entryName) (canonical : CanonicalArrayProgram program) :
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      PreservesWellFormedArrayExecution program entryName target hosts := by
  obtain ⟨symbolic, lowered, profile⟩ := arrayFragmentLowering source canonical
  obtain ⟨target, adapted⟩ := arrayFragmentAdapted source canonical profile
  obtain ⟨hosts, resolved⟩ := arrayFragmentResolved source canonical profile
  refine ⟨symbolic, target, hosts, lowered, arrayFragmentValidated source canonical profile, adapted, resolved, ?_⟩
  intro runtime final initial witness args words bytes value decl code env related objects installed clear
    operands budget found codeEq bound execution
  obtain ⟨fn, wasm, index, layout⟩ :=
    arrayDeclarationLayout source canonical profile lowered adapted found codeEq
  obtain ⟨body, numeric, wasmBody⟩ := layout.adapted
  have initialState : ArrayState runtime initial witness bytes := ⟨related, objects, installed, clear, budget⟩
  have frame := arrayEntryFrame layout initialState bound operands
  obtain ⟨after, word, nextWitness, _, state, result, ran⟩ :=
    preserveArrayBody source canonical profile lowered adapted resolved execution
      (reserve := 0) (suffix := FirTalos.functionTerminal symbolic fn)
      (layout.prepared source canonical found codeEq) layout.compiled numeric (by simpa using frame)
  have size := operands.length_eq.trans (Array.length_toList.trans
    (FirBlueprint.Targets.CoreFragment.bindParams_arity bound).symm)
  obtain ⟨fuelBound, terminates⟩ := arrayFunctionReturns layout (initial := initial)
    (args := words.map physical) (by simpa using size) (wasmBody.symm ▸ ran)
  refine ⟨index, layout.exported, fuelBound, ?_⟩
  intro fuel enough
  obtain ⟨values, store, ran, rfl, rfl⟩ := terminates fuel enough
  exact ⟨_, _, ran, nextWitness, physical word, state.related, state.clear,
    physicalOfLane_related result, rfl⟩

namespace Examples

private abbrev obj := LCNF.ImpureType.tobject

private def param (name : Name) (type := obj) : LCNF.Param .impure :=
  { fvarId := ⟨name⟩, binderName := name, type, borrow := false }

private def letValue (name : Name) (value : LCNF.LetValue .impure)
    (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  .let { fvarId := ⟨name⟩, binderName := name, type := obj, value } tail

private def arrayDecl (name : Name) (args : List Name) : LCNF.Decl .impure :=
  { name, type := obj, inlineAttr? := none, params := (param `typeArg LCNF.ImpureType.erased ::
      args.map (fun id => param id)).toArray, levelParams := [],
    value := .extern { entries := [] } }

private def emptyDecl := arrayDecl ``Array.emptyWithCapacity [`capacity]
private def pushDecl := arrayDecl ``Array.push [`array, `element]
private def sizeDecl := arrayDecl ``Array.size [`array]
private def getDecl := arrayDecl ``Array.get!Internal [`fallback, `array, `index]

private def buildPrefix (tail : LCNF.Code .impure) : LCNF.Code .impure :=
  letValue `capacity (.lit (.nat 4)) <|
  letValue `array0 (.fap ``Array.emptyWithCapacity #[.erased, .fvar ⟨`capacity⟩]) <|
  letValue `array1 (.fap ``Array.push #[.erased, .fvar ⟨`array0⟩, .fvar ⟨`a⟩]) tail

def buildPushTwoSizeEntry : Name := .num .anonymous 1

private def buildPushTwoSizeCode : LCNF.Code .impure :=
  buildPrefix <|
  letValue `array2 (.fap ``Array.push #[.erased, .fvar ⟨`array1⟩, .fvar ⟨`b⟩]) <|
  letValue `size (.fap ``Array.size #[.erased, .fvar ⟨`array2⟩]) <|
  .return ⟨`size⟩

private def buildPushTwoSizeDecl : LCNF.Decl .impure :=
  { name := buildPushTwoSizeEntry, type := obj, inlineAttr? := none, levelParams := [], params := #[param `a, param `b],
    value := .code buildPushTwoSizeCode }

def buildPushTwoSizeProgram : ImpureProgram :=
  ⟨#[buildPushTwoSizeDecl, emptyDecl, pushDecl, sizeDecl]⟩

def pushAndReadBackEntry : Name := .num .anonymous 2

private def pushAndReadBackCode : LCNF.Code .impure :=
  buildPrefix <|
  letValue `zero (.lit (.nat 0)) <|
  letValue `read (.fap ``Array.get!Internal #[.erased, .fvar ⟨`zero⟩, .fvar ⟨`array1⟩, .fvar ⟨`zero⟩]) <|
  .return ⟨`read⟩

private def pushAndReadBackDecl : LCNF.Decl .impure :=
  { name := pushAndReadBackEntry, type := obj, inlineAttr? := none, levelParams := [], params := #[param `a],
    value := .code pushAndReadBackCode }

def pushAndReadBackProgram : ImpureProgram :=
  ⟨#[pushAndReadBackDecl, emptyDecl, pushDecl, getDecl]⟩

private def emptyAt (runtime : RuntimeState) : RuntimeState :=
  semanticExternalRuntimeAfter ((arrayOperation ``Array.emptyWithCapacity emptyDecl).request
    #[.erased, .object (.tagged 4)]) runtime (semanticEmptyArrayResponse runtime 4)

private def pushedAt (original before : RuntimeState) (items : Array Value) (item : Value) : RuntimeState :=
  { before with
    heap := (original.nextLocation, semanticArrayCell (items.push item) 4) :: original.heap }

private def pushAt (original before : RuntimeState) (items : Array Value) (item : Value) : RuntimeState :=
  let ref : Value := .object (.heap original.nextLocation)
  semanticExternalRuntimeAfter ((arrayOperation ``Array.push pushDecl).request #[.erased, ref, item])
    before (arrayExternalResponse (pushedAt original before items item) ref)

private theorem readyArray (original before : RuntimeState) (elements : Array Value)
    (heap : before.heap = (original.nextLocation, semanticArrayCell elements 4) :: original.heap)
    (fits : elements.size ≤ 4) :
    LiveArray before original.nextLocation (semanticArrayCell elements 4) elements 4 :=
  ⟨by simp [heap, findCell?], rfl, rfl, fits⟩

private theorem updateArray (original before : RuntimeState) (items : Array Value) (item : Value)
    (heap : before.heap = (original.nextLocation, semanticArrayCell items 4) :: original.heap) :
    setCell before original.nextLocation
      { semanticArrayCell items 4 with object := .array (items.push item) 4 } =
        .ok (pushedAt original before items item) := by
  simp [setCell, heap, replaceCell, semanticArrayCell, pushedAt]

private theorem buildTwoBudget (runtime : RuntimeState) (a b : Value) :
    ∃ final, ArrayExecutionBudget buildPushTwoSizeProgram runtime [(⟨`b⟩, b), (⟨`a⟩, a)]
      buildPushTwoSizeCode final (.object (.tagged 2)) (residentArrayAllocationBytes 4) := by
  let before := emptyAt runtime
  let once := pushAt runtime before #[] a
  let twice := pushAt runtime once #[a] b
  let ref : Value := .object (.heap runtime.nextLocation)
  let final := semanticExternalRuntimeAfter ((arrayOperation ``Array.size sizeDecl).request #[.erased, ref])
    twice (semanticNaturalExternalResponse twice 2)
  refine ⟨final, ?_⟩
  have allocate : ArrayExternalBudget runtime ``Array.emptyWithCapacity #[.erased, .object (.tagged 4)]
      (semanticEmptyArrayResponse runtime 4) (residentArrayAllocationBytes 4) := .empty (.tagged 4)
  have first := ArrayExternalBudget.push (item := a) (readyArray runtime before #[] rfl (by decide)) rfl rfl
    (by simp) (updateArray runtime before #[] a rfl)
  have second := ArrayExternalBudget.push (item := b) (readyArray runtime once #[a] rfl (by simp)) rfl rfl
    (by simp) (updateArray runtime once #[a] b rfl)
  have size := ArrayExternalBudget.size (readyArray runtime twice #[a, b] rfl (by simp))
  refine .literal (n := 4) (bytes := residentArrayAllocationBytes 4) rfl ?_
  refine .external (target := emptyDecl) (bytes := 0) rfl
    (by simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, literal, maxTaggedPayload,
      Fir.LeanIR.Impure.bind, lookup, Bind.bind, Except.bind, pure, Except.pure,
      semanticEmptyArrayResponse, arrayExternalResponse, ref]) rfl rfl (by decide) rfl allocate ?_
  refine .external (target := pushDecl) (bytes := 0) rfl
    (by simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, literal, maxTaggedPayload,
      Fir.LeanIR.Impure.bind, lookup, Bind.bind, Except.bind, pure, Except.pure,
      semanticEmptyArrayResponse, arrayExternalResponse, ref]) rfl rfl (by decide) rfl first ?_
  refine .external (target := pushDecl) (bytes := 0) rfl
    (by simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, literal, maxTaggedPayload,
      Fir.LeanIR.Impure.bind, lookup, Bind.bind, Except.bind, pure, Except.pure,
      semanticEmptyArrayResponse, arrayExternalResponse, ref]) rfl rfl (by decide) rfl second ?_
  exact .external (target := sizeDecl) (bytes := 0) rfl
    (by simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, literal, maxTaggedPayload,
      Fir.LeanIR.Impure.bind, lookup, Bind.bind, Except.bind, pure, Except.pure,
      semanticEmptyArrayResponse, arrayExternalResponse, ref]) rfl rfl (by decide) rfl size (.ret rfl)

private theorem readBackBudget (runtime : RuntimeState) (a : UInt64) :
    ∃ final, ArrayExecutionBudget pushAndReadBackProgram runtime [(⟨`a⟩, .object (.tagged a))]
      pushAndReadBackCode final (.object (.tagged a)) (residentArrayAllocationBytes 4) := by
  let item : Value := .object (.tagged a)
  let zero : Value := .object (.tagged 0)
  let before := emptyAt runtime
  let once := pushAt runtime before #[] item
  let ref : Value := .object (.heap runtime.nextLocation)
  let final := semanticExternalRuntimeAfter ((arrayOperation ``Array.get!Internal getDecl).request
    #[.erased, zero, ref, zero]) once (arrayExternalResponse once item)
  refine ⟨final, ?_⟩
  have allocate : ArrayExternalBudget runtime ``Array.emptyWithCapacity #[.erased, .object (.tagged 4)]
      (semanticEmptyArrayResponse runtime 4) (residentArrayAllocationBytes 4) := .empty (.tagged 4)
  have first := ArrayExternalBudget.push (item := item) (readyArray runtime before #[] rfl (by decide)) rfl rfl
    (by simp) (updateArray runtime before #[] item rfl)
  have retain : RetainFits once item := by
    intro location impossible
    change Value.object (.tagged a) = .object (.heap location) at impossible
    cases impossible
  have read : ArrayExternalBudget once ``Array.get!Internal #[.erased, zero, ref, zero]
      (arrayExternalResponse once item) 0 :=
    .get (readyArray runtime once #[item] rfl (by simp)) (.tagged 0) retain rfl
  refine .literal (n := 4) (bytes := residentArrayAllocationBytes 4) rfl ?_
  refine .external (target := emptyDecl) (bytes := 0) rfl
    (by simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, literal, maxTaggedPayload,
      Fir.LeanIR.Impure.bind, lookup, Bind.bind, Except.bind, pure, Except.pure,
      semanticEmptyArrayResponse, arrayExternalResponse, item, ref, zero]) rfl rfl (by decide) rfl allocate ?_
  refine .external (target := pushDecl) (bytes := 0) rfl
    (by simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, literal, maxTaggedPayload,
      Fir.LeanIR.Impure.bind, lookup, Bind.bind, Except.bind, pure, Except.pure,
      semanticEmptyArrayResponse, arrayExternalResponse, item, ref, zero]) rfl rfl (by decide) rfl first ?_
  refine .literal (n := 0) (bytes := 0) rfl ?_
  exact .external (target := getDecl) (bytes := 0) rfl
    (by simp [evalArgs, Array.mapM_eq_mapM_toList, evalArg, literal, maxTaggedPayload,
      Fir.LeanIR.Impure.bind, lookup, Bind.bind, Except.bind, pure, Except.pure,
      semanticEmptyArrayResponse, arrayExternalResponse, item, ref, zero]) rfl rfl (by decide) rfl read (.ret rfl)

/-- For every pair of represented natural inputs, allocate with capacity four,
push both values, and return the natural number two through the concrete export. -/
theorem buildPushTwoSizePreservation :
    ∃ symbolic target hosts,
      lowerSupported buildPushTwoSizeProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ (a b : Nat) {aValue bValue : Value} {runtime : RuntimeState} {initial : Wasm.Store Host}
        {witness : RefinementWitness} {aWord bWord : Word32},
      NatArgument runtime aValue a → NatArgument runtime bValue b →
      ConcreteRuntimeRel initial.host.runtime witness runtime → AllObjectFields runtime →
      initial.host.externals = arrayExternalProvider → initial.host.failure? = none →
      ValueRel witness .tobject (.word32 aWord) aValue →
      ValueRel witness .tobject (.word32 bWord) bValue →
      initial.host.runtime.heap.AddressSpaceBudget (residentArrayAllocationBytes 4) →
      ∃ final, ConcreteExportTerminatesWith hosts.env target.wasmModule buildPushTwoSizeEntry.toString
        initial [physical bWord, physical aWord] (RefinedReturnPost final (.object (.tagged 2)) .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserved⟩ :=
    arrayFragmentUniversalPreservation
      (program := buildPushTwoSizeProgram) (entryName := buildPushTwoSizeEntry) (by decide +kernel) (by decide +kernel)
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro a b aValue bValue runtime initial witness aWord bWord _ _ related fields installed clear left right budget
  obtain ⟨final, execution⟩ := buildTwoBudget runtime aValue bValue
  exact ⟨final, preserved related fields installed clear (.cons left (.cons right .nil))
    budget rfl rfl rfl execution⟩

/-- An in-bounds get!Internal reads the previously pushed tagged Nat, using
the same erased slot and retain behavior as the validation interpreter. -/
theorem pushAndReadBackPreservation :
    ∃ symbolic target hosts,
      lowerSupported pushAndReadBackProgram = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ FirTalos.Concrete.resolveHosts symbolic = .ok hosts ∧
      ∀ (a : UInt64) {runtime : RuntimeState} {initial : Wasm.Store Host}
        {witness : RefinementWitness} {word : Word32},
      ConcreteRuntimeRel initial.host.runtime witness runtime → AllObjectFields runtime →
      initial.host.externals = arrayExternalProvider → initial.host.failure? = none →
      ValueRel witness .tobject (.word32 word) (.object (.tagged a)) →
      initial.host.runtime.heap.AddressSpaceBudget (residentArrayAllocationBytes 4) →
      ∃ final, ConcreteExportTerminatesWith hosts.env target.wasmModule pushAndReadBackEntry.toString
        initial [physical word] (RefinedReturnPost final (.object (.tagged a)) .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserved⟩ :=
    arrayFragmentUniversalPreservation
      (program := pushAndReadBackProgram) (entryName := pushAndReadBackEntry) (by decide +kernel) (by decide +kernel)
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro a runtime initial witness word related fields installed clear operand budget
  obtain ⟨final, execution⟩ := readBackBudget runtime a
  exact ⟨final, preserved related fields installed clear (.cons operand .nil)
    budget rfl rfl rfl execution⟩

end Examples

end FirBlueprint.Targets.ArrayFragment
