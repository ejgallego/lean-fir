import FirBlueprint.Targets.NameSpelling
import FirBlueprint.Targets.ResidentBignumNatAddWasmBytesModule

set_option autoImplicit false
set_option maxRecDepth 8192
set_option pp.maxSteps 400

namespace FirBlueprint.Targets.ResidentBignumNatAddWasmBytes

open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit
open Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Concrete.ResidentNat
open FirTalos.Correctness (FunctionBodyPost terminatesWith_of_wp_body_at)

open private linkedCandidate from FirBlueprint.Targets.NatAddResidentLinkedUnconditional

section Installation

open FirBlueprint.Targets.NameSpelling
open private checkedRow4 checkedRow19 checkedRow21 checkedRow22 from
  FirBlueprint.Targets.NatAddResidentLinkedUnconditional
open private linkedView from FirBlueprint.Targets.BinaryRoundTripUnconditional
open private magnitude validator carry from FirBlueprint.Targets.ResidentBignumNatAddWasmBytesModule

attribute [local cbv_eval] spellingNatadd toString_eval

private def writer (kind : AbiKind) :
    NaturalSumWriterInstallation (linkedCandidate kind) adapted (magnitude kind) where
  targetFunction := adapted.funcs[21]!
  index := 21
  adapted := (checkedRow21 kind).2
  magnitudeLowFound := by change _ = some 17; rw [linkedView]; cbv
  magnitudeHighFound := by change _ = some 18; rw [linkedView]; cbv
  notImport := rfl
  installed := rfl

def allocator (kind : AbiKind) :
    NaturalObjectAllocatorInstallation (linkedCandidate kind) adapted where
  objectTarget := adapted.funcs[19]!
  allocatorTarget := adapted.funcs[4]!
  objectIndex := 19
  allocatorIndex := 4
  frontierIndex := 0
  allocatorCallFound := by rw [linkedView]; cbv
  objectAdapted := (checkedRow19 kind).2
  objectNotImport := rfl
  objectInstalled := rfl
  allocatorAdapted := (checkedRow4 kind).2
  allocatorNotImport := rfl
  allocatorInstalled := rfl
  memory32 := rfl

def installation (kind : AbiKind) : NaturalAddInstallation (linkedCandidate kind) adapted where
  targetFunction := adapted.funcs[22]!
  index := 22
  checked := ⟨magnitude kind, validator kind, carry kind⟩
  sum := sum kind
  allocator := allocator kind
  writer := writer kind
  adapted := (checkedRow22 kind).2
  validateNaturalFound := by change _ = some 12; rw [linkedView]; cbv
  magnitudeCountFound := by change _ = some 16; rw [linkedView]; cbv
  sumCarryFound := by change _ = some 20; rw [linkedView]; cbv
  magnitudeLowFound := by change _ = some 17; rw [linkedView]; cbv
  magnitudeHighFound := by change _ = some 18; rw [linkedView]; cbv
  naturalSumFound := by change _ = some 7; rw [linkedView]; cbv
  allocateFound := by change _ = some 19; rw [linkedView]; cbv
  writeSumFound := by change _ = some 21; rw [linkedView]; cbv
  notImport := rfl
  installed := rfl

end Installation

def env : Wasm.HostEnv Host := Wasm.HostEnv.empty

/-- The actual one-limb allocation helper, with the allocator call factored
from the ten adjacent stores to the header and payload. -/
private def oneLimbFunction : Wasm.Function := {
  params := List.replicate 7 .i32
  locals := [.i32]
  results := [.i32]
  body := [.const 40, .call 4, .localSet 7,
    .localGet 7, .localGet 0, .store32 0,
    .localGet 7, .localGet 1, .store32 4,
    .localGet 7, .localGet 2, .store32 8,
    .localGet 7, .const 40, .store32 12,
    .localGet 7, .localGet 3, .store32 16,
    .localGet 7, .const 1, .store32 20,
    .localGet 7, .localGet 4, .store32 24,
    .localGet 7, .const 0, .store32 28,
    .localGet 7, .localGet 5, .store32 32,
    .localGet 7, .localGet 6, .store32 36,
    .localGet 7, .ret] }

private theorem oneLimbInstalled : adapted.funcs[5]? = some oneLimbFunction := by rfl

private theorem run_oneLimb {store raw : Wasm.Store Host} {addr flags refs marker low high : UInt32}
    (allocate : Wasm.TerminatesWith env adapted 4 store [.i32 40]
      (fun final values => final = raw ∧ values = [.i32 addr]))
    (inBounds : addr.toNat + 40 ≤ raw.mem.pages * wasmPageBytes) :
    Wasm.TerminatesWith env adapted 5 store
      [.i32 high, .i32 low, .i32 0, .i32 marker, .i32 refs, .i32 flags, .i32 ObjectKind.natural.code]
      (fun final values => final = ResidentMemoryRel.writeUInt32sStore raw addr
        [ObjectKind.natural.code, flags, refs, 40, marker, 1, 0, 0, low, high] ∧
        values = [.i32 addr]) := by
  apply terminatesWith_of_wp_body_at (by rfl) oneLimbInstalled
  simp only [oneLimbFunction, Wasm.Function.toLocals, Wasm.Function.numParams,
    List.length_replicate, List.take_succ_cons, List.take_zero,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Wasm.ValueType.zero, Wasm.wp_const_cons]
  apply Wasm.wp_call_tw allocate
  intro actual values complete
  obtain ⟨storeEq, valuesEq⟩ := complete
  subst actual values
  have bound (offset : UInt32) (fits : offset.toNat + 4 ≤ 40) :
      ¬ addr.toNat + offset.toNat + 4 > raw.mem.pages * 65536 := by
    change addr.toNat + 40 ≤ raw.mem.pages * 65536 at inBounds
    omega
  simp only [Wasm.wp_localSet_cons, Wasm.wp_localGet_cons, Wasm.wp_const_cons,
    Wasm.wp_store32_cons, Wasm.wp_ret_cons, Wasm.Locals.get, Wasm.Locals.set?,
    List.length_cons, List.length_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
    List.set_cons_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, ResidentMemoryRel.write32_pages, UInt32.add_zero,
    bound 0 (by decide), bound 4 (by decide), bound 8 (by decide), bound 12 (by decide),
    bound 16 (by decide), bound 20 (by decide), bound 24 (by decide), bound 28 (by decide),
    bound 32 (by decide), bound 36 (by decide), FunctionBodyPost]
  constructor
  · simp only [ResidentMemoryRel.writeUInt32sStore, ResidentMemoryRel.write32Store,
      UInt32.add_assoc, UInt32.reduceAdd]
  · rfl

private def makeLimbBranch (flags refs marker : UInt32) : Wasm.Program :=
  [.const ObjectKind.natural.code, .const flags, .const refs, .const marker,
    .const 0, .localGet 0, .localGet 1, .call 5, .ret]

private def makeLimbFunction : Wasm.Function :=
  makeNaturalTargetFunction
    (makeLimbBranch 3 0 promotedTagMarker) (makeLimbBranch 3 0 promotedTagMarker)
    (makeLimbBranch 2 1 bigNaturalMarker) [.unreachable]

private theorem makeLimbInstalled : adapted.funcs[6]? = some makeLimbFunction := by rfl

private theorem run_makeLimb {store final : Wasm.Store Host} {low high addr : UInt32}
    (boxed : high ≠ 0 ∨ ¬ low < 2147483648)
    (producer : Wasm.TerminatesWith env adapted 5 store
      [.i32 high, .i32 low, .i32 0,
        .i32 (if high < 2147483648 then promotedTagMarker else bigNaturalMarker),
        .i32 (if high < 2147483648 then 0 else 1),
        .i32 (if high < 2147483648 then 3 else 2), .i32 ObjectKind.natural.code]
      (fun s vs => s = final ∧ vs = [.i32 addr])) :
    Wasm.TerminatesWith env adapted 6 store [.i32 high, .i32 low]
      (fun s vs => s = final ∧ vs = [.i32 addr]) := by
  apply terminatesWith_of_wp_body_at (by rfl) makeLimbInstalled
  simp only [makeLimbFunction, makeNaturalTargetFunction, makeNaturalProgram,
    Wasm.Function.toLocals, Wasm.Function.numParams,
    List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.map_nil, Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
    Wasm.Locals.get, List.getElem?_cons_succ, List.getElem?_cons_zero]
  by_cases small : high < 2147483648
  · simp only [ite_eq_left small] at producer
    apply Wasm.wp_iff_cons (c := 1) (vs := []) (by simp [small])
    simp only [ite_eq_left (show (1 : UInt32) ≠ 0 by decide),
      Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_eq_cons,
      Wasm.Locals.get, List.getElem?_cons_succ, List.getElem?_cons_zero]
    by_cases zero : high = 0
    · have lowBig : ¬ low < 2147483648 := boxed.resolve_left (by simp [zero])
      apply Wasm.wp_iff_cons (c := 1) (vs := []) (by simp [zero])
      simp only [ite_eq_left (show (1 : UInt32) ≠ 0 by decide),
        Wasm.wp_localGet_cons, Wasm.wp_const_cons, Wasm.wp_ltU_cons,
        Wasm.Locals.get, List.getElem?_cons_zero]
      apply Wasm.wp_iff_cons (c := 0) (vs := []) (by simp [lowBig])
      simp only [ne_self_iff_false, ite_false, makeLimbBranch, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_succ, List.getElem?_cons_zero]
      apply Wasm.wp_call_tw producer
      rintro _ _ ⟨rfl, rfl⟩
      simp [Wasm.wp_ret_cons, FunctionBodyPost, Wasm.Function.numParams]
    · apply Wasm.wp_iff_cons (c := 0) (vs := []) (by simp [zero])
      simp only [ne_self_iff_false, ite_false, makeLimbBranch, Wasm.wp_const_cons,
        Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_succ, List.getElem?_cons_zero]
      apply Wasm.wp_call_tw producer
      rintro _ _ ⟨rfl, rfl⟩
      simp [Wasm.wp_ret_cons, FunctionBodyPost, Wasm.Function.numParams]
  · simp only [ite_eq_right small] at producer
    apply Wasm.wp_iff_cons (c := 0) (vs := []) (by simp [small])
    simp only [ne_self_iff_false, ite_false, makeLimbBranch, Wasm.wp_const_cons,
      Wasm.wp_localGet_cons, Wasm.Locals.get, List.getElem?_cons_succ, List.getElem?_cons_zero]
    apply Wasm.wp_call_tw producer
    rintro _ _ ⟨rfl, rfl⟩
    simp [Wasm.wp_ret_cons, FunctionBodyPost, Wasm.Function.numParams]

/-- Required extent for a bump allocation, including the pages that
`memory.grow` may have to expose. -/
def HasRoom (before : MemoryState) (store : Wasm.Store Host) (bytesNeeded : Nat) : Prop :=
  before.heapCursor + bytesNeeded < wordModulus ∧
    (before.heapCursor + bytesNeeded - 1) / wasmPageBytes + 1 ≤ store.memoryCap decoded 0

private theorem eq_payload (low high : UInt32) :
    UInt64.ofNat (naturalWordsValue low high) = limbUInt64OfWords (low, high) := by
  change UInt64.ofNat (limbWordsValue (low, high)) = _
  rw [← limbUInt64OfWords_toNat (low, high)]
  exact UInt64.ofNat_toNat

private theorem allocation_parts
    {before after : MemoryState} {address : Word32} {low high : UInt32}
    (bigEnough : maxImmediatePayload < naturalWordsValue low high)
    (allocated : allocateNatural before (naturalWordsValue low high) = .ok (after, address)) :
    let promoted := decide (high < 2147483648)
    let marker := if promoted then promotedTagMarker else bigNaturalMarker
    ∃ headerState,
      before.allocateObject .natural 8 promoted marker 1 = .ok (headerState, address) ∧
      headerState.memory.writeUInt64 (address.value + headerBytes)
        (limbUInt64OfWords (low, high)) = .ok after.memory ∧
      after.heapCursor = headerState.heapCursor := by
  have payload := eq_payload low high
  have fits64 : naturalWordsValue low high < UInt64.size := by
    change limbWordsValue (low, high) < _
    rw [← limbUInt64OfWords_toNat (low, high)]
    exact UInt64.toNat_lt _
  have taggedIff : naturalWordsValue low high ≤ maxTaggedPayload ↔ high < 2147483648 := by
    rw [UInt32.lt_iff_toNat_lt]
    have lowLt := low.toNat_lt
    change low.toNat < 4294967296 at lowLt
    change low.toNat + 4294967296 * high.toNat ≤ 9223372036854775807 ↔
      high.toNat < 2147483648
    omega
  by_cases tagged : naturalWordsValue low high ≤ maxTaggedPayload
  · have highSmall := taggedIff.mp tagged
    have nonImmediate : ¬ (UInt64.ofNat (naturalWordsValue low high)).toNat ≤ maxImmediatePayload := by
      rw [UInt64.toNat_ofNat_of_lt' fits64]
      omega
    simp only [allocateNatural, ite_eq_left tagged, encodeTagged, dite_eq_right nonImmediate] at allocated
    simpa only [highSmall, decide_true, ↓reduceIte, payload] using
      allocatePromotedTag_decompose before after _ address allocated
  · have highBig : ¬ high < 2147483648 := fun h => tagged (taggedIff.mpr h)
    obtain ⟨count, middle, hc, hm, written, cursor⟩ :=
      allocateNatural_heap_decompose before after _ address (Nat.lt_of_not_ge tagged) allocated
    have limbs : naturalLimbs (naturalWordsValue low high) = [limbUInt64OfWords (low, high)] := by
      rw [naturalLimbs, dite_eq_left fits64, payload]
    rw [limbs] at hc hm written
    have one : count = 1 := by
      simpa [uint32Field] using hc.symm
    subst count
    simp only [highBig, decide_false]
    refine ⟨middle, hm, ?_, cursor⟩
    cases h : middle.memory.writeUInt64 (address.value + headerBytes) (limbUInt64OfWords (low, high)) <;>
      simp_all [writeNaturalLimbs, Bind.bind, Except.bind]

/-- Execute the installed constructor for an above-immediate one-limb Nat
and preserve the exact allocator relation across the header and payload writes. -/
theorem run_makeNaturalAllocation (kind : AbiKind)
    {before : MemoryState} {store : Wasm.Store Host} {low high : UInt32}
    (valid : before.FrontierInvariant) (related : ResidentAllocatorRel before store 0)
    (boxed : maxImmediatePayload < naturalWordsValue low high)
    (room : HasRoom before store 40) :
    ∃ after address final,
      allocateNatural before (naturalWordsValue low high) = .ok (after, address) ∧
      address.value = before.heapCursor ∧ after.heapCursor = before.heapCursor + 40 ∧
      ResidentAllocatorRel after final 0 ∧
      Wasm.TerminatesWith env adapted 6 store [.i32 high, .i32 low]
        (fun s vs => s = final ∧ vs = [.i32 (UInt32.ofNat address.value)]) := by
  let value := naturalWordsValue low high
  change maxImmediatePayload < value at boxed
  have bound64 : value < UInt64.size := by
    unfold value
    change limbWordsValue (low, high) < _
    rw [← limbUInt64OfWords_toNat (low, high)]
    exact UInt64.toNat_lt _
  have cost : naturalAllocationBytes value = 40 := by
    by_cases tagged : value ≤ maxTaggedPayload
    · simp [naturalAllocationBytes, tagged, Nat.not_le.mpr boxed, target, headerBytes, align8]
    · have limbs : naturalLimbs value = [UInt64.ofNat value] := by
        rw [naturalLimbs, dite_eq_left bound64]
      simp [naturalAllocationBytes, tagged, limbs, target, headerBytes, align8]
  obtain ⟨after, address, allocated, _⟩ := valid.allocateNatural_eq_ok_of_budget value
    ⟨by have := related.frontierBase; change 1024 ≤ before.heapCursor at this; omega,
      Nat.le_of_lt room.1⟩ (Nat.le_of_eq cost)
  let promoted := decide (high < 2147483648)
  let marker := if promoted then promotedTagMarker else bigNaturalMarker
  let header := Header.forAllocation .natural 40 promoted marker 1
  obtain ⟨headerState, headerAlloc, payloadWrite, cursorAfter⟩ :=
    allocation_parts boxed allocated
  have addressEq := valid.allocateObject_address headerAlloc
  have endEq : headerState.heapCursor = address.value + 40 :=
    MemoryState.allocateObject_extent headerAlloc
  obtain ⟨rawState, rawAlloc, headerWrite, headerCursor, _⟩ :=
    MemoryState.allocateObject_header before headerState .natural 8 promoted
      marker 1 0 0 address headerAlloc
  have rawEnd : rawState.heapCursor = before.heapCursor + 40 := by omega
  have rawValid := valid.allocate rawAlloc
  have cap : (rawState.heapCursor - 1) / wasmPageBytes + 1 ≤ store.memoryCap adapted 0 := by
    rw [rawEnd, ← decodedCap_eq]
    exact room.2
  obtain ⟨raw, rawRelated, allocateRun⟩ :=
    FirTalos.Concrete.ResidentAllocator.terminatesWith_allocateFunction_of_allocate
      (env := env) (allocator kind).allocatorAdapted (allocator kind).allocatorNotImport
      (allocator kind).allocatorInstalled (allocator kind).memory32
      valid related (show 40 % target.heapAlignment = 0 by decide) rawAlloc
      (by rw [rawEnd]; exact room.1) cap
  let addr := UInt32.ofNat address.value
  have addrNat : addr.toNat = address.value :=
    UInt32.toNat_ofNat_of_lt' address.isLt
  have rawBound : address.value + 40 ≤ rawState.memory.size := by
    have := rawValid.cursorInBounds
    omega
  have headerBound : address.value + headerBytes ≤ rawState.memory.size := by
    have : headerBytes = 32 := rfl
    omega
  let headerStore : Wasm.Store Host :=
    { raw with mem := ResidentMemoryRel.writeUInt32sMemory raw.mem addr header.words }
  have withHeader : ResidentAllocatorRel headerState headerStore 0 := by
    have headerEq : ({ rawState with memory := headerState.memory } : MemoryState) = headerState := by
      cases rawState; cases headerState; simp_all
    rw [← headerEq]
    exact rawRelated.writeHeader (address := address) (header := header)
      (by rw [addressEq]; exact related.frontierBase) headerBound headerWrite
  have payloadBound : address.value + headerBytes + 7 < headerState.memory.size := by
    have := (valid.allocateObject headerAlloc).cursorInBounds
    have : headerBytes = 32 := rfl
    omega
  let final : Wasm.Store Host := ResidentMemoryRel.write64Store headerStore
    (UInt32.ofNat (address.value + headerBytes)) (limbUInt64OfWords (low, high))
  have finalRelated : ResidentAllocatorRel after final 0 := by
    have finalEq : ({ headerState with memory := after.memory } : MemoryState) = after := by
      cases headerState; cases after; simp_all
    rw [← finalEq]
    exact withHeader.writeUInt64 (by have := related.frontierBase; omega) payloadBound payloadWrite
  refine ⟨after, address, final, allocated, addressEq, by omega, finalRelated, ?_⟩
  apply run_makeLimb
  · by_contra! h
    obtain ⟨rfl, lowLt⟩ := h
    rw [UInt32.lt_iff_toNat_lt] at lowLt
    change low.toNat < 2147483648 at lowLt
    change 2147483647 < low.toNat + 4294967296 * 0 at boxed
    omega
  · have rawPages := rawRelated.toResidentMemoryRel.size_eq
    have rawInBounds : addr.toNat + 40 ≤ raw.mem.pages * wasmPageBytes := by
      rw [addrNat, ← rawPages]
      exact rawBound
    have run := run_oneLimb (flags := if high < 2147483648 then 3 else 2)
      (refs := if high < 2147483648 then 0 else 1)
      (marker := if high < 2147483648 then promotedTagMarker else bigNaturalMarker)
      (low := low) (high := high) allocateRun rawInBounds
    convert run using 2
    unfold final ResidentMemoryRel.write64Store
    have endFits : address.value + 40 < UInt32.size := by
      have := room.1
      change before.heapCursor + 40 < UInt32.size at this
      omega
    have adjacent : (addr + 36).toNat = (UInt32.ofNat (address.value + headerBytes)).toNat + 4 := by
      rw [show addr + 36 = UInt32.ofNat (address.value + 36) from UInt32.ofNat_add _ _ |>.symm]
      rw [UInt32.toNat_ofNat_of_lt' (by omega), UInt32.toNat_ofNat_of_lt' (by
        have : headerBytes = 32 := rfl
        omega)]
      rfl
    rw [ResidentMemoryRel.write64_eq_write32_pair _ _ (addr + 36) _ adjacent]
    have lowEq := congrArg Prod.fst (limbWordsOfUInt64_limbUInt64OfWords (low, high))
    have highEq := congrArg Prod.snd (limbWordsOfUInt64_limbUInt64OfWords (low, high))
    simp only [limbWordsOfUInt64] at lowEq highEq
    simp only [lowEq, highEq, ResidentMemoryRel.writeUInt32sStore_eq]
    by_cases h : high < 2147483648 <;>
      simp only [headerStore, header, promoted, marker, h, ↓reduceIte, decide_true, decide_false,
        Header.words, Header.forAllocation, Header.flags, ResidentMemoryRel.writeUInt32sMemory,
        UInt32.add_assoc, UInt32.reduceAdd, UInt32.ofNat_add] <;> rfl

/-- A seed store with an ordinary two-limb Nat. Its linear memory is the
concrete allocation model's byte array, with zero padding outside the page. -/
def seededStore (linked : Fir.Wasm.Module) (heap : MemoryState) : Wasm.Store Host :=
  { mem := { pages := 1, bytes := fun i => heap.memory[i]?.getD 0 },
    globals := { globals := [.i32 (UInt32.ofNat heap.heapCursor)] },
    globalIds := [0], functionIds := List.range 23, memoryIds := [0],
    memoryCaps := [65536],
    host := FirTalos.Concrete.initialHost linked FirTalos.Concrete.rejectExternalImpl }

theorem twoLimbSeed (linked : Fir.Wasm.Module) :
    ∃ (before : MemoryState) (word : Word32) (header : Header)
      (witness : RefinementWitness) (runtime : RuntimeState),
      ResidentAllocatorRel before (seededStore linked before) 0 ∧
      LiveHeapRel before witness runtime ∧
      NaturalObjectRel before word (2^64) header ∧
      NaturalValidatorAdmission before word (2^64) header ∧
      header.aux1 = 2 ∧ HasRoom before (seededStore linked before) 48 := by
  let initial := MemoryState.initial
  let valid := MemoryState.initial_frontierInvariant
  have large : maxTaggedPayload < 2 ^ 64 := by decide
  have limbs : naturalLimbs (2^64) = [0, 1] := by cbv
  obtain ⟨before, word, allocation, _⟩ := valid.allocateNatural_eq_ok_of_budget
    (2^64) (remainingBytes := 48) ⟨by decide, by decide⟩ (by cbv)
  obtain ⟨_, middle, _, objAlloc, written, cursor⟩ :=
    allocateNatural_heap_decompose initial before (2^64) word large allocation
  have fresh := valid.allocateObject_address objAlloc
  have extent := MemoryState.allocateObject_extent objAlloc
  rw [limbs] at objAlloc written extent
  have endEq : middle.heapCursor = word.value + 48 := extent
  have initialSize : initial.memory.size = wasmPageBytes := by
    simp [initial, MemoryState.initial, LinearMemory.withPages]
  obtain ⟨raw, rawAlloc, headWritten, headCursor, _⟩ :=
    MemoryState.allocateObject_header initial middle .natural (target.semanticSlotBytes * [0, 1].length)
      false bigNaturalMarker _ 0 0 word objAlloc
  have rawEnd : raw.heapCursor = 1072 := by rw [← headCursor, endEq, fresh]; rfl
  have rawSize : raw.memory.size = wasmPageBytes := by
    have post := MemoryState.allocate_spec initial raw _ word rawAlloc
    have memory := post.memory
    rw [← post.cursor, rawEnd] at memory
    have enough : 1072 ≤ initial.memory.size := by rw [initialSize]; decide
    simp only [LinearMemory.growToFit, enough, ite_true] at memory
    rw [memory, initialSize]
  have minimum : word.value + headerBytes ≤ raw.memory.size := by
    rw [fresh, rawSize]
    decide
  have middleSize : middle.memory.size = wasmPageBytes :=
    (Header.write_preserves_size _ _ word _ minimum headWritten).trans rawSize
  have finalSize : before.memory.size = wasmPageBytes := by
    have post := writeNaturalLimbs_post middle.memory before.memory word.value 0 [0, 1]
      (by rw [fresh, middleSize]; decide) written
    exact post.size.trans middleSize
  let witness := initialWitness linked.closureDispatch linked.closureDescriptors
  have live := LiveHeapRel.initial linked.closureDispatch linked.closureDescriptors
  obtain ⟨finalHeap, _⟩ :=
    allocateNatural_heap_liveHeapRel initial before witness {} (2^64) word live large allocation
  obtain ⟨_, header, objectRel⟩ :=
    allocateNatural_heap_objectRel initial before (2^64) word valid large allocation
  obtain ⟨_, header', admission⟩ :=
    allocateNatural_heap_validatorAdmission initial before (2^64) word valid live.frontierBase large allocation
  have headerEq : header = header' :=
    Except.ok.inj (objectRel.headerRead.symm.trans admission.headerRead)
  subst header'
  have frontier : before.heapCursor = 1072 := by rw [cursor, endEq, fresh]; rfl
  have extended := allocateNatural_heap_prefixExtension initial before (2^64) word valid large allocation
  have physical : ResidentAllocatorRel before (seededStore linked before) 0 := by
    refine ⟨⟨finalSize.trans (Nat.one_mul wasmPageBytes).symm, by rw [finalSize]; decide, ?_⟩,
      by rw [frontier]; decide, by rw [frontier]; decide, ?_, ?_, ?_⟩
    · intro i inBounds
      change (before.memory[i]?.getD 0) = _
      rw [Array.getElem?_eq_getElem inBounds]
      rfl
    · change some (Wasm.Value.i32 (UInt32.ofNat before.heapCursor)) = _
      rfl
    · intro i low
      change before.memory[i]?.getD 0 = 0
      have framed := extended.readByte i low
      have inBounds : i < initial.memory.size := by
        rw [initialSize]
        change i < 1024 at low
        exact Nat.lt_trans low (by decide)
      have initialZero : initial.memory.readByte i = .ok 0 := by
        have within : i < wasmPageBytes := initialSize ▸ inBounds
        simp [LinearMemory.readByte, initial, MemoryState.initial, LinearMemory.withPages, within]
      rw [initialZero] at framed
      unfold LinearMemory.readByte at framed
      cases h : before.memory[i]? <;> simp_all
    · intro i outOfBounds
      change before.memory[i]?.getD 0 = 0
      rw [Array.getElem?_eq_none outOfBounds]
      rfl
  have count : header.aux1 = 2 := UInt32.toNat_inj.mp (by
    rw [admission.limbCount, limbs]
    rfl)
  exact ⟨before, word, header, _, _, physical, finalHeap, objectRel, admission, count, by
    constructor
    · rw [frontier]; decide
    · rw [frontier]; change 1 ≤ Wasm.Module.memoryHardCap; decide⟩

end FirBlueprint.Targets.ResidentBignumNatAddWasmBytes
