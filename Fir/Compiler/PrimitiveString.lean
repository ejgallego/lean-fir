import Fir.Compiler.Primitives
import Fir.Wasm.Concrete.SpecHeapRead

/-!
# String primitive target bridge

The host meaning of `String.decEq` is defined once in `Primitives`. This file
relates it to the concrete string payload decoder used by the Wasm runtime.
-/

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler.Contract

/-- The canonical UTF-8 bytes determine their Lean string. -/
theorem stringUtf8Bytes_eq_iff {left right : String} :
    stringUtf8Bytes left = stringUtf8Bytes right ↔ left = right := by
  constructor
  · intro bytesEq
    apply String.toByteArray_inj.mp
    apply ByteArray.ext
    exact Array.toList_inj.mp (by simpa [stringUtf8Bytes] using bytesEq)
  · rintro rfl
    rfl

/-- The concrete target-oracle behavior for the resident String equality
helper: it reads both validated UTF-8 payloads from linear memory and compares
the canonical byte sequences. -/
def stringDecEqTargetOracle : TargetOracle := fun name args mem world =>
  if name == ``String.decEq then
    match args with
    | #[.word32 left, .word32 right] =>
      match readStringPayload mem left, readStringPayload mem right with
      | .ok leftBytes, .ok rightBytes =>
        .ok (.word32 (Word32.ofUInt8 (if leftBytes == rightBytes then 1 else 0)))
          mem world none
      | _, _ => .refuse "String.decEq: expected two live String objects"
    | _ => .refuse "String.decEq: expected two live String objects"
  else
    .refuse "unsupported private primitive"

private theorem traceRel_heapPair {addrMap : AddrMap} {args : Array ConcreteValue}
    {i j : Spec.Location}
    (related : TraceRel (SpecValueRel addrMap) args
      #[.object (.heap i), .object (.heap j)]) :
    ∃ left right,
      args = #[.word32 left, .word32 right] ∧
      SpecValueRel addrMap (.word32 left) (.object (.heap i)) ∧
      SpecValueRel addrMap (.word32 right) (.object (.heap j)) := by
  have size : args.size = 2 := by simpa using related.1
  have h0 : 0 < args.size := by omega
  have h1 : 1 < args.size := by omega
  let v0 := args[0]'h0
  let v1 := args[1]'h1
  have r0 : SpecValueRel addrMap v0 (.object (.heap i)) := by
    have item := related.2 0 h0 (by simp)
    simpa [v0] using item
  have r1 : SpecValueRel addrMap v1 (.object (.heap j)) := by
    have item := related.2 1 h1 (by simp)
    simpa [v1] using item

  have heap_inv {value : ConcreteValue} {loc : Spec.Location}
      (relation : SpecValueRel addrMap value (.object (.heap loc))) :
      ∃ address, value = .word32 address ∧ addrMap loc = some address ∧
        address.classify = .heap := by
    cases relation with
    | heap loc address mapped heap => exact ⟨address, rfl, mapped, heap⟩

  rcases heap_inv r0 with ⟨left, v0Eq, mapLeft, heapLeft⟩
  rcases heap_inv r1 with ⟨right, v1Eq, mapRight, heapRight⟩
  rw [v0Eq] at r0
  rw [v1Eq] at r1
  refine ⟨left, right, ?_, ?_, ?_⟩
  · apply Array.ext
    · exact size
    · intro n hn₁ hn₂
      have hn : n = 0 ∨ n = 1 := by omega
      rcases hn with rfl | rfl
      · simpa [v0] using v0Eq
      · simpa [v1] using v1Eq
  · simpa using r0
  · simpa using r1

/-- On live String arguments related by the mixed heap relation, the target
oracle reads the actual concrete payloads and returns the same decision as
String's pure definition. -/
theorem stringDecEqTarget_live
    {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState}
    {addrMap : AddrMap} (heapRel : HeapRel tables h mem addrMap)
    {req : Spec.Request .bits32} {tArgs : Array ConcreteValue} {world : Nat}
    {i j : Spec.Location} {c d : Spec.HeapCell .bits32} {left right : String}
    (name : req.name = ``String.decEq)
    (args : req.args = #[.object (.heap i), .object (.heap j)])
    (leftLive : Spec.live h i = .ok c)
    (leftString : c.object = .string left)
    (rightLive : Spec.live h j = .ok d)
    (rightString : d.object = .string right)
    (related : TraceRel (SpecValueRel addrMap) tArgs req.args) :
    stringDecEqTargetOracle req.name tArgs mem world =
      .ok (.word32 (Word32.ofUInt8 (if left == right then 1 else 0))) mem world none := by
  have pairRelated : TraceRel (SpecValueRel addrMap) tArgs
      #[.object (.heap i), .object (.heap j)] := by simpa [args] using related
  obtain ⟨leftAddr, rightAddr, tArgsEq, leftValue, rightValue⟩ :=
    traceRel_heapPair pairRelated
  have leftBytes := heapRel.read_string leftValue leftLive leftString
  have rightBytes := heapRel.read_string rightValue rightLive rightString
  have bytesEqIff : stringUtf8Bytes left = stringUtf8Bytes right ↔ left = right :=
    stringUtf8Bytes_eq_iff
  have decisions : (left == right) =
      (stringUtf8Bytes left == stringUtf8Bytes right) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, bytesEqIff]
  rw [name, tArgsEq]
  change (match readStringPayload mem leftAddr, readStringPayload mem rightAddr with
    | .ok leftBytes, .ok rightBytes =>
        TargetReply.ok (.word32 (Word32.ofUInt8 (if leftBytes == rightBytes then 1 else 0)))
          mem world none
    | _, _ => TargetReply.refuse "String.decEq: expected two live String objects") = _
  rw [leftBytes, rightBytes, decisions]

/-- The fixed source meaning returns the String equality decision on the same
live pair, for any exact private-helper request shape. -/
theorem stringDecEqMeaning_live
    {h : Spec.Heap .bits32} {req : Spec.Request .bits32} {i j : Spec.Location}
    {c d : Spec.HeapCell .bits32} {left right : String} {world : Nat}
    (name : req.name = ``String.decEq)
    (result : req.result = .scalar .uint8)
    (resultMode : req.resultMode = .owned)
    (params : ∃ p q, req.params = #[p, q] ∧ p.borrow = true ∧ q.borrow = true)
    (args : req.args = #[.object (.heap i), .object (.heap j)])
    (leftAt : h[i]? = some c) (leftLive : c.live = true)
    (leftString : c.object = .string left)
    (rightAt : h[j]? = some d) (rightLive : d.live = true)
    (rightString : d.object = .string right) :
    stringDecEqMeaning req h world =
      .ok (.scalar (.uint8 (if left == right then 1 else 0))) h world none := by
  rcases params with ⟨p, q, paramsEq, pBorrow, qBorrow⟩
  simp [stringDecEqMeaning, stringEqRequestShape, stringPairParams, stringPair,
    name, result, resultMode, paramsEq, pBorrow, qBorrow, args,
    leftAt, leftLive, leftString, rightAt, rightLive, rightString]

/-- One exact checked source/target consumer of the private string helper.
For arbitrary heaps, memory and related concrete arguments, both sides agree
on every live String pair. The premise is the liveness fact the caller must
establish; the frozen OracleRel contract does not currently include it. -/
theorem stringDecEqLiveAgreement
    {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState}
    {addrMap : AddrMap} (heapRel : HeapRel tables h mem addrMap)
    {req : Spec.Request .bits32} {tArgs : Array ConcreteValue} {world : Nat}
    {i j : Spec.Location} {c d : Spec.HeapCell .bits32} {left right : String}
    (name : req.name = ``String.decEq)
    (result : req.result = .scalar .uint8)
    (resultMode : req.resultMode = .owned)
    (params : ∃ p q, req.params = #[p, q] ∧ p.borrow = true ∧ q.borrow = true)
    (args : req.args = #[.object (.heap i), .object (.heap j)])
    (leftLive : Spec.live h i = .ok c)
    (leftString : c.object = .string left)
    (rightLive : Spec.live h j = .ok d)
    (rightString : d.object = .string right)
    (related : TraceRel (SpecValueRel addrMap) tArgs req.args) :
    stringDecEqMeaning req h world =
        .ok (.scalar (.uint8 (if left == right then 1 else 0))) h world none ∧
      stringDecEqTargetOracle req.name tArgs mem world =
        .ok (.word32 (Word32.ofUInt8 (if left == right then 1 else 0))) mem world none := by
  have ⟨leftAt, leftIsLive⟩ := spec_live_iff.mp leftLive
  have ⟨rightAt, rightIsLive⟩ := spec_live_iff.mp rightLive
  exact ⟨
    stringDecEqMeaning_live name result resultMode params args
      leftAt leftIsLive leftString rightAt rightIsLive rightString,
    stringDecEqTarget_live heapRel name args leftLive leftString rightLive rightString related⟩

/-- A dead semantic location may be mapped to an address already used by a
live cell: the mixed heap relation has no constraints for dead cells. -/
def deadAliasMap (addrMap : AddrMap) (location : Nat) (address : Word32) : AddrMap :=
  fun current => if current = location then some address else addrMap current

theorem HeapRel.pushDeadAlias
    {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState}
    {addrMap : AddrMap} (related : HeapRel tables h mem addrMap)
    (object : Spec.HeapObject .bits32) (address : Word32) :
    HeapRel tables (h.push { object := object, live := false }) mem
      (deadAliasMap addrMap h.size address) := by
  have old {l : Nat} {cell : Spec.HeapCell .bits32}
      (different : l ≠ h.size)
      (atCell : (h.push { object := object, live := false })[l]? = some cell) :
      h[l]? = some cell := by
    have lt := (Array.getElem?_eq_some_iff.mp atCell).1
    rw [Array.size_push] at lt
    have bound : l < h.size := by omega
    rw [Array.getElem?_push_lt bound] at atCell
    rwa [Array.getElem?_eq_getElem bound]
  refine {
    frontier := related.frontier
    cursorPos := related.cursorPos
    domainBound := ?_
    live := ?_
    disjoint := ?_ }
  · intro l a mapped
    by_cases isNew : l = h.size
    · subst l
      simp [Array.size_push]
    · have oldMap : addrMap l = some a := by
        simpa [deadAliasMap, isNew] using mapped
      simpa only [Array.size_push] using Nat.lt_succ_of_lt (related.domainBound l a oldMap)
  · intro l cell atCell cellLive
    by_cases isNew : l = h.size
    · subst l
      simp only [Array.getElem?_push, ↓reduceIte, Option.some.injEq] at atCell
      subst cell
      simp at cellLive
    · obtain ⟨a, mapped, heap, cellRelated⟩ := related.live l cell (old isNew atCell) cellLive
      have mapExtends : addrMap.Extends (deadAliasMap addrMap h.size address) := by
        intro oldLoc oldAddress oldMapped
        have oldBound := related.domainBound oldLoc oldAddress oldMapped
        simpa [deadAliasMap, Nat.ne_of_lt oldBound] using oldMapped
      have preserved := cellRelated.of_bytes_eq mapExtends (by omega) (by omega)
        (fun hdr read off _ _ => rfl)
      refine ⟨a, ?_, heap, preserved⟩
      simpa [deadAliasMap, isNew] using mapped
  · intro l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ different at₁ live₁ at₂ live₂ map₁ map₂ read₁ read₂
    have different₁ : l₁ ≠ h.size := by
      intro eq
      subst l₁
      simp only [Array.getElem?_push, ↓reduceIte, Option.some.injEq] at at₁
      subst c₁
      cases live₁
    have different₂ : l₂ ≠ h.size := by
      intro eq
      subst l₂
      simp only [Array.getElem?_push, ↓reduceIte, Option.some.injEq] at at₂
      subst c₂
      cases live₂
    have old₁ := old different₁ at₁
    have old₂ := old different₂ at₂
    have map₁' : addrMap l₁ = some a₁ := by
      simpa [deadAliasMap, different₁] using map₁
    have map₂' : addrMap l₂ = some a₂ := by
      simpa [deadAliasMap, different₂] using map₂
    exact related.disjoint l₁ l₂ c₁ c₂ a₁ a₂ hdr₁ hdr₂ different
      old₁ live₁ old₂ live₂ map₁' map₂' read₁ read₂

/-- A non-vacuity witness built through the real allocator and `literal_string`
heap relation. It supplies the live source cell used by the dead-alias
counterexample below. -/
theorem liveStringHeap_exists :
    ∃ (tables : ClosureTables) (h : Spec.Heap .bits32) (mem : MemoryState)
      (addrMap : AddrMap) (i : Spec.Location) (cell : Spec.HeapCell .bits32),
      HeapRel tables h mem addrMap ∧ Spec.live h i = .ok cell ∧
        cell.object = .string "x" := by
  let tables : ClosureTables := ⟨#[], #[]⟩
  have capacity : MemoryState.initial.AllocationCapacity
      (align8 (headerBytes + (stringUtf8Bytes "x").length)) := by
    refine ⟨?_, ?_⟩
    · decide
    · decide
  obtain ⟨mem, addr, allocated⟩ :=
    MemoryState.initial_frontierInvariant.allocateString_eq_ok_of_capacity "x" capacity
  obtain ⟨h, v, addrMap, literal, _, relation, valueRel⟩ :=
    HeapRel.literal_string (HeapRel.initial (tables := tables)) allocated
  let witnessHeap : Spec.Heap .bits32 := #[{ object := .string "x" }]
  let witnessCell : Spec.HeapCell .bits32 := { object := .string "x" }
  have literalExpected : Spec.literal (#[] : Spec.Heap .bits32) (.str "x") =
      .ok (witnessHeap, .object (.heap 0)) := rfl
  rw [literalExpected] at literal
  have pairEq : (h, v) = (#[{ object := .string "x" }], .object (.heap 0)) :=
    (Except.ok.inj literal).symm
  have heapEq : h = witnessHeap := congrArg Prod.fst pairEq
  have valueEq : v = .object (.heap 0) := congrArg Prod.snd pairEq
  subst h
  subst v
  have liveCell : Spec.live witnessHeap 0 = .ok witnessCell := by
    rfl
  exact ⟨tables, witnessHeap, mem, addrMap, 0, witnessCell, relation, liveCell, rfl⟩

/-- Concrete contract counterexample: `OracleRel` admits two requests whose
source arguments differ only by a dead heap location, while `TraceRel` maps
both argument arrays to the same concrete words. One source call succeeds and
the other refuses, so no deterministic target oracle can satisfy both clauses.
The explicit well-formedness premises isolate the missing liveness guarantee
from the unrelated module declaration shape. -/
theorem noStringOracleRel_deadAlias
    {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState}
    {addrMap : AddrMap} (heapRel : HeapRel tables h mem addrMap)
    {i : Spec.Location} {c : Spec.HeapCell .bits32} {value : String}
    (live : Spec.live h i = .ok c) (string : c.object = .string value)
    {m : Spec.Module} {req : Spec.Request .bits32}
    (name : req.name = ``String.decEq)
    (result : req.result = .scalar .uint8)
    (resultMode : req.resultMode = .owned)
    (params : ∃ p q, req.params = #[p, q] ∧ p.borrow = true ∧ q.borrow = true)
    (liveWf : ({ req with args := #[.object (.heap i), .object (.heap i)] } :
      Spec.Request .bits32).wellFormed m)
    (deadWf : ({ req with args := #[.object (.heap h.size), .object (.heap h.size)] } :
      Spec.Request .bits32).wellFormed m) :
    ¬ ∃ tgt, OracleRel m (HeapRel tables) stringDecEqMeaning tgt := by
  intro hosted
  obtain ⟨tgt, oracle⟩ := hosted
  obtain ⟨p, q, paramsEq, pBorrow, qBorrow⟩ := params
  obtain ⟨atCell, alive⟩ := spec_live_iff.mp live
  obtain ⟨addr, mapped, addrHeap, _⟩ := heapRel.live i c atCell alive
  let liveReq : Spec.Request .bits32 :=
    { req with args := #[.object (.heap i), .object (.heap i)] }
  let deadReq : Spec.Request .bits32 :=
    { req with args := #[.object (.heap h.size), .object (.heap h.size)] }
  let deadHeap : Spec.Heap .bits32 := h.push { object := .string "dead", live := false }
  let deadMap : AddrMap := deadAliasMap addrMap h.size addr
  let tArgs : Array ConcreteValue := #[.word32 addr, .word32 addr]
  have liveValue : SpecValueRel addrMap (.word32 addr) (.object (.heap i)) :=
    .heap i addr mapped addrHeap
  have deadValue : SpecValueRel deadMap (.word32 addr) (.object (.heap h.size)) := by
    apply SpecValueRel.heap
    · simp [deadMap, deadAliasMap]
    · exact addrHeap
  have liveTrace : TraceRel (SpecValueRel addrMap) tArgs liveReq.args := by
    change TraceRel (SpecValueRel addrMap)
      #[.word32 addr, .word32 addr] #[.object (.heap i), .object (.heap i)]
    refine ⟨rfl, ?_⟩
    intro n hn₁ hn₂
    have choices : n = 0 ∨ n = 1 := by simp at hn₁; omega
    rcases choices with rfl | rfl <;> simpa using liveValue
  have deadTrace : TraceRel (SpecValueRel deadMap) tArgs deadReq.args := by
    change TraceRel (SpecValueRel deadMap)
      #[.word32 addr, .word32 addr]
      #[.object (.heap h.size), .object (.heap h.size)]
    refine ⟨rfl, ?_⟩
    intro n hn₁ hn₂
    have choices : n = 0 ∨ n = 1 := by simp at hn₁; omega
    rcases choices with rfl | rfl <;> simpa using deadValue
  have deadHeapRel : HeapRel tables deadHeap mem deadMap := by
    exact HeapRel.pushDeadAlias heapRel (.string "dead") addr
  have sourceLive : stringDecEqMeaning liveReq h 0 =
      .ok (.scalar (.uint8 1)) h 0 none := by
    have liveName : liveReq.name = ``String.decEq := name
    have liveParams : ∃ p q, liveReq.params = #[p, q] ∧ p.borrow = true ∧ q.borrow = true :=
      ⟨p, q, by simpa [liveReq] using paramsEq, pBorrow, qBorrow⟩
    simpa using stringDecEqMeaning_live (req := liveReq) (world := 0)
      liveName result resultMode liveParams rfl atCell alive string atCell alive string
  have sourceDead : stringDecEqMeaning deadReq deadHeap 0 =
      .refuse "String.decEq: expected two live String objects" := by
    simp [stringDecEqMeaning, stringEqRequestShape, stringPairParams, stringPair,
      deadReq, deadHeap, name, result, resultMode, paramsEq, pBorrow, qBorrow]
  have liveOracle := oracle liveReq h mem addrMap tArgs 0 liveWf heapRel liveTrace
  rw [sourceLive] at liveOracle
  have deadOracle := oracle deadReq deadHeap mem deadMap tArgs 0 deadWf deadHeapRel deadTrace
  rw [sourceDead] at deadOracle
  have liveNotRefuse : tgt req.name tArgs mem 0 ≠
      .refuse "String.decEq: expected two live String objects" := by
    intro refused
    rcases liveOracle with ⟨witness, exhausted⟩ | ⟨r, mem', map', event?, reply, _, _, _, _, _⟩
    · rw [refused] at exhausted
      cases exhausted
    · rw [refused] at reply
      cases reply
  apply liveNotRefuse
  simpa [deadReq] using deadOracle

/-! This is the actual checked consumer of the concrete reader bridge. -/
#print axioms stringDecEqTarget_live
#print axioms stringDecEqLiveAgreement

end Fir.Compiler.Primitives
