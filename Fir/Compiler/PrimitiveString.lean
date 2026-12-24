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

private theorem traceRel_objectPair {addrMap : AddrMap} {args : Array ConcreteValue}
    {leftRef rightRef : Spec.ObjectRef .bits32}
    (related : TraceRel (SpecValueRel addrMap) args
      #[.object leftRef, .object rightRef]) :
    ∃ left right,
      args = #[.word32 left, .word32 right] ∧
      SpecValueRel addrMap (.word32 left) (.object leftRef) ∧
      SpecValueRel addrMap (.word32 right) (.object rightRef) := by
  have size : args.size = 2 := by simpa using related.1
  have h0 : 0 < args.size := by omega
  have h1 : 1 < args.size := by omega
  let v0 := args[0]'h0
  let v1 := args[1]'h1
  have r0 : SpecValueRel addrMap v0 (.object leftRef) := by
    have item := related.2 0 h0 (by simp)
    simpa [v0] using item
  have r1 : SpecValueRel addrMap v1 (.object rightRef) := by
    have item := related.2 1 h1 (by simp)
    simpa [v1] using item
  have object_inv {value : ConcreteValue} {ref : Spec.ObjectRef .bits32}
      (relation : SpecValueRel addrMap value (.object ref)) :
      ∃ word, value = .word32 word ∧ SpecValueRel addrMap (.word32 word) (.object ref) := by
    cases relation with
    | tagged payload bound => exact ⟨_, rfl, .tagged payload bound⟩
    | heap loc address mapped isHeap => exact ⟨address, rfl, .heap loc address mapped isHeap⟩
  rcases object_inv r0 with ⟨left, v0Eq, r0⟩
  rcases object_inv r1 with ⟨right, v1Eq, r1⟩
  refine ⟨left, right, ?_, r0, r1⟩
  apply Array.ext
  · exact size
  · intro n hn₁ hn₂
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl
    · simpa [v0] using v0Eq
    · simpa [v1] using v1Eq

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

/-- Concrete representations used for this private oracle additionally rule
out addresses attached to dead source locations. This strengthens the supplied
relation without changing the shared `HeapRel` or `OracleRel` definitions. -/
def LiveMappedHeapRel (tables : ClosureTables) : HeapRelation :=
  fun h mem addrMap =>
    HeapRel tables h mem addrMap ∧
      ∀ l addr, addrMap l = some addr → Spec.LiveAt h l

private theorem readStringPayload_refuses_kind
    {state : MemoryState} {addr : Word32} {hdr : Header}
    (heap : addr.classify = .heap)
    (headerRead : state.readLiveHeader addr = .ok hdr)
    (notString : hdr.kind ≠ .string)
    (bytes : List UInt8) : readStringPayload state addr ≠ .ok bytes := by
  cases kind : hdr.kind <;>
    first
    | intro payload; exact False.elim (notString kind)
    | have checkFalse : (hdr.kind == .string) = false := by rw [kind]; decide
      intro payload
      simp [readStringPayload, heap, headerRead, liftMemory, bind, Except.bind, checkFalse]
        at payload

private theorem readStringPayload_refuses_nonheap
    {state : MemoryState} {addr : Word32} (nonheap : addr.classify ≠ .heap)
    {bytes : List UInt8} : readStringPayload state addr ≠ .ok bytes := by
  intro success
  by_cases heap : addr.classify = .heap
  · exact False.elim (nonheap heap)
  · unfold readStringPayload at success
    simp [heap, liftMemory, bind, Except.bind] at success

private theorem readStringPayload_success_string
    {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState}
    {addrMap : AddrMap} {l : Spec.Location} {addr : Word32}
    {cell : Spec.HeapCell .bits32}
    (heapRel : HeapRel tables h mem addrMap)
    (mapped : addrMap l = some addr) (heap : addr.classify = .heap)
    (live : h[l]? = some cell) (alive : cell.live = true)
    (success : ∃ bytes, readStringPayload mem addr = .ok bytes) :
    ∃ str, cell.object = .string str := by
  obtain ⟨otherAddr, otherMapped, otherHeap, cellRel⟩ :=
    heapRel.live l cell live alive
  have addrEq : otherAddr = addr := Option.some.inj (otherMapped.symm.trans mapped)
  subst otherAddr
  obtain ⟨hdr, headerRead, _, _, objectRel⟩ := cellRel
  obtain ⟨bytes, payloadRead⟩ := success
  cases cell with
  | mk object rc persistent frozen liveFlag =>
    cases object
    all_goals
      first
      | exact ⟨_, rfl⟩
      | simp only [ObjectRel] at objectRel
        have kind := objectRel.1
        have notString : hdr.kind ≠ .string := by intro eq; rw [kind] at eq; cases eq
        exact False.elim (readStringPayload_refuses_kind heap headerRead notString bytes payloadRead)
      | simp only [ObjectRel] at objectRel
        obtain ⟨ctorHdr, ctorRead, ctorKind, _, _, _, _, _, _⟩ := objectRel.header
        have sameHdr : ctorHdr = hdr := (Except.ok.inj (ctorRead.symm.trans headerRead))
        have kind : hdr.kind = .constructor := by rw [← sameHdr]; exact ctorKind
        have notString : hdr.kind ≠ .string := by intro eq; rw [kind] at eq; cases eq
        exact False.elim (readStringPayload_refuses_kind heap headerRead notString bytes payloadRead)
      | simp only [ObjectRel] at objectRel

private theorem readStringPayload_success_object
    {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState}
    {addrMap : AddrMap} {addr : Word32} {ref : Spec.ObjectRef .bits32}
    (heapRel : HeapRel tables h mem addrMap)
    (liveMap : ∀ l a, addrMap l = some a → Spec.LiveAt h l)
    (related : SpecValueRel addrMap (.word32 addr) (.object ref))
    {bytes : List UInt8} (success : readStringPayload mem addr = .ok bytes) :
    ∃ loc cell str, ref = .heap loc ∧ h[loc]? = some cell ∧
      cell.live = true ∧ cell.object = .string str := by
  cases related with
  | tagged payload bound =>
    exact False.elim <| readStringPayload_refuses_nonheap
      (addr := Word32.encodeImmediate payload bound)
      (by
        intro isHeap
        have immediate : (Word32.encodeImmediate payload bound).classify = .immediate :=
          Word32.classify_encodeImmediate payload bound
        rw [isHeap] at immediate
        cases immediate)
      success
  | heap loc _ mapped isHeap =>
    obtain ⟨cell, cellAt, alive⟩ := liveMap loc addr mapped
    obtain ⟨str, object⟩ := readStringPayload_success_string heapRel mapped isHeap
      cellAt alive ⟨bytes, success⟩
    exact ⟨loc, cell, str, rfl, cellAt, alive, object⟩

/-- Module-side signature fact for the actual private helper: every
well-formed `String.decEq` request has the fixed two-borrowed-String shape,
two object arguments, and is private. A concrete declaration theorem below
can discharge this from the module's general external signature. -/
def StringDecEqRequestDomain (m : Spec.Module) : Prop :=
  ∀ req, req.wellFormed m → req.name = ``String.decEq →
    req.publicIO = false ∧ stringEqRequestShape req = true ∧
      ∃ leftRef rightRef,
        req.args = #[.object leftRef, .object rightRef]

/-- Concrete String equality discharges the complete OracleRel clause on the
exact-live-map host domain. Heap references mapped by the target are live;
valid immediate words fail the concrete string decoder just as the source
rejects non-String object arguments. -/
theorem stringDecEqOracleRel_liveMapped
    {tables : ClosureTables} {m : Spec.Module}
    (requestDomain : StringDecEqRequestDomain m) :
    OracleRel m (LiveMappedHeapRel tables) stringDecEqMeaning stringDecEqTargetOracle := by
  intro req h mem addrMap tArgs world reqWf representation related
  by_cases name : req.name = ``String.decEq
  · obtain ⟨privateIO, shape, args⟩ := requestDomain req reqWf name
    obtain ⟨leftRef, rightRef, argsEq⟩ := args
    have pairRelated : TraceRel (SpecValueRel addrMap) tArgs
        #[.object leftRef, .object rightRef] := by simpa [argsEq] using related
    obtain ⟨leftAddr, rightAddr, tArgsEq, leftVal, rightVal⟩ :=
      traceRel_objectPair pairRelated
    have liveMap : ∀ l addr, addrMap l = some addr → Spec.LiveAt h l := representation.2
    cases pair : stringPair h req.args with
    | none =>
      have sourceRefuse : stringDecEqMeaning req h world =
          .refuse "String.decEq: expected two live String objects" := by
        simp [stringDecEqMeaning, shape, pair]
      have cannotBothRead : ∀ leftBytes rightBytes,
          readStringPayload mem leftAddr = .ok leftBytes →
          readStringPayload mem rightAddr = .ok rightBytes → False := by
        intro leftBytes rightBytes leftRead rightRead
        obtain ⟨leftLoc, leftCell, leftString, leftRefEq, leftAt, leftAlive, leftObject⟩ :=
          readStringPayload_success_object representation.1 liveMap leftVal leftRead
        obtain ⟨rightLoc, rightCell, rightString, rightRefEq, rightAt, rightAlive, rightObject⟩ :=
          readStringPayload_success_object representation.1 liveMap rightVal rightRead
        have sourceArgs : req.args = #[.object (.heap leftLoc), .object (.heap rightLoc)] := by
          rw [argsEq, leftRefEq, rightRefEq]
        have successfulPair : stringPair h req.args = some (leftString, rightString) := by
          rw [sourceArgs]
          exact stringPair_complete leftAt rightAt leftAlive rightAlive leftObject rightObject
        rw [pair] at successfulPair
        cases successfulPair
      have targetRefuse : stringDecEqTargetOracle req.name tArgs mem world =
          .refuse "String.decEq: expected two live String objects" := by
        rw [name, tArgsEq]
        change (match readStringPayload mem leftAddr, readStringPayload mem rightAddr with
          | .ok leftBytes, .ok rightBytes =>
            TargetReply.ok (.word32 (Word32.ofUInt8 (if leftBytes == rightBytes then 1 else 0))) mem world none
          | _, _ => TargetReply.refuse "String.decEq: expected two live String objects") =
            TargetReply.refuse "String.decEq: expected two live String objects"
        cases leftRead : readStringPayload mem leftAddr with
        | error failure => rfl
        | ok leftBytes =>
          cases rightRead : readStringPayload mem rightAddr with
          | error failure => rfl
          | ok rightBytes => exact False.elim (cannotBothRead leftBytes rightBytes leftRead rightRead)
      rw [sourceRefuse]
      exact targetRefuse
    | some values =>
      obtain ⟨left, right⟩ := values
      obtain ⟨sourceLeft, sourceRight, sourceLeftCell, sourceRightCell,
        sourceArgsEq, sourceLeftAt, sourceRightAt, sourceLeftAlive, sourceRightAlive,
        sourceLeftObject, sourceRightObject⟩ := stringPair_sound pair
      have sourceRefs : leftRef = .heap sourceLeft ∧ rightRef = .heap sourceRight := by
        constructor
        · have item := congrArg (fun xs : Array (Spec.Value .bits32) => xs[0]?)
            (argsEq.symm.trans sourceArgsEq)
          have valueEq : some (Spec.Value.object leftRef) = some (.object (.heap sourceLeft)) := by
            simpa using item
          have objectEq := Option.some.inj valueEq
          cases leftRef with
          | heap loc => simpa using objectEq
          | tagged payload bound => cases objectEq
        · have item := congrArg (fun xs : Array (Spec.Value .bits32) => xs[1]?)
            (argsEq.symm.trans sourceArgsEq)
          have valueEq : some (Spec.Value.object rightRef) = some (.object (.heap sourceRight)) := by
            simpa using item
          have objectEq := Option.some.inj valueEq
          cases rightRef with
          | heap loc => simpa using objectEq
          | tagged payload bound => cases objectEq
      rcases sourceRefs with ⟨rfl, rfl⟩
      have sourceEq : stringDecEqMeaning req h world =
          .ok (.scalar (.uint8 (if left == right then 1 else 0))) h world none := by
        simp [stringDecEqMeaning, shape, pair]
      have targetEq := stringDecEqTarget_live (world := world) representation.1 name
        sourceArgsEq (spec_live_iff.mpr ⟨sourceLeftAt, sourceLeftAlive⟩) sourceLeftObject
        (spec_live_iff.mpr ⟨sourceRightAt, sourceRightAlive⟩) sourceRightObject related
      rw [sourceEq]
      refine Or.inr ⟨.word32 (Word32.ofUInt8 (if left == right then 1 else 0)),
        mem, addrMap, none, ?_, by omega, AddrMap.Extends.refl _, representation,
        SpecValueRel.uint8 _, ?_⟩
      · exact targetEq
      · simp [privateIO]
  · have helperName : (req.name == ``String.decEq) = false := by
      cases equal : req.name == ``String.decEq with
      | false => rfl
      | true => exact False.elim (name (beq_iff_eq.mp equal))
    have sourceRefuse : stringDecEqMeaning req h world =
        .refuse "unsupported private primitive" := by
      have shapeFalse : stringEqRequestShape req = false := by
        simp [stringEqRequestShape, name]
      simp [stringDecEqMeaning, shapeFalse]
    cases source : stringDecEqMeaning req h world with
    | refuse reason =>
      have reasonEq : reason = "unsupported private primitive" :=
        Spec.Reply.refuse.inj (source.symm.trans sourceRefuse)
      subst reason
      unfold stringDecEqTargetOracle
      rw [helperName]
      rfl
    | panic msg =>
      rw [sourceRefuse] at source
      cases source
    | ok value heap' world' report? =>
      rw [sourceRefuse] at source
      cases source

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
        cell.object = .string "x" ∧ h.size = 1 ∧ i = 0 := by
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
  exact ⟨tables, witnessHeap, mem, addrMap, 0, witnessCell, relation, liveCell,
    rfl, rfl, rfl⟩

/-- The real allocator witness also inhabits the stronger exact-live-map
relation used by the general String oracle proof. -/
theorem liveMappedStringHeap_exists :
    ∃ (tables : ClosureTables) (h : Spec.Heap .bits32) (mem : MemoryState)
      (addrMap : AddrMap), LiveMappedHeapRel tables h mem addrMap := by
  obtain ⟨tables, h, mem, addrMap, i, cell, heapRel, live, _, size, iZero⟩ :=
    liveStringHeap_exists
  subst i
  refine ⟨tables, h, mem, addrMap, heapRel, ?_⟩
  intro loc addr mapped
  have bound : loc < h.size := heapRel.domainBound loc addr mapped
  cases loc with
  | zero =>
    have cellAt : h[0]? = some cell := (spec_live_iff.mp live).1
    have alive : cell.live = true := (spec_live_iff.mp live).2
    unfold Spec.LiveAt
    exact ⟨cell, cellAt, alive⟩
  | succ loc =>
    simp [size] at bound

/-- An abstract module-level witness for the actual general external
declaration. It fixes the two borrowed object parameters, UInt8 result and
private owned-result metadata, without choosing a test program. -/
structure StringDecEqSignature (m : Spec.Module) where
  decl : Spec.Decl
  attr : ExternAttrData
  present : m.program.findDecl? ``String.decEq = some decl
  external : decl.value = .extern attr
  params : ∃ p q, decl.params = #[p, q] ∧
    p.borrow = true ∧ q.borrow = true ∧
    ImpureType.ofExpr? p.type = some .object ∧
    ImpureType.ofExpr? q.type = some .object
  result : ImpureType.ofExpr? decl.type = some (.scalar .uint8)
  notPanicCore : Spec.isPanicCore ``String.decEq attr = false
  privateIO : (m.metaOf ``String.decEq).publicIO = false
  ownedResult : (m.metaOf ``String.decEq).resultMode = .owned

def StringDecEqSignature.request {m : Spec.Module} (sig : StringDecEqSignature m)
    (i j : Spec.Location) : Spec.Request .bits32 := {
  name := ``String.decEq
  params := sig.decl.params
  result := .scalar .uint8
  args := #[.object (.heap i), .object (.heap j)]
  publicIO := false
  attr := sig.attr
  resultMode := .owned
}

/-- Both concrete heap-request instances of this declaration satisfy the
machine's request boundary from one general two-borrowed-String signature. -/
theorem StringDecEqSignature.request_wellFormed {m : Spec.Module}
    (sig : StringDecEqSignature m) (i j : Spec.Location) :
    (sig.request i j).wellFormed m := by
  obtain ⟨p, q, paramsEq, pBorrow, qBorrow, pType, qType⟩ := sig.params
  have inputs : Spec.RC.Inputs (a := .bits32)
      [p, q] ([.object (.heap i), .object (.heap j)] : List (Spec.Value .bits32)) := by
    exact .cons pType (by rfl) (.cons qType (by rfl) .nil)
  refine ⟨sig.notPanicCore, sig.decl, ?_, sig.external, ?_, sig.result,
    ?_, ?_, ?_⟩
  · simpa [StringDecEqSignature.request] using sig.present
  · simp [StringDecEqSignature.request, paramsEq]
  · simpa [StringDecEqSignature.request] using sig.privateIO
  · simpa [StringDecEqSignature.request] using sig.ownedResult
  · refine ⟨(Spec.RC.pairs (a := .bits32) [p, q]
      [.object (.heap i), .object (.heap j)]).reverse, ?_⟩
    simpa [StringDecEqSignature.request, paramsEq] using inputs.bind

private theorem checked_object_arg {v w : Spec.Value .bits32}
    (ok : Spec.checkedValue v .object = .ok w) : ∃ i, v = .object (.heap i) := by
  cases v with
  | object ref =>
    cases ref with
    | heap i => exact ⟨i, rfl⟩
    | tagged => contradiction
  | erased | scalar => contradiction

private theorem two_object_args {args : Array (Spec.Value .bits32)}
    {p q : Spec.Param} {env : Spec.Env .bits32}
    (left : ImpureType.ofExpr? p.type = some .object)
    (right : ImpureType.ofExpr? q.type = some .object)
    (ok : Spec.bindParams [] #[p, q] args = .ok env) :
    ∃ i j, args = #[.object (.heap i), .object (.heap j)] := by
  have size : args.size = 2 := by
    unfold Spec.bindParams at ok
    obtain ⟨_, valid, _⟩ := Spec.bind_ok ok
    exact (eq_of_beq (Spec.ensure_ok valid)).symm
  have pair : ∃ v w, args = #[v, w] := by
    have len : args.toList.length = 2 := by simpa using size
    apply (show (∃ v w, args.toList = [v, w]) → _ from fun ⟨v, w, h⟩ =>
      ⟨v, w, Array.toList_inj.mp h⟩)
    generalize args.toList = xs at len ⊢
    match xs with
    | [v, w] => exact ⟨v, w, rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at len
  obtain ⟨v, w, rfl⟩ := pair
  unfold Spec.bindParams at ok
  rw [show Spec.ensure .fir (#[p,q].size == #[v,w].size) = .ok () by rfl] at ok
  have one : Std.Stream.next? (Std.toStream #[v,w]) =
      some (v, (Std.toStream #[v,w]).drop 1) := rfl
  have two : Std.Stream.next? ((Std.toStream #[v,w]).drop 1) =
      some (w, ((Std.toStream #[v,w]).drop 1).drop 1) := rfl
  simp only [← Array.forIn_toList, one, List.forIn_cons, left, right,
    Spec.need, Bind.bind, Except.bind, pure, Except.pure] at ok
  cases a : Spec.checkedValue v .object with
  | error => rw [a] at ok; contradiction
  | ok x =>
    simp only [a, two] at ok
    cases b : Spec.checkedValue w .object with
    | error => rw [b] at ok; contradiction
    | ok y =>
      obtain ⟨i, rfl⟩ := checked_object_arg a
      obtain ⟨j, rfl⟩ := checked_object_arg b
      exact ⟨i, j, rfl⟩

/-- The module declaration determines all well-formed requests, including
the types of both arguments. No call-site shape hypothesis remains. -/
theorem StringDecEqSignature.domain {m : Spec.Module} (sig : StringDecEqSignature m) :
    StringDecEqRequestDomain m := by
  intro req wf name
  obtain ⟨_, d, found, _, params, type, io, mode, env, bind⟩ := wf
  rw [name, sig.present] at found
  cases found
  rw [name, sig.privateIO] at io
  rw [name, sig.ownedResult] at mode
  rw [sig.result] at type
  obtain ⟨p, q, eq, bp, bq, pty, qty⟩ := sig.params
  rw [eq] at params
  rw [params] at bind
  obtain ⟨i, j, args⟩ := two_object_args pty qty bind
  refine ⟨io.symm, ?_, .heap i, .heap j, args⟩
  simp [stringEqRequestShape, name, (Option.some.inj type).symm, mode.symm,
    params, stringPairParams, bp, bq]

private theorem stringReply (name : Name) (args : Array ConcreteValue) (mem : MemoryState)
    (w : Nat) :
    (∃ s, stringDecEqTargetOracle name args mem w = .refuse s) ∨
      ∃ v, stringDecEqTargetOracle name args mem w = .ok v mem w none := by
  unfold stringDecEqTargetOracle
  split
  · obtain ⟨xs⟩ := args
    match xs with
    | [x, y] =>
      cases x <;> cases y <;> try exact .inl ⟨_, rfl⟩
      rename_i i j
      let clean := fun reply : TargetReply =>
        (∃ s, reply = .refuse s) ∨ ∃ v, reply = .ok v mem w none
      change clean (match readStringPayload mem i, readStringPayload mem j with
        | .ok u, .ok v => .ok (.word32 (Word32.ofUInt8 (if u == v then 1 else 0))) mem w none
        | _, _ => .refuse "String.decEq: expected two live String objects")
      cases readStringPayload mem i <;> cases readStringPayload mem j <;>
        first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩
    | [] => exact .inl ⟨_, rfl⟩
    | [_] => exact .inl ⟨_, rfl⟩
    | _ :: _ :: _ :: _ => exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-- This oracle pair neither exhausts nor advances the heap cursor.
Refusals for other names and malformed arguments are included. -/
theorem stringDecEq_frugal {m : Spec.Module} {H : HeapRelation} :
    Frugal m H stringDecEqMeaning stringDecEqTargetOracle := by
  intro req h mem am args w _ _ _
  constructor
  · intro e
    rcases stringReply req.name args mem w with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> intro h <;> cases h
  · intro v h' w' report x mem' z e a b
    have source : h' = h := by
      unfold stringDecEqMeaning at a
      split at a
      · split at a <;> cases a
        rfl
      · contradiction
    have target : mem' = mem := by
      rcases stringReply req.name args mem w with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq] at b <;> cases b
      rfl
    rw [source, target]
    exact Nat.le_refl _

/-- The two-borrowed-object signature suffices for an admissible, frugal
host pair for the fixed String equality table on the live address domain. -/
theorem StringDecEqSignature.hosts {m : Spec.Module} (sig : StringDecEqSignature m)
    (tables : ClosureTables) :
    Hosts m stringDecEqPrimitives (LiveMappedHeapRel tables)
      stringDecEqMeaning stringDecEqTargetOracle ∧
    Frugal m (LiveMappedHeapRel tables) stringDecEqMeaning stringDecEqTargetOracle :=
  ⟨⟨stringDecEqPrimitives.admissible m, fun _ _ _ _ _ => rfl,
    stringDecEqOracleRel_liveMapped sig.domain⟩, stringDecEq_frugal⟩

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

/-- The dead-alias counterexample's live and dead requests are both
well-formed from one general two-borrowed-String declaration. -/
theorem noStringOracleRel_deadAlias_fromSignature
    {tables : ClosureTables} {h : Spec.Heap .bits32} {mem : MemoryState}
    {addrMap : AddrMap} (heapRel : HeapRel tables h mem addrMap)
    {i : Spec.Location} {c : Spec.HeapCell .bits32} {value : String}
    (live : Spec.live h i = .ok c) (string : c.object = .string value)
    {m : Spec.Module} (sig : StringDecEqSignature m) :
    ¬ ∃ tgt, OracleRel m (HeapRel tables) stringDecEqMeaning tgt := by
  let req := sig.request i i
  obtain ⟨p, q, paramsEq, pBorrow, qBorrow, _, _⟩ := sig.params
  have name : req.name = ``String.decEq := rfl
  have result : req.result = .scalar .uint8 := rfl
  have resultMode : req.resultMode = .owned := rfl
  have params : ∃ p q, req.params = #[p, q] ∧ p.borrow = true ∧ q.borrow = true :=
    ⟨p, q, by simpa [req, StringDecEqSignature.request] using paramsEq,
      pBorrow, qBorrow⟩
  have liveWf : ({ req with args := #[.object (.heap i), .object (.heap i)] } :
      Spec.Request .bits32).wellFormed m := by
    simpa [req, StringDecEqSignature.request] using sig.request_wellFormed i i
  have deadWf : ({ req with args := #[.object (.heap h.size), .object (.heap h.size)] } :
      Spec.Request .bits32).wellFormed m := by
    simpa [req, StringDecEqSignature.request] using sig.request_wellFormed h.size h.size
  exact noStringOracleRel_deadAlias heapRel live string name result resultMode
    params liveWf deadWf

/-! This is the actual checked consumer of the concrete reader bridge. -/
#print axioms stringDecEqTarget_live
#print axioms stringDecEqLiveAgreement
#print axioms stringDecEqOracleRel_liveMapped

end Fir.Compiler.Primitives
