module

public import FirTalos.Binary.ArraySlotRead
public import FirTalos.Binary.LinkerArrayWriteFull
public import Fir.Compiler.ArrayHost
public import Fir.Compiler.ArrayWriteHost
public import Fir.Compiler.Contract

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushInput

open Lean Wasm
open Fir.LeanIR Fir.LeanIR.Spec
open Fir.Compiler Fir.Compiler.Primitives
open Fir.Compiler.Contract
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking
open FirTalos.ResidentArrayReads (HeaderAt)

private theorem pair_target_mem {α β : Type} {R : Spec.Param → α → β → Prop}
    {left : List (Spec.Param × α)} {right : List (Spec.Param × β)}
    (pairs : Pairs R left right) {p : Spec.Param} {target : β}
    (member : (p, target) ∈ right) :
    ∃ source, (p, source) ∈ left ∧ R p source target := by
  induction pairs with
  | nil => simp at member
  | @cons p0 source0 target0 left right rel tail ih =>
    rcases List.mem_cons.mp member with head | rest
    · cases head
      exact ⟨source0, by simp, rel⟩
    · obtain ⟨source, sourceMem, related⟩ := ih rest
      exact ⟨source, by simp [sourceMem], related⟩

/-- Source and binary facts for one accepted, typed `Array.push` plan. -/
structure Facts (start g : Nat) (a : Store Host) (b : Store Unit)
    (h : Spec.Heap .bits32) (am : AddrMap) (source pushedWord : Word32)
    (planExclusive : Bool) where
  loc : Spec.Location
  cell : Spec.HeapCell .bits32
  elems : Array (Spec.Value .bits32)
  pushed : Spec.Value .bits32
  receiver : Spec.Value .bits32
  receiver_eq : receiver = .object (.heap loc)
  cell_at : h[loc]? = some cell
  live : cell.live = true
  array : cell.object = .array elems
  mapped : am loc = some source
  pushed_rel : SpecObjectRel am pushedWord pushed
  pushed_live : LiveValue h pushed
  receiver_live : LiveValue h receiver
  alive : ∀ x ∈ elems, LiveValue h x
  header : Header
  header_read : a.host.runtime.heap.readLiveHeader source = .ok header
  header_at : HeaderAt b.mem (UInt32.ofNat source.value) header
  region : ClosureRegion a.host.runtime.heap source header
  size : header.aux1.toNat = elems.size
  size_le_capacity : elems.size ≤ header.aux2.toNat
  capacity : header.kind = .opaque ∧ header.aux0 = residentArrayMarker ∧
    header.aux3 = 0 ∧
    header.allocationBytes.toNat = residentArrayAllocationBytes header.aux2.toNat
  words : Array Word32
  host_words : readArrayWords a.host.runtime.heap source elems.size = some words
  words_size : words.size = elems.size
  slot : ∀ (i : Nat) (x : Spec.Value .bits32), elems[i]? = some x →
    ∃ w, words[i]? = some w ∧ SpecObjectRel am w x ∧
      a.host.runtime.heap.memory.readWord32 (source.value + headerBytes + 4 * i) = .ok w ∧
      b.mem.read32 (UInt32.ofNat (source.value + headerBytes + 4 * i)) = UInt32.ofNat w.value
  exclusive : header.refCount = 1 ↔ cell.exclusive = true
  plan_exclusive : planExclusive = cell.exclusive

/-- Transfer an accepted concrete push plan to its source array, exact header,
and linked slot reads. The only array argument shape used here comes from the
`planWrite` equation itself. -/
theorem of_planWrite {start g : Nat} {m : Spec.Module} {q : Request .bits32}
    {args : Array ConcreteValue} {a : Store Host} {b : Store Unit}
    {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}
    {source pushedWord : Word32} {planExclusive : Bool}
    (sv : StoreView start g a b)
    (memRel : MemRel true tables h a.host.runtime.heap am)
    (wf : q.wellFormed m)
    (liveArgs : LiveArgs h q.args)
    (values : TraceRel (SpecValueRel am) args q.args)
    (hostPlan : planWrite (hostWriteReader a.host.runtime.heap) .push
      (q.params.toList.zip args.toList) =
      some (.push (.word32 source) (.word32 pushedWord) planExclusive)) :
    Nonempty (Facts start g a b h am source pushedWord planExclusive) := by
  rcases wf with ⟨_, _, _, _, params, _, _, _, env, typed⟩
  have pairRel : Pairs (Typed h am) (q.params.toList.zip args.toList)
      (q.params.toList.zip q.args.toList) := typed_pairs liveArgs typed values
  have plans := planWrite_agree (hostWrite_agree memRel.1) .push pairRel
  generalize hpx : planWrite (hostWriteReader a.host.runtime.heap) .push
      (q.params.toList.zip args.toList) = px at plans
  generalize hpy : planWrite (sourceWriteReader h) .push
      (q.params.toList.zip q.args.toList) = py at plans
  cases plans with
  | none => simp [hostPlan] at hpx
  | alloc _ => simp [hostPlan] at hpx
  | @push aC aS vC vS excl relArr relVal =>
    have hostEq : some (WritePlan.push (.word32 source) (.word32 pushedWord) planExclusive) =
        some (WritePlan.push aC vC excl) := by
      simpa [hostPlan] using hpx
    have hostPlanEq := Option.some.inj hostEq
    cases hostPlanEq
    obtain ⟨_, p0, arg0, p1, p2, _, zipEq, _, _, _, isWord, arrayRead⟩ :=
      planWrite_push hpy
    obtain ⟨⟨loc, cell, elems⟩, arrayAt, arrayPair⟩ := Option.map_eq_some_iff.mp arrayRead
    cases arrayPair
    obtain ⟨receiverEq, cellAt, cellLive, cellArray⟩ := arrayCellAt_some arrayAt
    have receiverRel : SpecValueRel am (.word32 source) (.object (.heap loc)) := by
      simpa [receiverEq] using relArr.1
    have mapped : am loc = some source := by
      cases receiverRel with
      | heap _ _ map _ => exact map
    have sourceMem : (p2, vS) ∈ q.params.toList.zip q.args.toList := by
      rw [zipEq]
      simp
    obtain ⟨_, _, typedAt⟩ := pair_target_mem pairRel sourceMem
    have pushedNotScalar : ∀ x, vS ≠ .scalar x := by
      intro x
      exact Fir.Wasm.Concrete.SpecHeap.not_scalar isWord x
    have pushedRel : SpecObjectRel am pushedWord vS :=
      relVal.1.toObjectRel pushedNotScalar
    obtain ⟨words, hdr, read, kind, mark, res0, size, cap, alloc, limit,
      readWords, wordsSize, wordRel, memElems⟩ :=
      readArrayWords_of_rel memRel.1 cellAt cellLive cellArray mapped
    have hostWordsByteEq : ∀ (i : Nat) (x : Spec.Value .bits32), elems[i]? = some x →
        ∃ w, words[i]? = some w ∧ SpecObjectRel am w x ∧
          a.host.runtime.heap.memory.readWord32 (source.value + headerBytes + 4 * i) = .ok w ∧
          b.mem.read32 (UInt32.ofNat (source.value + headerBytes + 4 * i)) = UInt32.ofNat w.value := by
      intro i x at_
      obtain ⟨wWords, wordsAt, relWords⟩ := wordRel i x at_
      obtain ⟨wHost, hostRead, relHost⟩ := memElems i x at_
      have wordsEq : wWords = wHost := SpecObjectRel.unique relWords relHost
      subst wHost
      have wasmRead := FirTalos.Binary.ArraySlotRead.readSlot sv memRel cellAt cellLive
        cellArray mapped at_ relHost
      refine ⟨wWords, wordsAt, relWords, ?_, ?_⟩
      · simpa [Fir.Wasm.Concrete.target] using hostRead
      · simpa using wasmRead
    have pushedLive : LiveValue h vS :=
      LiveArgs.value typedAt.2.1 (Array.mem_singleton.mpr rfl)
    have receiverMember : .object (.heap loc) ∈ q.args := by
      have receiverPair : (p1, aS) ∈ q.params.toList.zip q.args.toList := by
        rw [zipEq]
        simp
      have argListMember : aS ∈ q.args.toList :=
        (List.of_mem_zip receiverPair).2
      have argMember : aS ∈ q.args := Array.mem_toList_iff.mp argListMember
      simpa [receiverEq] using argMember
    have receiverLive : LiveValue h (.object (.heap loc)) :=
      LiveArgs.value liveArgs receiverMember
    have elemsLive : ∀ x ∈ elems, LiveValue h x := by
      intro x member child points
      have reach : Spec.Reachable h q.args child :=
        .field (.root receiverMember rfl) cellAt cellLive (by rw [cellArray]; exact member) points
      exact liveArgs child reach
    have rc : SpecRcRel hdr cell := by
      obtain ⟨hdr0, read0, _, rc0, _⟩ := memRel.1.at_live cellAt cellLive mapped
      cases Except.ok.inj (read0.symm.trans read)
      exact rc0
    have persistentZero : hdr.persistent = true → hdr.refCount = 0 :=
      (memRel.2.headers.header loc cell source hdr cellAt cellLive mapped read).2.2
    have exclusiveEq : hdr.refCount = 1 ↔ cell.exclusive = true := by
      constructor
      · intro refOne
        rcases rc with ⟨pers, frozen, persistentCase | frozenCase | normalCase⟩
        · have hdrPersistent : hdr.persistent = true := by
            rw [pers, persistentCase.1]
          have zero := persistentZero hdrPersistent
          have impossible : (0 : UInt32) = 1 := zero.symm.trans refOne
          exact False.elim (by cases impossible)
        · have hdrFrozen : hdr.isFrozen = true := by rw [frozen, frozenCase.2]
          exact False.elim ((Header.refCount_ne_one_of_isFrozen hdrFrozen) refOne)
        · rcases normalCase with ⟨cellPersistent, cellFrozen, oneLe, leBound, sameCount⟩
          have countNat : hdr.refCount.toNat = 1 := by simp [refOne]
          have cellCount : cell.rc = 1 := by omega
          simp [HeapCell.exclusive, cellLive, cellPersistent, cellFrozen, cellCount]
      · intro cellExclusive
        have parts : (cell.persistent = false ∧ cell.frozen = false) ∧ cell.rc = 1 := by
          simpa [HeapCell.exclusive, cellLive] using cellExclusive
        rcases parts with ⟨⟨cellPersistent, cellFrozen⟩, cellCount⟩
        rcases rc with ⟨pers, frozen, persistentCase | frozenCase | normalCase⟩
        · have : cell.persistent = true := persistentCase.1
          rw [cellPersistent] at this
          cases this
        · have : cell.frozen = true := frozenCase.2
          rw [cellFrozen] at this
          cases this
        · rcases normalCase with ⟨_, _, _, _, sameCount⟩
          have countNat : hdr.refCount.toNat = 1 := by rw [sameCount, cellCount]
          exact UInt32.toNat_inj.mp (by simpa using countNat)
    have region := FirTalos.Binary.ArraySlotRead.region_of_live memRel
      cellAt cellLive mapped read
    have hdrAt : HeaderAt b.mem (UInt32.ofNat source.value) hdr := by
      exact FirTalos.Linking.readHeader sv region
    exact ⟨{
      loc := loc
      cell := cell
      elems := elems
      pushed := vS
      receiver := .object (.heap loc)
      receiver_eq := rfl
      cell_at := cellAt
      live := cellLive
      array := cellArray
      mapped := mapped
      pushed_rel := pushedRel
      pushed_live := pushedLive
      receiver_live := receiverLive
      alive := elemsLive
      header := hdr
      header_read := read
      header_at := hdrAt
      region := region
      size := size
      size_le_capacity := cap
      capacity := ⟨kind, mark, res0, alloc⟩
      words := words
      host_words := readWords
      words_size := wordsSize
      slot := hostWordsByteEq
      exclusive := exclusiveEq
      plan_exclusive := by rfl
    }⟩
  | @pop aC aS sz excl relArr => simp [hostPlan] at hpx
  | @set aC aS vC vS i excl relArr relVal => simp [hostPlan] at hpx
  | @swap aC aS i j excl relArr => simp [hostPlan] at hpx

end FirTalos.Binary.ArrayPushInput
