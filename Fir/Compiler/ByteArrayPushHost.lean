module

public import Fir.Compiler.ByteArrayWriteHost
public import Fir.Compiler.OwnedArguments
public import Fir.Wasm.Emit.ResidentByteArray

/-!
# Capacity-preserving byte array push host

Implements the released-block-aware Wasm32 host for `ByteArray.push`,
matching `ResidentByteArray.pushFunctionFor .trusted`:
- Exclusive in-place reuse when `size + 1 ≤ capacity`, `!persistent`,
  `!isFrozen`, and `refCount == 1`.
- Otherwise allocates a fresh block with `sharedGrowthCapacity (size + 1)`
  via `allocateIn` (clamped to `maxContainerBytes`, or marked exhaustion if
  `size + 1 > maxContainerBytes` or memory runs out), copies the payload plus
  the appended byte, and releases the consumed input via `releaseOnce`.

All proofs about result values, unchanged arguments, and memory growth are
independent of program `Ownership` / `Owned` invariants.
-/

@[expose] public section

set_option autoImplicit false

namespace Fir.Compiler.Primitives

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm.Concrete hiding ObjectKind
open Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.ResidentContainerLayout (byteArrayMarker maxContainerBytes)
open Fir.Wasm.Emit.ResidentByteArray (sharedGrowthCapacity)

/-! ## General byte-array allocation with explicit capacity -/

/-- Allocate a live resident `ByteArray` storing `b` with physical capacity
`capacity` (zeroing spare capacity and alignment tail). Oversized capacities
fail via `containerExtent`. -/
def allocateByteArrayWithCapacity (b : ByteArray) (capacity : Nat) (s : MemoryState) :
    Except ConcreteError (MemoryState × Word32) := do
  let (s, a) ← liftMemory <| s.allocateObject .byteArray
    (containerExtent capacity) false byteArrayMarker
    (UInt32.ofNat b.size) (UInt32.ofNat capacity) 0
  let memory ← liftMemory <| writeStringBytes s.memory a.value 0 b.data.toList
  return ({ s with memory }, a)

/-- Capacity chosen on the grow/copy path of `ByteArray.push` (and non-exact
`ByteArray.copySlice`): `sharedGrowthCapacity newSize` when `newSize` fits
`maxContainerBytes`, else `newSize` (which triggers exhaustion via `containerExtent`). -/
def byteArrayGrowthCapacity (newSize : Nat) : Nat :=
  if newSize ≤ maxImmediatePayload then sharedGrowthCapacity newSize else newSize

theorem maxContainerBytes_eq_maxImmediatePayload :
    maxContainerBytes = maxImmediatePayload := rfl

theorem byteArrayGrowthCapacity_ge (n : Nat) : n ≤ byteArrayGrowthCapacity n := by
  unfold byteArrayGrowthCapacity sharedGrowthCapacity
  rw [maxContainerBytes_eq_maxImmediatePayload]
  split <;> omega

theorem byteArrayGrowthCapacity_le_double (n : Nat) :
    byteArrayGrowthCapacity n ≤ 2 * n := by
  unfold byteArrayGrowthCapacity sharedGrowthCapacity
  split <;> omega

theorem byteArrayGrowthCapacity_reserve_le (b : ByteArray) :
    byteArrayReserveBytes (byteArrayGrowthCapacity b.size) ≤ objectBytes (.byteArray b) := by
  unfold byteArrayReserveBytes objectBytes
  by_cases hFit : b.size ≤ maxImmediatePayload
  · have hCap : byteArrayGrowthCapacity b.size ≤ maxImmediatePayload := by
      unfold byteArrayGrowthCapacity sharedGrowthCapacity
      rw [ite_eq_left hFit, maxContainerBytes_eq_maxImmediatePayload]
      exact Nat.min_le_right _ _
    rw [containerExtent_eq hCap]
    have hDbl := byteArrayGrowthCapacity_le_double b.size
    simp only [align8, headerBytes]; omega
  · have hEq : byteArrayGrowthCapacity b.size = b.size := by
      unfold byteArrayGrowthCapacity; rw [ite_eq_right hFit]
    rw [hEq]
    have hExt := containerExtent_le_double b.size
    simp only [align8, headerBytes]; omega

private theorem allocateByteArrayWithCapacity_small {b : ByteArray} {capacity : Nat}
    {s t : MemoryState} {a : Word32}
    (ok : allocateByteArrayWithCapacity b capacity s = .ok (t, a)) :
    capacity ≤ maxImmediatePayload := by
  unfold allocateByteArrayWithCapacity at ok
  cases block : s.allocateObject .byteArray (containerExtent capacity) false
      byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat capacity) 0 with
  | error => rw [block] at ok; cases ok
  | ok pair =>
    obtain ⟨_, raw, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ block
    have within := (MemoryState.allocate_spec _ _ _ _ raw).endWithinAddressSpace
    rw [align8_align8] at within
    have extent := align8_ge (headerBytes + containerExtent capacity)
    have : 0 < headerBytes := by decide
    exact containerExtent_small (by omega)

theorem byteArrayWithCapacity_fresh (tables : ClosureTables) (am : AddrMap) (size : Nat)
    (b : ByteArray) (capacity : Nat) (hFit : b.size ≤ capacity) :
    Fresh tables am size (byteArrayReserveBytes capacity) (.byteArray b)
      (allocateByteArrayWithCapacity b capacity) where
  known _ member := by simp [HeapObject.fields] at member
  made {h s t a} rel _ ok := by
    have short : capacity ≤ maxImmediatePayload := allocateByteArrayWithCapacity_small ok
    unfold allocateByteArrayWithCapacity at ok
    rw [containerExtent_eq short] at ok
    cases block : s.allocateObject .byteArray capacity false
        byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat capacity) 0 with
    | error => rw [block] at ok; cases ok
    | ok pair =>
      obtain ⟨mid, a'⟩ := pair
      rw [block] at ok
      simp only [liftMemory, Bind.bind, Except.bind] at ok
      cases write : writeStringBytes mid.memory a'.value 0 b.data.toList with
      | error => rw [write] at ok; cases ok
      | ok memory =>
        rw [write] at ok
        cases ok
        have extent := MemoryState.allocateObject_extent block
        have start := rel.frontier.allocateObject_address block
        have midValid := rel.frontier.allocateObject block
        have grow := rel.frontier.allocateObject_prefixExtension block
        have room := align8_ge (headerBytes + capacity)
        have bLen : b.data.toList.length = b.size := rfl
        have inside : a.value + headerBytes + 0 + b.data.toList.length ≤ mid.heapCursor := by omega
        have post := writeStringBytes_post mid.memory memory a.value 0 b.data.toList
          (Nat.le_trans inside midValid.cursorInBounds) write
        have header := (mid.readLiveHeader_of_writeStringBytes memory a b.data.toList post).trans
          (MemoryState.readLiveHeader_of_allocateObject_eq_ok _ _ _ _ _ _ _ _ _ _ block)
        obtain ⟨raw, rawAlloc, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ block
        have within := (MemoryState.allocate_spec _ _ _ _ rawAlloc).endWithinAddressSpace
        rw [align8_align8] at within
        have word : wordModulus = UInt32.size := rfl
        have heap : a.classify = .heap :=
          (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ header).1
        have aNe0 : a.value ≠ 0 := by
          intro zero; simp [Word32.classify, zero] at heap
        have hHdrPos : 0 < headerBytes := by decide
        have total : (UInt32.ofNat (align8 (headerBytes + capacity))).toNat =
            align8 (headerBytes + capacity) := UInt32.toNat_ofNat_of_lt' (by omega)
        have capNat : (UInt32.ofNat capacity).toNat = capacity :=
          UInt32.toNat_ofNat_of_lt' (by omega)
        have sizeNat : (UInt32.ofNat b.size).toNat = b.size :=
          UInt32.toNat_ofNat_of_lt' (by omega)
        have allocBytesEq : byteArrayReserveBytes capacity = align8 (headerBytes + capacity) := by
          unfold byteArrayReserveBytes; rw [containerExtent_eq short]
        have spent : mid.heapCursor = s.heapCursor + byteArrayReserveBytes capacity := by
          rw [extent, start, allocBytesEq]
        refine ⟨⟨midValid.writeStringBytes inside write,
          ⟨grow.cursor, Nat.le_trans grow.memorySize (Nat.le_of_eq post.size.symm), fun byte before =>
            (post.byteFrame byte (.inl (by omega))).trans (grow.readByte byte before)⟩,
          Nat.le_of_eq start.symm, heap,
          ⟨_, header, ?_, SpecRcRel.fresh _ _ rfl rfl rfl rfl rfl,
            rfl, rfl, sizeNat, ?_, ?_, rfl, ?_, ?_⟩,
          spent⟩, ?_⟩
        · change a.value + (UInt32.ofNat _).toNat ≤ mid.heapCursor
          rw [total]; omega
        · change b.size ≤ (UInt32.ofNat capacity).toNat
          rw [capNat]; exact hFit
        · change (UInt32.ofNat capacity).toNat ≤ maxImmediatePayload
          rw [capNat]; exact short
        · change headerBytes + (UInt32.ofNat capacity).toNat ≤ (UInt32.ofNat _).toNat
          rw [total, capNat]; omega
        · intro i x at_
          simpa only [Nat.add_zero] using post.byteAt i x at_
        · intro hdr' read'
          cases Except.ok.inj (read'.symm.trans header)
          have exactMid := Header.ExactWords.ofAllocateObject block
          have exactOut :=
            exactWords_of_bytes_eq (s := mid) (t := { mid with memory }) exactMid fun off lo hi =>
              post.byteFrame off (.inl (by omega))
          refine ⟨exactOut, ?_, trivial⟩
          intro bad; cases bad
  enough {h s} rel room := by
    have hHdrPos : 0 < headerBytes := by decide
    have short : containerExtent capacity = capacity := by
      refine containerExtent_eq (containerExtent_small ?_)
      have := align8_ge (headerBytes + containerExtent capacity)
      unfold byteArrayReserveBytes at room; omega
    have cost : byteArrayReserveBytes capacity = align8 (headerBytes + capacity) := by
      unfold byteArrayReserveBytes; rw [short]
    have pos := align8_ge (headerBytes + capacity)
    have budget : s.AddressSpaceBudget (byteArrayReserveBytes capacity) := ⟨rel.cursorPos, by omega⟩
    obtain ⟨mid, a, block⟩ := s.allocateObject_eq_ok_of_capacity .byteArray capacity false
      byteArrayMarker (UInt32.ofNat b.size) (UInt32.ofNat capacity) 0
      rel.frontier.cursorAligned (budget.allocationCapacity (by rw [cost, align8_align8]; exact Nat.le_refl _))
    have extent := MemoryState.allocateObject_extent block
    have inside := (rel.frontier.allocateObject block).cursorInBounds
    have bLen : b.data.toList.length = b.size := rfl
    obtain ⟨memory, write, _⟩ := writeStringBytes_spec mid.memory a.value 0 b.data.toList (by omega)
    refine ⟨({ mid with memory }, a), ?_⟩
    unfold allocateByteArrayWithCapacity
    rw [short, block]
    simp only [liftMemory, Bind.bind, Except.bind, write, pure, Except.pure]

/-! ## Single leaf release (matching `releaseConsumedTrusted`) -/

/-- Release one leaf heap address, updating `released` (identical to one step of
`releaseWords` / `releaseOnce`). -/
def releaseByteArray (s : MemoryState) (a : Word32) : Except ConcreteError MemoryState :=
  (releaseOnce (s, s.released) a true).map fun (t, blocks) => { t with released := blocks }

theorem releaseByteArray_related {tables : ClosureTables} {h k : Heap .bits32}
    {s : MemoryState} {am : AddrMap} {a : Word32} {l : Location} {b : ByteArray} {c : HeapCell .bits32}
    (rel : MemRel true tables h s am) (val : SpecObjectRel am a (.object (.heap l)))
    (cell : h[l]? = some c) (obj : c.object = .byteArray b)
    (ok : releaseAll h [l] = .ok k) :
    ∃ t, releaseByteArray s a = .ok t ∧ MemRel true tables k t am ∧ t.heapCursor = s.heapCursor := by
  have noFields : c.object.fields = #[] := by rw [obj]; rfl
  rw [releaseAll_cons cell noFields] at ok
  cases hDrop : drop c with
  | none => rw [hDrop] at ok; cases ok
  | some d =>
    rw [hDrop] at ok
    cases ok
    have step : release h (.object (.heap l)) = .ok (h.setIfInBounds l d) := by
      rw [release_leaf cell noFields, hDrop]
    have alive : c.live = true := (drop_same hDrop).2.2.2.1
    obtain ⟨heaps, free⟩ := rel
    obtain ⟨t, blocks, ran, cursor, next, ⟨headers, numbers⟩, free'⟩ :=
      heaps.dec_blocks (CountStable.and (CanonicalFrom.stable (low := 0)) Numbers.stable)
        ⟨free.headers, free.numbers⟩ free.blocks val step
    cases val with
    | heap _ _ map heap =>
    obtain ⟨hdr, read, _, _, objRel⟩ := heaps.at_live cell alive map
    have kind : hdr.kind = .byteArray := by
      simp only [ObjectRel, obj] at objRel; exact objRel.1
    have ranEmpty : releaseOnce (s, s.released) a true = .ok (t, blocks) := by
      have owned : readOwnedReferences s a hdr tables.descriptors = .ok [] := by
        unfold readOwnedReferences; rw [kind]
      have owned' : readOwnedReferences s a hdr #[] = .ok [] := by
        unfold readOwnedReferences; rw [kind]
      unfold releaseOnce at ran ⊢
      simp only [releaseFuel, heap, read, decrementReferenceOnceFuel, liftMemory,
        bind, Except.bind, owned, owned', List.foldlM_nil] at ran ⊢
      exact ran
    refine ⟨{ t with released := blocks }, ?_,
      ⟨next.withReleased blocks, Free.withReleased ⟨free', headers, numbers⟩ blocks⟩, cursor⟩
    unfold releaseByteArray
    rw [ranEmpty]; rfl

/-! ## Exclusive in-place push -/

/-- Exclusive in-place push: append `val` at `a + headerBytes + size` and
bump `aux1` to `size + 1`. -/
def pushInPlace (s : MemoryState) (a : Word32) (val : UInt8) :
    Except ConcreteError MemoryState := do
  let hdr ← liftMemory <| s.readLiveHeader a
  let mem1 ← liftMemory <| s.memory.writeByte (a.value + headerBytes + hdr.aux1.toNat) val
  let s1 : MemoryState := { s with memory := mem1 }
  writeLiveHeader s1 a { hdr with aux1 := UInt32.ofNat (hdr.aux1.toNat + 1) }

private theorem pushInPlace_spec {s : MemoryState} {a : Word32} {hdr : Header}
    {b : ByteArray} (val : UInt8)
    (valid : s.FrontierInvariant)
    (read : s.readLiveHeader a = .ok hdr)
    (limit : a.value + hdr.allocationBytes.toNat ≤ s.heapCursor)
    (sz : hdr.aux1.toNat = b.size)
    (fit : b.size + 1 ≤ hdr.aux2.toNat)
    (allocFits : headerBytes + hdr.aux2.toNat ≤ hdr.allocationBytes.toNat) :
    ∃ t, pushInPlace s a val = .ok t ∧
      t.heapCursor = s.heapCursor ∧
      t.released = s.released ∧
      t.memory.size = s.memory.size ∧
      t.FrontierInvariant ∧
      t.readLiveHeader a = .ok { hdr with aux1 := UInt32.ofNat (b.size + 1) } ∧
      ({ hdr with aux1 := UInt32.ofNat (b.size + 1) } : Header).ExactWords t.memory a ∧
      t.memory.readByte (a.value + headerBytes + b.size) = .ok val ∧
      (∀ p, p < a.value ∨ a.value + hdr.allocationBytes.toNat ≤ p →
        t.memory.readByte p = s.memory.readByte p) ∧
      (∀ i, i < b.size →
        t.memory.readByte (a.value + headerBytes + i) = s.memory.readByte (a.value + headerBytes + i)) := by
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have cursorBound := valid.cursorInBounds
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat := facts.2.2.2.1
  have hPosLt : a.value + headerBytes + b.size < s.memory.size := by omega
  have hWriteByte : s.memory.writeByte (a.value + headerBytes + b.size) val =
      .ok (s.memory.set (a.value + headerBytes + b.size) val hPosLt) := by
    unfold LinearMemory.writeByte; rw [dite_eq_left hPosLt]
  let mem1 : LinearMemory := s.memory.set (a.value + headerBytes + b.size) val hPosLt
  have hMem1Sz : mem1.size = s.memory.size := Array.size_set hPosLt
  have hHdrBound : a.value + headerBytes ≤ mem1.size := by omega
  let hdr' : Header := { hdr with aux1 := UInt32.ofNat (b.size + 1) }
  obtain ⟨mem2, hWriteHdr, _⟩ := Header.write_spec mem1 a hdr' hHdrBound
  have hMem2Sz : mem2.size = mem1.size := Header.write_preserves_size mem1 mem2 a hdr' hHdrBound hWriteHdr
  have hMem2Sz0 : mem2.size = s.memory.size := hMem2Sz.trans hMem1Sz
  have hOk : pushInPlace s a val = .ok { s with memory := mem2 } := by
    unfold pushInPlace writeLiveHeader
    simp only [liftMemory, read, sz, hWriteByte, Bind.bind, Except.bind]
    have hW : Header.write (s.memory.set (a.value + headerBytes + b.size) val hPosLt) a
        { hdr with aux1 := UInt32.ofNat (b.size + 1) } = .ok mem2 := hWriteHdr
    simp only [hW, pure, Except.pure]
  have hByteFrame : ∀ p, p < a.value ∨ a.value + hdr.allocationBytes.toNat ≤ p →
      mem2.readByte p = s.memory.readByte p := by
    intro p hOut
    have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 a hdr' p hHdrBound hWriteHdr (by omega)
    rw [h1]
    unfold LinearMemory.readByte
    have hNe : a.value + headerBytes + b.size ≠ p := by omega
    simp only [mem1, Array.getElem?_set_ne hPosLt hNe, hMem1Sz]
  have hOldPayload : ∀ i, i < b.size →
      mem2.readByte (a.value + headerBytes + i) = s.memory.readByte (a.value + headerBytes + i) := by
    intro i hi
    have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 a hdr' (a.value + headerBytes + i)
      hHdrBound hWriteHdr (by omega)
    rw [h1]
    unfold LinearMemory.readByte
    have hNe : a.value + headerBytes + b.size ≠ a.value + headerBytes + i := by omega
    simp only [mem1, Array.getElem?_set_ne hPosLt hNe, hMem1Sz]
  have hNewByte : mem2.readByte (a.value + headerBytes + b.size) = .ok val := by
    have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 a hdr' (a.value + headerBytes + b.size)
      hHdrBound hWriteHdr (by omega)
    rw [h1]
    unfold LinearMemory.readByte
    simp only [mem1, Array.getElem?_set_self hPosLt]
  have hValid2 : ({ s with memory := mem2 } : MemoryState).FrontierInvariant :=
    ⟨valid.cursorAligned, by simpa [hMem2Sz0] using valid.cursorInBounds,
      fun p hp1 hp2 => by
        dsimp only at hp1 hp2
        have hOut : p < a.value ∨ a.value + hdr.allocationBytes.toNat ≤ p := .inr (by omega)
        have hEq := hByteFrame p hOut
        have hLt0 : p < s.memory.size := by omega
        have hOld := valid.unusedZero p hp1 hLt0
        unfold LinearMemory.readByte at hEq
        rw [Array.getElem?_eq_getElem hp2, Array.getElem?_eq_getElem hLt0] at hEq
        rw [Array.getElem?_eq_getElem hp2, Except.ok.inj hEq, ← Array.getElem?_eq_getElem hLt0]
        exact hOld⟩
  have hReadNew : ({ s with memory := mem2 } : MemoryState).readLiveHeader a = .ok hdr' := by
    have hRaw := Header.read_of_write_eq_ok mem1 mem2 a hdr' hHdrBound hWriteHdr
    have hLive : hdr'.live = true := facts.2.2.1
    have hAllocEq : hdr'.allocationBytes = hdr.allocationBytes := rfl
    have hBound2 : a.value + hdr.allocationBytes.toNat ≤ mem2.size := by omega
    unfold MemoryState.readLiveHeader
    simp only [facts.1, hRaw, hLive, hAllocEq,
      show hdr.allocationBytes.toNat ≥ headerBytes from facts.2.2.2.1,
      show hdr.allocationBytes.toNat % target.heapAlignment = 0 from facts.2.2.2.2.1,
      hBound2, decide_true, Bool.and_self, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨{ s with memory := mem2 }, hOk, rfl, rfl, hMem2Sz0, hValid2, hReadNew,
    Header.ExactWords.ofWrite_eq_ok hHdrBound hWriteHdr, hNewByte, hByteFrame, hOldPayload⟩

/-! ## Host reply and refinement -/

/-- The host transition for `ByteArray.push a val` where `a` holds `b`. -/
def byteArrayPushReply (a : Word32) (b : ByteArray) (val : UInt8)
    (s : MemoryState) (w : Nat) : TargetReply :=
  match s.readLiveHeader a with
  | .error _ => .refuse "invalid byte array header"
  | .ok hdr =>
    let newSize := b.size + 1
    if newSize ≤ hdr.aux2.toNat && !hdr.persistent && !hdr.isFrozen && hdr.refCount == 1 then
      match pushInPlace s a val with
      | .ok t => .ok (.word32 a) t w none
      | .error _ => .refuse "in-place push failed"
    else
      let b' := b.push val
      let cap := byteArrayGrowthCapacity newSize
      match place "ByteArray.push" (byteArrayReserveBytes cap)
          (allocateByteArrayWithCapacity b' cap) s w with
      | .ok x t w' r =>
        match releaseByteArray t a with
        | .ok t' => .ok x t' w' r
        | .error _ => .refuse "unsupported ownership"
      | other => other

/-- Target host oracle for `ByteArray.push`. -/
def byteArrayPushHostIn (m : Spec.Module) : TargetOracle := fun f args s w =>
  if f == ``ByteArray.push then
    match m.program.findDecl? f with
    | none => .refuse "undeclared primitive"
    | some d =>
      if (m.metaOf f).resultMode == .owned then
        match d.params.toList, args.toList with
        | [p0, _p1], [.word32 a, _] =>
          if !p0.borrow && isRef (paramType p0) (.word32 a) then
            match contentsAt s d.params args with
            | some [c0, c1] =>
              match (Leaf.read c0 : Option ByteArray), (Leaf.read c1 : Option UInt8) with
              | some b, some val =>
                if (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) then
                  byteArrayPushReply a b val s w
                else .refuse "unsupported result"
              | _, _ => .refuse "unsupported arguments"
            | _ => .refuse "unsupported arguments"
          else .refuse "unsupported ownership"
        | _, _ => .refuse "unsupported arguments"
      else .refuse "unsupported ownership"
  else .refuse "unsupported byte array op"

private theorem drop_of_exclusive {c : HeapCell .bits32}
    (alive : c.live = true) (notPers : c.persistent = false)
    (notFroz : c.frozen = false) (rc1 : c.rc = 1) :
    drop c = some { c with live := false, rc := 0 } := by
  unfold drop
  simp [alive, notPers, notFroz, rc1]

/-- Refinement for `byteArrayPushReply` against allocating `b.push val` and
releasing `l`, independent of `Ownership`/`Owned`. -/
theorem byteArrayPushReply_related {tables : ClosureTables} {h h' : Heap .bits32}
    {s : MemoryState} {am : AddrMap} {l : Location} {a : Word32}
    {c : HeapCell .bits32} {b : ByteArray} (val : UInt8) (w : Nat)
    (rel : MemRel true tables h s am)
    (cell : h[l]? = some c) (alive : c.live = true) (obj : c.object = .byteArray b)
    (map : am l = some a) (aHeap : a.classify = .heap)
    (released : releaseAll (Spec.alloc h (.byteArray (b.push val))).1 [l] = .ok h') :
    (∃ e, byteArrayPushReply a b val s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h') ∨
    ∃ x t am', byteArrayPushReply a b val s w = .ok x t w none ∧ h.size ≤ h'.size ∧ am.Extends am' ∧
      MemRel true tables h' t am' ∧ SpecValueRel am' x (.object (.heap h.size)) ∧
      s.heapCursor ≤ t.heapCursor ∧ t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' := by
  obtain ⟨hdr, read, limit, rcRel, objRel⟩ := rel.heap.at_live cell alive map
  simp only [ObjectRel, obj] at objRel
  obtain ⟨hKind, hMark, hSz, hSzLeCap, hCapMax, hAux3, hAllocFits, hBytes⟩ := objRel
  have hNoFields : c.object.fields = #[] := by rw [obj]; rfl
  have hLtL : l < h.size := (Array.getElem?_eq_some_iff.mp cell).1
  have hCellOld : (Spec.alloc h (.byteArray (b.push val))).1[l]? = some c := by
    change (h.push { object := .byteArray (b.push val) })[l]? = some c
    rw [Array.getElem?_push_lt hLtL, ← Array.getElem?_eq_getElem hLtL]; exact cell
  have hDropped : Dropped [l] (Spec.alloc h (.byteArray (b.push val))).1 h' :=
    releaseAll_dropped (fun i hi => by
      simp only [List.mem_singleton] at hi; subst hi
      exact ⟨c, hCellOld, hNoFields⟩) released
  have hBytesEq : heapBytes h' = heapBytes h + objectBytes (.byteArray (b.push val)) := by
    have h1 := heapBytes_objects hDropped.size fun i x at_ =>
      let ⟨d, there, o, _⟩ := hDropped.cell i x at_
      ⟨d, there, o⟩
    rw [h1, heapBytes_alloc]
  have hSizeEq : h'.size = h.size + 1 := by
    rw [hDropped.size]; simp [Spec.alloc]
  unfold byteArrayPushReply
  rw [read]; dsimp only
  by_cases hReuse : (b.size + 1 ≤ hdr.aux2.toNat && !hdr.persistent && !hdr.isFrozen && hdr.refCount == 1) = true
  · rw [hReuse]; simp only [↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hReuse
    obtain ⟨⟨⟨hFit, hNotPers⟩, hNotFroz⟩, hRc1⟩ := hReuse
    have hCPers : c.persistent = false := rcRel.1.symm.trans hNotPers
    have hCFroz : c.frozen = false := rcRel.2.1.symm.trans hNotFroz
    have hCRc1 : c.rc = 1 := by
      rcases rcRel.2.2 with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, _, _, eq⟩
      · rw [hCPers] at p; cases p
      · rw [hCFroz] at f; cases f
      · rw [← eq, hRc1]; rfl
    rw [releaseAll_cons hCellOld hNoFields, drop_of_exclusive alive hCPers hCFroz hCRc1] at released
    cases released
    obtain ⟨t, hPushOk, hCursorEq, hRelEq, hMemSz, hValidT, hReadNew, hExactNew, hNewByte,
      hByteFrame, hOldPayload⟩ :=
      pushInPlace_spec val rel.heap.frontier read limit hSz hFit hAllocFits
    rw [hPushOk]
    let am' := am.extend h.size a
    have hExt : am.Extends am' := am.extend_extends h.size a rel.heap.fresh
    have hNewMap : am' h.size = some a := am.extend_self h.size a
    have hLNeSz : l ≠ h.size := Nat.ne_of_lt hLtL
    have hNewCellAt : ((Spec.alloc h (.byteArray (b.push val))).1.setIfInBounds l
        { c with live := false, rc := 0 })[h.size]? = some { object := .byteArray (b.push val) } := by
      rw [array_getElem?_setIfInBounds_other _ _ (Ne.symm hLNeSz)]
      simp [Spec.alloc]
    have hAtLDead : ((Spec.alloc h (.byteArray (b.push val))).1.setIfInBounds l
        { c with live := false, rc := 0 })[l]? = some { c with live := false, rc := 0 } := by
      rw [array_getElem?_setIfInBounds_same _ _ (by simp [Spec.alloc]; exact Nat.lt_succ_of_lt hLtL)]
    have hOtherCell : ∀ i, i ≠ l → i ≠ h.size →
        ((Spec.alloc h (.byteArray (b.push val))).1.setIfInBounds l
          { c with live := false, rc := 0 })[i]? = h[i]? := by
      intro i hiL hiSz
      rw [array_getElem?_setIfInBounds_other _ _ hiL]
      change (h.push { object := .byteArray (b.push val) })[i]? = h[i]?
      by_cases hiLt : i < h.size
      · rw [Array.getElem?_push_lt hiLt, Array.getElem?_eq_getElem hiLt]
      · have hGe2 : h.size ≤ i := Nat.le_of_not_lt hiLt
        have hGe1 : (h.push { object := .byteArray (b.push val) }).size ≤ i := by
          rw [Array.size_push]
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hGe2 (Ne.symm hiSz))
        rw [Array.getElem?_eq_none hGe1, Array.getElem?_eq_none hGe2]
    have hPushSize : (b.push val).size = b.size + 1 := by simp [ByteArray.size_push]
    have hWord : wordModulus = UInt32.size := rfl
    have hNewSzNat : (UInt32.ofNat (b.size + 1)).toNat = b.size + 1 := by
      have : maxImmediatePayload < UInt32.size := by decide
      exact UInt32.toNat_ofNat_of_lt' (by omega)
    have hHeapRel : HeapRel tables
        ((Spec.alloc h (.byteArray (b.push val))).1.setIfInBounds l { c with live := false, rc := 0 })
        t am' := by
      refine {
        frontier := hValidT
        cursorPos := by rw [hCursorEq]; exact rel.heap.cursorPos
        domainBound := fun i w hMap => by
          by_cases hi : i = h.size
          · subst hi; simp [Spec.alloc]
          · have hOldMap : am i = some w := by
              unfold am' AddrMap.extend at hMap; rw [ite_eq_right hi] at hMap; exact hMap
            have hDom := rel.heap.domainBound i w hOldMap
            simp [Spec.alloc]; exact Nat.lt_succ_of_lt hDom
        live := fun i ci hAt hLive => by
          by_cases hiL : i = l
          · subst hiL; rw [hAtLDead] at hAt; cases hAt; cases hLive
          · by_cases hiSz : i = h.size
            · subst hiSz; rw [hNewCellAt] at hAt; cases hAt
              refine ⟨a, hNewMap, aHeap, { hdr with aux1 := UInt32.ofNat (b.size + 1) }, hReadNew,
                by rw [hCursorEq]; exact limit,
                ⟨hNotPers, hNotFroz, Or.inr (Or.inr ⟨rfl, rfl, Nat.le_refl 1,
                  by change 1 ≤ stickyRefCountThreshold; decide,
                  by change hdr.refCount.toNat = 1; rw [hRc1]; rfl⟩)⟩,
                hKind, hMark, by simpa [hPushSize] using hNewSzNat,
                by rw [hPushSize]; exact hFit, hCapMax, hAux3, hAllocFits, ?_⟩
              intro j x hj
              have hList : (b.push val).data.toList = b.data.toList ++ [val] := by
                simp [ByteArray.push]
              rw [hList] at hj
              have hLenB : b.data.toList.length = b.size := rfl
              by_cases hjLt : j < b.size
              · rw [List.getElem?_append_left (by omega)] at hj
                rw [hOldPayload j hjLt]
                exact hBytes j x hj
              · have hjEq : j = b.size := by
                  have hLt := (List.getElem?_eq_some_iff.mp hj).1
                  simp [hLenB] at hLt; omega
                subst hjEq
                rw [List.getElem?_append_right (by omega)] at hj
                have hSub : b.size - b.data.toList.length = 0 := by omega
                rw [hSub] at hj
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                subst hj
                exact hNewByte
            · rw [hOtherCell i hiL hiSz] at hAt
              obtain ⟨ai, hMapI, hHeapI, hCellI⟩ := rel.heap.live i ci hAt hLive
              have ⟨hdri, hReadI, _, _, _⟩ := hCellI
              have hDisj := rel.heap.disjoint i l ci c ai a hdri hdr hiL hAt hLive cell alive
                hMapI map hReadI read
              refine ⟨ai, hExt i ai hMapI, hHeapI,
                CellRel.of_bytes_eq hCellI hExt (Nat.le_of_eq hCursorEq.symm) (Nat.le_of_eq hMemSz.symm)
                  fun r hR p hpLo hpHi => ?_⟩
              cases hReadI.symm.trans hR
              exact hByteFrame p (by omega)
        disjoint := fun i j ci cj ai aj hdri hdrj hNe hAtI hLiveI hAtJ hLiveJ hMapI hMapJ hReadI hReadJ => by
          have hiNeL : i ≠ l := by intro e; subst e; rw [hAtLDead] at hAtI; cases hAtI; cases hLiveI
          have hjNeL : j ≠ l := by intro e; subst e; rw [hAtLDead] at hAtJ; cases hAtJ; cases hLiveJ
          by_cases hiSz : i = h.size
          · subst hiSz
            have hjNeSz : j ≠ h.size := Ne.symm hNe
            rw [hOtherCell j hjNeL hjNeSz] at hAtJ
            have hMapJOld : am j = some aj := by
              unfold am' AddrMap.extend at hMapJ; rw [ite_eq_right hjNeSz] at hMapJ; exact hMapJ
            cases hNewMap.symm.trans hMapI
            cases hReadNew.symm.trans hReadI
            obtain ⟨hdrj0, hReadJ0, _⟩ := rel.heap.at_live hAtJ hLiveJ hMapJOld
            have hDisj := rel.heap.disjoint l j c cj a aj hdr hdrj0 (Ne.symm hjNeL)
              cell alive hAtJ hLiveJ map hMapJOld read hReadJ0
            have hMinJ := (MemoryState.PrefixExtension.readLiveHeader_facts s aj hdrj0 hReadJ0).2.2.2.1
            have hSameJ := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadJ0
              fun p hp1 hp2 => hByteFrame p (by omega)
            cases hSameJ.symm.trans hReadJ
            exact hDisj
          · by_cases hjSz : j = h.size
            · subst hjSz
              rw [hOtherCell i hiNeL hiSz] at hAtI
              have hMapIOld : am i = some ai := by
                unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
              cases hNewMap.symm.trans hMapJ
              cases hReadNew.symm.trans hReadJ
              obtain ⟨hdri0, hReadI0, _⟩ := rel.heap.at_live hAtI hLiveI hMapIOld
              have hDisj := rel.heap.disjoint i l ci c ai a hdri0 hdr hiNeL
                hAtI hLiveI cell alive hMapIOld map hReadI0 read
              have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s ai hdri0 hReadI0).2.2.2.1
              have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0
                fun p hp1 hp2 => hByteFrame p (by omega)
              cases hSameI.symm.trans hReadI
              exact hDisj
            · rw [hOtherCell i hiNeL hiSz] at hAtI
              rw [hOtherCell j hjNeL hjSz] at hAtJ
              have hMapIOld : am i = some ai := by
                unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
              have hMapJOld : am j = some aj := by
                unfold am' AddrMap.extend at hMapJ; rw [ite_eq_right hjSz] at hMapJ; exact hMapJ
              obtain ⟨hdri0, hReadI0, _⟩ := rel.heap.at_live hAtI hLiveI hMapIOld
              obtain ⟨hdrj0, hReadJ0, _⟩ := rel.heap.at_live hAtJ hLiveJ hMapJOld
              have hDisjI := rel.heap.disjoint i l ci c ai a hdri0 hdr hiNeL
                hAtI hLiveI cell alive hMapIOld map hReadI0 read
              have hDisjJ := rel.heap.disjoint j l cj c aj a hdrj0 hdr hjNeL
                hAtJ hLiveJ cell alive hMapJOld map hReadJ0 read
              have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s ai hdri0 hReadI0).2.2.2.1
              have hMinJ := (MemoryState.PrefixExtension.readLiveHeader_facts s aj hdrj0 hReadJ0).2.2.2.1
              have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0
                fun p hp1 hp2 => hByteFrame p (by omega)
              have hSameJ := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadJ0
                fun p hp1 hp2 => hByteFrame p (by omega)
              cases hSameI.symm.trans hReadI
              cases hSameJ.symm.trans hReadJ
              exact rel.heap.disjoint i j ci cj ai aj hdri hdrj hNe hAtI hLiveI hAtJ hLiveJ
                hMapIOld hMapJOld hReadI0 hReadJ0 }
    have hFreeRel : Free t.released
        ((Spec.alloc h (.byteArray (b.push val))).1.setIfInBounds l { c with live := false, rc := 0 })
        t am' := by
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨fun rb hRb => by rw [hCursorEq]; exact rel.2.blocks.fits rb (hRelEq ▸ hRb),
          hRelEq ▸ rel.2.blocks.apart, fun rb hRb i ci ai hdri hAtI hLiveI hMapI hReadI => ?_⟩
        have hRb' : rb ∈ s.released := hRelEq ▸ hRb
        have hiNeL : i ≠ l := by intro e; subst e; rw [hAtLDead] at hAtI; cases hAtI; cases hLiveI
        by_cases hiSz : i = h.size
        · subst hiSz
          cases hNewMap.symm.trans hMapI
          cases hReadNew.symm.trans hReadI
          exact rel.2.blocks.live rb hRb' l c a hdr cell alive map read
        · rw [hOtherCell i hiNeL hiSz] at hAtI
          have hMapIOld : am i = some ai := by
            unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
          obtain ⟨hdri0, hReadI0, _⟩ := rel.heap.at_live hAtI hLiveI hMapIOld
          have hDisjI := rel.heap.disjoint i l ci c ai a hdri0 hdr hiNeL
            hAtI hLiveI cell alive hMapIOld map hReadI0 read
          have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s ai hdri0 hReadI0).2.2.2.1
          have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0
            fun p hp1 hp2 => hByteFrame p (by omega)
          cases hSameI.symm.trans hReadI
          exact rel.2.blocks.live rb hRb' i ci ai hdri hAtI hLiveI hMapIOld hReadI0
      · refine ⟨Nat.zero_le _, fun i ci ai hdri hAtI hLiveI hMapI hReadI => ?_⟩
        have hiNeL : i ≠ l := by intro e; subst e; rw [hAtLDead] at hAtI; cases hAtI; cases hLiveI
        by_cases hiSz : i = h.size
        · subst hiSz
          cases hNewMap.symm.trans hMapI
          cases hReadNew.symm.trans hReadI
          refine ⟨Nat.zero_le _, hExactNew, fun bad => by simp [hNotPers] at bad⟩
        · rw [hOtherCell i hiNeL hiSz] at hAtI
          have hMapIOld : am i = some ai := by
            unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
          obtain ⟨hdri0, hReadI0, _⟩ := rel.heap.at_live hAtI hLiveI hMapIOld
          have hDisjI := rel.heap.disjoint i l ci c ai a hdri0 hdr hiNeL
            hAtI hLiveI cell alive hMapIOld map hReadI0 read
          have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s ai hdri0 hReadI0).2.2.2.1
          have hBytesI : ∀ p, ai.value ≤ p → p < ai.value + headerBytes →
              t.memory.readByte p = s.memory.readByte p := fun p hp1 hp2 => hByteFrame p (by omega)
          have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0 hBytesI
          cases hSameI.symm.trans hReadI
          obtain ⟨_, hEx, hZero⟩ := rel.2.headers.header i ci ai hdri hAtI hLiveI hMapIOld hReadI0
          exact ⟨Nat.zero_le _, exactWords_of_bytes_eq hEx hBytesI, hZero⟩
      · intro i ci ai hdri hAtI hLiveI hMapI hReadI
        have hiNeL : i ≠ l := by intro e; subst e; rw [hAtLDead] at hAtI; cases hAtI; cases hLiveI
        by_cases hiSz : i = h.size
        · subst hiSz; rw [hNewCellAt] at hAtI; cases hAtI; trivial
        · rw [hOtherCell i hiNeL hiSz] at hAtI
          have hMapIOld : am i = some ai := by
            unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
          obtain ⟨hdri0, hReadI0, _⟩ := rel.heap.at_live hAtI hLiveI hMapIOld
          have hDisjI := rel.heap.disjoint i l ci c ai a hdri0 hdr hiNeL
            hAtI hLiveI cell alive hMapIOld map hReadI0 read
          have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s ai hdri0 hReadI0).2.2.2.1
          have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0
            fun p hp1 hp2 => hByteFrame p (by omega)
          cases hSameI.symm.trans hReadI
          exact rel.2.numbers i ci ai hdri hAtI hLiveI hMapIOld hReadI0
    exact .inr ⟨.word32 a, t, am', rfl, by simp [Spec.alloc], hExt, ⟨hHeapRel, hFreeRel⟩,
      .heap h.size a hNewMap aHeap, Nat.le_of_eq hCursorEq.symm, by rw [hCursorEq, hBytesEq]; omega⟩
  · rw [Bool.eq_false_iff.mpr hReuse]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hPushSize : (b.push val).size = b.size + 1 := by simp [ByteArray.size_push]
    have hCapFit : (b.push val).size ≤ byteArrayGrowthCapacity (b.size + 1) := by
      rw [hPushSize]; exact byteArrayGrowthCapacity_ge (b.size + 1)
    have hCharge : byteArrayReserveBytes (byteArrayGrowthCapacity (b.size + 1)) ≤
        objectBytes (.byteArray (b.push val)) + 0 := by
      rw [Nat.add_zero, ← hPushSize]
      exact byteArrayGrowthCapacity_reserve_le (b.push val)
    rcases (byteArrayWithCapacity_fresh tables am h.size (b.push val)
        (byteArrayGrowthCapacity (b.size + 1)) hCapFit).place
        (what := "ByteArray.push") rel hCharge w with
      ⟨e, hEx, hShort⟩ | ⟨t1, newAddr, hPlaceOk, hExt, hMem1, hVal1, hGrow1, hCost1⟩
    · rw [hEx]
      exact .inl ⟨e, rfl, by rw [hBytesEq]; simpa [heapBytes_alloc] using hShort⟩
    · rw [hPlaceOk]
      have hValA : SpecObjectRel (am.extend h.size newAddr) a (.object (.heap l)) :=
        .heap l a (hExt l a map) aHeap
      obtain ⟨t2, hRelOk, hMem2, hCur2⟩ :=
        releaseByteArray_related hMem1 hValA hCellOld obj released
      dsimp only
      rw [hRelOk]
      exact .inr ⟨.word32 newAddr, t2, am.extend h.size newAddr, rfl, by omega, hExt, hMem2,
        hVal1, hCur2 ▸ hGrow1, by rw [hCur2, hBytesEq]; simpa [heapBytes_alloc] using hCost1⟩

private theorem array_eq_two {α : Type} {xs : Array α} (h : xs.size = 2) :
    ∃ x0 x1, xs = #[x0, x1] := by
  cases xs with
  | mk l =>
    cases l with
    | nil => simp at h
    | cons x0 tl =>
      cases tl with
      | nil => simp at h
      | cons x1 tl2 =>
        cases tl2 with
        | nil => exact ⟨x0, x1, rfl⟩
        | cons _ _ => simp at h

/-- Refinement for `byteArrayPushHostIn` against `ownedMeaning (fn2 ByteArray.push)`. -/
theorem byteArrayPushHostIn_related (m : Spec.Module) {tables : ClosureTables}
    {h h' : Heap .bits32} {s : MemoryState} {am : AddrMap}
    {q : Request .bits32} {args : Array ConcreteValue} {w : Nat} {v : Value .bits32}
    (name : q.name = ``ByteArray.push) (gives : allLent q.params q.args = false)
    (wf : q.wellFormed m) (live : LiveArgs h q.args)
    (rel : MemRel true tables h s am) (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : ownedMeaning (fn2 ByteArray.push) q h w = .ok v h' w none) :
    (∃ e, byteArrayPushHostIn m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h' + requestBytes h q) ∨
    ∃ x t am', byteArrayPushHostIn m q.name args s w = .ok x t w none ∧ h.size ≤ h'.size ∧ am.Extends am' ∧
      MemRel true tables h' t am' ∧ SpecValueRel am' x v ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' + requestBytes h q := by
  obtain ⟨mode, cs, cOut, read, ran, _, typed, rfl, relAll, _, _⟩ := ownedMeaning_ok ok
  cases cs with
  | nil => simp [fn2, fn2?] at ran
  | cons c0 rest =>
    cases rest with
    | nil => simp [fn2, fn2?] at ran
    | cons c1 rest2 =>
      cases rest2 with
      | cons _ _ => simp [fn2, fn2?] at ran
      | nil =>
        simp only [fn2, fn2?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at ran
        obtain ⟨b, hReadB, val, hReadVal, bOut, hEqB, hGive⟩ := ran
        cases hEqB; cases hGive
        obtain ⟨_, d, found, _, params, type, _, resMode, env, bound⟩ := wf
        obtain ⟨same, _⟩ := arguments_eq rel.heap (fun _ mem => LiveArgs.value live mem) bound vals
        have hArgsTwo : ∃ v0 v1, q.args = #[v0, v1] ∧ content h v0 = some c0 ∧ content h v1 = some c1 := by
          cases hL : q.args.toList with
          | nil =>
            simp only [contents, hL, List.mapM_nil, Option.pure_def, Option.some.injEq] at read; cases read
          | cons v0 tl =>
            cases tl with
            | nil =>
              cases h0 : content h v0 <;> simp [contents, hL, h0] at read
            | cons v1 tl2 =>
              cases tl2 with
              | cons v2 tl3 =>
                cases h0 : content h v0 <;> cases h1 : content h v1 <;> cases h2 : content h v2 <;>
                  cases h3 : tl3.mapM (content h) <;> simp [contents, hL, h0, h1, h2, h3] at read
              | nil =>
                simp only [contents, hL, List.mapM_cons, List.mapM_nil, Option.pure_def,
                  Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, List.cons.injEq] at read
                obtain ⟨y0, hy0, _, ⟨y1, hy1, _, hNil, rfl, _⟩, rfl, hEq1⟩ := read
                cases hEq1
                exact ⟨v0, v1, Array.toList_inj.mp (by simpa using hL), hy0, hy1⟩
        obtain ⟨v0, v1, hQArgs, hCont0, hCont1⟩ := hArgsTwo
        have hC0Eq : c0 = .leaf (.byteArray b) := by
          cases c0 with
          | leaf o =>
            cases o <;> simp [Leaf.read] at hReadB
            subst hReadB; rfl
          | _ => simp [Leaf.read] at hReadB
        have hC1Eq : c1 = .scalar (.uint8 val) := by
          cases c1 with
          | scalar sc =>
            cases sc <;> simp [Leaf.read] at hReadVal
            subst hReadVal; rfl
          | _ => simp [Leaf.read] at hReadVal
        subst hC0Eq; subst hC1Eq
        have hV0Heap : ∃ l cell, v0 = .object (.heap l) ∧ h[l]? = some cell ∧
            cell.live = true ∧ cell.object = .byteArray b := by
          cases v0 with
          | erased | scalar _ => simp [content] at hCont0
          | object r =>
            cases r with
            | tagged _ _ => simp [content] at hCont0
            | heap l =>
              simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCont0
              obtain ⟨cell, hCell, hOk⟩ := hCont0
              split at hOk
              · next liveLeaf =>
                have hObjEq : cell.object = .byteArray b := by
                  have h1 := Option.some.inj hOk
                  injection h1
                exact ⟨l, cell, rfl, hCell, (Bool.and_eq_true_iff.mp liveLeaf).1, hObjEq⟩
              · cases hOk
        obtain ⟨l, cell, rfl, hCell, hAlive, hObj⟩ := hV0Heap
        have hV1Eq : v1 = .scalar (.uint8 val) := by
          cases v1 with
          | scalar sc => simp [content] at hCont1; subst hCont1; rfl
          | erased => simp [content] at hCont1
          | object r =>
            cases r with
            | tagged _ _ => simp [content] at hCont1
            | heap _ =>
              simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCont1
              obtain ⟨_, _, hOk⟩ := hCont1
              split at hOk <;> cases hOk
        subst hV1Eq
        obtain ⟨x0, x1, hArgsEq⟩ := array_eq_two (show args.size = 2 by rw [vals.1, hQArgs]; rfl)
        have hRel0 : SpecValueRel am x0 (.object (.heap l)) := by
          have := vals.2 0 (by rw [hArgsEq]; simp) (by rw [hQArgs]; simp)
          simpa [hArgsEq, hQArgs] using this
        have hRel1 : SpecValueRel am x1 (.scalar (.uint8 val)) := by
          have := vals.2 1 (by rw [hArgsEq]; simp) (by rw [hQArgs]; simp)
          simpa [hArgsEq, hQArgs] using this
        cases hRel0 with
        | heap _ a hMap hAHeap =>
          cases hRel1
          have hPsLen : q.params.size = 2 := by
            by_cases hEq : q.params.size = 2
            · exact hEq
            · unfold Spec.bindParams at bound
              simp [Spec.ensure, hQArgs, hEq, Bind.bind, Except.bind] at bound
          obtain ⟨p0, p1, hPsEq⟩ := array_eq_two hPsLen
          have hNotBorrow : p0.borrow = false := by
            cases hb : p0.borrow with
            | false => rfl
            | true =>
              simp [allLent, hPsEq, hQArgs, hb, Value.loc?] at gives
          have hTaken : taken q.params.toList q.args.toList = [l] := by
            simp [taken, hPsEq, hQArgs, hNotBorrow, Value.loc?]
          rw [hTaken] at relAll
          have hIsRef : isRef (paramType p0) (.word32 a) = true := by
            have hPairs := typed_pairs live bound vals
            rw [hPsEq, hArgsEq, hQArgs] at hPairs
            cases hPairs with
            | cons first _ =>
              obtain ⟨val0, alive0, _, hDec0⟩ := first
              have hSame0 := (decode_eq rel.heap (LiveArgs.value alive0 (by simp)) val0 hDec0).2
              rw [hSame0]; rfl
          have hFits : hasType (.leaf (.byteArray .empty)) q.result = true := by
            have hEq : hasType (.leaf (.byteArray .empty)) q.result =
                (build h (Leaf.give (b.push val))).2.matchesType q.result := by
              cases q.result <;> rfl
            rw [hEq]; exact typed
          have hHasType : (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true := by
            rw [type]; exact hFits
          have hHostEq : byteArrayPushHostIn m q.name args s w = byteArrayPushReply a b val s w := by
            unfold byteArrayPushHostIn
            rw [name]; simp only [beq_self_eq_true, ↓reduceIte]
            rw [← name, found]; dsimp only
            rw [resMode, mode]
            simp only [show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl, ↓reduceIte]
            rw [← params, hPsEq, hArgsEq]
            simp only [hNotBorrow, Bool.not_false, hIsRef, Bool.and_self, ↓reduceIte]
            rw [← hArgsEq, ← hPsEq, same, read]
            simp only [Leaf.read, hHasType, ↓reduceIte]
          rw [hHostEq]
          rcases byteArrayPushReply_related val w rel hCell hAlive hObj hMap hAHeap relAll with
            ⟨e, hEx, hShort⟩ | ⟨x, t, am', hOk, hSz, hExt, hMem', hVal', hGrow, hCost⟩
          · exact .inl ⟨e, hEx, Nat.lt_of_lt_of_le hShort (Nat.le_add_right ..)⟩
          · exact .inr ⟨x, t, am', hOk, hSz, hExt, hMem', hVal', hGrow,
              Nat.le_trans hCost (Nat.le_add_right ..)⟩

/-- Invert a non-refusing `byteArrayPushHostIn` call. -/
theorem byteArrayPushHostIn_inv {m : Spec.Module} {f : Name}
    {args : Array ConcreteValue} {s : MemoryState} {w : Nat} {reply : TargetReply}
    (host : byteArrayPushHostIn m f args s w = reply)
    (nonrefuse : ∀ reason, reply ≠ .refuse reason) :
    f = ``ByteArray.push ∧
      ∃ d p0 p1 a a1 c0 c1 b val, m.program.findDecl? f = some d ∧
        (m.metaOf f).resultMode = .owned ∧
        d.params.toList = [p0, p1] ∧
        args.toList = [.word32 a, a1] ∧
        p0.borrow = false ∧
        isRef (paramType p0) (.word32 a) = true ∧
        contentsAt s d.params args = some [c0, c1] ∧
        (Leaf.read c0 : Option ByteArray) = some b ∧
        (Leaf.read c1 : Option UInt8) = some val ∧
        (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true ∧
        byteArrayPushReply a b val s w = reply := by
  unfold byteArrayPushHostIn at host
  by_cases hName : f = ``ByteArray.push
  · subst hName
    simp only [beq_self_eq_true, ↓reduceIte] at host
    cases hFind : m.program.findDecl? ``ByteArray.push with
    | none => rw [hFind] at host; exact (nonrefuse _ host.symm).elim
    | some d =>
      rw [hFind] at host; dsimp only at host
      cases hMode : (m.metaOf ``ByteArray.push).resultMode with
      | borrowed =>
        rw [hMode] at host
        simp only [show (Spec.ResultMode.borrowed == Spec.ResultMode.owned) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at host
        exact (nonrefuse _ host.symm).elim
      | owned =>
        rw [hMode] at host
        simp only [show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl, ↓reduceIte] at host
        cases hPs : d.params.toList with
        | nil => rw [hPs] at host; exact (nonrefuse _ host.symm).elim
        | cons p0 ps1 =>
          cases ps1 with
          | nil => rw [hPs] at host; exact (nonrefuse _ host.symm).elim
          | cons p1 ps2 =>
            cases ps2 with
            | cons _ _ => rw [hPs] at host; exact (nonrefuse _ host.symm).elim
            | nil =>
              cases hAs : args.toList with
              | nil => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
              | cons a0 as1 =>
                cases as1 with
                | nil => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                | cons a1 as2 =>
                  cases as2 with
                  | cons _ _ => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                  | nil =>
                    cases a0 with
                    | word32 a =>
                      rw [hPs, hAs] at host; dsimp only at host
                      by_cases hOwn : (!p0.borrow && isRef (paramType p0) (.word32 a)) = true
                      · rw [hOwn] at host; simp only [↓reduceIte] at host
                        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOwn
                        cases hCont : contentsAt s d.params args with
                        | none => rw [hCont] at host; exact (nonrefuse _ host.symm).elim
                        | some cs =>
                          rw [hCont] at host
                          cases cs with
                          | nil => exact (nonrefuse _ host.symm).elim
                          | cons c0 cs1 =>
                            cases cs1 with
                            | nil => exact (nonrefuse _ host.symm).elim
                            | cons c1 cs2 =>
                              cases cs2 with
                              | cons _ _ => exact (nonrefuse _ host.symm).elim
                              | nil =>
                                dsimp only at host
                                cases hB : (Leaf.read c0 : Option ByteArray) with
                                | none => rw [hB] at host; exact (nonrefuse _ host.symm).elim
                                | some b =>
                                  cases hVal : (Leaf.read c1 : Option UInt8) with
                                  | none => rw [hB, hVal] at host; exact (nonrefuse _ host.symm).elim
                                  | some val =>
                                    rw [hB, hVal] at host; dsimp only at host
                                    by_cases hRes : (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true
                                    · rw [hRes] at host; simp only [↓reduceIte] at host
                                      exact ⟨rfl, d, p0, p1, a, a1, c0, c1, b, val, rfl, rfl,
                                        hPs, rfl, hOwn.1, hOwn.2, hCont, hB, hVal, hRes, host⟩
                                    · rw [Bool.eq_false_iff.mpr hRes] at host
                                      simp only [Bool.false_eq_true, ↓reduceIte] at host
                                      exact (nonrefuse _ host.symm).elim
                      · rw [Bool.eq_false_iff.mpr hOwn] at host
                        simp only [Bool.false_eq_true, ↓reduceIte] at host
                        exact (nonrefuse _ host.symm).elim
                    | _ => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
  · rw [beq_false_of_ne hName] at host; simp only [Bool.false_eq_true, ↓reduceIte] at host
    exact (nonrefuse _ host.symm).elim

end Fir.Compiler.Primitives
