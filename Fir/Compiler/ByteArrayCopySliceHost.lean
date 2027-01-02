module

public import Fir.Compiler.ByteArrayPushHost

/-!
# Capacity-preserving `ByteArray.copySlice` host

Implements the released-block-aware Wasm32 host for `ByteArray.copySlice`,
matching `ResidentByteArray.copySliceFunctionFor .trusted`:
1. Releases the three consumed `Nat` arguments (`srcOff`, `destOff`, `len`)
   first via `releaseOnce` (`releaseNatWords`), matching `checkedDecrementLocal`.
2. When `src.size < srcOff`, returns `dest` unchanged (transferring its owned
   share directly without copying or releasing `dest`).
3. Otherwise computes `b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)`:
   - Exclusive in-place reuse when `b'.size ≤ capacity`, `!persistent`,
     `!isFrozen`, and `refCount == 1`.
   - Otherwise allocates a fresh block with capacity `b'.size` (when `exact != 0`)
     or `byteArrayGrowthCapacity b'.size` (when `exact == 0`) via `place` /
     `allocateByteArrayWithCapacity`, and releases `dest` via `releaseByteArray`.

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

/-! ## Capacity helpers -/

/-- Capacity chosen on the grow/copy path of `ByteArray.copySlice`. -/
def byteArrayCopySliceCap (newSize : Nat) (exact : UInt8) : Nat :=
  if exact != 0 then newSize else byteArrayGrowthCapacity newSize

theorem byteArrayCopySliceCap_ge (n : Nat) (exact : UInt8) :
    n ≤ byteArrayCopySliceCap n exact := by
  unfold byteArrayCopySliceCap
  split
  · exact Nat.le_refl n
  · exact byteArrayGrowthCapacity_ge n

theorem byteArrayCopySliceCap_reserve_le (b : ByteArray) (exact : UInt8) :
    byteArrayReserveBytes (byteArrayCopySliceCap b.size exact) ≤ objectBytes (.byteArray b) := by
  unfold byteArrayCopySliceCap
  split
  · unfold byteArrayReserveBytes objectBytes
    have hExt := containerExtent_le_double b.size
    simp only [align8, headerBytes]; omega
  · exact byteArrayGrowthCapacity_reserve_le b

/-! ## Releasing the three consumed `Nat` arguments -/

/-- Heap words among a list of `Nat` argument words (immediates are skipped). -/
def copySliceNatWords (ws : List Word32) : List Word32 :=
  ws.filter (fun w => w.classify == .heap)

/-- Sequentially release leaf heap words, updating `released`. Definitionally
equal to `releaseWords`. -/
def releaseNatWords (s : MemoryState) (ws : List Word32) : Except ConcreteError MemoryState :=
  ws.foldlM releaseByteArray s

/-- Pairwise relation between heap words and source locations for `Nat` arguments. -/
inductive NatWords (am : AddrMap) : List Word32 → List Location → Prop where
  | nil : NatWords am [] []
  | cons {w l ws ls} : SpecObjectRel am w (.object (.heap l)) →
      NatWords am ws ls → NatWords am (w :: ws) (l :: ls)

theorem releaseNatWords_related {tables : ClosureTables} {h k : Heap .bits32}
    {s : MemoryState} {am : AddrMap} {ws : List Word32} {ls : List Location}
    (words : NatWords am ws ls)
    (nats : ∀ l ∈ ls, ∃ c n, h[l]? = some c ∧ c.object = .natural n)
    (rel : MemRel true tables h s am)
    (ok : releaseAll h ls = .ok k) :
    ∃ t, releaseNatWords s ws = .ok t ∧ MemRel true tables k t am ∧ t.heapCursor = s.heapCursor := by
  induction words generalizing h s with
  | nil => cases ok; exact ⟨s, rfl, rel, rfl⟩
  | @cons w l ws ls val _ ih =>
    obtain ⟨c, n, cell, hObj⟩ := nats l List.mem_cons_self
    have noFields : c.object.fields = #[] := by rw [hObj]; rfl
    rw [releaseAll_cons cell noFields] at ok
    cases hDrop : drop c with
    | none => rw [hDrop] at ok; cases ok
    | some d =>
      rw [hDrop] at ok
      have step : release h (.object (.heap l)) = .ok (h.setIfInBounds l d) := by
        rw [release_leaf cell noFields, hDrop]
      obtain ⟨hObjD, _, _, alive, _⟩ := drop_same hDrop
      obtain ⟨heaps, free⟩ := rel
      obtain ⟨t, blocks, ran, cursor, next, ⟨headers, numbers⟩, free'⟩ :=
        heaps.dec_blocks (CountStable.and (CanonicalFrom.stable (low := 0)) Numbers.stable)
          ⟨free.headers, free.numbers⟩ free.blocks val step
      cases val with
      | heap _ _ map heap =>
      obtain ⟨hdr, read, _, _, objRel⟩ := heaps.at_live cell alive map
      have kind : hdr.kind = .natural := by
        simp only [ObjectRel, hObj] at objRel; exact objRel.1
      have ranEmpty : releaseOnce (s, s.released) w true = .ok (t, blocks) := by
        have owned : readOwnedReferences s w hdr tables.descriptors = .ok [] := by
          unfold readOwnedReferences; rw [kind]
        have owned' : readOwnedReferences s w hdr #[] = .ok [] := by
          unfold readOwnedReferences; rw [kind]
        unfold releaseOnce at ran ⊢
        simp only [releaseFuel, heap, read, decrementReferenceOnceFuel, liftMemory,
          bind, Except.bind, owned, owned', List.foldlM_nil] at ran ⊢
        exact ran
      have after : MemRel true tables (h.setIfInBounds l d) { t with released := blocks } am :=
        ⟨next.withReleased blocks, Free.withReleased ⟨free', headers, numbers⟩ blocks⟩
      have natsNext : ∀ i ∈ ls, ∃ b m, (h.setIfInBounds l d)[i]? = some b ∧ b.object = .natural m := by
        intro i mem
        obtain ⟨b, m, at_, ob⟩ := nats i (List.mem_cons_of_mem _ mem)
        rw [Array.getElem?_setIfInBounds]
        split
        · next e =>
          subst e
          cases cell.symm.trans at_
          exact ⟨d, m, by simp [(Array.getElem?_eq_some_iff.mp cell).1], hObjD.trans ob⟩
        · exact ⟨b, m, at_, ob⟩
      obtain ⟨u, rest, last, cursor'⟩ := ih natsNext after ok
      refine ⟨u, ?_, last, cursor'.trans cursor⟩
      unfold releaseNatWords
      rw [List.foldlM_cons]
      have hStep : releaseByteArray s w = .ok { t with released := blocks } := by
        unfold releaseByteArray; rw [ranEmpty]; rfl
      rw [hStep]
      exact rest

/-! ## Exclusive in-place `ByteArray.copySlice` -/

/-- Exclusive in-place `ByteArray.copySlice`: writes `b'.data.toList` into the
payload region `[a + headerBytes, a + headerBytes + b'.size)` and updates
`aux1 := UInt32.ofNat b'.size`. Matches Wasm's `aux1 := newSize` followed by
`copyBytes` (`memmove`), including when `src = dest`. -/
def copySliceInPlace (s : MemoryState) (a : Word32) (b' : ByteArray) :
    Except ConcreteError MemoryState := do
  let hdr ← liftMemory <| s.readLiveHeader a
  let mem1 ← liftMemory <| writeStringBytes s.memory a.value 0 b'.data.toList
  let s1 : MemoryState := { s with memory := mem1 }
  writeLiveHeader s1 a { hdr with aux1 := UInt32.ofNat b'.size }

private theorem copySliceInPlace_spec {s : MemoryState} {a : Word32} {hdr : Header}
    (b' : ByteArray)
    (valid : s.FrontierInvariant)
    (read : s.readLiveHeader a = .ok hdr)
    (limit : a.value + hdr.allocationBytes.toNat ≤ s.heapCursor)
    (fit : b'.size ≤ hdr.aux2.toNat)
    (allocFits : headerBytes + hdr.aux2.toNat ≤ hdr.allocationBytes.toNat) :
    ∃ t, copySliceInPlace s a b' = .ok t ∧
      t.heapCursor = s.heapCursor ∧
      t.released = s.released ∧
      t.memory.size = s.memory.size ∧
      t.FrontierInvariant ∧
      t.readLiveHeader a = .ok { hdr with aux1 := UInt32.ofNat b'.size } ∧
      ({ hdr with aux1 := UInt32.ofNat b'.size } : Header).ExactWords t.memory a ∧
      (∀ i x, b'.data.toList[i]? = some x →
        t.memory.readByte (a.value + headerBytes + i) = .ok x) ∧
      (∀ p, p < a.value ∨ a.value + hdr.allocationBytes.toNat ≤ p →
        t.memory.readByte p = s.memory.readByte p) ∧
      (∀ p, a.value + headerBytes + b'.size ≤ p →
        t.memory.readByte p = s.memory.readByte p) := by
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have cursorBound := valid.cursorInBounds
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat := facts.2.2.2.1
  have bLen : b'.data.toList.length = b'.size := rfl
  obtain ⟨mem1, hWriteBytes, hPost⟩ := writeStringBytes_spec s.memory a.value 0 b'.data.toList (by omega)
  have hMem1Sz : mem1.size = s.memory.size := hPost.size
  have hHdrBound : a.value + headerBytes ≤ mem1.size := by omega
  let hdr' : Header := { hdr with aux1 := UInt32.ofNat b'.size }
  obtain ⟨mem2, hWriteHdr, _⟩ := Header.write_spec mem1 a hdr' hHdrBound
  have hMem2Sz : mem2.size = mem1.size := Header.write_preserves_size mem1 mem2 a hdr' hHdrBound hWriteHdr
  have hMem2Sz0 : mem2.size = s.memory.size := hMem2Sz.trans hMem1Sz
  have hOk : copySliceInPlace s a b' = .ok { s with memory := mem2 } := by
    unfold copySliceInPlace writeLiveHeader
    simp only [liftMemory, read, hWriteBytes, Bind.bind, Except.bind]
    have hW : Header.write mem1 a { hdr with aux1 := UInt32.ofNat b'.size } = .ok mem2 := hWriteHdr
    simp only [hW, pure, Except.pure]
  have hPayload : ∀ i x, b'.data.toList[i]? = some x →
      mem2.readByte (a.value + headerBytes + i) = .ok x := by
    intro i x hx
    have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 a hdr' (a.value + headerBytes + i)
      hHdrBound hWriteHdr (.inr (by omega))
    rw [h1]
    simpa only [Nat.add_zero] using hPost.byteAt i x hx
  have hAbovePayload : ∀ p, a.value + headerBytes + b'.size ≤ p →
      mem2.readByte p = s.memory.readByte p := by
    intro p hp
    have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 a hdr' p hHdrBound hWriteHdr (.inr (by omega))
    rw [h1]
    exact hPost.byteFrame p (.inr (by omega))
  have hByteFrame : ∀ p, p < a.value ∨ a.value + hdr.allocationBytes.toNat ≤ p →
      mem2.readByte p = s.memory.readByte p := by
    intro p hOut
    rcases hOut with hLo | hHi
    · have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 a hdr' p hHdrBound hWriteHdr (.inl hLo)
      rw [h1]
      exact hPost.byteFrame p (.inl (by omega))
    · exact hAbovePayload p (by omega)
  have hValid2 : ({ s with memory := mem2 } : MemoryState).FrontierInvariant :=
    ⟨valid.cursorAligned, by simpa [hMem2Sz0] using valid.cursorInBounds,
      fun p hp1 hp2 => by
        dsimp only at hp1 hp2
        have hEq := hByteFrame p (.inr (by omega))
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
    Header.ExactWords.ofWrite_eq_ok hHdrBound hWriteHdr, hPayload, hByteFrame, hAbovePayload⟩

/-! ## Host reply and refinement -/

/-- The host transition for `ByteArray.copySlice` on concrete arguments. -/
def byteArrayCopySliceReply (srcOffW dstAddr dstOffW lenW : Word32)
    (src : ByteArray) (srcOff : Nat) (dst : ByteArray) (dstOff len : Nat) (exact : UInt8)
    (s : MemoryState) (w : Nat) : TargetReply :=
  match releaseNatWords s (copySliceNatWords [srcOffW, dstOffW, lenW]) with
  | .error _ => .refuse "unsupported ownership"
  | .ok s1 =>
    if src.size < srcOff then
      .ok (.word32 dstAddr) s1 w none
    else
      match s1.readLiveHeader dstAddr with
      | .error _ => .refuse "invalid byte array header"
      | .ok hdr =>
        let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
        if b'.size ≤ hdr.aux2.toNat && !hdr.persistent && !hdr.isFrozen && hdr.refCount == 1 then
          match copySliceInPlace s1 dstAddr b' with
          | .ok t => .ok (.word32 dstAddr) t w none
          | .error _ => .refuse "in-place copySlice failed"
        else
          let cap := byteArrayCopySliceCap b'.size exact
          match place "ByteArray.copySlice" (byteArrayReserveBytes cap)
              (allocateByteArrayWithCapacity b' cap) s1 w with
          | .ok x t w' r =>
            match releaseByteArray t dstAddr with
            | .ok t' => .ok x t' w' r
            | .error _ => .refuse "unsupported ownership"
          | other => other

/-- Target host oracle for `ByteArray.copySlice`. -/
def byteArrayCopySliceHostIn (m : Spec.Module) : TargetOracle := fun f args s w =>
  if f == ``ByteArray.copySlice then
    match m.program.findDecl? f with
    | none => .refuse "undeclared primitive"
    | some d =>
      if (m.metaOf f).resultMode == .owned then
        match d.params.toList, args.toList with
        | [p0, p1, p2, p3, p4, p5], [.word32 _, .word32 srcOffW, .word32 dstAddr, .word32 dstOffW, .word32 lenW, _] =>
          if p0.borrow && !p1.borrow && !p2.borrow && !p3.borrow && !p4.borrow && !p5.borrow &&
              isRef (paramType p2) (.word32 dstAddr) then
            match contentsAt s d.params args with
            | some [c0, c1, c2, c3, c4, c5] =>
              match (Leaf.read c0 : Option ByteArray), (Leaf.read c1 : Option Nat),
                    (Leaf.read c2 : Option ByteArray), (Leaf.read c3 : Option Nat),
                    (Leaf.read c4 : Option Nat), (Leaf.read c5 : Option UInt8) with
              | some src, some srcOff, some dst, some dstOff, some len, some exact =>
                if (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) then
                  byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact s w
                else .refuse "unsupported result"
              | _, _, _, _, _, _ => .refuse "unsupported arguments"
            | _ => .refuse "unsupported arguments"
          else .refuse "unsupported ownership"
        | _, _ => .refuse "unsupported arguments"
      else .refuse "unsupported ownership"
  else .refuse "unsupported byte array op"

private theorem drop_of_exclusive_cs {c : HeapCell .bits32}
    (alive : c.live = true) (notPers : c.persistent = false)
    (notFroz : c.frozen = false) (rc1 : c.rc = 1) :
    drop c = some { c with live := false, rc := 0 } := by
  unfold drop
  simp [alive, notPers, notFroz, rc1]

/-- In-bounds step refinement: given `MemRel` after releasing the 3 `Nat` args,
the reuse/grow-copy-release step refines allocating `b'` and releasing `lDst`,
independent of `Ownership`/`Owned`. -/
private theorem byteArrayCopySliceInBounds_related {tables : ClosureTables}
    {h1 h3 : Heap .bits32} {s1 : MemoryState} {am : AddrMap}
    {lDst : Location} {dstAddr : Word32} {cDst : HeapCell .bits32}
    {dst : ByteArray} (b' : ByteArray) (exact : UInt8) (w : Nat)
    (rel1 : MemRel true tables h1 s1 am)
    (cell : h1[lDst]? = some cDst) (alive : cDst.live = true) (obj : cDst.object = .byteArray dst)
    (map : am lDst = some dstAddr) (aHeap : dstAddr.classify = .heap)
    (released : releaseAll (Spec.alloc h1 (.byteArray b')).1 [lDst] = .ok h3) :
    let reply : TargetReply :=
      match s1.readLiveHeader dstAddr with
      | .error _ => .refuse "invalid byte array header"
      | .ok hdr =>
        if b'.size ≤ hdr.aux2.toNat && !hdr.persistent && !hdr.isFrozen && hdr.refCount == 1 then
          match copySliceInPlace s1 dstAddr b' with
          | .ok t => .ok (.word32 dstAddr) t w none
          | .error _ => .refuse "in-place copySlice failed"
        else
          let cap := byteArrayCopySliceCap b'.size exact
          match place "ByteArray.copySlice" (byteArrayReserveBytes cap)
              (allocateByteArrayWithCapacity b' cap) s1 w with
          | .ok x t w' r =>
            match releaseByteArray t dstAddr with
            | .ok t' => .ok x t' w' r
            | .error _ => .refuse "unsupported ownership"
          | other => other
    (∃ e, reply = .exhausted e ∧ wordModulus + heapBytes h1 < s1.heapCursor + heapBytes h3) ∨
    ∃ x t am', reply = .ok x t w none ∧ h1.size ≤ h3.size ∧ am.Extends am' ∧
      MemRel true tables h3 t am' ∧ SpecValueRel am' x (.object (.heap h1.size)) ∧
      s1.heapCursor ≤ t.heapCursor ∧ t.heapCursor + heapBytes h1 ≤ s1.heapCursor + heapBytes h3 := by
  dsimp only
  obtain ⟨hdr, read, limit, rcRel, objRel⟩ := rel1.heap.at_live cell alive map
  simp only [ObjectRel, obj] at objRel
  obtain ⟨hKind, hMark, _, _, hCapMax, hAux3, hAllocFits, _⟩ := objRel
  have hNoFields : cDst.object.fields = #[] := by rw [obj]; rfl
  have hLtL : lDst < h1.size := (Array.getElem?_eq_some_iff.mp cell).1
  have hCellOld : (Spec.alloc h1 (.byteArray b')).1[lDst]? = some cDst := by
    change (h1.push { object := .byteArray b' })[lDst]? = some cDst
    rw [Array.getElem?_push_lt hLtL, ← Array.getElem?_eq_getElem hLtL]; exact cell
  have hDropped : Dropped [lDst] (Spec.alloc h1 (.byteArray b')).1 h3 :=
    releaseAll_dropped (fun i hi => by
      simp only [List.mem_singleton] at hi; subst hi
      exact ⟨cDst, hCellOld, hNoFields⟩) released
  have hBytesEq : heapBytes h3 = heapBytes h1 + objectBytes (.byteArray b') := by
    have hEq := heapBytes_objects hDropped.size fun i x at_ =>
      let ⟨d, there, o, _⟩ := hDropped.cell i x at_
      ⟨d, there, o⟩
    rw [hEq, heapBytes_alloc]
  have hSizeEq : h3.size = h1.size + 1 := by
    rw [hDropped.size]; simp [Spec.alloc]
  rw [read]; dsimp only
  by_cases hReuse : (b'.size ≤ hdr.aux2.toNat && !hdr.persistent && !hdr.isFrozen && hdr.refCount == 1) = true
  · rw [hReuse]; simp only [↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at hReuse
    obtain ⟨⟨⟨hFit, hNotPers⟩, hNotFroz⟩, hRc1⟩ := hReuse
    have hCPers : cDst.persistent = false := rcRel.1.symm.trans hNotPers
    have hCFroz : cDst.frozen = false := rcRel.2.1.symm.trans hNotFroz
    have hCRc1 : cDst.rc = 1 := by
      rcases rcRel.2.2 with ⟨p, _⟩ | ⟨_, f⟩ | ⟨_, _, _, _, eq⟩
      · rw [hCPers] at p; cases p
      · rw [hCFroz] at f; cases f
      · rw [← eq, hRc1]; rfl
    rw [releaseAll_cons hCellOld hNoFields, drop_of_exclusive_cs alive hCPers hCFroz hCRc1] at released
    cases released
    obtain ⟨t, hInOk, hCursorEq, hRelEq, hMemSz, hValidT, hReadNew, hExactNew, hPayload,
      hByteFrame, _⟩ := copySliceInPlace_spec b' rel1.heap.frontier read limit hFit hAllocFits
    rw [hInOk]
    let am' := am.extend h1.size dstAddr
    have hExt : am.Extends am' := am.extend_extends h1.size dstAddr rel1.heap.fresh
    have hNewMap : am' h1.size = some dstAddr := am.extend_self h1.size dstAddr
    have hLNeSz : lDst ≠ h1.size := Nat.ne_of_lt hLtL
    have hNewCellAt : ((Spec.alloc h1 (.byteArray b')).1.setIfInBounds lDst
        { cDst with live := false, rc := 0 })[h1.size]? = some { object := .byteArray b' } := by
      rw [array_getElem?_setIfInBounds_other _ _ (Ne.symm hLNeSz)]
      simp [Spec.alloc]
    have hAtLDead : ((Spec.alloc h1 (.byteArray b')).1.setIfInBounds lDst
        { cDst with live := false, rc := 0 })[lDst]? = some { cDst with live := false, rc := 0 } := by
      rw [array_getElem?_setIfInBounds_same _ _ (by simp [Spec.alloc]; exact Nat.lt_succ_of_lt hLtL)]
    have hOtherCell : ∀ i, i ≠ lDst → i ≠ h1.size →
        ((Spec.alloc h1 (.byteArray b')).1.setIfInBounds lDst
          { cDst with live := false, rc := 0 })[i]? = h1[i]? := by
      intro i hiL hiSz
      rw [array_getElem?_setIfInBounds_other _ _ hiL]
      change (h1.push { object := .byteArray b' })[i]? = h1[i]?
      by_cases hiLt : i < h1.size
      · rw [Array.getElem?_push_lt hiLt, Array.getElem?_eq_getElem hiLt]
      · have hGe2 : h1.size ≤ i := Nat.le_of_not_lt hiLt
        have hGe1 : (h1.push { object := .byteArray b' }).size ≤ i := by
          rw [Array.size_push]
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hGe2 (Ne.symm hiSz))
        rw [Array.getElem?_eq_none hGe1, Array.getElem?_eq_none hGe2]
    have hNewSzNat : (UInt32.ofNat b'.size).toNat = b'.size := by
      have : maxImmediatePayload < UInt32.size := by decide
      exact UInt32.toNat_ofNat_of_lt' (by omega)
    have hHeapRel : HeapRel tables
        ((Spec.alloc h1 (.byteArray b')).1.setIfInBounds lDst { cDst with live := false, rc := 0 })
        t am' := by
      refine {
        frontier := hValidT
        cursorPos := by rw [hCursorEq]; exact rel1.heap.cursorPos
        domainBound := fun i w hMap => by
          by_cases hi : i = h1.size
          · subst hi; simp [Spec.alloc]
          · have hOldMap : am i = some w := by
              unfold am' AddrMap.extend at hMap; rw [ite_eq_right hi] at hMap; exact hMap
            have hDom := rel1.heap.domainBound i w hOldMap
            simp [Spec.alloc]; exact Nat.lt_succ_of_lt hDom
        live := fun i ci hAt hLive => by
          by_cases hiL : i = lDst
          · subst hiL; rw [hAtLDead] at hAt; cases hAt; cases hLive
          · by_cases hiSz : i = h1.size
            · subst hiSz; rw [hNewCellAt] at hAt; cases hAt
              refine ⟨dstAddr, hNewMap, aHeap, { hdr with aux1 := UInt32.ofNat b'.size }, hReadNew,
                by rw [hCursorEq]; exact limit,
                ⟨hNotPers, hNotFroz, Or.inr (Or.inr ⟨rfl, rfl, Nat.le_refl 1,
                  by change 1 ≤ stickyRefCountThreshold; decide,
                  by change hdr.refCount.toNat = 1; rw [hRc1]; rfl⟩)⟩,
                hKind, hMark, hNewSzNat, hFit, hCapMax, hAux3, hAllocFits, hPayload⟩
            · rw [hOtherCell i hiL hiSz] at hAt
              obtain ⟨ai, hMapI, hHeapI, hCellI⟩ := rel1.heap.live i ci hAt hLive
              have ⟨hdri, hReadI, _, _, _⟩ := hCellI
              have hDisj := rel1.heap.disjoint i lDst ci cDst ai dstAddr hdri hdr hiL hAt hLive cell alive
                hMapI map hReadI read
              refine ⟨ai, hExt i ai hMapI, hHeapI,
                CellRel.of_bytes_eq hCellI hExt (Nat.le_of_eq hCursorEq.symm) (Nat.le_of_eq hMemSz.symm)
                  fun r hR p hpLo hpHi => ?_⟩
              cases hReadI.symm.trans hR
              exact hByteFrame p (by omega)
        disjoint := fun i j ci cj ai aj hdri hdrj hNe hAtI hLiveI hAtJ hLiveJ hMapI hMapJ hReadI hReadJ => by
          have hiNeL : i ≠ lDst := by intro e; subst e; rw [hAtLDead] at hAtI; cases hAtI; cases hLiveI
          have hjNeL : j ≠ lDst := by intro e; subst e; rw [hAtLDead] at hAtJ; cases hAtJ; cases hLiveJ
          by_cases hiSz : i = h1.size
          · subst hiSz
            have hjNeSz : j ≠ h1.size := Ne.symm hNe
            rw [hOtherCell j hjNeL hjNeSz] at hAtJ
            have hMapJOld : am j = some aj := by
              unfold am' AddrMap.extend at hMapJ; rw [ite_eq_right hjNeSz] at hMapJ; exact hMapJ
            cases hNewMap.symm.trans hMapI
            cases hReadNew.symm.trans hReadI
            obtain ⟨hdrj0, hReadJ0, _⟩ := rel1.heap.at_live hAtJ hLiveJ hMapJOld
            have hDisj := rel1.heap.disjoint lDst j cDst cj dstAddr aj hdr hdrj0 (Ne.symm hjNeL)
              cell alive hAtJ hLiveJ map hMapJOld read hReadJ0
            have hMinJ := (MemoryState.PrefixExtension.readLiveHeader_facts s1 aj hdrj0 hReadJ0).2.2.2.1
            have hSameJ := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadJ0
              fun p hp1 hp2 => hByteFrame p (by omega)
            cases hSameJ.symm.trans hReadJ
            exact hDisj
          · by_cases hjSz : j = h1.size
            · subst hjSz
              rw [hOtherCell i hiNeL hiSz] at hAtI
              have hMapIOld : am i = some ai := by
                unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
              cases hNewMap.symm.trans hMapJ
              cases hReadNew.symm.trans hReadJ
              obtain ⟨hdri0, hReadI0, _⟩ := rel1.heap.at_live hAtI hLiveI hMapIOld
              have hDisj := rel1.heap.disjoint i lDst ci cDst ai dstAddr hdri0 hdr hiNeL
                hAtI hLiveI cell alive hMapIOld map hReadI0 read
              have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s1 ai hdri0 hReadI0).2.2.2.1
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
              obtain ⟨hdri0, hReadI0, _⟩ := rel1.heap.at_live hAtI hLiveI hMapIOld
              obtain ⟨hdrj0, hReadJ0, _⟩ := rel1.heap.at_live hAtJ hLiveJ hMapJOld
              have hDisjIL := rel1.heap.disjoint i lDst ci cDst ai dstAddr hdri0 hdr hiNeL
                hAtI hLiveI cell alive hMapIOld map hReadI0 read
              have hDisjJL := rel1.heap.disjoint j lDst cj cDst aj dstAddr hdrj0 hdr hjNeL
                hAtJ hLiveJ cell alive hMapJOld map hReadJ0 read
              have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s1 ai hdri0 hReadI0).2.2.2.1
              have hMinJ := (MemoryState.PrefixExtension.readLiveHeader_facts s1 aj hdrj0 hReadJ0).2.2.2.1
              have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0
                fun p hp1 hp2 => hByteFrame p (by omega)
              have hSameJ := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadJ0
                fun p hp1 hp2 => hByteFrame p (by omega)
              cases hSameI.symm.trans hReadI
              cases hSameJ.symm.trans hReadJ
              exact rel1.heap.disjoint i j ci cj ai aj hdri hdrj hNe hAtI hLiveI hAtJ hLiveJ
                hMapIOld hMapJOld hReadI0 hReadJ0 }
    have hFreeRel : Free t.released
        ((Spec.alloc h1 (.byteArray b')).1.setIfInBounds lDst { cDst with live := false, rc := 0 })
        t am' := by
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨fun rb hRb => by rw [hCursorEq]; exact rel1.2.blocks.fits rb (hRelEq ▸ hRb),
          hRelEq ▸ rel1.2.blocks.apart, fun rb hRb i ci ai hdri hAtI hLiveI hMapI hReadI => ?_⟩
        have hRb' : rb ∈ s1.released := hRelEq ▸ hRb
        have hiNeL : i ≠ lDst := by intro e; subst e; rw [hAtLDead] at hAtI; cases hAtI; cases hLiveI
        by_cases hiSz : i = h1.size
        · subst hiSz
          cases hNewMap.symm.trans hMapI
          cases hReadNew.symm.trans hReadI
          exact rel1.2.blocks.live rb hRb' lDst cDst dstAddr hdr cell alive map read
        · rw [hOtherCell i hiNeL hiSz] at hAtI
          have hMapIOld : am i = some ai := by
            unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
          obtain ⟨hdri0, hReadI0, _⟩ := rel1.heap.at_live hAtI hLiveI hMapIOld
          have hDisjI := rel1.heap.disjoint i lDst ci cDst ai dstAddr hdri0 hdr hiNeL
            hAtI hLiveI cell alive hMapIOld map hReadI0 read
          have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s1 ai hdri0 hReadI0).2.2.2.1
          have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0
            fun p hp1 hp2 => hByteFrame p (by omega)
          cases hSameI.symm.trans hReadI
          exact rel1.2.blocks.live rb hRb' i ci ai hdri hAtI hLiveI hMapIOld hReadI0
      · refine ⟨Nat.zero_le _, fun i ci ai hdri hAtI hLiveI hMapI hReadI => ?_⟩
        have hiNeL : i ≠ lDst := by intro e; subst e; rw [hAtLDead] at hAtI; cases hAtI; cases hLiveI
        by_cases hiSz : i = h1.size
        · subst hiSz
          cases hNewMap.symm.trans hMapI
          cases hReadNew.symm.trans hReadI
          refine ⟨Nat.zero_le _, hExactNew, fun bad => by simp [hNotPers] at bad⟩
        · rw [hOtherCell i hiNeL hiSz] at hAtI
          have hMapIOld : am i = some ai := by
            unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
          obtain ⟨hdri0, hReadI0, _⟩ := rel1.heap.at_live hAtI hLiveI hMapIOld
          have hDisjI := rel1.heap.disjoint i lDst ci cDst ai dstAddr hdri0 hdr hiNeL
            hAtI hLiveI cell alive hMapIOld map hReadI0 read
          have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s1 ai hdri0 hReadI0).2.2.2.1
          have hBytesI : ∀ p, ai.value ≤ p → p < ai.value + headerBytes →
              t.memory.readByte p = s1.memory.readByte p := fun p hp1 hp2 => hByteFrame p (by omega)
          have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0 hBytesI
          cases hSameI.symm.trans hReadI
          obtain ⟨_, hEx, hZero⟩ := rel1.2.headers.header i ci ai hdri hAtI hLiveI hMapIOld hReadI0
          exact ⟨Nat.zero_le _, exactWords_of_bytes_eq hEx hBytesI, hZero⟩
      · intro i ci ai hdri hAtI hLiveI hMapI hReadI
        have hiNeL : i ≠ lDst := by intro e; subst e; rw [hAtLDead] at hAtI; cases hAtI; cases hLiveI
        by_cases hiSz : i = h1.size
        · subst hiSz; rw [hNewCellAt] at hAtI; cases hAtI; trivial
        · rw [hOtherCell i hiNeL hiSz] at hAtI
          have hMapIOld : am i = some ai := by
            unfold am' AddrMap.extend at hMapI; rw [ite_eq_right hiSz] at hMapI; exact hMapI
          obtain ⟨hdri0, hReadI0, _⟩ := rel1.heap.at_live hAtI hLiveI hMapIOld
          have hDisjI := rel1.heap.disjoint i lDst ci cDst ai dstAddr hdri0 hdr hiNeL
            hAtI hLiveI cell alive hMapIOld map hReadI0 read
          have hMinI := (MemoryState.PrefixExtension.readLiveHeader_facts s1 ai hdri0 hReadI0).2.2.2.1
          have hSameI := readLiveHeader_of_bytes_eq (s₂ := t) (Nat.le_of_eq hMemSz.symm) hReadI0
            fun p hp1 hp2 => hByteFrame p (by omega)
          cases hSameI.symm.trans hReadI
          exact rel1.2.numbers i ci ai hdri hAtI hLiveI hMapIOld hReadI0
    exact .inr ⟨.word32 dstAddr, t, am', rfl,
      by simp [Spec.alloc], hExt, ⟨hHeapRel, hFreeRel⟩,
      .heap h1.size dstAddr hNewMap aHeap,
      Nat.le_of_eq hCursorEq.symm, by rw [hCursorEq, hBytesEq]; omega⟩
  · -- Grow/copy path: allocate fresh `b'` with `byteArrayCopySliceCap b'.size exact`, then release `dstAddr`
    rw [Bool.eq_false_iff.mpr hReuse]; simp only [Bool.false_eq_true, ↓reduceIte]
    let cap := byteArrayCopySliceCap b'.size exact
    have hCapFit : b'.size ≤ cap := byteArrayCopySliceCap_ge b'.size exact
    have hCharge : byteArrayReserveBytes cap ≤ objectBytes (.byteArray b') + 0 := by
      rw [Nat.add_zero]
      exact byteArrayCopySliceCap_reserve_le b' exact
    rcases (byteArrayWithCapacity_fresh tables am h1.size b' cap hCapFit).place
        (what := "ByteArray.copySlice") rel1 hCharge w with
      ⟨e, hEx, hShort⟩ | ⟨t1, newAddr, hPlaceOk, hExt, hMem1, hVal1, hGrow1, hCost1⟩
    · rw [hEx]
      exact .inl ⟨e, rfl, by rw [hBytesEq]; simpa [heapBytes_alloc] using hShort⟩
    · rw [hPlaceOk]
      have hValOld : SpecObjectRel (am.extend h1.size newAddr) dstAddr (.object (.heap lDst)) :=
        .heap lDst dstAddr (hExt lDst dstAddr map) aHeap
      obtain ⟨t2, hRelOk, hMem2, hCur2⟩ :=
        releaseByteArray_related hMem1 hValOld hCellOld obj released
      dsimp only
      rw [hRelOk]
      exact .inr ⟨.word32 newAddr, t2, am.extend h1.size newAddr, rfl,
        by rw [hSizeEq]; exact Nat.le_succ h1.size, hExt, hMem2, hVal1,
        by rw [hCur2]; exact hGrow1,
        by rw [hCur2, hBytesEq]; simpa [heapBytes_alloc] using hCost1⟩

private theorem array_eq_six {α : Type} {xs : Array α} (h : xs.size = 6) :
    ∃ a0 a1 a2 a3 a4 a5, xs = #[a0, a1, a2, a3, a4, a5] := by
  have hL : xs.toList.length = 6 := by simpa using h
  match e : xs.toList with
  | [a0, a1, a2, a3, a4, a5] =>
    exact ⟨a0, a1, a2, a3, a4, a5, Array.toList_inj.mp e⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [e] at hL

private theorem nat_value_word {h : Heap .bits32}
    {am : AddrMap} {x : ConcreteValue} {v : Value .bits32} {c : Content} {n : Nat}
    (hc : content h v = some c)
    (hn : (Leaf.read c : Option Nat) = some n) (val : SpecValueRel am x v) :
    ∃ w : Word32, x = .word32 w ∧
      ((∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.live = true ∧
          cell.object = .natural n ∧ am l = some w ∧ w.classify = .heap) ∨
       (v.loc? = none ∧ w.classify ≠ .heap)) := by
  cases v with
  | erased => simp [content] at hc; subst hc; simp [Leaf.read] at hn
  | scalar _ => simp [content] at hc; subst hc; simp [Leaf.read] at hn
  | object r =>
    cases r with
    | tagged p b =>
      cases val with
      | tagged _ _ =>
        refine ⟨Word32.encodeImmediate p b, rfl, .inr ⟨rfl, ?_⟩⟩
        rw [Word32.classify_encodeImmediate p b]
        intro hBad; cases hBad
    | heap l =>
      cases val with
      | heap _ w hMap hHeap =>
        simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
        obtain ⟨cell, hCell, hOk⟩ := hc
        split at hOk
        · next liveLeaf =>
          have hcEq := Option.some.inj hOk
          subst hcEq
          cases hObj : cell.object with
          | natural m =>
            rw [hObj] at hn; simp [Leaf.read] at hn; subst hn
            exact ⟨w, rfl, .inl ⟨l, cell, rfl, hCell, (Bool.and_eq_true_iff.mp liveLeaf).1, hObj, hMap, hHeap⟩⟩
          | _ => rw [hObj] at hn; simp [Leaf.read] at hn
        · cases hOk

private theorem byteArray_value_word {h : Heap .bits32} {am : AddrMap}
    {x : ConcreteValue} {v : Value .bits32} {c : Content} {b : ByteArray}
    (hc : content h v = some c) (hb : (Leaf.read c : Option ByteArray) = some b)
    (val : SpecValueRel am x v) :
    ∃ (l : Location) (cell : HeapCell .bits32) (w : Word32),
      x = .word32 w ∧ v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.live = true ∧
      cell.object = .byteArray b ∧ am l = some w ∧ w.classify = .heap := by
  have hcEq : c = .leaf (.byteArray b) := by
    cases c with
    | leaf o => cases o <;> simp [Leaf.read] at hb; subst hb; rfl
    | _ => simp [Leaf.read] at hb
  subst hcEq
  cases v with
  | erased | scalar _ => simp [content] at hc
  | object r =>
    cases r with
    | tagged _ _ => simp [content] at hc
    | heap l =>
      cases val with
      | heap _ w hMap hHeap =>
        simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
        obtain ⟨cell, hCell, hOk⟩ := hc
        split at hOk
        · next liveLeaf =>
          have hObj : cell.object = .byteArray b := by
            have h1 := Option.some.inj hOk; injection h1
          exact ⟨l, cell, w, rfl, rfl, hCell, (Bool.and_eq_true_iff.mp liveLeaf).1, hObj, hMap, hHeap⟩
        · cases hOk

/-- Full refinement for `byteArrayCopySliceHostIn` against `byteArrayCopySliceMeaning`,
independent of `Ownership`/`Owned`. -/
theorem byteArrayCopySliceHostIn_related {tables : ClosureTables} {h h' : Heap .bits32}
    {s : MemoryState} {am : AddrMap} {q : Request .bits32} {args : Array ConcreteValue}
    {v : Value .bits32} {w : Nat} (m : Spec.Module)
    (name : q.name = ``ByteArray.copySlice)
    (wf : q.wellFormed m) (live : LiveArgs h q.args)
    (rel : MemRel true tables h s am) (vals : TraceRel (SpecValueRel am) args q.args)
    (ok : byteArrayCopySliceMeaning q h w = .ok v h' w none) :
    (∃ e, byteArrayCopySliceHostIn m q.name args s w = .exhausted e ∧
      wordModulus + heapBytes h < s.heapCursor + heapBytes h') ∨
    ∃ x t am', byteArrayCopySliceHostIn m q.name args s w = .ok x t w none ∧
      h.size ≤ h'.size ∧ am.Extends am' ∧ MemRel true tables h' t am' ∧
      SpecValueRel am' x v ∧ s.heapCursor ≤ t.heapCursor ∧
      t.heapCursor + heapBytes h ≤ s.heapCursor + heapBytes h' := by
  obtain ⟨mode, _, _, p0, p1, p2, p3, p4, p5, v0, v1, v2, v3, v4, v5,
    c0, c1, c2, c3, c4, c5, src, srcOff, dst, dstOff, len, exact, h1,
    hPs, hVs, hb0, hb1, hb2, hb3, hb4, hb5, hCont, hr0, hr1, hr2, hr3, hr4, hr5,
    _, hTyNew, hRel1, hBranch⟩ := byteArrayCopySliceMeaning_ok ok
  obtain ⟨_, d, found, _, params, type, _, resMode, _, bound⟩ := wf
  have hQArgs : q.args = #[v0, v1, v2, v3, v4, v5] := Array.toList_inj.mp hVs
  have hQParams : q.params = #[p0, p1, p2, p3, p4, p5] := Array.toList_inj.mp hPs
  obtain ⟨same, _⟩ := arguments_eq rel.heap (fun _ mem => LiveArgs.value live mem) bound vals
  have hArgsSz : args.size = 6 := by rw [vals.1, hQArgs]; rfl
  obtain ⟨a0, a1, a2, a3, a4, a5, hArgsEq⟩ := array_eq_six hArgsSz
  have hRelAt : ∀ i (hi : i < 6),
      SpecValueRel am (args[i]'(by rw [hArgsEq]; simp; omega))
        (q.args[i]'(by rw [hQArgs]; simp; omega)) :=
    fun i _ => vals.2 i _ _
  have hR0 : SpecValueRel am a0 v0 := by simpa [hArgsEq, hQArgs] using hRelAt 0 (by decide)
  have hR1 : SpecValueRel am a1 v1 := by simpa [hArgsEq, hQArgs] using hRelAt 1 (by decide)
  have hR2 : SpecValueRel am a2 v2 := by simpa [hArgsEq, hQArgs] using hRelAt 2 (by decide)
  have hR3 : SpecValueRel am a3 v3 := by simpa [hArgsEq, hQArgs] using hRelAt 3 (by decide)
  have hR4 : SpecValueRel am a4 v4 := by simpa [hArgsEq, hQArgs] using hRelAt 4 (by decide)
  have hR5 : SpecValueRel am a5 v5 := by simpa [hArgsEq, hQArgs] using hRelAt 5 (by decide)
  have extractCont : content h v0 = some c0 ∧ content h v1 = some c1 ∧ content h v2 = some c2 ∧
      content h v3 = some c3 ∧ content h v4 = some c4 ∧ content h v5 = some c5 := by
    have hM := hCont; unfold contents at hM; rw [hVs] at hM
    cases hc0 : content h v0 with
    | none => simp [hc0] at hM
    | some x0 =>
      cases hc1 : content h v1 with
      | none => simp [hc0, hc1] at hM
      | some x1 =>
        cases hc2 : content h v2 with
        | none => simp [hc0, hc1, hc2] at hM
        | some x2 =>
          cases hc3 : content h v3 with
          | none => simp [hc0, hc1, hc2, hc3] at hM
          | some x3 =>
            cases hc4 : content h v4 with
            | none => simp [hc0, hc1, hc2, hc3, hc4] at hM
            | some x4 =>
              cases hc5 : content h v5 with
              | none => simp [hc0, hc1, hc2, hc3, hc4, hc5] at hM
              | some x5 =>
                simp [hc0, hc1, hc2, hc3, hc4, hc5] at hM
                rcases hM with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := extractCont
  obtain ⟨lSrc, cSrc, srcAddr, rfl, rfl, _, _, _, _, _⟩ := byteArray_value_word hc0 hr0 hR0
  obtain ⟨srcOffW, rfl, hN1⟩ := nat_value_word hc1 hr1 hR1
  obtain ⟨lDst, cDst, dstAddr, rfl, rfl, hCellDst, hLiveDst, hObjDst, hMapDst, hHeapDst⟩ :=
    byteArray_value_word hc2 hr2 hR2
  obtain ⟨dstOffW, rfl, hN3⟩ := nat_value_word hc3 hr3 hR3
  obtain ⟨lenW, rfl, hN4⟩ := nat_value_word hc4 hr4 hR4
  have hIsRef2 : isRef (paramType p2) (.word32 dstAddr) = true := by
    have hPairs := typed_pairs live bound vals
    rw [hQParams, hArgsEq, hQArgs] at hPairs
    cases hPairs with
    | cons _ t1 =>
      cases t1 with
      | cons _ t2 =>
        cases t2 with
        | cons third _ =>
          obtain ⟨val2, alive2, _, hDec2⟩ := third
          have hSame2 := (decode_eq rel.heap (LiveArgs.value alive2 (by simp)) val2 hDec2).2
          rw [hSame2]; rfl
  have hFits : hasType (.leaf (.byteArray .empty)) q.result = true := by
    have hEq : hasType (.leaf (.byteArray .empty)) q.result =
        (build h (.leaf (.byteArray .empty))).2.matchesType q.result := by
      cases q.result <;> rfl
    rw [hEq]; exact hTyNew
  have hHasType : (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true := by
    rw [type]; exact hFits
  have hHostEq : byteArrayCopySliceHostIn m q.name args s w =
      byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact s w := by
    unfold byteArrayCopySliceHostIn
    rw [name]; simp only [beq_self_eq_true, ↓reduceIte]
    rw [← name, found]; dsimp only
    rw [resMode, mode]
    simp only [show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl, ↓reduceIte]
    rw [← params, hQParams, hArgsEq]
    simp only [hb0, hb1, hb2, hb3, hb4, hb5, Bool.not_false, hIsRef2, Bool.and_self, ↓reduceIte]
    rw [← hArgsEq, ← hQParams, same, hCont]
    simp only [hr0, hr1, hr2, hr3, hr4, hr5, hHasType, ↓reduceIte]
  rw [hHostEq]
  -- Build `NatWords` and `nats` for `[srcOffW, dstOffW, lenW]` vs `taken [p1, p3, p4] [v1, v3, v4]`
  have pairStep : ∀ {wX : Word32} {vX : Value .bits32} {nX : Nat} {pX : Spec.Param}
      {ws : List Word32} {ls : List Location},
      pX.borrow = false →
      ((∃ l cell, vX = .object (.heap l) ∧ h[l]? = some cell ∧ cell.live = true ∧
          cell.object = .natural nX ∧ am l = some wX ∧ wX.classify = .heap) ∨
       (vX.loc? = none ∧ wX.classify ≠ .heap)) →
      NatWords am (copySliceNatWords ws) ls →
      (∀ l ∈ ls, ∃ c m, h[l]? = some c ∧ c.object = .natural m) →
      NatWords am (copySliceNatWords (wX :: ws)) (vX.loc?.toList ++ ls) ∧
      (∀ l ∈ (vX.loc?.toList ++ ls), ∃ c m, h[l]? = some c ∧ c.object = .natural m) := by
    intro wX vX nX pX ws ls _ hCase hNW hNats
    rcases hCase with ⟨l, cell, rfl, hCell, _, hObj, hMap, hHeap⟩ | ⟨hLocNone, hNotHeap⟩
    · refine ⟨?_, fun i hi => ?_⟩
      · unfold copySliceNatWords
        simp only [List.filter_cons, hHeap, show (ObjectWordClass.heap == .heap) = true from rfl,
          ↓reduceIte, Value.loc?, Option.toList_some, List.singleton_append]
        exact .cons (.heap l wX hMap hHeap) hNW
      · simp only [Value.loc?, Option.toList_some, List.singleton_append, List.mem_cons] at hi
        rcases hi with rfl | hi'
        · exact ⟨cell, nX, hCell, hObj⟩
        · exact hNats i hi'
    · refine ⟨?_, fun i hi => ?_⟩
      · have hNotB : (wX.classify == .heap) = false := by
          cases hC : wX.classify with
          | heap => exact absurd hC hNotHeap
          | immediate | sentinel | invalid => rfl
        unfold copySliceNatWords
        simp only [List.filter_cons, hNotB, Bool.false_eq_true, ↓reduceIte,
          hLocNone, Option.toList_none, List.nil_append]
        exact hNW
      · simp only [hLocNone, Option.toList_none, List.nil_append] at hi
        exact hNats i hi
  have hT3Eq : taken [p1, p3, p4] [v1, v3, v4] = v1.loc?.toList ++ (v3.loc?.toList ++ (v4.loc?.toList ++ [])) := by
    simp only [taken, List.zip_cons_cons, List.zip_nil_right, List.filterMap_cons, List.filterMap_nil,
      hb1, hb3, hb4, Bool.false_eq_true, ↓reduceIte]
    cases v1.loc? <;> cases v3.loc? <;> cases v4.loc? <;> rfl
  obtain ⟨hNW4, hNats4⟩ := pairStep (ws := []) (ls := []) hb4 hN4 NatWords.nil (fun _ h => by cases h)
  obtain ⟨hNW3, hNats3⟩ := pairStep hb3 hN3 hNW4 hNats4
  obtain ⟨hNW1, hNats1⟩ := pairStep hb1 hN1 hNW3 hNats3
  rw [← hT3Eq] at hNW1 hNats1
  obtain ⟨s1, hRelNatOk, hMem1, hCur1⟩ := releaseNatWords_related hNW1 hNats1 rel hRel1
  have hNatLeaves : Leaves h (taken [p1, p3, p4] [v1, v3, v4]) := fun l hm =>
    let ⟨c, _, hc, ho⟩ := hNats1 l hm; ⟨c, hc, by rw [ho]; rfl⟩
  have hDrop1 : Dropped (taken [p1, p3, p4] [v1, v3, v4]) h h1 := releaseAll_dropped hNatLeaves hRel1
  have hBytes1 : heapBytes h1 = heapBytes h :=
    heapBytes_objects hDrop1.size fun i x at_ =>
      let ⟨d, there, o, _⟩ := hDrop1.cell i x at_; ⟨d, there, o⟩
  have hNotNatDst : lDst ∉ taken [p1, p3, p4] [v1, v3, v4] := by
    intro hm
    obtain ⟨cn, nn, hcn, hon⟩ := hNats1 lDst hm
    cases hCellDst.symm.trans hcn; rw [hObjDst] at hon; cases hon
  have hDstAt1 : h1[lDst]? = some cDst := by
    obtain ⟨d, hAt, _, _, _, _, hKeep⟩ := hDrop1.cell lDst cDst hCellDst
    rw [hKeep (.inl hNotNatDst)] at hAt; exact hAt
  unfold byteArrayCopySliceReply
  rw [hRelNatOk]; dsimp only
  rcases hBranch with ⟨hOob, rfl, rfl⟩ | ⟨hInB, rfl, hRel2⟩
  · -- Out-of-bounds: returns `dstAddr` in `s1`
    rw [ite_eq_left hOob]
    exact .inr ⟨.word32 dstAddr, s1, am, rfl,
      by rw [hDrop1.size]; exact Nat.le_refl _, fun _ _ => id, hMem1,
      .heap lDst dstAddr hMapDst hHeapDst,
      Nat.le_of_eq hCur1.symm, by rw [hCur1, hBytes1]; exact Nat.le_refl _⟩
  · -- In-bounds: reuse or grow/copy + release `dstAddr`
    have hNotOob : ¬ src.size < srcOff := Nat.not_lt.mpr hInB
    rw [ite_eq_right hNotOob]
    have hTaken2 : taken [p2] [.object (.heap lDst)] = [lDst] := by
      simp [taken, hb2, Value.loc?]
    rw [hTaken2] at hRel2
    let b' := ByteArray.copySlice src srcOff dst dstOff len (exact != 0)
    rcases byteArrayCopySliceInBounds_related b' exact w hMem1 hDstAt1 hLiveDst hObjDst hMapDst hHeapDst hRel2 with
      ⟨e, hEx, hShort⟩ | ⟨x, t, am', hOk', hSz', hExt', hMem', hVal', hGrow', hCost'⟩
    · exact .inl ⟨e, hEx, by rw [← hCur1, ← hBytes1]; exact hShort⟩
    · exact .inr ⟨x, t, am', hOk',
        by rw [← hDrop1.size]; exact hSz', hExt', hMem',
        by simpa [build, hDrop1.size] using hVal',
        by rw [← hCur1]; exact hGrow',
        by rw [← hCur1, ← hBytes1]; exact hCost'⟩

/-- Invert a non-refusing `byteArrayCopySliceHostIn` call. -/
theorem byteArrayCopySliceHostIn_inv {m : Spec.Module} {f : Name}
    {args : Array ConcreteValue} {s : MemoryState} {w : Nat} {reply : TargetReply}
    (host : byteArrayCopySliceHostIn m f args s w = reply)
    (nonrefuse : ∀ reason, reply ≠ .refuse reason) :
    f = ``ByteArray.copySlice ∧
      ∃ d p0 p1 p2 p3 p4 p5 srcAddr srcOffW dstAddr dstOffW lenW a5 c0 c1 c2 c3 c4 c5,
      ∃ (src : ByteArray) (srcOff : Nat) (dst : ByteArray) (dstOff len : Nat) (exact : UInt8),
        m.program.findDecl? f = some d ∧
        (m.metaOf f).resultMode = .owned ∧
        d.params.toList = [p0, p1, p2, p3, p4, p5] ∧
        args.toList = [.word32 srcAddr, .word32 srcOffW, .word32 dstAddr, .word32 dstOffW, .word32 lenW, a5] ∧
        p0.borrow = true ∧ p1.borrow = false ∧ p2.borrow = false ∧
        p3.borrow = false ∧ p4.borrow = false ∧ p5.borrow = false ∧
        isRef (paramType p2) (.word32 dstAddr) = true ∧
        contentsAt s d.params args = some [c0, c1, c2, c3, c4, c5] ∧
        (Leaf.read c0 : Option ByteArray) = some src ∧
        (Leaf.read c1 : Option Nat) = some srcOff ∧
        (Leaf.read c2 : Option ByteArray) = some dst ∧
        (Leaf.read c3 : Option Nat) = some dstOff ∧
        (Leaf.read c4 : Option Nat) = some len ∧
        (Leaf.read c5 : Option UInt8) = some exact ∧
        (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true ∧
        byteArrayCopySliceReply srcOffW dstAddr dstOffW lenW src srcOff dst dstOff len exact s w = reply := by
  unfold byteArrayCopySliceHostIn at host
  by_cases hName : f = ``ByteArray.copySlice
  · subst hName
    simp only [beq_self_eq_true, ↓reduceIte] at host
    cases hFind : m.program.findDecl? ``ByteArray.copySlice with
    | none => rw [hFind] at host; exact (nonrefuse _ host.symm).elim
    | some d =>
      rw [hFind] at host; dsimp only at host
      cases hMode : (m.metaOf ``ByteArray.copySlice).resultMode with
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
            | nil => rw [hPs] at host; exact (nonrefuse _ host.symm).elim
            | cons p2 ps3 =>
              cases ps3 with
              | nil => rw [hPs] at host; exact (nonrefuse _ host.symm).elim
              | cons p3 ps4 =>
                cases ps4 with
                | nil => rw [hPs] at host; exact (nonrefuse _ host.symm).elim
                | cons p4 ps5 =>
                  cases ps5 with
                  | nil => rw [hPs] at host; exact (nonrefuse _ host.symm).elim
                  | cons p5 ps6 =>
                    cases ps6 with
                    | cons _ _ => rw [hPs] at host; exact (nonrefuse _ host.symm).elim
                    | nil =>
                      cases hAs : args.toList with
                      | nil => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                      | cons x0 xs1 =>
                        cases xs1 with
                        | nil => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                        | cons x1 xs2 =>
                          cases xs2 with
                          | nil => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                          | cons x2 xs3 =>
                            cases xs3 with
                            | nil => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                            | cons x3 xs4 =>
                              cases xs4 with
                              | nil => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                              | cons x4 xs5 =>
                                cases xs5 with
                                | nil => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                                | cons x5 xs6 =>
                                  cases xs6 with
                                  | cons _ _ => simp only [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                                  | nil =>
                                    cases x0 with
                                    | word32 srcAddr =>
                                      cases x1 with
                                      | word32 srcOffW =>
                                        cases x2 with
                                        | word32 dstAddr =>
                                          cases x3 with
                                          | word32 dstOffW =>
                                            cases x4 with
                                            | word32 lenW =>
                                              rw [hPs, hAs] at host; dsimp only at host
                                              by_cases hOwn : (p0.borrow && !p1.borrow && !p2.borrow &&
                                                  !p3.borrow && !p4.borrow && !p5.borrow &&
                                                  isRef (paramType p2) (.word32 dstAddr)) = true
                                              · rw [hOwn] at host; simp only [↓reduceIte] at host
                                                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOwn
                                                obtain ⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hRef2⟩ := hOwn
                                                cases hCont : contentsAt s d.params args with
                                                | none => rw [hCont] at host; exact (nonrefuse _ host.symm).elim
                                                | some cs =>
                                                  rw [hCont] at host
                                                  match cs with
                                                  | [c0, c1, c2, c3, c4, c5] =>
                                                    dsimp only at host
                                                    cases hr0 : (Leaf.read c0 : Option ByteArray) with
                                                    | none => rw [hr0] at host; exact (nonrefuse _ host.symm).elim
                                                    | some src =>
                                                      cases hr1 : (Leaf.read c1 : Option Nat) with
                                                      | none => rw [hr0, hr1] at host; exact (nonrefuse _ host.symm).elim
                                                      | some srcOff =>
                                                        cases hr2 : (Leaf.read c2 : Option ByteArray) with
                                                        | none => rw [hr0, hr1, hr2] at host; exact (nonrefuse _ host.symm).elim
                                                        | some dst =>
                                                          cases hr3 : (Leaf.read c3 : Option Nat) with
                                                          | none => rw [hr0, hr1, hr2, hr3] at host; exact (nonrefuse _ host.symm).elim
                                                          | some dstOff =>
                                                            cases hr4 : (Leaf.read c4 : Option Nat) with
                                                            | none => rw [hr0, hr1, hr2, hr3, hr4] at host; exact (nonrefuse _ host.symm).elim
                                                            | some len =>
                                                              cases hr5 : (Leaf.read c5 : Option UInt8) with
                                                              | none => rw [hr0, hr1, hr2, hr3, hr4, hr5] at host; exact (nonrefuse _ host.symm).elim
                                                              | some exact =>
                                                                rw [hr0, hr1, hr2, hr3, hr4, hr5] at host; dsimp only at host
                                                                by_cases hRes : (ImpureType.ofExpr? d.type).any (hasType (.leaf (.byteArray .empty))) = true
                                                                · rw [hRes] at host; simp only [↓reduceIte] at host
                                                                  exact ⟨rfl, d, p0, p1, p2, p3, p4, p5,
                                                                    srcAddr, srcOffW, dstAddr, dstOffW, lenW, x5,
                                                                    c0, c1, c2, c3, c4, c5, src, srcOff, dst, dstOff, len, exact,
                                                                    rfl, rfl, hPs, rfl, hb0, hb1, hb2, hb3, hb4, hb5,
                                                                    hRef2, hCont, hr0, hr1, hr2, hr3, hr4, hr5, hRes, host⟩
                                                                · rw [Bool.eq_false_iff.mpr hRes] at host
                                                                  simp only [Bool.false_eq_true, ↓reduceIte] at host
                                                                  exact (nonrefuse _ host.symm).elim
                                                  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
                                                  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
                                                    exact (nonrefuse _ host.symm).elim
                                              · rw [Bool.eq_false_iff.mpr hOwn] at host
                                                simp only [Bool.false_eq_true, ↓reduceIte] at host
                                                exact (nonrefuse _ host.symm).elim
                                            | _ => rw [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                                          | _ => rw [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                                        | _ => rw [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                                      | _ => rw [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
                                    | _ => rw [hPs, hAs] at host; exact (nonrefuse _ host.symm).elim
  · rw [beq_false_of_ne hName] at host; simp only [Bool.false_eq_true, ↓reduceIte] at host
    exact (nonrefuse _ host.symm).elim

end Fir.Compiler.Primitives
