module

public import FirTalos.Binary.LinkerArrayWriteFull
public import FirTalos.Binary.ClosureRegion
public import Fir.Compiler.ArrayWriteHost
public import Fir.Wasm.Concrete.ArrayAllocationCorrectness

/-!
# Initializing a resident array before the copy loop

A successful hosted allocation already contains the completed payload. The
binary helper first installs its header and clears the unused tail. We relate
these states by completing only the slots still to be written. The same
argument covers a fresh block and an exact-size recycled block.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushInit

open Wasm Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Resident.Reuse
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Binary.LinkerStringPosRaw


private theorem getElem?_of_readByte {m m' : LinearMemory} {x : Nat}
    (eq : m.readByte x = m'.readByte x) : m[x]? = m'[x]? := by
  unfold LinearMemory.readByte at eq
  cases h : m[x]? <;> cases h' : m'[x]? <;> simp_all

/-- The block made by the host. A recycled allocation uses this same image at
a different address, including its zero spare capacity and alignment bytes. -/
private structure Image (s t : MemoryState) (a : Word32)
    (elements : Array Word32) (cap : Nat) : Prop where
  sizeLe : elements.size ≤ cap
  address : a.value = s.heapCursor
  cursor : t.heapCursor = s.heapCursor + arrayAllocBytes cap
  size : t.memory.size = (s.memory.growToFit (s.heapCursor + arrayAllocBytes cap)).size
  bound : a.value + arrayAllocBytes cap ≤ t.memory.size
  fits : a.value + arrayAllocBytes cap ≤ UInt32.size
  frontier : t.FrontierInvariant
  below : ∀ x, x < s.heapCursor → t.memory[x]? = s.memory[x]?
  header : ∀ j (hj : j < 8) r, r < 4 →
    t.memory[a.value + 4 * j + r]? = some (LinearMemory.byte32
      ([ObjectKind.opaque.code, liveFlag, 1, UInt32.ofNat (arrayAllocBytes cap),
        ResidentArray.arrayMarker, UInt32.ofNat elements.size, UInt32.ofNat cap, 0][j]'(by simp; exact hj))
      (8 * r))
  spare : ∀ x, a.value + headerBytes + 4 * elements.size ≤ x →
    x < a.value + arrayAllocBytes cap → t.memory[x]? = some 0

private theorem image_of_alloc {s t : MemoryState} {a : Word32}
    {elements : Array Word32} {cap : Nat} (valid : s.FrontierInvariant)
    (ok : allocateResidentArray s elements cap = .ok (t, a)) :
    Image s t a elements cap := by
  obtain ⟨le, sz, cp⟩ := allocateResidentArray_bounds ok
  obtain ⟨mid, obj, fields, cursor⟩ :=
    allocateResidentArray_decompose s t elements cap a le sz cp ok
  have fieldEnd : objectFieldAddress a.value elements.toList.length =
      a.value + headerBytes + 4 * elements.size := by
    simp [objectFieldAddress, target]
  have fits : objectFieldAddress a.value elements.toList.length ≤
      a.value + arrayAllocBytes cap := by
    rw [fieldEnd]
    have := arrayAllocBytes_coversCapacity cap
    omega
  obtain ⟨front, _, written, spare⟩ := valid.allocateObject_writeObjectFields obj fits fields
  have frontier : t.FrontierInvariant := front.congr rfl cursor
  obtain ⟨raw, alloc, installed, cur, _⟩ := MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ obj
  have bump := MemoryState.allocate_spec s raw (arrayAllocBytes cap) a alloc
  have addr := valid.allocateObject_address obj
  have align₁ := align8_eq_of_mod_eq_zero s.heapCursor (by simpa [target] using valid.cursorAligned)
  have align₂ := align8_eq_of_mod_eq_zero _ (arrayAllocBytes_aligned cap)
  have cur' : t.heapCursor = s.heapCursor + arrayAllocBytes cap := by
    rw [cursor, cur, bump.cursor, align₁, align₂]
  obtain ⟨same, _, header⟩ := writeUInt32s_facts installed
  refine ⟨le, addr, cur', ?_, ?_, ?_, frontier, ?_, ?_, ?_⟩
  · rw [written.size, same, bump.memory, align₁, align₂]
  · rw [addr, ← cur']
    exact frontier.cursorInBounds
  · rw [← align₂]
    exact bump.endWithinAddressSpace
  · intro x lo
    exact getElem?_of_readByte
      ((allocateResidentArray_prefixExtension s t elements cap a valid le sz cp ok).readByte x lo)
  · intro j hj r hr
    have low : a.value + 4 * j + r < objectFieldAddress a.value 0 := by
      change a.value + 4 * j + r < a.value + 32 + 4 * 0
      omega
    rw [getElem?_of_readByte (written.byteFrame _ (.inl low))]
    exact header j hj r hr
  · intro x lo hi
    exact spare x (fieldEnd.symm ▸ lo) hi

/-- Actual Wasm memory immediately before copying the old elements. -/
def initialized (mem : Wasm.Mem) (dst : UInt32) (size cap : Nat) : Wasm.Mem :=
  ArrayTail.afterUsedSlots
    (writeHeader32Aux2 mem dst ObjectKind.opaque.code ResidentArray.arrayMarker
      (UInt32.ofNat size) (UInt32.ofNat cap) (UInt32.ofNat (arrayAllocBytes cap)))
    dst (UInt32.ofNat size) (UInt32.ofNat (arrayAllocBytes cap))

@[simp] theorem initialized_pages (mem : Wasm.Mem) (dst : UInt32) (size cap : Nat) :
    (initialized mem dst size cap).pages = mem.pages := by
  simp [initialized]

private theorem initialized_byte {size cap : Nat} (mem : Wasm.Mem) (dst : UInt32) (x : Nat)
    (le : size ≤ cap) (fits : arrayAllocBytes cap < UInt32.size) :
    (initialized mem dst size cap).bytes x =
      if dst.toNat + headerBytes + 4 * size ≤ x ∧ x < dst.toNat + arrayAllocBytes cap
      then 0
      else (writeHeader32Aux2 mem dst ObjectKind.opaque.code ResidentArray.arrayMarker
        (UInt32.ofNat size) (UInt32.ofNat cap) (UInt32.ofNat (arrayAllocBytes cap))).bytes x := by
  have cover := arrayAllocBytes_coversCapacity cap
  have sz : size < UInt32.size := by omega
  have beginFit : headerBytes + 4 * size < UInt32.size := by omega
  have endEq : dst.toNat + (headerBytes + 4 * size) +
      (arrayAllocBytes cap - (headerBytes + 4 * size)) = dst.toNat + arrayAllocBytes cap := by
    omega
  simp only [initialized, ArrayTail.afterUsedSlots, ContainerTail.zeroTailFill, Wasm.Mem.fill,
    UInt32.toNat_ofNat_of_lt' sz, UInt32.toNat_ofNat_of_lt' beginFit,
    UInt32.toNat_ofNat_of_lt' fits, endEq, Nat.add_assoc]

/-- Initializing a recycled block may change its spare bytes, but leaves every
byte outside the allocation untouched. -/
theorem initialized_outside {size cap : Nat} {mem : Wasm.Mem} {dst : UInt32} {x : Nat}
    (le : size ≤ cap) (fits : arrayAllocBytes cap < UInt32.size)
    (bound : dst.toNat + arrayAllocBytes cap ≤ UInt32.size)
    (out : x < dst.toNat ∨ dst.toNat + arrayAllocBytes cap ≤ x) :
    (initialized mem dst size cap).bytes x = mem.bytes x := by
  have := arrayAllocBytes_least cap
  rw [initialized_byte _ _ _ le fits, ite_eq_right (by omega)]
  exact writeHeader32Aux2_outside _ (by omega) (by omega)

/-- Fill only the live slots with bytes from the host image. The binary
store may have a different page count or free-list links from the host. -/
private def completed (mem : Wasm.Mem) (dst : UInt32) (size cap : Nat)
    (image : LinearMemory) (base : Nat) : Wasm.Mem :=
  let init := initialized mem dst size cap
  { init with bytes := fun x =>
      if dst.toNat + headerBytes ≤ x ∧ x < dst.toNat + headerBytes + 4 * size
      then image[base + (x - dst.toNat)]?.getD 0
      else init.bytes x }

private theorem completed_outside {mem : Wasm.Mem} {dst : UInt32} {size cap : Nat}
    {image : LinearMemory} {base x : Nat}
    (out : x < dst.toNat + headerBytes ∨ dst.toNat + headerBytes + 4 * size ≤ x) :
    (completed mem dst size cap image base).bytes x = (initialized mem dst size cap).bytes x := by
  simp only [completed, ite_eq_right (show ¬ (dst.toNat + headerBytes ≤ x ∧
    x < dst.toNat + headerBytes + 4 * size) by omega)]

private theorem Image.outside {s t : MemoryState} {a : Word32} {elements : Array Word32}
    {cap : Nat} {mem : Wasm.Mem} {dst : UInt32}
    (img : Image s t a elements cap)
    (fits : arrayAllocBytes cap < UInt32.size)
    (bound : dst.toNat + arrayAllocBytes cap ≤ UInt32.size)
    (x : Nat) (out : x < dst.toNat ∨ dst.toNat + arrayAllocBytes cap ≤ x) :
    (completed mem dst elements.size cap t.memory a.value).bytes x = mem.bytes x := by
  have := arrayAllocBytes_coversCapacity cap
  have := img.sizeLe
  rw [completed_outside (by omega)]
  exact initialized_outside img.sizeLe fits bound out

private theorem Image.inside {s t : MemoryState} {a : Word32} {elements : Array Word32}
    {cap : Nat} {mem : Wasm.Mem} {dst : UInt32}
    (img : Image s t a elements cap)
    (fits : arrayAllocBytes cap < UInt32.size)
    (bound : dst.toNat + arrayAllocBytes cap ≤ UInt32.size)
    (off : Nat) (lt : off < arrayAllocBytes cap) :
    t.memory[a.value + off]? =
      some ((completed mem dst elements.size cap t.memory a.value).bytes (dst.toNat + off)) := by
  by_cases first : off < headerBytes
  · have := arrayAllocBytes_least cap
    rw [completed_outside (.inl (by omega)), initialized_byte _ _ _ img.sizeLe fits, ite_eq_right (by omega)]
    have eq : off = 4 * (off / 4) + off % 4 := by omega
    have j : off / 4 < 8 := by change off < 32 at first; omega
    have r : off % 4 < 4 := by omega
    rw [eq, ← Nat.add_assoc, ← Nat.add_assoc dst.toNat,
      writeHeader32Aux2_inside _ (by omega) j r]
    exact img.header _ j _ r
  by_cases slot : off < headerBytes + 4 * elements.size
  · have inside : dst.toNat + headerBytes ≤ dst.toNat + off ∧
        dst.toNat + off < dst.toNat + headerBytes + 4 * elements.size := by omega
    have ok : a.value + off < t.memory.size := by have := img.bound; omega
    simp only [completed, ite_eq_left inside, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem ok,
      Option.getD_some]
  · rw [completed_outside (.inr (by omega)), initialized_byte _ _ _ img.sizeLe fits, ite_eq_left (by omega)]
    exact img.spare _ (by omega) (by omega)

/-- The two ways in which the allocator can produce this host result. -/
private inductive Origin (s : MemoryState) (elements : Array Word32) (cap : Nat) :
    MemoryState → ReleasedBlockIndex → Word32 → Prop where
  | reuse {u : MemoryState} {base : Word32} {blk : ReleasedBlock} {rest : ReleasedBlockIndex} :
      Image .initial u base elements cap →
      ReleasedBlockIndex.takeExact s.released (arrayAllocBytes cap) = some (blk, rest) →
      Origin s elements cap (s.moveTo u base blk) rest blk.address
  | bump {t : MemoryState} {dst : Word32} :
      Image s t dst elements cap →
      ReleasedBlockIndex.takeExact s.released (arrayAllocBytes cap) = none →
      Origin s elements cap t s.released dst

private theorem initial_enough {elements : Array Word32} {cap : Nat}
    (le : elements.size ≤ cap) (fits : heapBase + arrayAllocBytes cap ≤ UInt32.size) :
    ∃ t a, allocateResidentArray .initial elements cap = .ok (t, a) := by
  apply allocateResidentArray_enough (HeapRel.initial (tables := ⟨#[], #[], []⟩)) le
  change arrayAllocBytes cap ≤ UInt32.size - heapBase
  omega

private theorem origin_of_success {s t : MemoryState} {dst : Word32}
    {rest : ReleasedBlockIndex} {elements : Array Word32} {cap : Nat}
    (low : heapBase ≤ s.heapCursor) (valid : s.FrontierInvariant)
    (ok : allocateIn (allocateResidentArray · elements cap) s.released s = .ok (t, rest, dst)) :
    Origin s elements cap t rest dst := by
  have init : ∃ t₀ a₀, allocateResidentArray .initial elements cap = .ok (t₀, a₀) := by
    cases run : allocateResidentArray .initial elements cap with
    | ok pair => exact ⟨pair.1, pair.2, rfl⟩
    | error err =>
      simp only [allocateIn, run] at ok
      cases direct : allocateResidentArray s elements cap with
      | error _ => rw [direct] at ok; cases ok
      | ok pair =>
        obtain ⟨m, a⟩ := pair
        have img := image_of_alloc valid direct
        obtain ⟨u, base, done⟩ := initial_enough img.sizeLe
          ((Nat.add_le_add_right (low.trans_eq img.address.symm) _).trans img.fits)
        cases run.symm.trans done
  obtain ⟨u, base, alone⟩ := init
  have img := image_of_alloc MemoryState.initial_frontierInvariant alone
  have spent : u.heapCursor - MemoryState.initial.heapCursor = arrayAllocBytes cap := by
    rw [img.cursor, Nat.add_sub_cancel_left]
  simp only [allocateIn, alone, spent] at ok
  cases take : ReleasedBlockIndex.takeExact s.released (arrayAllocBytes cap) with
  | none =>
    rw [take] at ok
    cases direct : allocateResidentArray s elements cap with
    | error _ => rw [direct] at ok; cases ok
    | ok pair =>
      obtain ⟨m, a⟩ := pair
      rw [direct] at ok
      cases ok
      exact .bump (image_of_alloc valid direct) take
  | some pair =>
    obtain ⟨blk, blocks⟩ := pair
    rw [take] at ok
    cases ok
    exact .reuse img take

/-- Conditions under which the Wasm allocator must trap. The host can still
return in the page-limit case, or when the cursor would be exactly 2^32. -/
def OutOfSpace (s : MemoryState) (limit cap : Nat) : Prop :=
  UInt32.size ≤ arrayAllocBytes cap ∨
    (ReleasedBlockIndex.takeExact s.released (arrayAllocBytes cap) = none ∧
      (UInt32.size ≤ s.heapCursor + arrayAllocBytes cap ∨
        limit < pagesFor (s.heapCursor + arrayAllocBytes cap)))

theorem outOfSpace_of_failed {s : MemoryState} {elements : Array Word32} {cap : Nat}
    {limit : Nat} {e : ConcreteError}
    {mem : Wasm.Mem} (le : elements.size ≤ cap) (free : FreeLists mem s.heapCursor s.released)
    (lack : wordModulus - s.heapCursor < residentArrayAllocationBytes cap)
    (error : allocateIn (allocateResidentArray · elements cap) s.released s = .error e) :
    OutOfSpace s limit cap := by
  change UInt32.size - s.heapCursor < arrayAllocBytes cap at lack
  right
  refine ⟨?_, .inl (by omega)⟩
  cases take : ReleasedBlockIndex.takeExact s.released (arrayAllocBytes cap) with
  | none => rfl
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    have selected := ReleasedBlockIndex.takeExact_sound take
    have memBlk := (SpecHeap.takeExact_perm selected).mem_iff.mpr (List.mem_cons_self ..)
    have dead := free.dead blk memBlk
    have room := dead.limit.trans (Nat.le_of_lt free.fits)
    rw [selected.selectedExact] at room
    obtain ⟨u, a, alone⟩ := initial_enough le ((Nat.add_le_add_right dead.base _).trans room)
    have img := image_of_alloc MemoryState.initial_frontierInvariant alone
    have no := (SpecHeap.allocateIn_fails error).2 u a alone
    rw [img.cursor, Nat.add_sub_cancel_left, take] at no
    contradiction

/-- State at the allocator return. The completed memory is identical to the
concrete initialized store except on the slots that the helper will write.
The free lists and frontier here are those of the actual allocator run. -/
structure Frame (R : Store Host → Store Unit → Prop) (n : Wasm.Module)
    (start g allocIdx : Nat) (a : Store Host) (b b₁ : Store Unit) (t : MemoryState)
    (rest : ReleasedBlockIndex) (dst : Word32) (size cap : Nat) : Prop where
  run : ArrayAllocationRun n allocIdx b b₁ (arrayAllocBytes cap) (UInt32.ofNat dst.value)
  lists : FreeLists b₁.mem t.heapCursor rest
  here : AtFrontier b₁ g t.heapCursor
  grows : a.host.runtime.heap.heapCursor ≤ t.heapCursor
  above : start ≤ dst.value
  limit : dst.value + arrayAllocBytes cap ≤ t.heapCursor
  fits : arrayAllocBytes cap < UInt32.size
  apart : ∀ y ∈ rest, Apart ⟨dst, arrayAllocBytes cap⟩ y
  stable : ∀ {source hdr}, ClosureRegion a.host.runtime.heap source hdr →
    t.readLiveHeader source = .ok hdr ∧
    Apart ⟨source, hdr.allocationBytes.toNat⟩ ⟨dst, arrayAllocBytes cap⟩
  ready : ∃ complete : Wasm.Mem,
    R (setHeap a t rest) { b₁ with mem := complete } ∧
    complete.pages = b₁.mem.pages ∧
    ∀ x, x < dst.value + headerBytes ∨ dst.value + headerBytes + 4 * size ≤ x →
      complete.bytes x = (initialized b₁.mem (UInt32.ofNat dst.value) size cap).bytes x

private theorem frontier_move {s u : MemoryState} {base : Word32} {blk : ReleasedBlock}
    (valid : s.FrontierInvariant) (limit : blk.address.value + blk.bytes ≤ s.heapCursor) :
    (s.moveTo u base blk).FrontierInvariant := by
  refine ⟨valid.cursorAligned, ?_, ?_⟩
  · simpa only [MemoryState.moveTo, LinearMemory.paste_size] using valid.cursorInBounds
  · intro x lo hi
    simp only [MemoryState.moveTo, LinearMemory.paste_size] at lo hi ⊢
    rw [LinearMemory.paste_other _ _ (.inr (by simp only [Array.size_extract]; omega))]
    exact valid.unusedZero _ lo hi

private theorem link_end {mem : Wasm.Mem} {frontier bytes : Nat}
    {rest : ReleasedBlockIndex} {place : UInt32}
    (base : heapBase ≤ frontier) (free : FreeLists mem frontier rest)
    (ptr : place = entryAt (slot bytes) ∨ ∃ y ∈ rest, place = linkAt y) :
    place.toNat + 4 ≤ frontier := by
  rcases ptr with rfl | ⟨y, hy, rfl⟩
  · have h := slot_lt bytes
    rw [entry_toNat h]
    unfold heapBase at base
    omega
  · have lim := (free.dead y hy).limit
    have least := free.least y hy
    have fits := free.fits
    unfold leastReusable at least
    have : headerBytes = 32 := rfl
    have : headerAux3Offset = 28 := rfl
    unfold linkAt
    rw [UInt32.toNat_ofNat_of_lt' (by omega)]
    omega

variable {V : Type} {n : Wasm.Module} {start g allocIdx cap : Nat}
  {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop}
  {a : Store Host} {b : Store Unit} {elements : Array Word32}

private theorem reuse_frame {u : MemoryState} {base : Word32}
    {blk : ReleasedBlock} {rest : ReleasedBlockIndex} {place value : UInt32}
    (alloc : Allocating n R view full ends start g) (rel : R a b)
    (img : Image .initial u base elements cap)
    (take : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (arrayAllocBytes cap) =
      some (blk, rest))
    (ptr : place = entryAt (slot (arrayAllocBytes cap)) ∨ ∃ y ∈ rest, place = linkAt y)
    (limit : blk.address.value + arrayAllocBytes cap ≤ a.host.runtime.heap.heapCursor)
    (here : AtFrontier { b with mem := b.mem.write32 place value } g a.host.runtime.heap.heapCursor)
    (lists : FreeLists (b.mem.write32 place value) a.host.runtime.heap.heapCursor rest)
    (run : Wasm.TerminatesWith {} n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes cap))]
      (fun b₁ vs => b₁ = { b with mem := b.mem.write32 place value } ∧
        vs = [.i32 (UInt32.ofNat blk.address.value)])) :
    Frame R n start g allocIdx a b { b with mem := b.mem.write32 place value }
      (a.host.runtime.heap.moveTo u base blk) rest blk.address elements.size cap := by
  let s := a.host.runtime.heap
  let dst := UInt32.ofNat blk.address.value
  let mem := b.mem.write32 place value
  let final := completed mem dst elements.size cap u.memory base.value
  have asNat : dst.toNat = blk.address.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using blk.address.isLt)
  have noWrap : dst.toNat + arrayAllocBytes cap ≤ UInt32.size := by
    rw [asNat]
    exact limit.trans lists.fits.le
  have fits : arrayAllocBytes cap < UInt32.size :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _ |>.trans limit) lists.fits
  have selected := ReleasedBlockIndex.takeExact_sound take
  have members := SpecHeap.takeExact_perm selected
  have above := alloc.releasedAbove rel blk (members.mem_iff.mpr (List.mem_cons_self ..))
  have restAbove : ∀ y ∈ rest, start ≤ y.address.value :=
    fun y hy => alloc.releasedAbove rel y (members.mem_iff.mpr (.tail _ hy))
  have outside : ∀ x, x < blk.address.value ∨ blk.address.value + arrayAllocBytes cap ≤ x →
      final.bytes x = mem.bytes x := by
    intro x h
    exact img.outside fits noWrap x (by rwa [asNat])
  have inside : ∀ off, off < arrayAllocBytes cap →
      u.memory[base.value + off]? = some (final.bytes (blk.address.value + off)) := by
    intro off lt
    have got := img.inside (mem := mem) fits noWrap off lt
    rw [asNat] at got
    exact got
  have pages : final.pages = b.mem.pages := rfl
  have sv := storeView_after_block_reuse (alloc.store rel) alloc.startBase above take ptr
    lists pages outside img.bound inside
  have zero : ZeroTail { b with mem := final } := by
    intro x hx
    change b.mem.pages * wasmPageBytes ≤ x at hx
    have bound : s.heapCursor ≤ x := here.inside.trans hx
    have endPtr := link_end here.base lists ptr
    change final.bytes x = 0
    rw [outside _ (.inr (limit.trans bound))]
    exact (mem_write32_byte_outside (.inr (endPtr.trans bound))).trans (alloc.zeroTail rel _ hx)
  have valid : (s.moveTo u base blk).FrontierInvariant :=
    frontier_move (alloc.frontier rel) (by rw [selected.selectedExact]; exact limit)
  have report := reportBytes_after_block_reuse alloc.startBase above ptr restAbove
    (fun y hy => (lists.dead y hy).limit) lists.least lists.fits outside
  have ready : R (setHeap a (s.moveTo u base blk) rest) { b with mem := final } :=
    alloc.keep (heap := s.moveTo u base blk) (blocks := rest) rel sv (alloc.startLe rel)
      restAbove (valid.congr rfl rfl)
      (by simpa only [MemoryState.moveTo, LinearMemory.paste_size] using alloc.pageAlign rel)
      zero (by simpa only [pages, Wasm.Store.memoryCap] using alloc.cap rel) rfl rfl (fun _ _ => rfl) report
  refine ⟨⟨run, noWrap, ?_⟩, lists, here, le_rfl, above, limit, fits, ?_, ?_, final, ready, rfl, ?_⟩
  · change dst.toNat + arrayAllocBytes cap ≤ _
    rw [asNat]
    exact limit.trans here.inside
  · have pw : (blk :: rest).Pairwise Apart :=
      (members.pairwise_iff Apart.symm).mp (alloc.store rel).lists.apart
    rw [← selected.selectedExact]
    exact (List.pairwise_cons.mp pw).1
  · intro source hdr region
    have away := region.apart blk (members.mem_iff.mpr (List.mem_cons_self ..))
    rw [← selected.selectedExact]
    refine ⟨readLiveHeader_of_bytes_eq (Nat.le_of_eq (LinearMemory.paste_size ..).symm)
      region.read ?_, away⟩
    intro x lo hi
    have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.1
    have outside : x < blk.address.value ∨ blk.address.value + blk.bytes ≤ x := by
      rcases away with left | right
      · exact .inl ((hi.trans_le (Nat.add_le_add_left least _)).trans_le left)
      · exact .inr (right.trans lo)
    have width : (u.memory.extract base.value (base.value + blk.bytes)).size ≤ blk.bytes := by
      rw [Array.size_extract]; omega
    have byte : (s.moveTo u base blk).memory[x]? = s.memory[x]? :=
      LinearMemory.paste_other _ _ (by omega)
    change (s.moveTo u base blk).memory.readByte x = s.memory.readByte x
    simp only [LinearMemory.readByte, byte]
    rw [show (s.moveTo u base blk).memory.size = s.memory.size from LinearMemory.paste_size ..]
  · intro x out
    exact completed_outside (by rwa [asNat])

private theorem bump_frame {t : MemoryState} {dst : Word32}
    (alloc : Allocating n R view full ends start g) (rel : R a b)
    (img : Image a.host.runtime.heap t dst elements cap)
    (fits : a.host.runtime.heap.heapCursor + arrayAllocBytes cap < UInt32.size)
    (here : AtFrontier (bumped b g (a.host.runtime.heap.heapCursor + arrayAllocBytes cap)) g
      (a.host.runtime.heap.heapCursor + arrayAllocBytes cap))
    (lists : FreeLists (bumped b g (a.host.runtime.heap.heapCursor + arrayAllocBytes cap)).mem
      (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) a.host.runtime.heap.released)
    (pageCap : (bumped b g (a.host.runtime.heap.heapCursor + arrayAllocBytes cap)).mem.pages ≤
      (bumped b g (a.host.runtime.heap.heapCursor + arrayAllocBytes cap)).memoryCap n 0)
    (run : Wasm.TerminatesWith {} n allocIdx b [.i32 (UInt32.ofNat (arrayAllocBytes cap))]
      (fun b₁ vs => b₁ = bumped b g (a.host.runtime.heap.heapCursor + arrayAllocBytes cap) ∧
        vs = [.i32 (UInt32.ofNat a.host.runtime.heap.heapCursor)])) :
    Frame R n start g allocIdx a b (bumped b g (a.host.runtime.heap.heapCursor + arrayAllocBytes cap))
      t a.host.runtime.heap.released dst elements.size cap := by
  let s := a.host.runtime.heap
  let addr := UInt32.ofNat dst.value
  let next := s.heapCursor + arrayAllocBytes cap
  let b₁ := bumped b g next
  let final := completed b₁.mem addr elements.size cap t.memory dst.value
  have asNat : addr.toNat = dst.value := UInt32.toNat_ofNat_of_lt'
    (by simpa [wordModulus] using dst.isLt)
  have noWrap : addr.toNat + arrayAllocBytes cap ≤ UInt32.size := asNat.symm ▸ img.fits
  have small : arrayAllocBytes cap < UInt32.size := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fits
  have outside : ∀ x, x < s.heapCursor ∨ s.heapCursor + arrayAllocBytes cap ≤ x →
      final.bytes x = b.mem.bytes x := by
    intro x h
    exact img.outside (mem := b₁.mem) small noWrap x (by rwa [asNat, img.address])
  have inside : ∀ off, off < arrayAllocBytes cap →
      t.memory[s.heapCursor + off]? = some (final.bytes (s.heapCursor + off)) := by
    intro off lt
    have got := img.inside (mem := b₁.mem) small noWrap off lt
    rw [asNat] at got
    change t.memory[a.host.runtime.heap.heapCursor + off]? =
      some (final.bytes (a.host.runtime.heap.heapCursor + off))
    rw [← img.address]
    exact got
  have pages : final.pages = b₁.mem.pages := rfl
  have above : ∀ x, next ≤ x → x < t.memory.size → t.memory[x]? = some 0 :=
    fun x hx => img.frontier.unusedZero _ (img.cursor.le.trans hx)
  obtain ⟨align, zero, sv⟩ := storeView_after_block_bump (alloc.store rel)
    (alloc.startBase.trans (alloc.startLe rel)) (alloc.startLe rel) (alloc.frontier rel)
    (alloc.pageAlign rel) (alloc.zeroTail rel) (arrayAllocBytes_aligned cap) fits here lists
    pages outside img.cursor img.size img.below above inside
  obtain ⟨fields, len, globals⟩ := bumped_globals_frame b g next final
  have grows : s.heapCursor ≤ t.heapCursor := by rw [img.cursor]; exact Nat.le_add_right ..
  have ready : R (setHeap a t s.released) { b₁ with mem := final } :=
    alloc.keep (heap := t) (blocks := s.released) rel sv ((alloc.startLe rel).trans grows)
      (alloc.releasedAbove rel) (img.frontier.congr rfl rfl) align zero pageCap fields len globals
      (fun x _ hx => outside x (.inl (hx.trans_le (alloc.startLe rel))))
  refine ⟨⟨?_, noWrap, ?_⟩, ?_, ?_, grows, ?_, ?_, small, ?_, ?_, final, ready, rfl, ?_⟩
  · rw [img.address]
    exact run
  · change addr.toNat + arrayAllocBytes cap ≤ _
    rw [asNat, img.address]
    exact here.inside
  · rw [img.cursor]
    exact lists
  · rw [img.cursor]
    exact here
  · rw [img.address]
    exact alloc.startLe rel
  · rw [img.address, img.cursor]
  · intro y hy
    right
    change y.address.value + y.bytes ≤ dst.value
    rw [img.address]
    exact ((alloc.store rel).lists.dead y hy).limit
  · intro source hdr region
    have growsMem : s.memory.size ≤ t.memory.size := by
      rw [img.size]
      unfold LinearMemory.growToFit
      split
      · exact le_rfl
      · simp [s]
    refine ⟨readLiveHeader_of_bytes_eq growsMem region.read ?_, .inl ?_⟩
    · intro x lo hi
      have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.1
      have before : x < s.heapCursor := Nat.lt_of_lt_of_le (by omega) region.limit
      have lt := before.trans_le (alloc.frontier rel).cursorInBounds
      simp only [s, LinearMemory.readByte, img.below x before, Array.getElem?_eq_getElem lt]
    · change source.value + hdr.allocationBytes.toNat ≤ dst.value
      rw [img.address]
      exact region.limit
  · intro x out
    exact completed_outside (by rwa [asNat])

/-- A successful host allocation either gives the exact state needed to
start copying, or the linked allocator must trap. The latter is impossible
when the host cursor is strict and the binary has the full 32-bit page cap. -/
theorem frame_of_success {sm : Fir.Wasm.Module} {gAlloc : Wasm.Function}
    {t : MemoryState} {dst : Word32} {rest : ReleasedBlockIndex}
    (alloc : Allocating n R view full ends start g) (rel : R a b)
    (closed : n.imports = []) (mem32 : n.memIs64 = false)
    (adapt : FirTalos.function sm (ResidentAllocator.allocateFunction g) = .ok gAlloc)
    (found : n.funcs[allocIdx]? = some gAlloc)
    (ok : allocateIn (allocateResidentArray · elements cap) a.host.runtime.heap.released
      a.host.runtime.heap = .ok (t, rest, dst)) :
    (∃ b₁, Frame R n start g allocIdx a b b₁ t rest dst elements.size cap) ∨
      (OutOfSpace a.host.runtime.heap (b.memoryCap n 0) cap ∧
        ¬ (t.heapCursor < UInt32.size ∧ b.memoryCap n 0 = 65536)) := by
  have low := alloc.startBase.trans (alloc.startLe rel)
  have origin := origin_of_success low (alloc.frontier rel) ok
  have fits : arrayAllocBytes cap < UInt32.size := by
    have pos : 0 < heapBase := by decide
    cases origin with
    | reuse img =>
      have bound := img.fits
      rw [img.address] at bound
      change heapBase + arrayAllocBytes cap ≤ UInt32.size at bound
      omega
    | bump img =>
      have bound := img.fits
      rw [img.address] at bound
      omega
  rcases array_allocBlock_dispatch alloc rel closed mem32 adapt found fits with
    ⟨blk, rest₁, place, value, take, ptr, _, _, limit, _, here, lists, run⟩ |
    ⟨none_, room, _, here, lists, pageCap, run⟩ | ⟨none_, oom, _⟩
  · cases origin with
    | bump _ missing => cases missing.symm.trans take
    | reuse img selected =>
      cases Option.some.inj (selected.symm.trans take)
      exact .inl ⟨_, reuse_frame alloc rel img selected ptr limit here lists run⟩
  · cases origin with
    | reuse _ selected => cases selected.symm.trans none_
    | bump img => exact .inl ⟨_, bump_frame alloc rel img room here lists pageCap run⟩
  · cases origin with
    | reuse _ selected => cases selected.symm.trans none_
    | bump img =>
      refine .inr ⟨.inr ⟨none_, oom⟩, ?_⟩
      rintro ⟨strict, fullCap⟩
      rw [img.cursor] at strict
      rcases oom with end_ | pages
      · exact Nat.not_lt_of_ge end_ strict
      · rw [fullCap] at pages
        unfold pagesFor wasmPageBytes at pages
        unfold UInt32.size at strict
        omega

end FirTalos.Binary.ArrayPushInit
