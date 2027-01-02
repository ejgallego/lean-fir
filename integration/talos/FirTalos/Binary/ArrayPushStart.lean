module

public import FirTalos.Binary.ArrayPushAlloc
public import FirTalos.Binary.ArrayPushCopy
public import FirTalos.Binary.ArrayPushInit

/-!
# Entering either copy loop of the linked array helper

From a successful hosted allocation and its linked allocator execution,
recover the initial loads for the actual Wasm copy. The old array is live
in the intermediate host heap and disjoint from the new one. The completed
Wasm memory provides the same loads for both arrays, even when the allocator
rewrote a free-list pointer or grew memory.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushStart

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking FirTalos.Resident.Reuse
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.ArrayPushInit FirTalos.Binary.ArrayPushSlots
open FirTalos.Binary.ArraySlotRead FirTalos.Binary.ArrayPushAlloc FirTalos.Binary.ArrayPushCopy

/-- Endpoints and matching loads just before the first copy. -/
structure Ready (complete actual : Wasm.Mem) (source dst size value : UInt32)
    (words : Array Word32) : Prop where
  pages : complete.pages = actual.pages
  sourceEnd : source.toNat + headerBytes + 4 * size.toNat ≤ actual.pages * wasmPageBytes
  sourceStrict : source.toNat + headerBytes + 4 * size.toNat < UInt32.size
  destEnd : dst.toNat + headerBytes + 4 * (size.toNat + 1) ≤ UInt32.size
  apart : source.toNat + headerBytes + 4 * size.toNat ≤ dst.toNat ∨
    dst.toNat + headerBytes + 4 * (size.toNat + 1) ≤ source.toNat
  frame : ∀ x, ¬ deferredSlotBytes dst 0 size.toNat x → complete.bytes x = actual.bytes x
  slots : ∀ i, i < size.toNat → ∃ w, words.toList[i]? = some w ∧
    actual.read32 (source + UInt32.ofNat headerBytes + UInt32.ofNat (4 * i)) = UInt32.ofNat w.value ∧
    complete.read32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * i)) = UInt32.ofNat w.value
  last : complete.read32 (arraySlotAddr dst size) = value

theorem Ready.pending {complete actual : Wasm.Mem} {source dst size value : UInt32}
    {words : Array Word32} (ready : Ready complete actual source dst size value words) :
    PendingWord complete (copyMemWords actual (dst + UInt32.ofNat headerBytes)
      (fun i => actual.read32 (source + UInt32.ofNat headerBytes + UInt32.ofNat (4 * i)))
      size.toNat) (arraySlotAddr dst size) := by
  apply copy_pending ready.destEnd ready.pages ready.frame
  intro i hi
  obtain ⟨_, _, src, dst⟩ := ready.slots i hi
  exact dst.trans src.symm

theorem next_size (size : UInt32) : UInt32.ofNat (size.toNat + 1) = 1 + size := by
  rw [UInt32.ofNat_add, UInt32.ofNat_toNat, UInt32.add_comm]
  rfl

theorem word_toNat (w : Word32) : (UInt32.ofNat w.value).toNat = w.value :=
  UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using w.isLt)

theorem slot_eq (w : Word32) (size : UInt32) :
    arraySlotAddr (UInt32.ofNat w.value) size =
      UInt32.ofNat (w.value + headerBytes + 4 * size.toNat) := by
  rw [arraySlotAddr_eq, UInt32.ofNat_add, UInt32.ofNat_add, UInt32.ofNat_mul, UInt32.ofNat_toNat]
  rfl

variable {tables : ClosureTables} {h : Spec.Heap .bits32} {s : MemoryState}
    {am : AddrMap} {l : Spec.Location} {c : Spec.HeapCell .bits32} {xs : Array (Spec.Value .bits32)}
    {source dst : Word32} {words : Array Word32}
    {v : Spec.Value .bits32} {w : Word32} {size : UInt32}
    {a : Store Host} {b : Store Unit} {start g : Nat}

/-- All initial source loads and completed destination loads. -/
private theorem ready_of_view {actual : Wasm.Mem} {d : Spec.HeapCell .bits32} {new : Spec.Location}
    (sv : StoreView start g a b)
    (mem : MemRel true tables h a.host.runtime.heap am)
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs)
    (map : am l = some source) (dest : h[new]? = some d) (destLive : d.live = true)
    (destObj : d.object = .array (xs.push v)) (destMap : am new = some dst)
    (ne : l ≠ new) (length : size.toNat = xs.size)
    (each : ∀ (i : Nat) x, xs[i]? = some x → ∃ p, words[i]? = some p ∧ SpecObjectRel am p x)
    (val : SpecObjectRel am w v)
    (pages : b.mem.pages = actual.pages)
    (frame : ∀ x, ¬ deferredSlotBytes (UInt32.ofNat dst.value) 0 size.toNat x →
      b.mem.bytes x = actual.bytes x) :
    Ready b.mem actual (UInt32.ofNat source.value) (UInt32.ofNat dst.value) size
      (UInt32.ofNat w.value) words := by
  obtain ⟨srcHdr, srcRead, srcLimit, _⟩ := mem.1.at_live cell live map
  obtain ⟨dstHdr, dstRead, dstLimit, _⟩ := mem.1.at_live dest destLive destMap
  have srcBound := used_bound mem.1 cell live obj map srcRead
  have dstBound := used_bound mem.1 dest destLive destObj destMap dstRead
  rw [Array.size_push] at dstBound
  have disjoint := mem.1.disjoint _ _ _ _ _ _ _ _ ne cell live dest destLive map destMap srcRead dstRead
  have strict := sv.lists.fits
  have capacity : a.host.runtime.heap.heapCursor ≤ actual.pages * wasmPageBytes := by
    obtain ⟨_, related, mirrors⟩ := sv.memory
    rw [← pages, ← related.size_eq]
    exact mem.1.frontier.cursorInBounds.trans mirrors.size
  refine ⟨pages, ?_, ?_, ?_, ?_, frame, ?_, ?_⟩
  · rw [word_toNat]; omega
  · rw [word_toNat]; omega
  · rw [word_toNat]; omega
  · rw [word_toNat, word_toNat]; omega
  · intro i lt
    have inRange : i < xs.size := by omega
    obtain ⟨p, found, rel⟩ := each i xs[i] (Array.getElem?_eq_getElem inRange)
    refine ⟨p, by simpa using found, ?_, ?_⟩
    · have src := readSlot sv mem cell live obj map (Array.getElem?_eq_getElem inRange) rel
      rw [← UInt32.ofNat_add, ← UInt32.ofNat_add]
      refine Eq.trans (read32_congr (by omega) ?_) src
      intro x lo hi
      apply Eq.symm
      apply frame
      unfold deferredSlotBytes
      rw [word_toNat]
      omega
    · rw [← UInt32.ofNat_add, ← UInt32.ofNat_add]
      exact readSlot sv mem dest destLive destObj destMap (Array.getElem?_push_lt inRange) rel
  · rw [slot_eq, length]
    exact readSlot sv mem dest destLive destObj destMap Array.getElem?_push_size val

/-- The source cell is unchanged by appending any new heap cell. -/
private theorem old_cell {d : Spec.HeapCell .bits32} (cell : h[l]? = some c) :
    (h.push d)[l]? = some c := by
  have lt := (Array.getElem?_eq_some_iff.mp cell).1
  rw [Array.getElem?_push_lt lt, ← Array.getElem?_eq_getElem lt, cell]

/-- The source and destination of the copy in the intermediate heap. -/
structure Placement (h : Spec.Heap .bits32) (l : Spec.Location) (c d : Spec.HeapCell .bits32) :
    Prop where
  old : (h.push d)[l]? = some c
  dest : (h.push d)[h.size]? = some d
  distinct : l ≠ h.size

/-- Use the allocator frame and the host allocation together. In particular
the physical destination can be below the old receiver on a reuse hit. -/
theorem prepare {n : Wasm.Module} {allocIdx cap : Nat} {b₁ : Store Unit}
    {t : MemoryState} {rest : ReleasedBlockIndex} {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop}
    (writing : Writing R ends start g)
    (mem : MemRel true tables h a.host.runtime.heap am)
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs)
    (map : am l = some source) (length : size.toNat = xs.size)
    (count : words.size = xs.size) (fit : xs.size + 1 ≤ cap)
    (each : ∀ (i : Nat) x, xs[i]? = some x → ∃ p, words[i]? = some p ∧ SpecObjectRel am p x)
    (val : SpecObjectRel am w v)
    (ok : allocateIn (allocateResidentArray · (words.push w) cap) a.host.runtime.heap.released
      a.host.runtime.heap = .ok (t, rest, dst))
    (stage : Frame R n start g allocIdx a b b₁ t rest dst (words.push w).size cap) :
    am.Extends (am.extend h.size dst) ∧
    MemRel true tables (h.push { object := .array (xs.push v) }) { t with released := rest }
      (am.extend h.size dst) ∧
    Placement h l c { object := .array (xs.push v) } ∧
    ∃ complete : Wasm.Mem,
      R (setHeap a t rest) { b₁ with mem := complete } ∧
      Ready complete (initialized b₁.mem (UInt32.ofNat dst.value) (size.toNat + 1) cap)
        (UInt32.ofNat source.value) (UInt32.ofNat dst.value) size (UInt32.ofNat w.value) words := by
  obtain ⟨ext, post⟩ := mem_of_allocated mem (by simp [count]) (by simpa using fit)
    (push_words count each val) ok
  have placed : Placement h l c { object := .array (xs.push v) } :=
    ⟨old_cell cell, Array.getElem?_push_size, Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp cell).1⟩
  obtain ⟨complete, ready, pages, frame⟩ := stage.ready
  have len : (words.push w).size = size.toNat + 1 := by rw [Array.size_push, count, length]
  rw [len] at frame
  refine ⟨ext, post, placed, complete, ready, ?_⟩
  apply ready_of_view (words := words) (size := size)
    (actual := initialized b₁.mem (UInt32.ofNat dst.value) (size.toNat + 1) cap) (writing.store ready) post
    placed.old live obj (ext _ _ map) placed.dest rfl rfl (am.extend_self _ _) placed.distinct length
    _ (val.mono ext) pages
  · intro x outside
    apply frame
    unfold deferredSlotBytes at outside
    rw [word_toNat] at outside
    omega
  · intro i x at_
    obtain ⟨p, read, rel⟩ := each i x at_
    exact ⟨p, read, rel.mono ext⟩

/-- Each increment targets a value that was already live before the
destination existed. It cannot change a reference count in the new block. -/
theorem old_slots {am' : AddrMap} {d : Spec.HeapCell .bits32}
    (ext : am.Extends am')
    (each : ∀ (i : Nat) x, xs[i]? = some x → ∃ p, words[i]? = some p ∧ SpecObjectRel am p x)
    (alive : ∀ x ∈ xs, LiveValue h x) :
    ∀ (i : Nat) p x, words.toList[i]? = some p → xs.toList[i]? = some x →
      SpecObjectRel am' p x ∧ LiveValue (h.push d) x ∧ x.loc? ≠ some h.size := by
  intro i p x pw xv
  rw [Array.getElem?_toList] at pw xv
  obtain ⟨p', pw', rel⟩ := each i x xv
  cases Option.some.inj (pw'.symm.trans pw)
  have old := alive x (Array.mem_of_getElem? xv)
  refine ⟨rel.mono ext, ?_, ?_⟩
  · intro l points
    obtain ⟨c, at_, live⟩ := old l points
    exact ⟨c, old_cell at_, live⟩
  · intro points
    obtain ⟨_, at_, _⟩ := old _ points
    exact Nat.lt_irrefl _ (Array.getElem?_eq_some_iff.mp at_).1

end FirTalos.Binary.ArrayPushStart
