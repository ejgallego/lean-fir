module

public import FirTalos.Binary.ArrayPushStart
public import FirTalos.Binary.ArrayPushRetain
public import FirTalos.Binary.ArrayPushConsume

/-!
# Entering and leaving the shared Array.push copy loop

Use the heap at the end of the retain loop. The old receiver can occur
among its own elements, so consumption must read the current header.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushLoop

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking FirTalos.Resident.Reuse FirTalos.ResidentArrayReads
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Binary.ArrayPushAlloc FirTalos.Binary.ArrayPushSlots FirTalos.Binary.ArrayPushCopy
open FirTalos.Binary.ArrayPushStart FirTalos.Binary.ArrayPushRetain
open FirTalos.Linking.Joint.ArrayPushConsume

variable {tables : ClosureTables} {h h' : Spec.Heap .bits32} {s t : MemoryState}
    {am : AddrMap} {l new : Spec.Location} {c d : Spec.HeapCell .bits32}
    {xs : Array (Spec.Value .bits32)} {v : Spec.Value .bits32}
    {source dst w : Word32} {size : UInt32}
    {a : Store Host} {complete actual : Store Unit} {start g : Nat}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}

/-- The state established by either real allocation path initializes the
retain loop. At step zero the entire destination payload is still pending. -/
theorem enter {b : Store Unit} {final : Wasm.Mem} {blocks : ReleasedBlockIndex} {words : Array Word32}
    (writing : Writing R ends start g) (len : size.toNat = xs.size) (count : words.size = xs.size)
    (mem : MemRel true tables h { s with released := blocks } am)
    (rel : R (setHeap a s blocks) { b with mem := final })
    (ready : Ready final (ArrayPushInit.initialized b.mem (UInt32.ofNat dst.value)
      (size.toNat + 1) (2 * (size.toNat + 1))) (UInt32.ofNat source.value)
      (UInt32.ofNat dst.value) size (UInt32.ofNat w.value) words) :
    copyRetainInv R start g a { s with released := blocks } tables h am xs.toList words.toList
      (UInt32.ofNat source.value) (UInt32.ofNat dst.value) size.toNat 0
      { b with
        mem := ArrayPushInit.initialized b.mem (UInt32.ofNat dst.value)
          (size.toNat + 1) (2 * (size.toNat + 1)) } := by
  refine inv_zero (by simp [len]) (by simp [len, count]) mem (writing.store rel) rel
    rfl ready.pages ?_ ready.frame
  intro i lt
  obtain ⟨p, at_, read, _⟩ := ready.slots i lt
  exact ⟨p, at_, read⟩

/-- The used payload still fits in the linked memory after the retains.
The strict frontier also rules out wrap at the final address. -/
theorem last_bound {vs : List (Spec.Value .bits32)}
    (sv : StoreView start g a complete)
    (mem : MemRel true tables h' a.host.runtime.heap am)
    (run : retainsList h vs = .ok h')
    (targetCell : h[new]? = some d) (targetLive : d.live = true)
    (obj : d.object = .array (xs.push v)) (targetMap : am new = some dst)
    (len : size.toNat = xs.size) :
    let pos := arraySlotAddr (UInt32.ofNat dst.value) size
    pos.toNat = (UInt32.ofNat dst.value).toNat + headerBytes + 4 * size.toNat ∧
    pos.toNat + 4 ≤ complete.mem.pages * wasmPageBytes := by
  obtain ⟨_, there, alive, same, _⟩ := retainsList_preserveCell run targetCell
  have live := alive.trans targetLive
  obtain ⟨_, read, limit, _⟩ := mem.1.at_live there live targetMap
  have used := used_bound mem.1 there live (same.trans obj) targetMap read
  rw [Array.size_push] at used
  have endMem : a.host.runtime.heap.heapCursor ≤ complete.mem.pages * wasmPageBytes := by
    obtain ⟨_, related, mirrors⟩ := sv.memory
    rw [← related.size_eq]
    exact mem.1.frontier.cursorInBounds.trans mirrors.size
  have strict := sv.lists.fits
  dsimp only
  have exactAddr := arraySlotAddr_toNat (a := UInt32.ofNat dst.value) (idx := size)
    (by rw [word_toNat]; omega)
  refine ⟨exactAddr, ?_⟩
  rw [exactAddr, word_toNat]
  omega

/-- The deferred store gives the same whole linked state as consuming the
receiver in the completed one. -/
theorem restore {addr sourceWord value : UInt32} {hdr : Header}
    (other : complete = { actual with mem := complete.mem })
    (pending : PendingWord complete.mem actual.mem addr)
    (word : complete.mem.read32 addr = value)
    (fit : sourceWord.toNat + headerBytes ≤ UInt32.size)
    (apart : addr.toNat + 4 ≤ sourceWord.toNat ∨ sourceWord.toNat + headerBytes ≤ addr.toNat) :
    let consumed := consumeSharedStore actual sourceWord hdr
    { consumed with mem := consumed.mem.write32 addr value } =
      consumeSharedStore complete sourceWord hdr := by
  dsimp only
  rw [finish_shared (hdr := hdr) pending word fit apart]
  conv => rhs; rw [other]
  have same : ∀ mem, ({ consumeSharedStore actual sourceWord hdr with mem := mem } : Store Unit) =
      { actual with mem := mem } := by
    intro mem
    unfold consumeSharedStore
    split
    · rfl
    · split <;> rfl
  rw [same]
  conv => lhs; rw [other]
  unfold consumeSharedStore
  split
  · rfl
  · split <;> rfl

/-- Final iteration of the shared copy. Reading the old header before the
retains would give the wrong count for an element aliasing the receiver. -/
theorem after_copy {words : Array Word32}
    (writing : Writing R ends start g) (startMem : HeapRel tables h s am)
    (cell : h[l]? = some c) (live : c.live = true) (shared : c.exclusive = false)
    (map : am l = some source)
    (targetCell : h[new]? = some d) (targetLive : d.live = true)
    (obj : d.object = .array (xs.push v)) (targetMap : am new = some dst)
    (ne : l ≠ new) (val : SpecObjectRel am w v) (len : size.toNat = xs.size)
    (inc : incrementMany s words.toList = .ok t)
    (inv : copyRetainInv R start g a s tables h am xs.toList words.toList
      (UInt32.ofNat source.value) (UInt32.ofNat dst.value) size.toNat size.toNat actual) :
    ∃ hdr,
      HeaderAt actual.mem (UInt32.ofNat source.value) hdr ∧
      (hdr.flags &&& persistentFlag = persistentFlag ∨ (1 : UInt32) < hdr.refCount) ∧
      (arraySlotAddr (UInt32.ofNat dst.value) size).toNat + 4 ≤ actual.mem.pages * wasmPageBytes ∧
      0 < actual.mem.pages ∧
      let consumed := consumeSharedStore actual (UInt32.ofNat source.value) hdr
      R (replaceHeap a (consumeSharedHost t source))
        { consumed with
          mem := consumed.mem.write32 (arraySlotAddr (UInt32.ofNat dst.value) size)
            (UInt32.ofNat w.value) } := by
  obtain ⟨mid, raw, complete, xsLen, wordsLen, run, increments, mem, sv, rel, other, pages, _, frame⟩ :=
    inv
  rw [List.take_of_length_le xsLen.le] at run
  rw [List.take_of_length_le wordsLen.le] at increments
  cases Except.ok.inj (increments.symm.trans inc)
  obtain ⟨_, there, alive, _, many⟩ := still_shared startMem run cell live shared
  obtain ⟨hdr, read, region, inMem, count, consumed⟩ :=
    consumeSharedInput writing rel mem there alive many map
  obtain ⟨location, fits⟩ := last_bound sv mem run targetCell targetLive obj targetMap len
  have pending := pending_last location pages frame
  have last : complete.mem.read32 (arraySlotAddr (UInt32.ofNat dst.value) size) =
      UInt32.ofNat w.value := by
    rw [slot_eq, len]
    exact retained_slot sv mem run targetCell targetLive obj targetMap Array.getElem?_push_size val
  have apart := retained_apart mem.1 run cell live map targetCell targetLive obj targetMap ne read
  rw [Array.size_push] at apart
  have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.1
  have cap : complete.mem.pages * wasmPageBytes ≤ UInt32.size := by
    obtain ⟨_, resident, _⟩ := sv.memory
    rw [← resident.size_eq]
    exact resident.size_le
  have separate :
      (arraySlotAddr (UInt32.ofNat dst.value) size).toNat + 4 ≤ (UInt32.ofNat source.value).toNat ∨
      (UInt32.ofNat source.value).toNat + headerBytes ≤
        (arraySlotAddr (UInt32.ofNat dst.value) size).toNat := by
    rw [location, word_toNat, word_toNat]
    omega
  refine ⟨hdr, ?_, ?_, by rwa [← pages], ?_, ?_⟩
  · apply FirTalos.ResidentArrayReads.HeaderAt.of_bytes_eq cap pages.symm inMem
    intro x lo hi
    exact (pending.other x (by omega)).symm
  · rcases count with persistent | high
    · exact .inl persistent
    · exact .inr high
  · rw [pages] at fits
    unfold wasmPageBytes at fits
    omega
  · dsimp only
    rw [restore (hdr := hdr) other pending last (inMem.bound.trans cap) separate]
    exact consumed

end FirTalos.Binary.ArrayPushLoop
