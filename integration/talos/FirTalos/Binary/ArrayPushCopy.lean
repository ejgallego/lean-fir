module

public import FirTalos.Binary.ArrayPushSlots
public import FirTalos.Binary.LinkerArrayWriteFull
public import FirTalos.Binary.ClosureRegionRelease

/-!
# Completing a copied array

The host constructs the new array before updating reference counts or
recycling the old allocation. The Wasm helper writes the last slot after
these operations. Prove that the two orders give the same entire store.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushCopy

open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentRelease
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Binary.ArrayPushSlots

variable {actual complete : Wasm.Mem} {addr value : UInt32}

/-- An exclusive grow copies every old word without retaining it. Applying
the same one-slot argument as in the shared loop leaves only the last slot. -/
theorem copy_pending {dst size : UInt32} {f : Nat → UInt32}
    (fit : dst.toNat + headerBytes + 4 * (size.toNat + 1) ≤ UInt32.size)
    (pages : complete.pages = actual.pages)
    (deferred : ∀ x, ¬ deferredSlotBytes dst 0 size.toNat x → complete.bytes x = actual.bytes x)
    (words : ∀ i, i < size.toNat →
      complete.read32 (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * i)) = f i) :
    PendingWord complete (copyMemWords actual (dst + UInt32.ofNat headerBytes) f size.toNat)
      (arraySlotAddr dst size) := by
  have upto (k : Nat) (le : k ≤ size.toNat) :
      ∀ x, ¬ deferredSlotBytes dst k size.toNat x → complete.bytes x =
        (copyMemWords actual (dst + UInt32.ofNat headerBytes) f k).bytes x := by
    induction k with
    | zero => exact deferred
    | succ k ih =>
      have : UInt32.size = 4294967296 := rfl
      have step : (dst + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)).toNat =
          dst.toNat + headerBytes + 4 * k := by
        rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by omega),
          UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [copyMemWords]
      exact advance step (words k le) (ih (Nat.le_of_succ_le le))
  exact pending_last (arraySlotAddr_toNat (by omega))
    (pages.trans (copyMemWords_pages ..).symm) (upto _ le_rfl)

private theorem read_equal {left right : Wasm.Mem} {pos : UInt32}
    (eq : ∀ x, pos.toNat ≤ x → x < pos.toNat + 4 → left.bytes x = right.bytes x) :
    left.read32 pos = right.read32 pos := by
  have atByte (k : Nat) (small : k < 4) := eq (pos.toNat + k) (by omega) (by omega)
  simp only [Wasm.Mem.read32, eq pos.toNat le_rfl (by omega), atByte 1 (by decide),
    atByte 2 (by decide), atByte 3 (by decide)]

/-- Releasing the header writes the same seven words in each store. -/
theorem release_pending (p : PendingWord complete actual addr) (source : UInt32) :
    PendingWord (releaseHeaderMemory complete source) (releaseHeaderMemory actual source) addr := by
  unfold releaseHeaderMemory
  repeat' apply PendingWord.write
  exact p

private theorem recycle_pending (p : PendingWord complete actual addr)
    (above : heapBase ≤ addr.toNat) (blk : ReleasedBlock) :
    PendingWord (recycled complete blk) (recycled actual blk) addr := by
  unfold recycled
  split
  · have entry : (entryAt (slot blk.bytes)).toNat + 4 ≤ addr.toNat := by
      have h := slot_lt blk.bytes
      rw [entry_toNat h]
      unfold heapBase at above
      omega
    unfold pushed
    rw [p.read _ (.inl entry)]
    exact (p.write _ _).write _ _
  · exact p

/-- The last word lies in the destination allocation, away from both the
retired source and the table of free-list heads. Even if the source is too
small for a link, the last store recovers exactly the expected memory. -/
theorem finish_exclusive {source : Word32} {hdr : Header}
    (p : PendingWord complete actual addr)
    (word : complete.read32 addr = value)
    (above : heapBase ≤ addr.toNat)
    (minimum : headerBytes ≤ hdr.allocationBytes.toNat)
    (fits : source.value + hdr.allocationBytes.toNat < UInt32.size)
    (apart : addr.toNat + 4 ≤ source.value ∨
      source.value + hdr.allocationBytes.toNat ≤ addr.toNat) :
    (closureRegionReleasedMemory actual source hdr).write32 addr value =
      closureRegionReleasedMemory complete source hdr := by
  have lag : PendingWord (closureRegionReleasedMemory complete source hdr)
      (closureRegionReleasedMemory actual source hdr) addr :=
    recycle_pending (release_pending p _) above _
  apply lag.finish
  refine Eq.trans (read_equal ?_) word
  intro x lo hi
  have bound : source.value + headerBytes < UInt32.size := by omega
  unfold closureRegionReleasedMemory recycled
  split
  · next large =>
    change leastReusable ≤ hdr.allocationBytes.toNat at large
    unfold leastReusable at large
    have := slot_lt hdr.allocationBytes.toNat
    unfold heapBase at above
    rw [pushed_bytes (by exact bound) (by dsimp only; omega) (by dsimp only; omega)]
    exact releaseHeader_bytes bound (by omega)
  · exact releaseHeader_bytes bound (by omega)

/-- The final shared-case store also restores the completed memory when
consuming the old array decrements its count, or when consumption is inert. -/
theorem finish_shared {before after : Store Unit} {source : UInt32} {hdr : Header}
    (p : PendingWord before.mem after.mem addr)
    (word : before.mem.read32 addr = value)
    (fit : source.toNat + headerBytes ≤ UInt32.size)
    (apart : addr.toNat + 4 ≤ source.toNat ∨ source.toNat + headerBytes ≤ addr.toNat) :
    (consumeSharedStore after source hdr).mem.write32 addr value =
      (consumeSharedStore before source hdr).mem := by
  have lag : PendingWord (consumeSharedStore before source hdr).mem
      (consumeSharedStore after source hdr).mem addr := by
    unfold consumeSharedStore
    split
    · exact p
    · split
      · exact p
      · exact p.write _ _
  apply lag.finish
  refine Eq.trans (read_equal ?_) word
  intro x lo hi
  have endCount : headerRefCountOffset + 4 ≤ headerBytes := by decide
  exact consumeSharedStore_bytes_outside _ _ _ fit (by omega)

/-- Deleting the transferred array frees only its header. The slots were
moved to the new array and must not be released as individual references. -/
theorem delete_transferred {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} {a : Store Host} {b : Store Unit} {s t : MemoryState}
    {blocks rest : ReleasedBlockIndex} {source : Word32} {hdr : Header}
    (writing : Writing R ends start g) (rel : R (setHeap a s blocks) b)
    (region : ClosureRegion ({ s with released := blocks } : MemoryState) source hdr)
    (ok : deleteIn (s, blocks) source = .ok (t, rest)) :
    t.heapCursor = s.heapCursor ∧
    R (setHeap a t rest) { b with mem := closureRegionReleasedMemory b.mem source hdr } := by
  have read : s.readLiveHeader source = .ok hdr := region.read
  have heap := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ read).1
  have nz : (source == Word32.zero) = false := by
    change (source.value == 0) = false
    apply beq_eq_false_iff_ne.mpr
    intro eq
    simp [Word32.classify, eq] at heap
  simp only [deleteIn, deleteObject, nz, heap, read, Bool.false_eq_true, ↓reduceIte,
    liftMemory, Bind.bind, Except.bind] at ok
  cases promoted : hdr.isPromotedTag with
  | true => rw [promoted] at ok; cases ok
  | false =>
    rw [promoted] at ok
    cases wrote : writeLiveHeader s source hdr.forRelease with
    | error err => rw [wrote] at ok; cases ok
    | ok u =>
      rw [wrote] at ok
      cases ok
      have moved : writeLiveHeader (setHeap a s blocks).host.runtime.heap source hdr.forRelease =
          .ok { t with released := blocks } := by
        change writeLiveHeader { s with released := blocks } _ _ = _
        simp only [writeLiveHeader, liftMemory, Bind.bind, Except.bind, pure, Except.pure] at wrote ⊢
        split at wrote <;> cases wrote
        rfl
      have final := ClosureRegion.release writing rel region moved
      exact ⟨(headerWrite_fields wrote).1, final⟩

end FirTalos.Binary.ArrayPushCopy
