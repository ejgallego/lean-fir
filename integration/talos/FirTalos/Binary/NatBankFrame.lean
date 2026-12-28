import Fir.Compiler.NatBanks
import FirTalos.Binary.RuntimeHeadroomStore

/-!
# Framing a private arithmetic prefix

A module with just the end marker places its report immediately after the
two slots. A call may leave arbitrary bytes in the slots and selector.
Neither the report header, free-list words nor heap can observe such writes.
No zero initialization or clearing of the private region is assumed.
-/

set_option autoImplicit false
namespace FirTalos.Linking.Headroom

open Wasm Fir.Compiler.NatBanks Fir.Wasm.Concrete Fir.Wasm.Emit
open FirTalos.Resident.Reuse FirTalos.Concrete FirTalos.Correctness
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode

theorem decoded_banks {out : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {n : Wasm.Module}
    (layout : out.dataSegments = #[marker]) (decoded : Decoded out bytes rows n) :
    (reportDescriptor n).start = finish ∧
    (reportDescriptor n).finish = finish + align8 (8 + Fir.Compiler.Contract.floorReportBytes) := by
  obtain ⟨lo, hi⟩ := reportDescriptor_eq_linked decoded
  rw [lo, hi, linkedReportFinish, linkedReportStart, layout]
  decide

/-- Only the selector and the two temporary objects are writable. -/
structure BankWrites (before after : Wasm.Mem) : Prop where
  pages : after.pages = before.pages
  frame : ∀ i, i < selector ∨ finish ≤ i → after.bytes i = before.bytes i

namespace BankWrites

variable {m m' m'' : Wasm.Mem}

theorem refl (m : Wasm.Mem) : BankWrites m m := ⟨rfl, fun _ _ => rfl⟩

theorem trans (first : BankWrites m m') (second : BankWrites m' m'') : BankWrites m m'' :=
  ⟨second.pages.trans first.pages,
    fun i hi => (second.frame i hi).trans (first.frame i hi)⟩

theorem write32 (frame : BankWrites m m') (ptr word : UInt32)
    (lo : selector ≤ ptr.toNat) (hi : ptr.toNat + 4 ≤ finish) :
    BankWrites m (m'.write32 ptr word) :=
  frame.trans ⟨rfl, fun _ _ => mem_write32_byte_outside (by omega)⟩

theorem write64 (frame : BankWrites m m') (ptr : UInt32) (limb : UInt64)
    (lo : selector ≤ ptr.toNat) (hi : ptr.toNat + 8 ≤ finish) :
    BankWrites m (m'.write64 ptr limb) :=
  frame.trans ⟨rfl, fun _ _ => mem_write64_byte_outside (by omega)⟩

/-- Both initialization and toggling of the selector are framed. -/
theorem select (frame : BankWrites m m') (p : UInt32) :
    BankWrites m (m'.write32 (UInt32.ofNat selector) p) :=
  frame.write32 _ _ (by decide) (by decide)

/-- A bounded limb index gives a real Wasm32 address inside this slot
including the final eight bytes at maximum capacity. -/
theorem limb (frame : BankWrites m m') (p : UInt32)
    (slot : p.toNat = first ∨ p.toNat = second) (i : Nat) (index : i < maxLimbs) (v : UInt64) :
    BankWrites m (m'.write64 (p + UInt32.ofNat (headerBytes + naturalLimbBytes * i)) v) := by
  have inside : selector ≤ p.toNat ∧ p.toNat + Fir.Compiler.Contract.floorBytes ≤ finish := by
    rcases slot with h | h <;> rw [h] <;> decide
  have fit : headerBytes + naturalLimbBytes * i + 8 ≤ Fir.Compiler.Contract.floorBytes := by
    unfold maxLimbs Fir.Compiler.Contract.floorBytes naturalLimbBytes headerBytes at *
    omega
  have space : finish < UInt32.size := by decide
  have addr : (p + UInt32.ofNat (headerBytes + naturalLimbBytes * i)).toNat =
      p.toNat + (headerBytes + naturalLimbBytes * i) := by
    rw [← (show UInt32.ofNat p.toNat = p from UInt32.ofNat_toNat), ← UInt32.ofNat_add, UInt32.ofNat_toNat,
      UInt32.toNat_ofNat_of_lt' (by omega)]
  apply frame.write64 <;> rw [addr] <;> omega

end BankWrites

variable {start g world0 : Nat} {n : Wasm.Module} {T : Table}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} {mem : Wasm.Mem}

/-- Reconstruct the resident mirror even though it records the *entire*
linear memory, including the dirty private region. -/
private theorem bank_mirror {s t : MemoryState} (rel : ResidentMemoryRel t b.mem)
    (mirror : Mirrors start s t) (low : finish ≤ start) (before : start ≤ s.heapCursor)
    (writes : BankWrites b.mem mem) :
    ∃ t', ResidentMemoryRel t' mem ∧ Mirrors start s t' := by
  let t' := {t with memory := readLinearMemory mem}
  have size : t'.memory.size = t.memory.size := by
    simp only [t', readLinearMemory, Array.size_ofFn, rel.size_eq, writes.pages]
  have rel' : ResidentMemoryRel t' mem :=
    ⟨by rw [size, rel.size_eq, writes.pages], by rw [size]; exact rel.size_le,
     fun i hi => by simp [t', readLinearMemory]⟩
  have keep (i : Nat) (lo : start ≤ i) (hi : i < t.memory.size) :
      t'.memory[i]? = t.memory[i]? := by
    have hi' : i < t'.memory.size := size ▸ hi
    rw [Array.getElem?_eq_getElem hi', Array.getElem?_eq_getElem hi, ← rel'.byte_eq i hi',
      ← rel.byte_eq i hi, writes.frame i (.inr (Nat.le_trans low lo))]
  refine ⟨t', rel', ?_, by rw [size]; exact mirror.size, mirror.cursor, ?_,
    mirror.low, mirror.aligned, mirror.least⟩
  · intro i own hi
    exact (keep i own.1 (Nat.lt_of_lt_of_le hi mirror.size)).trans (mirror.bytes _ own hi)
  · refine ⟨mirror.frontier.cursorAligned, by rw [size]; exact mirror.frontier.cursorInBounds, ?_⟩
    intro i le hi
    have bound : i < t.memory.size := size ▸ hi
    have fromCursor : start ≤ t.heapCursor := mirror.cursor.symm ▸ before
    exact (keep i (Nat.le_trans fromCursor le) bound).trans (mirror.frontier.unusedZero _ le bound)

/-- A private prefix is disjoint from both report words. -/
private theorem bank_header {trace} (inv : RoomLowInv n b.mem.bytes trace)
    (loc : (reportDescriptor n).start = finish) (writes : BankWrites b.mem mem) :
    RoomLowInv n mem.bytes trace := by
  have keep (ptr : Nat) (lo : finish ≤ ptr) (hi : ptr < UInt32.size) :
      (⟨0, mem.bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat ptr) =
      (⟨0, b.mem.bytes⟩ : Wasm.Mem).read32 (UInt32.ofNat ptr) := by
    apply Binary.PanicReportProof.read32_of_bytes_eq
    intro k hk
    rw [UInt32.toNat_ofNat_of_lt' hi]
    exact writes.frame _ (.inr (by omega))
  unfold RoomLowInv at inv ⊢
  rw [loc] at inv ⊢
  exact ⟨(keep finish le_rfl (by decide)).trans inv.1,
    (keep (finish + ResidentPanicReport.overflowOffset) (Nat.le_add_right ..) (by decide)).trans inv.2⟩

/-- Before publishing the result, the unchanged hosted heap and the
actual resident store still meet the original headroom relation. -/
theorem roomStore_after_banks (room : RoomStore n T start g world0 dispatch descriptors a b)
    (loc : (reportDescriptor n).start = finish) (low : finish ≤ start)
    (writes : BankWrites b.mem mem) :
    RoomStore n T start g world0 dispatch descriptors a {b with mem} := by
  obtain ⟨r, cap⟩ := room
  have lists : FreeLists mem a.host.runtime.heap.heapCursor a.host.runtime.heap.released := by
    refine free_lists_frame r.store.lists le_rfl r.store.lists.fits ?_
    intro i watch
    apply writes.frame
    rcases watch with small | ⟨blk, at_, above, _⟩
    · exact .inl small
    · exact .inr (le_trans low (le_trans (r.releasedAbove _ at_) above))
  obtain ⟨t, rel, mirror⟩ := r.store.memory
  have tail : ZeroTail {b with mem} := by
    intro i hi
    change mem.pages * wasmPageBytes ≤ i at hi
    rw [writes.pages] at hi
    have bound := le_trans low (le_trans r.startLe (le_trans r.frontier.cursorInBounds mirror.size))
    rw [rel.size_eq] at bound
    exact (writes.frame i (.inr (le_trans bound hi))).trans (r.zeroTail _ hi)
  exact ⟨{r with
    store := ⟨bank_mirror rel mirror low r.startLe writes, lists, r.store.frontier⟩
    zeroTail := tail
    cap := le_trans (le_of_eq writes.pages) r.cap
    low := bank_header r.low loc writes}, cap⟩


/-- For outputs carrying just the end marker the decoded module supplies
both bounds. The caller only needs to show the footprint of its writes. -/
theorem decoded_roomStore_after_banks {out : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} (layout : out.dataSegments = #[marker])
    (decoded : Decoded out bytes rows n)
    (room : RoomStore n T (linkedReportFinish out) g world0 dispatch descriptors a b)
    (writes : BankWrites b.mem mem) :
    RoomStore n T (linkedReportFinish out) g world0 dispatch descriptors a {b with mem} := by
  obtain ⟨header, end_⟩ := decoded_banks layout decoded
  have bound : finish ≤ linkedReportFinish out := by
    rw [← (reportDescriptor_eq_linked decoded).2, end_]
    exact Nat.le_add_right ..
  exact roomStore_after_banks room header bound writes

end FirTalos.Linking.Headroom
