module

public import FirTalos.Binary.LinkerArrayWriteFull
public import FirTalos.Binary.ClosureRecycler
public import FirTalos.Binary.ClosureRegionRelease
public import FirTalos.Binary.ArrayPushSlots
public import FirTalos.Binary.ArrayPushCopy
public import FirTalos.Binary.ArrayTail
public import FirTalos.Binary.LinkerStringPosRaw

/-! The installed recycler execution used by the exclusive-growth branch of
`Array.push`.  The frame and heap facts are kept explicit so callers can derive
them from allocation and `ClosureRegion` evidence. -/

@[expose] public section
set_option autoImplicit false

namespace FirTalos.Linking.ArrayPushRecycle

open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Concrete.ResidentRelease
open FirTalos.Resident.Reuse
open FirTalos.Binary.LinkerArrayWrite
open FirTalos.Binary.ArrayPushSlots
open FirTalos.Binary.ArrayPushCopy
open FirTalos.Linking FirTalos.Binary.LinkerStringPosRaw
open Fir.Wasm.Emit.ResidentAllocator (recycleName)
open FirTalos.Linking (ClosureRecycler)
open Fir.Wasm.Emit

/-- The final pushed value word lies inside the complete new allocation. -/
theorem arraySlot_insideAllocatedArray {dst idx : UInt32} {capacity : Nat}
    (slotFits : idx.toNat + 1 ≤ capacity)
    (noWrap : dst.toNat + arrayAllocBytes capacity ≤ UInt32.size) :
    dst.toNat ≤ (arraySlotAddr dst idx).toNat ∧
      (arraySlotAddr dst idx).toNat + 4 ≤ dst.toNat + arrayAllocBytes capacity := by
  have covers := arrayAllocBytes_coversCapacity capacity
  have startFits : dst.toNat + headerBytes + 4 * idx.toNat < UInt32.size := by omega
  have slotNat := arraySlotAddr_toNat startFits
  rw [slotNat]
  constructor <;> omega

/-- A validated live region always admits the concrete release-header write. -/
private theorem releaseLiveHeader_exists {state : MemoryState} {object : Word32} {hdr : Header}
    (region : ClosureRegion state object hdr) :
    ∃ dead, writeLiveHeader state object hdr.forRelease = .ok dead := by
  have facts := MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read
  have headerBound : object.value + headerBytes ≤ state.memory.size := by
    have minimum := facts.2.2.2.1
    have bound := facts.2.2.2.2.2
    omega
  obtain ⟨memory, wrote, _⟩ := Header.write_spec state.memory object hdr.forRelease headerBound
  refine ⟨{ state with memory }, ?_⟩
  unfold writeLiveHeader
  simp [wrote, liftMemory]

def pushMemHdr (after : Wasm.Store Unit) (dst : Word32) (hdr : Header)
    (capacity : Nat) : Wasm.Mem :=
  FirTalos.Binary.ArrayTail.afterUsedSlots
    (writeHeader32Aux2 after.mem (UInt32.ofNat dst.value) ObjectKind.opaque.code
      ResidentArray.arrayMarker (1 + hdr.aux1) (UInt32.ofNat capacity)
      (UInt32.ofNat (arrayAllocBytes capacity)))
    (UInt32.ofNat dst.value) (1 + hdr.aux1) (UInt32.ofNat (arrayAllocBytes capacity))

private theorem allocation_apart_headerSlot {source dst : Word32} {slot : UInt32}
    {sourceBytes extent offset : Nat}
    (apart : Apart ⟨source, sourceBytes⟩ ⟨dst, extent⟩)
    (slotIn : dst.value ≤ slot.toNat ∧ slot.toNat + 4 ≤ dst.value + extent)
    (headerIn : offset + 4 ≤ sourceBytes)
    (sourceEnd : source.value + sourceBytes ≤ UInt32.size) :
    (UInt32.ofNat source.value + UInt32.ofNat offset).toNat + 4 ≤ slot.toNat ∨
      slot.toNat + 4 ≤ (UInt32.ofNat source.value + UInt32.ofNat offset).toNat := by
  have pos : (UInt32.ofNat source.value + UInt32.ofNat offset).toNat = source.value + offset := by
    have sourceSmall : source.value < UInt32.size := by omega
    have offsetSmall : offset < UInt32.size := by omega
    have sumSmall : source.value + offset < UInt32.size := by omega
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' sourceSmall,
      UInt32.toNat_ofNat_of_lt' offsetSmall, Nat.mod_eq_of_lt sumSmall]
  change source.value + sourceBytes ≤ dst.value ∨ dst.value + extent ≤ source.value at apart
  rw [pos]
  rcases apart with before | after
  · left
    omega
  · right
    omega

/-- Run the decoded allocator recycler on a released block. `ClosureRecycler`
supplies the exact adapted function used by this call in the closed module. -/
theorem recycleRun {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {g recycleIdx : Nat} {st : Wasm.Store Unit} {frontier : Nat}
    {blocks : ReleasedBlockIndex} {w : Word32} {hdr : Header}
    (closed : n.imports = [])
    (recycler : ClosureRecycler sm n g)
    (recycleCall : FirTalos.callIndex? sm (.declaration recycleName) = some recycleIdx)
    (here : AtFrontier st g frontier)
    (lists : FreeLists st.mem frontier blocks)
    (dead : DeadBlock st.mem frontier ⟨w, hdr.allocationBytes.toNat⟩)
    (apart : ∀ x ∈ blocks, Apart ⟨w, hdr.allocationBytes.toNat⟩ x) :
    Wasm.TerminatesWith {} n recycleIdx st [.i32 (UInt32.ofNat w.value)]
      (fun st' values =>
        st' = { st with mem := recycled st.mem ⟨w, hdr.allocationBytes.toNat⟩ } ∧
        values = []) := by
  obtain ⟨wf, adapted, found⟩ := recycler recycleCall
  have notImport : n.imports[recycleIdx]? = none := by simp [closed]
  have found' : n.funcs[recycleIdx - n.imports.length]? = some wf := by
    simpa [closed] using found
  exact (recycle_push adapted notImport found' here lists dead apart).2

/-- Finish the exclusive-growth Array.push recycling step from the allocator
frame and the one pending value slot. The completed StoreView is the host
array after allocation; `pending` records the actual copy's only remaining
byte difference. -/
theorem pushRecycleRun {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g allocIdx recycleIdx : Nat}
    {host : Store Host} {before after : Wasm.Store Unit}
    {t : MemoryState} {rest : ReleasedBlockIndex} {obj dst : Word32} {hdr : Header}
    {capacity : Nat} {complete : Wasm.Mem}
    (closed : n.imports = [])
    (recycler : ClosureRecycler sm n g)
    (recycleCall : FirTalos.callIndex? sm (.declaration recycleName) = some recycleIdx)
    (base : heapBase ≤ start)
    (dstAbove : heapBase ≤ dst.value)
    (allocated : ArrayAllocationRun n allocIdx before after (arrayAllocBytes capacity)
      (UInt32.ofNat dst.value))
    (here : AtFrontier after g t.heapCursor)
    (completePages : complete.pages = after.mem.pages)
    (view : StoreView start g (setHeap host t rest) { after with mem := complete })
    (region : ClosureRegion (setHeap host t rest).host.runtime.heap obj hdr)
    (destApart : Apart ⟨obj, hdr.allocationBytes.toNat⟩ ⟨dst, arrayAllocBytes capacity⟩)
    (destApartRest : ∀ y ∈ rest, Apart ⟨dst, arrayAllocBytes capacity⟩ y)
    (slotFits : hdr.aux1.toNat + 1 ≤ capacity)
    (pending : PendingWord complete
      (copyMemWords (pushMemHdr after dst hdr capacity)
        (UInt32.ofNat dst.value + UInt32.ofNat headerBytes)
        (fun k => (pushMemHdr after dst hdr capacity).read32
          (UInt32.ofNat obj.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k)))
        hdr.aux1.toNat)
      (arraySlotAddr (UInt32.ofNat dst.value) hdr.aux1)) :
    let memHdr := pushMemHdr after dst hdr capacity
    let memCopy := copyMemWords memHdr (UInt32.ofNat dst.value + UInt32.ofNat headerBytes)
      (fun k => memHdr.read32 (UInt32.ofNat obj.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) hdr.aux1.toNat
    let deadBlock : ReleasedBlock := ⟨obj, hdr.allocationBytes.toNat⟩
    let bRec : Wasm.Store Unit :=
      { after with mem := recycled (releaseHeaderMemory memCopy (UInt32.ofNat obj.value)) deadBlock }
    Wasm.TerminatesWith {} n recycleIdx
      { after with mem := releaseHeaderMemory memCopy (UInt32.ofNat obj.value) }
      [.i32 (UInt32.ofNat obj.value)]
      (fun next vs => next = bRec ∧ vs = []) ∧
    (arraySlotAddr (UInt32.ofNat dst.value) hdr.aux1).toNat + 4 ≤ bRec.mem.pages * wasmPageBytes ∧
    0 < bRec.mem.pages := by
  let memHdr : Wasm.Mem := pushMemHdr after dst hdr capacity
  let memCopy : Wasm.Mem := copyMemWords memHdr (UInt32.ofNat dst.value + UInt32.ofNat headerBytes)
    (fun k => memHdr.read32 (UInt32.ofNat obj.value + UInt32.ofNat headerBytes + UInt32.ofNat (4 * k))) hdr.aux1.toNat
  let slot := arraySlotAddr (UInt32.ofNat dst.value) hdr.aux1
  let deadBlock : ReleasedBlock := ⟨obj, hdr.allocationBytes.toNat⟩
  let bRec : Wasm.Store Unit :=
    { after with mem := recycled (releaseHeaderMemory memCopy (UInt32.ofNat obj.value)) deadBlock }
  have slotInside := arraySlot_insideAllocatedArray
    (dst := UInt32.ofNat dst.value) slotFits allocated.extentNoWrap
  have dstWordSmall : dst.value < UInt32.size := by
    simpa [wordModulus] using dst.isLt
  have dstNat : (UInt32.ofNat dst.value).toNat = dst.value :=
    UInt32.toNat_ofNat_of_lt' dstWordSmall
  have slotInsideHost : dst.value ≤ slot.toNat ∧
      slot.toNat + 4 ≤ dst.value + arrayAllocBytes capacity := by
    simpa [dstNat] using slotInside
  have listComplete : FreeLists complete t.heapCursor rest := by
    simpa [setHeap, replaceHeap, clearFailure] using view.lists
  have sourceEnd : obj.value + hdr.allocationBytes.toNat < UInt32.size := by
    exact Nat.lt_of_le_of_lt region.limit listComplete.fits
  have headerMinimum : headerBytes ≤ hdr.allocationBytes.toNat :=
    (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.1
  have sourceHeaderEnd : obj.value + headerBytes < UInt32.size := by
    have minimum := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.1
    omega
  have pendingRelease :
      PendingWord (releaseHeaderMemory complete (UInt32.ofNat obj.value))
        (releaseHeaderMemory memCopy (UInt32.ofNat obj.value)) slot :=
    FirTalos.Binary.ArrayPushCopy.release_pending pending _
  obtain ⟨deadState, wrote⟩ := releaseLiveHeader_exists region
  obtain ⟨_, deadComplete⟩ := ClosureRegion.markDead view base region wrote
  have deadCopy : DeadBlock (releaseHeaderMemory memCopy (UInt32.ofNat obj.value)) t.heapCursor
      ⟨obj, hdr.allocationBytes.toNat⟩ := by
    have deadAt : DeadBlock (releaseHeaderMemory memCopy (UInt32.ofNat obj.value))
        (setHeap host t rest).host.runtime.heap.heapCursor
        ⟨obj, hdr.allocationBytes.toNat⟩ := by
      apply deadComplete.congr (mem' := releaseHeaderMemory memCopy (UInt32.ofNat obj.value))
        (Nat.le_refl _)
      intro i hi
      have wordApart := allocation_apart_headerSlot destApart slotInsideHost
        (offset := 4 * i) (by have hB : headerBytes = 32 := rfl; omega) sourceEnd.le
      have apartI := wordApart
      have same := pendingRelease.read (UInt32.ofNat obj.value + UInt32.ofNat (4 * i)) apartI
      have posEq : UInt32.ofNat obj.value + UInt32.ofNat (4 * i) =
          UInt32.ofNat (obj.value + 4 * i) := (UInt32.ofNat_add _ _).symm
      rw [← posEq]
      exact same.symm
    simpa [setHeap, replaceHeap, clearFailure] using deadAt
  have listsCopy : FreeLists (releaseHeaderMemory memCopy (UInt32.ofNat obj.value)) t.heapCursor rest := by
    refine free_lists_frame listComplete (Nat.le_refl _) listComplete.fits ?_
    intro x watched
    have outsideSlot : x < slot.toNat ∨ slot.toNat + 4 ≤ x := by
      rcases watched with below | ⟨y, memY, low, high⟩
      · left
        have slotAbove : heapBase ≤ slot.toNat := Nat.le_trans dstAbove slotInsideHost.1
        omega
      · have apart := destApartRest y memY
        change dst.value + arrayAllocBytes capacity ≤ y.address.value ∨
          y.address.value + y.bytes ≤ dst.value at apart
        rcases apart with before | after_
        · right
          exact Nat.le_trans slotInsideHost.2 (Nat.le_trans before low)
        · left
          have least := listComplete.least y memY
          omega
    have outsideSource : x < obj.value ∨ obj.value + headerBytes ≤ x := by
      rcases watched with below | ⟨y, memY, low, high⟩
      · left
        have mirrors := view.memory
        obtain ⟨_, _, mirrors⟩ := mirrors
        have objAbove := mirrors.above region.read
        exact Nat.lt_of_lt_of_le below (Nat.le_trans base objAbove)
      · have apart := region.apart y memY
        change obj.value + hdr.allocationBytes.toNat ≤ y.address.value ∨
          y.address.value + y.bytes ≤ obj.value at apart
        rcases apart with before | after_
        · right
          have headerToBlock := Nat.add_le_add_left headerMinimum obj.value
          exact Nat.le_trans headerToBlock (Nat.le_trans before low)
        · left
          have least := listComplete.least y memY
          omega
    calc
      (releaseHeaderMemory memCopy (UInt32.ofNat obj.value)).bytes x = memCopy.bytes x :=
        releaseHeader_bytes sourceHeaderEnd (by simpa using outsideSource)
      _ = complete.bytes x := (pending.other x outsideSlot).symm
  have hereCopy : AtFrontier { after with mem := releaseHeaderMemory memCopy (UInt32.ofNat obj.value) }
      g t.heapCursor := by
    apply here.write
    calc
      (releaseHeaderMemory memCopy (UInt32.ofNat obj.value)).pages = memCopy.pages := by
        simp [releaseHeaderMemory]
      _ = complete.pages := pending.pages.symm
      _ = after.mem.pages := completePages
  have hRecycleRun := recycleRun closed recycler recycleCall hereCopy listsCopy deadCopy region.apart
  have positivePages : 0 < after.mem.pages := by
    have base := here.base
    have inside := here.inside
    change 1024 ≤ t.heapCursor at base
    change t.heapCursor ≤ after.mem.pages * 65536 at inside
    omega
  have pagesRec : bRec.mem.pages = after.mem.pages := by
    calc
      bRec.mem.pages = (releaseHeaderMemory memCopy (UInt32.ofNat obj.value)).pages := by
        simp [bRec, recycled_pages]
      _ = memCopy.pages := by simp [releaseHeaderMemory]
      _ = complete.pages := pending.pages.symm
      _ = after.mem.pages := completePages
  have slotInMemory : slot.toNat + 4 ≤ after.mem.pages * wasmPageBytes := by
    calc
      slot.toNat + 4 ≤ (UInt32.ofNat dst.value).toNat + arrayAllocBytes capacity := slotInside.2
      _ ≤ after.mem.pages * wasmPageBytes := allocated.extentInMemory
  refine ⟨?_, ?_, ?_⟩
  · simpa [memHdr, memCopy, bRec] using hRecycleRun
  · rw [pagesRec]
    exact slotInMemory
  · rw [pagesRec]
    exact positivePages

end FirTalos.Linking.ArrayPushRecycle
