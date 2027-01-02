import FirTalos.Binary.NatDivWideExec

/-! # Exact result placement for the two division workers -/

set_option autoImplicit false

namespace FirTalos.Binary.NatDivLinked
open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap FirTalos.Concrete Fir.Wasm.Emit
open FirTalos.Binary.NatDivOutput
open FirTalos.Binary.LinkerNatAddSubAlloc (LiveNaturalBlock)
open FirTalos.Linking FirTalos.Correctness FirTalos.ExecSteps
open FirTalos.Resident.Reuse (entryAt linkAt slot pagesFor bumped takeExact_split)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)

variable {sm : Fir.Wasm.Module} {n : Wasm.Module} {start g : Nat} {V : Type}
  {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
  {full : Store Unit → Prop} {ends : Store Host → Prop}
  {a : Store Host} {b : Store Unit} {u v : Word32} {x y z : Nat} {Q : Assertion Unit}

def bytes (z : Nat) := headerBytes + naturalLimbBytes * (naturalLimbs z).length

theorem size_bytes (z : Nat) : bytes z = 32 + 8*limbs z := rfl

private theorem live {s : MemoryState} (h : LiveNaturalBlock s u x) (big : 2^31 ≤ x) :
    heapBase ≤ u.value ∧ u.value+32+8*limbs x ≤ s.heapCursor ∧
    ∀ r ∈ s.released, u.value+32+8*limbs x ≤ r.address.value ∨ r.address.value+r.bytes ≤ u.value := by
  rcases h with ⟨small,_⟩ | h
  · unfold maxImmediatePayload at small; omega
  · exact h

private theorem nz {p : Nat} (lo : heapBase ≤ p) (hi : p < UInt32.size) :
    UInt32.ofNat p ≠ 0 := by
  rw [Ne, ← UInt32.toNat_inj, UInt32.toNat_ofNat_of_lt' hi]
  unfold heapBase at lo
  change p ≠ 0
  omega

private theorem reuse_preserves {blk : ReleasedBlock} {rest : ReleasedBlockIndex}
    {place linkVal : UInt32}
    (sv : StoreView start g a b)
    (take : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (bytes z) = some (blk,rest))
    (where_ : place = entryAt (slot (bytes z)) ∨ ∃ r ∈ rest, place = linkAt r)
    (h : LiveNaturalBlock a.host.runtime.heap u x) (big : 2^31 ≤ x) :
    Agrees b.mem (b.mem.write32 place linkVal) (UInt32.ofNat u.value) (limbs x) ∧
    Apart (UInt32.ofNat u.value) (limbs x) (UInt32.ofNat blk.address.value) z := by
  obtain ⟨lo,_,apart⟩ := live h big
  have perm := takeExact_perm (ReleasedBlockIndex.takeExact_sound take)
  have mem : blk ∈ a.host.runtime.heap.released := perm.mem_iff.mpr (List.mem_cons_self ..)
  obtain ⟨_,_,_,_,_,sz⟩ := takeExact_split take
  rw [size_bytes] at sz
  unfold Agrees Apart
  rw [UInt32.toNat_ofNat_of_lt' u.isLt, UInt32.toNat_ofNat_of_lt' blk.address.isLt]
  refine ⟨?_, by have := apart blk mem; omega⟩
  intro j hj hj'
  apply FirTalos.Linking.mem_write32_byte_outside
  rcases where_ with rfl | ⟨r, hr, rfl⟩
  · rw [FirTalos.Resident.Reuse.entry_toNat (FirTalos.Resident.Reuse.slot_lt _)]
    have := FirTalos.Resident.Reuse.slot_lt (bytes z)
    unfold heapBase at lo
    omega
  · have member : r ∈ a.host.runtime.heap.released :=
      perm.mem_iff.mpr (List.mem_cons_of_mem _ hr)
    have lim := (sv.lists.dead r member).limit
    have least : 32 ≤ r.bytes := sv.lists.least r member
    have := sv.lists.fits
    have aux : headerAux3Offset = 28 := rfl
    have eq : (linkAt r).toNat = r.address.value+28 := UInt32.toNat_ofNat_of_lt' (by omega)
    rw [eq]
    have := apart r member
    omega

private theorem bump_preserves (h : LiveNaturalBlock a.host.runtime.heap u x)
    (fit : a.host.runtime.heap.heapCursor + bytes z < UInt32.size) (big : 2^31 ≤ x) :
    Agrees b.mem (bumped b g (a.host.runtime.heap.heapCursor + bytes z)).mem
      (UInt32.ofNat u.value) (limbs x) ∧
    Apart (UInt32.ofNat u.value) (limbs x) (UInt32.ofNat a.host.runtime.heap.heapCursor) z := by
  refine ⟨fun _ _ _ => rfl, Or.inl ?_⟩
  rw [UInt32.toNat_ofNat_of_lt' u.isLt, UInt32.toNat_ofNat_of_lt' (by omega)]
  exact (live h big).2.1

def Placed (R : Store Host → Store Unit → Prop) (a : Store Host) (z : Nat)
    (Q : Assertion Unit) : Prop :=
  ∀ s' rest addr b', allocateIn (allocateNatural · z) a.host.runtime.heap.released
      a.host.runtime.heap = .ok (s',rest,addr) →
    R (setHeap (clearFailure a) s' rest) b' → Q (.Return b' [.i32 (UInt32.ofNat addr.value)])

private theorem spec (large : maxImmediatePayload < z) (fit : bytes z < UInt32.size) :
    ObjectWriteSpec (bytes z) (allocateNatural · z) (fun m p => writeNaturalBytes m p z) := by
  have align : align8 (bytes z) = bytes z := by rw [size_bytes]; unfold align8; omega
  have small : (naturalLimbs z).length < UInt32.size := by
    rw [size_bytes] at fit
    change limbs z < UInt32.size
    omega
  have h := bigNatural_objectWriteSpec large small (align.trans_lt fit)
  rw [← show bytes z = headerBytes + naturalLimbBytes * (naturalLimbs z).length from rfl, align] at h
  exact h

theorem reuse {blk : ReleasedBlock} {rest : ReleasedBlockIndex}
    (H : Allocators sm n g) (alloc : Allocating n R view full ends start g) (rel : R a b)
    (left : LiveNaturalBlock a.host.runtime.heap u x) (right : LiveNaturalBlock a.host.runtime.heap v y)
    (large : maxImmediatePayload < z)
    (take : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (bytes z) = some (blk,rest))
    (ok : Placed R a z Q) : Outcome H a b u v x y z Q := by
  have sv := alloc.store rel
  obtain ⟨place,val,hp,_,lo,lim,_,_,lists,run⟩ :=
    allocBlock_storeView_reuse sv (alloc.startBase.trans (alloc.startLe rel))
      H.rawAdapted H.rawLocal H.rawInstalled take
  have top := sv.lists.fits
  obtain ⟨s',placed,sv',fr,pg,cur,above,zero,low⟩ :=
    storeView_alloc_reuse (spec large (by omega)) sv alloc.startBase (alloc.releasedAbove rel)
      (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) take hp lists
  have next := alloc.keep rel sv' (cur.symm ▸ alloc.startLe rel) above
    ⟨fr.cursorAligned,fr.cursorInBounds,fr.unusedZero⟩ pg zero
    (by rw [writeNaturalBytes_pages]; exact alloc.cap rel) rfl rfl (fun _ _ => rfl) low
  obtain ⟨_,mem,mir⟩ := sv.memory
  have cap : a.host.runtime.heap.heapCursor ≤ b.mem.pages * 65536 := by
    rw [← mir.cursor]
    exact mir.frontier.cursorInBounds.trans_eq mem.size_eq
  have addr := UInt32.toNat_ofNat_of_lt' blk.address.isLt
  have limit := lim
  rw [size_bytes] at limit
  have big : ¬ z < 2^31 := by unfold maxImmediatePayload at large; omega
  rw [Outcome, ite_eq_right big]
  refine Or.inl ⟨{b with mem := b.mem.write32 place val}, UInt32.ofNat blk.address.value,
    Nat.le_refl _, reuse_preserves sv take hp left, reuse_preserves sv take hp right,
    nz lo blk.address.isLt, by omega, ?_, run, ok _ _ _ _ placed next⟩
  change _ ≤ b.mem.pages * 65536
  omega

theorem bump (H : Allocators sm n g) (alloc : Allocating n R view full ends start g) (rel : R a b)
    (left : LiveNaturalBlock a.host.runtime.heap u x) (right : LiveNaturalBlock a.host.runtime.heap v y)
    (large : maxImmediatePayload < z)
    (take : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (bytes z) = none)
    (fit : a.host.runtime.heap.heapCursor + bytes z < UInt32.size)
    (room : pagesFor (a.host.runtime.heap.heapCursor + bytes z) ≤ b.memoryCap n 0)
    (ok : Placed R a z Q) : Outcome H a b u v x y z Q := by
  have sv := alloc.store rel
  have lo := alloc.startBase.trans (alloc.startLe rel)
  obtain ⟨_,_,cap,run⟩ := allocBlock_storeView_bump sv lo (alloc.cap rel) H.rawAdapted
    H.rawLocal H.rawInstalled H.memory32 take (by rw [size_bytes]; unfold headerBytes; omega)
      (by rw [size_bytes]; omega) fit room
  obtain ⟨s',_,placed,sv',fr,pg,cur,zero,low⟩ :=
    storeView_alloc_bump (spec large (by omega)) sv alloc.startBase (alloc.startLe rel)
      (alloc.frontier rel) (alloc.pageAlign rel) (alloc.zeroTail rel) take fit
  let p := a.host.runtime.heap.heapCursor
  let st := bumped b g (p+bytes z)
  have frame := bumped_globals_frame b g (p+bytes z)
    (writeNaturalBytes st.mem (UInt32.ofNat p) z)
  have next := alloc.keep rel sv' (by rw [cur]; exact (alloc.startLe rel).trans (Nat.le_add_right ..))
    (alloc.releasedAbove rel) ⟨fr.cursorAligned,fr.cursorInBounds,fr.unusedZero⟩ pg zero
    (by rw [writeNaturalBytes_pages]; exact cap) frame.1 frame.2.1 frame.2.2 low
  have small : p < UInt32.size := sv.lists.fits
  have addr := UInt32.toNat_ofNat_of_lt' small
  have limit : p+bytes z ≤ st.mem.pages*65536 :=
    le_trans (b := pagesFor (p+bytes z)*65536) (by unfold pagesFor wasmPageBytes; omega)
      (Nat.mul_le_mul_right _ (Nat.le_max_right ..))
  have big : ¬ z < 2^31 := by unfold maxImmediatePayload at large; omega
  rw [Outcome, ite_eq_right big]
  refine Or.inl ⟨st, UInt32.ofNat p, Nat.le_max_left .., bump_preserves left fit,
    bump_preserves right fit, nz lo small, ?_, ?_, run, ok _ _ _ _ placed next⟩
  · change p + bytes z < UInt32.size at fit
    rw [size_bytes] at fit
    omega
  · rw [size_bytes] at limit
    omega

theorem outcome (H : Allocators sm n g) (alloc : Allocating n R view full ends start g) (rel : R a b)
    (left : LiveNaturalBlock a.host.runtime.heap u x) (right : LiveNaturalBlock a.host.runtime.heap v y)
    (small : ∀ h : z ≤ maxImmediatePayload,
      Q (.Return b [.i32 (UInt32.ofNat (Word32.encodeImmediate z h).value)]))
    (ok : maxImmediatePayload < z → Placed R a z Q)
    (oom : maxImmediatePayload < z →
      ReleasedBlockIndex.takeExact a.host.runtime.heap.released (bytes z) = none →
      (let stop := a.host.runtime.heap.heapCursor + bytes z
       UInt32.size ≤ stop ∨ b.mem.pages < pagesFor stop ∧ b.memoryCap n 0 < pagesFor stop) →
      full (setFrontierStore b g ResidentAllocator.oomFrontierMark) →
      view (setFrontierStore b g ResidentAllocator.oomFrontierMark) = view b →
      Q (.Trap (setFrontierStore b g ResidentAllocator.oomFrontierMark) "unreachable")) :
    Outcome H a b u v x y z Q := by
  by_cases fits : z ≤ maxImmediatePayload
  · have lt : z < 2^31 := by unfold maxImmediatePayload at fits; omega
    rw [Outcome, ite_eq_left lt, Nat.mul_comm 2 z]
    exact small fits
  have large := Nat.lt_of_not_ge fits
  cases take : ReleasedBlockIndex.takeExact a.host.runtime.heap.released (bytes z) with
  | some p =>
    obtain ⟨blk,rest⟩ := p
    exact reuse H alloc rel left right large take (ok large)
  | none =>
    let stop := a.host.runtime.heap.heapCursor + bytes z
    by_cases room : stop < UInt32.size ∧ pagesFor stop ≤ b.memoryCap n 0
    · exact bump H alloc rel left right large take room.1 room.2 (ok large)
    have cap := alloc.cap rel
    have lack : UInt32.size ≤ stop ∨ b.mem.pages < pagesFor stop ∧ b.memoryCap n 0 < pagesFor stop := by
      omega
    obtain ⟨full',same⟩ := alloc.oom rel
    have ge : ¬ z < 2^31 := by unfold maxImmediatePayload at large; omega
    rw [Outcome, ite_eq_right ge]
    exact Or.inr ⟨take,lack,oom large take lack full' same⟩

end FirTalos.Binary.NatDivLinked
