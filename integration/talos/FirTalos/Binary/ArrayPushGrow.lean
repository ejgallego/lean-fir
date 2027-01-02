module

public import FirTalos.Binary.ArrayPushStart
public import FirTalos.Binary.ArrayPushRecycle

/-!
# Exclusive growth of a linked Array.push

Use the old receiver as a live region across allocation, move its words,
then run the actual recycler and fill the final slot. The final store is
related to the host that deleted the transferred receiver, for every
stack tail and either allocator return path.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayPushGrow

open Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Linking FirTalos.Resident.Reuse FirTalos.ResidentArrayReads
open FirTalos.Linking.ArrayPushRecycle
open FirTalos.Binary.LinkerArrayWrite FirTalos.Binary.LinkerArrayWriteFull
open FirTalos.Binary.ArrayPushInit FirTalos.Binary.ArrayPushSlots FirTalos.Binary.ArrayPushCopy
open FirTalos.Binary.ArrayPushStart FirTalos.Binary.ArraySlotRead

variable {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {start g idx oomIdx allocIdx recycleIdx incIdx : Nat} {gf : Wasm.Function}
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop}
    {a : Store Host} {b b₁ : Store Unit} {t u : MemoryState} {blocks rest : ReleasedBlockIndex}
    {source dst w : Word32} {hdr : Header} {words : Array Word32}
    {e0 : UInt32} {tail : List Wasm.Value}

/-- Once the old header has been freed and linked, the last store gives the
entire related heap, including the updated free list. -/
private theorem final_store {complete actual : Wasm.Mem} {cap : Nat}
    (writing : Writing R ends start g)
    (stage : Frame R n start g allocIdx a b b₁ t blocks dst (words.push w).size cap)
    (rel : R (setHeap a t blocks) { b₁ with mem := complete })
    (region : ClosureRegion ({ t with released := blocks } : MemoryState) source hdr)
    (disjoint : Apart ⟨source, hdr.allocationBytes.toNat⟩ ⟨dst, arrayAllocBytes cap⟩)
    (fits : hdr.aux1.toNat + 1 ≤ cap)
    (pending : PendingWord complete actual (arraySlotAddr (UInt32.ofNat dst.value) hdr.aux1))
    (last : complete.read32 (arraySlotAddr (UInt32.ofNat dst.value) hdr.aux1) = UInt32.ofNat w.value)
    (ok : deleteIn (t, blocks) source = .ok (u, rest)) :
    R (setHeap a u rest)
      { b₁ with
        mem := (closureRegionReleasedMemory actual source hdr).write32
          (arraySlotAddr (UInt32.ofNat dst.value) hdr.aux1) (UInt32.ofNat w.value) } := by
  obtain ⟨lo, hi⟩ := arraySlot_insideAllocatedArray fits stage.run.extentNoWrap
  rw [word_toNat] at lo hi
  have above := writing.base.trans (stage.above.trans lo)
  have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ region.read).2.2.2.1
  have strict : source.value + hdr.allocationBytes.toNat < UInt32.size :=
    Nat.lt_of_le_of_lt region.limit stage.lists.fits
  rw [finish_exclusive pending last above least strict (by
    rcases disjoint with src | dest
    · exact .inr (src.trans lo)
    · exact .inl (hi.trans dest))]
  exact (delete_transferred writing rel region ok).2

/-- Refinement of a successful exclusive copy and release. The helper uses
twice the old capacity plus two, and the host uses twice the old length
plus two. Fullness makes the two extents equal. -/
theorem grow {tables : ClosureTables} {h : Spec.Heap .bits32} {am : AddrMap}
    {l : Spec.Location} {c : Spec.HeapCell .bits32}
    {xs : Array (Spec.Value .bits32)} {v : Spec.Value .bits32}
    (closed : n.imports = [])
    (oomCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.oomTrapName) = some oomIdx)
    (allocCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.allocateName) = some allocIdx)
    (recycleCall : FirTalos.callIndex? sm (.declaration ResidentAllocator.recycleName) = some recycleIdx)
    (incCall : FirTalos.callIndex? sm (.declaration ResidentReferenceCount.incrementOnceName) = some incIdx)
    (recycler : ClosureRecycler sm n g)
    (adapt : FirTalos.function sm pushTrustedFn = .ok gf) (found : n.funcs[idx]? = some gf)
    (writing : Writing R ends start g)
    (mem : MemRel true tables h a.host.runtime.heap am)
    (cell : h[l]? = some c) (live : c.live = true) (obj : c.object = .array xs)
    (map : am l = some source) (read : a.host.runtime.heap.readLiveHeader source = .ok hdr)
    (header : HeaderAt b.mem (UInt32.ofNat source.value) hdr)
    (length : hdr.aux1.toNat = xs.size) (le : xs.size ≤ hdr.aux2.toNat)
    (count : words.size = xs.size)
    (each : ∀ (i : Nat) x, xs[i]? = some x → ∃ p, words[i]? = some p ∧ SpecObjectRel am p x)
    (val : SpecObjectRel am w v) (exclusive : hdr.refCount = 1) (full : ¬ hdr.aux1 < hdr.aux2)
    (ok : allocateIn (allocateResidentArray · (words.push w) (2 * (hdr.aux1.toNat + 1)))
      a.host.runtime.heap.released a.host.runtime.heap = .ok (t, blocks, dst))
    (retire : deleteIn (t, blocks) source = .ok (u, rest))
    (stage : Frame R n start g allocIdx a b b₁ t blocks dst (words.push w).size
      (2 * (hdr.aux1.toNat + 1))) :
    Wasm.TerminatesWith {} n idx b
      ([.i32 (UInt32.ofNat w.value), .i32 (UInt32.ofNat source.value), .i32 e0] ++ tail)
      (fun b' out => out = .i32 (UInt32.ofNat dst.value) :: tail ∧ R (setHeap a u rest) b') := by
  obtain ⟨ext, post, placed, complete, rel, ready⟩ :=
    prepare writing mem cell live obj map length count (by omega) each val ok stage
  obtain ⟨same, disjoint⟩ := stage.stable (region_of_live mem cell live map read)
  have region := region_of_live post placed.old live (ext _ _ map) same
  have fit : hdr.aux1.toNat + 1 ≤ 2 * (hdr.aux1.toNat + 1) := by omega
  have pages := ready.pages
  rw [initialized_pages] at pages
  have pending := ready.pending
  have final := final_store writing stage rel region disjoint fit pending ready.last retire
  unfold initialized at pending final
  rw [next_size] at pending final
  obtain ⟨recycle, inSlot, positive⟩ := pushRecycleRun closed recycler recycleCall writing.base
    (writing.base.trans stage.above) stage.run stage.here pages (writing.store rel) region
    disjoint stage.apart fit pending
  have capacity : hdr.aux2.toNat = hdr.aux1.toNat := by
    have ge : ¬ hdr.aux1.toNat < hdr.aux2.toNat := full
    omega
  have src := ready.sourceEnd
  rw [initialized_pages] at src
  have sep := ready.apart

  have run := pushTrusted_runs_grow_exclusive_ok
    (tail := tail) (val := UInt32.ofNat w.value) (e0 := e0)
    (b1 := b₁) (dst := UInt32.ofNat dst.value)
    closed oomCall allocCall recycleCall incCall adapt found header exclusive full
    (by omega) (by rw [capacity]; exact stage.fits) (by rw [capacity]; exact stage.run)
    src ready.sourceStrict (by omega) (by omega)
    (by rw [capacity]; exact recycle) inSlot positive
  obtain ⟨N, runs⟩ := run
  refine ⟨N, fun fuel enough => ?_⟩
  obtain ⟨out, st, ran, rfl, rfl⟩ := runs fuel enough
  exact ⟨_, _, ran, rfl, final⟩

end FirTalos.Binary.ArrayPushGrow
