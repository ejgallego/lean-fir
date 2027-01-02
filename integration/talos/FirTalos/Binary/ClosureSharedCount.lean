module

public import FirTalos.Binary.ClosureCount
public import FirTalos.Binary.ClosureSharedBody

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete Fir.Compiler.Primitives

/-- A justified shared closure take changes the linked count exactly as the
resident shared branch does, including the sticky-count no-op case. The
concrete decrement also preserves the released-block list. -/
theorem closureShared_count
    {a : Store Host} {b : Store Unit} {bits : UInt32} {hdr : Header} {s' : MemoryState}
    {descriptors : ClosureDescriptorTable} {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop} {start g : Nat}
    (justified : ClosureJustified a [.i32 bits])
    (read : a.host.runtime.heap.readLiveHeader (Word32.ofUInt32 bits) = .ok hdr)
    (pers : hdr.persistent = false)
    (many : 1 < hdr.refCount)
    (decr : decrementReferenceOnce a.host.runtime.heap (Word32.ofUInt32 bits) true descriptors = .ok s')
    (writing : Writing R ends start g)
    (rel : R a b) :
    R (replaceHeap a s') (closureSharedCountStore b bits hdr.refCount) ∧
      s'.released = a.host.runtime.heap.released := by
  have just : ClosureJustified a [.i32 bits] := justified
  obtain ⟨tables, h, am, memRel, fine⟩ := justified
  obtain ⟨_, _, w, l, c, args, value, live, _, _, _, _⟩ := fine
  have hW : Word32.ofUInt32 bits = w := by
    simp only [objectArg, List.cons.injEq, Value.i32.injEq, and_true] at args
    rw [args, Word32.ofUInt32_ofNat_value]
  have mapW : am l = some w := by
    cases value with
    | heap _ _ map _ => exact map
  obtain ⟨atCell, alive⟩ := Spec.live_ok live
  obtain ⟨address, mapAddress, addressHeap, cellRel⟩ := memRel.1.live l c atCell alive
  have addressEq : address = w := Option.some.inj (mapAddress.symm.trans mapW)
  subst address
  have isHeap : (Word32.ofUInt32 bits).classify = .heap := by
    rw [hW]
    exact addressHeap
  have readW : a.host.runtime.heap.readLiveHeader w = .ok hdr := by
    simpa [hW] using read
  obtain ⟨storedHdr, storedRead, _, _, objectRel⟩ := cellRel
  have storedHdrEq : storedHdr = hdr := Except.ok.inj (storedRead.symm.trans readW)
  subst storedHdr
  have notPromoted : hdr.isPromotedTag = false := objectRel.not_promoted readW
  have oneLt : 1 < hdr.refCount.toNat := (UInt32.lt_iff_toNat_lt).mp many
  have nonzero : hdr.refCount ≠ 0 := by
    intro zero
    rw [zero] at oneLt
    simp at oneLt
  by_cases frozen : hdr.isFrozen = true
  · have sticky : stickyRefCountThresholdU32 < hdr.refCount := by
      rw [UInt32.lt_iff_toNat_lt, stickyRefCountThresholdU32_toNat]
      exact (Header.isFrozen_iff hdr).mp frozen
    have same : s' = a.host.runtime.heap := by
      simp [decrementReferenceOnce, decrementReferenceOnceFuel, Bind.bind,
        Except.bind, liftMemory, pure, Except.pure, isHeap, read, notPromoted,
        pers, frozen] at decr
      exact decr.symm
    have noAlloc : NoAlloc start a.host.runtime.heap a.host.runtime.heap b.mem b.mem := by
      refine ⟨rfl, rfl, ?_, Keeps.refl⟩
      intro r member
      exact Or.inl member
    have viewForReplace : StoreView start g (replaceHeap a a.host.runtime.heap)
        { b with mem := b.mem } := by
      obtain ⟨memory, lists, frontier⟩ := writing.store rel
      have heapEq : (replaceHeap a a.host.runtime.heap).host.runtime.heap =
          a.host.runtime.heap := rfl
      refine ⟨?_, ?_, ?_⟩
      · rcases memory with ⟨t, relMem, mirrors⟩
        exact ⟨t, by simpa using relMem, by simpa [replaceHeap] using mirrors⟩
      · rw [heapEq]
        exact lists
      · rw [heapEq]
        exact frontier
    have relation₀ := writing.replace rel noAlloc viewForReplace
    have sameStore : { b with mem := b.mem } = b := by cases b; rfl
    have relation : R (replaceHeap a s') b := by
      rw [same]
      exact sameStore ▸ relation₀
    have released : s'.released = a.host.runtime.heap.released := by rw [same]
    simpa [closureSharedCountStore, sticky] using ⟨relation, released⟩
  · have unfrozen : hdr.isFrozen = false := Bool.eq_false_iff.mpr frozen
    have noSticky : ¬ stickyRefCountThresholdU32 < hdr.refCount := by
      rw [UInt32.lt_iff_toNat_lt, stickyRefCountThresholdU32_toNat]
      exact Nat.not_lt_of_ge ((Header.isFrozen_eq_false_iff hdr).mp unfrozen)
    have countEq : UInt32.ofNat (hdr.refCount.toNat - 1) = hdr.refCount - 1 := by
      apply UInt32.toNat_inj.mp
      have subLt : hdr.refCount.toNat - 1 < UInt32.size :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) hdr.refCount.toNat_lt
      rw [UInt32.toNat_ofNat_of_lt' subLt]
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt many)]
      rfl
    have zeroFalse : (hdr.refCount == 0) = false :=
      beq_eq_false_iff_ne.mpr nonzero
    have wrote : writeLiveHeader a.host.runtime.heap (Word32.ofUInt32 bits)
        { hdr with refCount := hdr.refCount - 1 } = .ok s' := by
      simp [decrementReferenceOnce, decrementReferenceOnceFuel, Bind.bind,
        Except.bind, liftMemory, isHeap, read, notPromoted,
        pers, unfrozen, zeroFalse, oneLt] at decr
      rw [countEq] at decr
      simpa [pers] using decr
    have fields := headerWrite_fields wrote
    have relation := closureCount_write just read wrote writing rel
    simpa [closureSharedCountStore, noSticky] using ⟨relation.1, fields.2⟩

end FirTalos.Linking
