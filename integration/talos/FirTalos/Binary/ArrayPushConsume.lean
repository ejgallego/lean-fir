module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.Binary.LinkerArrayWriteFull
public import FirTalos.Binary.ClosureRegion
public import FirTalos.Binary.HostedWrite
public import Fir.Compiler.ArrayWriteHost
public import FirTalos.Binary.ArraySlotRead

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking.Joint.ArrayPushConsume

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Linking FirTalos.ResidentArrayReads
open FirTalos.Binary.LinkerArrayWriteFull (consumeSharedStore)

/-- Consuming the source array's shared reference after the copy loop preserves
any `Writing` relation. The source and linked headers are the same header; the
header remains persistent or has a count above one before the decrement. -/
theorem consumeSharedInput
    {R : Store Host → Store Unit → Prop} {ends : Store Host → Prop} {start g : Nat}
    {a : Store Host} {b : Store Unit} {tables : ClosureTables}
    {h : Spec.Heap .bits32} {am : AddrMap} {l : Spec.Location}
    {c : Spec.HeapCell .bits32} {w : Word32}
    (writing : Writing R ends start g) (rel : R a b)
    (mem : MemRel true tables h a.host.runtime.heap am)
    (cell : h[l]? = some c) (live : c.live = true)
    (shared : c.exclusive = false) (map : am l = some w) :
    ∃ hdr,
      a.host.runtime.heap.readLiveHeader w = .ok hdr ∧
      ClosureRegion a.host.runtime.heap w hdr ∧
      HeaderAt b.mem (UInt32.ofNat w.value) hdr ∧
      (_root_.Or ((hdr.flags &&& persistentFlag) = persistentFlag) (1 < hdr.refCount.toNat)) ∧
      R (replaceHeap a (consumeSharedHost a.host.runtime.heap w))
        (consumeSharedStore b (UInt32.ofNat w.value) hdr) := by
  obtain ⟨heapRel, free⟩ := mem
  have mem' : MemRel true tables h a.host.runtime.heap am := ⟨heapRel, free⟩
  obtain ⟨hdr, read, _, rcRel, _⟩ := heapRel.at_live cell live map
  have region : ClosureRegion a.host.runtime.heap w hdr :=
    FirTalos.Binary.ArraySlotRead.region_of_live mem' cell live map read
  have linkedHeaderAt : HeaderAt b.mem (UInt32.ofNat w.value) hdr :=
    FirTalos.Linking.readHeader (writing.store rel) region
  refine ⟨hdr, read, region, linkedHeaderAt, ?_, ?_⟩
  ·
    rcases rcRel with ⟨persEq, frozenEq, rcCases⟩
    rcases rcCases with ⟨pers, _, _⟩ | ⟨unpers, frozen⟩ |
        ⟨unpers, unfrozen, rcPos, rcBound, rcEq⟩
    · have hPers : hdr.persistent = true := by rw [persEq, pers]
      have hFlags : (hdr.flags &&& persistentFlag) = persistentFlag := by
        unfold Header.flags
        rw [hPers]
        cases hdr.live <;> decide
      exact Or.inl hFlags
    · have hFrozen : hdr.isFrozen = true := by rw [frozenEq, frozen]
      exact Or.inr (Header.one_lt_refCount_of_isFrozen hFrozen)
    · have hRcNotOne : c.rc ≠ 1 := by
        have hShared := shared
        simp only [Spec.HeapCell.exclusive, live, Bool.true_and, Bool.and_eq_false_iff,
          Bool.not_eq_false', beq_eq_false_iff_ne] at hShared
        rcases hShared with (p | f) | ne1
        · rw [unpers] at p; cases p
        · rw [unfrozen] at f; cases f
        · exact ne1
      have hCount : 1 < hdr.refCount.toNat := by rw [rcEq]; omega
      exact Or.inr hCount
  ·
    rcases rcRel with ⟨persEq, frozenEq, rcCases⟩
    rcases rcCases with ⟨pers, _, _⟩ | ⟨unpers, frozen⟩ |
        ⟨unpers, unfrozen, rcPos, rcBound, rcEq⟩
    · have hPers : hdr.persistent = true := by rw [persEq, pers]
      have hPersistentFlag : (hdr.flags &&& persistentFlag) = persistentFlag := by
        unfold Header.flags
        rw [hPers]
        cases hdr.live <;> decide
      have hostSame : consumeSharedHost a.host.runtime.heap w = a.host.runtime.heap := by
        simp [consumeSharedHost, read, hPers]
      have linkedSame : consumeSharedStore b (UInt32.ofNat w.value) hdr = b := by
        simp [consumeSharedStore, hPersistentFlag]
      rw [hostSame, linkedSame]
      simpa [replaceHeap, clearFailure] using writing.clear rel
    · have hPers : hdr.persistent = false := by rw [persEq, unpers]
      have hFrozen : hdr.isFrozen = true := by rw [frozenEq, frozen]
      have hNoPersistentFlag : (hdr.flags &&& persistentFlag) ≠ persistentFlag := by
        unfold Header.flags
        rw [hPers]
        cases hdr.live <;> decide
      have hostSame : consumeSharedHost a.host.runtime.heap w = a.host.runtime.heap := by
        simp [consumeSharedHost, read, hFrozen]
      have linkedSame : consumeSharedStore b (UInt32.ofNat w.value) hdr = b := by
        have hSticky : stickyRefCountThresholdU32 < hdr.refCount := by
          rw [UInt32.lt_iff_toNat_lt, stickyRefCountThresholdU32_toNat]
          exact (Header.isFrozen_iff hdr).mp hFrozen
        simp [consumeSharedStore, hNoPersistentFlag, hSticky]
      rw [hostSame, linkedSame]
      simpa [replaceHeap, clearFailure] using writing.clear rel
    · have hPers : hdr.persistent = false := by rw [persEq, unpers]
      have hFrozen : hdr.isFrozen = false := by rw [frozenEq, unfrozen]
      have hRcNotOne : c.rc ≠ 1 := by
        have hShared := shared
        simp only [Spec.HeapCell.exclusive, live, Bool.true_and, Bool.and_eq_false_iff,
          Bool.not_eq_false', beq_eq_false_iff_ne] at hShared
        rcases hShared with (p | f) | ne1
        · rw [unpers] at p; cases p
        · rw [unfrozen] at f; cases f
        · exact ne1
      have hRcGt : 1 < c.rc := by omega
      have hRefLt : hdr.refCount.toNat < UInt32.size := by
        calc
          hdr.refCount.toNat = c.rc := rcEq
          _ ≤ stickyRefCountThreshold := rcBound
          _ < UInt32.size := stickyRefCountThreshold_lt_uint32_size
      have hCountNat : (UInt32.ofNat (hdr.refCount.toNat - 1)).toNat = c.rc - 1 := by
        rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hRefLt), rcEq]
      have hNextFrozen :
          ({ hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) }).isFrozen = false := by
        rw [Header.isFrozen_eq_false_iff, hCountNat]
        exact Nat.le_trans (Nat.sub_le _ _) rcBound
      have hRcTwo : 2 ≤ c.rc := by omega
      have nextRcRel : SpecRcRel
          { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) }
          { c with rc := c.rc - 1 } := by
        refine ⟨?_, ?_, .inr (.inr ⟨unpers, unfrozen, ?_, ?_, hCountNat⟩)⟩
        · simp [hPers, unpers]
        · simp [hNextFrozen, unfrozen]
        · exact Nat.le_sub_of_add_le (by omega)
        · exact (Nat.sub_le _ _).trans rcBound
      obtain ⟨s', wrote, _, _⟩ := heapRel.update_header cell live map read
        (next := { c with rc := c.rc - 1 })
        (new := { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) })
        (by intro nextLive; exact ⟨rfl, rfl, nextRcRel⟩)
      have hNewEq :
          ({ hdr with persistent := false, refCount := UInt32.ofNat (hdr.refCount.toNat - 1) } : Header) =
            { hdr with refCount := UInt32.ofNat (hdr.refCount.toNat - 1) } := by
        cases hdr
        simp_all
      have hostDone : consumeSharedHost a.host.runtime.heap w = s' := by
        simp [consumeSharedHost, read, hPers, hFrozen, show ¬ hdr.refCount.toNat ≤ 1 by omega,
          hNewEq, wrote]
      have hCursor : s'.heapCursor = a.host.runtime.heap.heapCursor := by
        have consumed := memRel_consumeSharedHost mem' cell live map shared
        calc
          s'.heapCursor = (consumeSharedHost a.host.runtime.heap w).heapCursor := by rw [hostDone]
          _ = a.host.runtime.heap.heapCursor := consumed.1
      have hReleased : s'.released = a.host.runtime.heap.released := by
        have consumed := memRel_consumeSharedHost mem' cell live map shared
        calc
          s'.released = (consumeSharedHost a.host.runtime.heap w).released := by rw [hostDone]
          _ = a.host.runtime.heap.released := consumed.2.1
      have hHeaderBound : w.value + headerBytes ≤ a.host.runtime.heap.memory.size := by
        have facts := MemoryState.PrefixExtension.readLiveHeader_facts
          a.host.runtime.heap w hdr read
        have hMin := facts.2.2.2.1
        have hEnd := facts.2.2.2.2.2
        omega
      have hCountEq : UInt32.ofNat (hdr.refCount.toNat - 1) = hdr.refCount - 1 := by
        have hOneLt : 1 < hdr.refCount := by
          rw [UInt32.lt_iff_toNat_lt]
          simpa [rcEq] using hRcGt
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hRefLt)]
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_of_lt hOneLt)]
        rfl
      have hNoPersistentFlag : ¬ ((hdr.flags &&& persistentFlag) = persistentFlag) := by
        unfold Header.flags
        rw [hPers]
        cases hdr.live <;> decide
      have hNoSticky : ¬ stickyRefCountThresholdU32 < hdr.refCount := by
        rw [UInt32.lt_iff_toNat_lt, stickyRefCountThresholdU32_toNat]
        exact Nat.not_lt_of_ge ((Header.isFrozen_eq_false_iff hdr).mp hFrozen)
      have hStore : consumeSharedStore b (UInt32.ofNat w.value) hdr =
          { b with mem := (b.mem.write32
            (UInt32.ofNat w.value + UInt32.ofNat headerRefCountOffset)
            (UInt32.ofNat (hdr.refCount.toNat - 1))) } := by
        simp [consumeSharedStore, hNoPersistentFlag, hNoSticky, hCountEq]
      obtain ⟨view', keeps⟩ := StoreView.lower (writing.store rel) heapRel free
        writing.base cell live map read wrote (held := []) (by simp)
      have noAlloc : NoAlloc start a.host.runtime.heap s' b.mem
          (b.mem.write32 (UInt32.ofNat w.value + UInt32.ofNat headerRefCountOffset)
            (UInt32.ofNat (hdr.refCount.toNat - 1))) := by
        refine ⟨writeLiveHeader_size wrote hHeaderBound, hCursor, ?_, ?_⟩
        · intro r hr
          rw [hReleased] at hr
          exact .inl hr
        · exact keeps
      have related := writing.replace rel noAlloc view'
      rw [← hStore] at related
      simpa [hostDone] using related
end FirTalos.Linking.Joint.ArrayPushConsume
