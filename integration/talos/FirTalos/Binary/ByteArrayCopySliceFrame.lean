import Fir.Compiler.ByteArrayCopySliceHost
import FirTalos.Binary.ArrayEmptyCapacity
import FirTalos.Binary.ByteArrayPushFrame
import FirTalos.Binary.JointOwned
import FirTalos.Binary.LinkerByteArray

/-!
# Frame, `Nat` decode/decrement, reuse, and grow-copy lemmas for `ByteArray.copySlice`

Builds on `ByteArrayPushFrame` (`writeByteArrayWasm`, `byteArray_allocBlock_dispatch`,
`releaseByteArray_runs_and_keeps_rel`), `ArrayEmptyCapacity` (`natural_admission`),
`JointOwned` (`drops_of_release`), and `LinkerByteArray` (`bytes_copySlice_reuse`,
`bytes_copySlice_copy`, `wasmCopySlice_eq_byteArray_copySlice`):

1. `canonicalSatNat_of_memRel`: derives `CanonicalSatNat b.mem (UInt32.ofNat w.value) n`
   for any immediate or heap-backed `Nat` represented in `MemRel` + `StoreView`.
2. `drops_nat_arg`: executes one `checkedDecrementLocal` on an owned `Nat` argument
   (immediate no-op or heap `.natural` release via `drops_of_release`), advancing
   `R` and `MemRel` simultaneously.
3. `copySlice_size_eq`: proves `(ByteArray.copySlice src srcOff dst dstOff len exact).size =
   max dst.size (min dst.size dstOff + min (src.size - srcOff) len)` when `srcOff ≤ src.size`.
4. `copySlice_grow_mem_eq`: proves the Wasm grow/copy memory image (allocate +
   `copyBytes` dest + `copyBytes` src slice) equals `writeByteArrayWasm b'.data.toList cap`.
5. `copySliceInPlace_keeps_rel`: proves exclusive in-place reuse (`aux1 := newSize` +
   `memmoveMem`, including `src = dest` overlap) preserves `R` via `Allocating.keep`.
-/

set_option autoImplicit false

namespace FirTalos.Binary.ByteArrayCopySliceFrame

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.Linking FirTalos.Linking.Joint
open FirTalos.Resident.Reuse
open FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.LinkerByteArray
open FirTalos.Binary.ByteArrayPushFrame
open FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Linking.NatMulDiv (natDigit32 natDigit32_lt naturalAdmission_read32)

/-! ## 1. `ByteArray.copySlice` result size -/

theorem copySlice_size_eq (src : ByteArray) (srcOff : Nat) (dst : ByteArray)
    (dstOff len : Nat) (exact : Bool) (hInBounds : srcOff ≤ src.size) :
    (ByteArray.copySlice src srcOff dst dstOff len exact).size =
      max dst.size (min dst.size dstOff + min (src.size - srcOff) len) := by
  have hL : (ByteArray.copySlice src srcOff dst dstOff len exact).size =
      (ByteArray.copySlice src srcOff dst dstOff len exact).data.toList.length := rfl
  rw [hL, wasmCopySlice_eq_byteArray_copySlice]
  unfold wasmCopySlice
  have hSrcLen : src.data.toList.length = src.size := rfl
  have hDstLen : dst.data.toList.length = dst.size := rfl
  rw [hSrcLen, hDstLen, ite_eq_right (by omega)]
  simp

/-! ## 2. `CanonicalSatNat` from `MemRel` + `StoreView` -/

/-- Any `Nat` value (tagged immediate, 1-limb big natural, or multi-limb big natural)
represented in `MemRel` and `StoreView` satisfies `CanonicalSatNat b.mem`. -/
theorem canonicalSatNat_of_memRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {start g : Nat} {a : Store Host} {b : Store Unit}
    {v : Spec.Value .bits32} {c : Content} {n : Nat} {w : Word32}
    (hHeap : a.host.runtime.heap = s)
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (rel : MemRel true tables h s am)
    (hCont : content h v = some c)
    (hNat : (Leaf.read c : Option Nat) = some n)
    (hVal : SpecValueRel am (.word32 w) v) :
    CanonicalSatNat b.mem (UInt32.ofNat w.value) n := by
  subst hHeap
  cases v with
  | erased => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | scalar _ => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | object r =>
    cases r with
    | tagged p bp =>
      cases hVal with
      | tagged _ _ =>
        simp [content] at hCont; subst hCont
        simp [Leaf.read] at hNat; subst hNat
        refine .tagged bp ?_
        have hW : (Word32.encodeImmediate p bp).value = 2 * p + 1 := by
          unfold Word32.encodeImmediate; dsimp only; omega
        rw [hW]
    | heap l =>
      cases hVal with
      | heap _ _ hMap _ =>
        simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCont
        obtain ⟨cell, hCell, hOk⟩ := hCont
        split at hOk
        · next liveLeaf =>
          have hLive : cell.live = true := (Bool.and_eq_true_iff.mp liveLeaf).1
          have hcEq := Option.some.inj hOk
          subst hcEq
          cases hObj : cell.object with
          | natural m =>
            rw [hObj] at hNat; simp [Leaf.read] at hNat; subst hNat
            obtain ⟨hdr0, hRead0, _, _, _⟩ := rel.1.at_live hCell hLive hMap
            obtain ⟨t, hRelT, hMir⟩ := sv.memory
            have hAbove : start ≤ w.value := hMir.above hRead0
            have hBase : heapBase ≤ w.value := Nat.le_trans hStartBase hAbove
            obtain ⟨hdr, hAdm⟩ := Fir.Wasm.Concrete.SpecHeap.natural_admission
              rel.1 rel.2 hCell hLive hMap hObj hBase
            have hAdmT := FirTalos.Linking.FixedWidthNat.NaturalValidatorAdmission.mirror
              hMir rel.2.blocks hCell hLive hMap hAdm
            have hWLt : w.value < UInt32.size := by simpa [wordModulus] using w.isLt
            have hWToNat : (UInt32.ofNat w.value).toNat = w.value := UInt32.toNat_ofNat_of_lt' hWLt
            have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts a.host.runtime.heap w hdr hAdm.headerRead
            have hFactsT := MemoryState.PrefixExtension.readLiveHeader_facts t w hdr hAdmT.headerRead
            have hAlign : w.value % target.heapAlignment = 0 := by
              have hCl := hFacts.1
              unfold Word32.classify at hCl
              split at hCl
              · cases hCl
              split at hCl
              · cases hCl
              split at hCl
              · assumption
              cases hCl
            have hHeaderBound : w.value + headerBytes ≤ t.memory.size := by
              have hMin : headerBytes ≤ hdr.allocationBytes.toNat := hFactsT.2.2.2.1
              calc
                w.value + headerBytes ≤ w.value + hdr.allocationBytes.toNat := Nat.add_le_add_left hMin _
                _ ≤ t.heapCursor := hAdmT.extent
                _ = a.host.runtime.heap.heapCursor := hMir.cursor
                _ ≤ a.host.runtime.heap.memory.size := rel.1.frontier.cursorInBounds
                _ ≤ t.memory.size := hMir.size
            have hHdrAt : FirTalos.ResidentArrayReads.HeaderAt b.mem (UInt32.ofNat w.value) hdr :=
              FirTalos.ResidentArrayReads.headerAt hRelT hAdmT.rawHeader hHeaderBound
            have hHdrKind : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerKindOffset) = hdr.kind.code :=
              hHdrAt.word 0 hdr.kind.code (by simp [Header.words])
            have hHdrFlags : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerFlagsOffset) = hdr.flags :=
              hHdrAt.word 1 hdr.flags (by simp [Header.words])
            have hHdrRc : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerRefCountOffset) = hdr.refCount :=
              hHdrAt.word 2 hdr.refCount (by simp [Header.words])
            have hHdrAlloc : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerAllocationBytesOffset) = hdr.allocationBytes :=
              hHdrAt.word 3 hdr.allocationBytes (by simp [Header.words])
            have hHdrAux0 : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerAux0Offset) = hdr.aux0 :=
              hHdrAt.word 4 hdr.aux0 (by simp [Header.words])
            have hHdrAux1 : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerAux1Offset) = hdr.aux1 :=
              hHdrAt.word 5 hdr.aux1 (by simp [Header.words])
            have hHdrAux3 : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerAux3Offset) = hdr.aux3 :=
              hHdrAt.word 7 hdr.aux3 (by simp [Header.words])
            have hFlagsRc : (hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) ∨
                (hdr.flags = persistentFlag + liveFlag ∧ hdr.refCount = 0) := by
              have hLiveH : hdr.live = true := hFacts.2.2.1
              have hCnt := hAdm.ownership
              cases hP : hdr.persistent with
              | false =>
                simp only [hP, Bool.false_eq_true, ↓reduceIte] at hCnt
                exact .inl ⟨by simp [Header.flags, hP, hLiveH, liveFlag], hCnt⟩
              | true =>
                simp only [hP, ↓reduceIte] at hCnt
                exact .inr ⟨by simp [Header.flags, hP, hLiveH, persistentFlag, liveFlag], hCnt⟩
            have hLenPos : 0 < (naturalLimbs m).length := naturalLimbs_length_pos m
            by_cases hLen1 : (naturalLimbs m).length = 1
            · have hAux1 : hdr.aux1 = 1 := by
                apply UInt32.toNat_inj.mp
                rw [hAdm.limbCount, hLen1]; rfl
              have hAlloc40 : hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) := by
                apply UInt32.toNat_inj.mp
                rw [hAdm.allocationBytes, hLen1, Nat.mul_one,
                  UInt32.toNat_ofNat_of_lt' (by decide : headerBytes + naturalLimbBytes < UInt32.size)]
              have hInPages : (UInt32.ofNat w.value).toNat + headerBytes + naturalLimbBytes ≤
                  b.mem.pages * wasmPageBytes := by
                rw [hWToNat, ← hRelT.size_eq]
                have hEnd := hAdmT.extent
                rw [hAdmT.allocationBytes, hLen1, Nat.mul_one] at hEnd
                have hCursor := rel.1.frontier.cursorInBounds
                rw [hMir.cursor] at hEnd
                exact Nat.le_trans (by omega) (Nat.le_trans hEnd (Nat.le_trans hCursor hMir.size))
              have hFit40 : w.value + headerBytes + naturalLimbBytes ≤ UInt32.size := by
                have hEnd := hAdmT.extent
                rw [hAdmT.allocationBytes, hLen1, Nat.mul_one] at hEnd
                have hCursor := rel.1.frontier.cursorInBounds
                rw [hMir.cursor] at hEnd
                exact Nat.le_trans (by omega) (Nat.le_trans hEnd
                  (Nat.le_trans hCursor (Nat.le_trans hMir.size hRelT.size_le)))
              have hFitAdm : w.value + headerBytes + naturalLimbBytes * (naturalLimbs m).length ≤
                  UInt32.size := by simpa [hLen1] using hFit40
              have hReadLo := naturalAdmission_read32 (k := 0) hRelT hAdmT hFitAdm (by omega)
              have hReadHi := naturalAdmission_read32 (k := 1) hRelT hAdmT hFitAdm (by omega)
              have hAddr32 : UInt32.ofNat headerBytes + UInt32.ofNat 4 = UInt32.ofNat (headerBytes + 4) := by
                apply UInt32.toNat_inj.mp
                simp [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size)]
              have hMLt64 : m < 2 ^ 64 := by
                have h := (naturalLimbs_length_eq_one_iff m).mp hLen1
                simpa [UInt64.size] using h
              have hLoEq : natDigit32 m 0 = m % UInt32.size := by
                unfold natDigit32; simp [UInt32.size]
              have hHiEq : natDigit32 m 1 = m / UInt32.size := by
                unfold natDigit32
                have hU : UInt32.size = 2 ^ 32 := rfl
                rw [hU, Nat.mul_one]
                exact Nat.mod_eq_of_lt (by omega)
              have hReadLo' : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerBytes) =
                  UInt32.ofNat (m % UInt32.size) := by
                rw [← hLoEq]; simpa [headerBytes] using hReadLo.2.2
              have hReadHi' : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat (headerBytes + 4)) =
                  UInt32.ofNat (m / UInt32.size) := by
                have hAddr : UInt32.ofNat w.value + UInt32.ofNat headerBytes + UInt32.ofNat 4 =
                    UInt32.ofNat w.value + UInt32.ofNat (headerBytes + 4) := by
                  rw [UInt32.add_assoc, hAddr32]
                rw [← hHiEq]; simpa only [hAddr] using hReadHi.2.2
              exact .heap1 (by rw [hWToNat]; exact hBase) (by rw [hWToNat]; exact hAlign)
                hInPages hHdrFlags hHdrRc hFlagsRc
                (by rw [hHdrKind, hAdm.headerKind])
                (by rw [hHdrAux0, hAdm.marker])
                (by rw [hHdrAux1, hAux1])
                (by rw [hHdrAux3, hAdm.reserved3])
                (by rw [hHdrAlloc, hAlloc40])
                ⟨hAdm.heapBacked, hMLt64⟩ hReadLo' hReadHi'
            · have hLenGe2 : 2 ≤ (naturalLimbs m).length := by omega
              have hLimbsGe2 : 2 ≤ hdr.aux1.toNat := by rw [hAdm.limbCount]; exact hLenGe2
              have hBig : 0xffffffff ≤ m := by
                by_contra hLt
                have hLt64 : m < UInt64.size := by
                  have : UInt64.size = 18446744073709551616 := rfl; omega
                have h1 := (naturalLimbs_length_eq_one_iff m).mpr hLt64
                omega
              have hInHdr : (UInt32.ofNat w.value).toNat + headerBytes ≤ b.mem.pages * wasmPageBytes := by
                rw [hWToNat, ← hRelT.size_eq]; exact hHeaderBound
              exact .heapMulti (by rw [hWToNat]; exact hBase) (by rw [hWToNat]; exact hAlign)
                hInHdr hHdrFlags hHdrRc hFlagsRc
                (by rw [hHdrKind, hAdm.headerKind])
                (by rw [hHdrAux0, hAdm.marker])
                hHdrAux1 hLimbsGe2
                (by rw [hHdrAux3, hAdm.reserved3]) hBig
          | _ => rw [hObj] at hNat; simp [Leaf.read] at hNat
        · cases hOk

/-! ## 3. Releasing one owned `Nat` argument (immediate or heap) -/

/-- Convert `Drops n self b wU b'` to the disjunction form expected by
`LinkerByteArray.copySlice_*_runs`. -/
theorem drops_to_copySlice_dec {n : Wasm.Module} {decIdx : Nat} {b b' : Store Unit} {wU : UInt32}
    (hD : Drops n decIdx b wU b') :
    ((1 : UInt32) &&& wU = 1 ∨ wU = 0) ∧ b' = b ∨
    ((1 : UInt32) &&& wU ≠ 1 ∧ wU ≠ 0 ∧
      Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 wU] (fun st' vs => st' = b' ∧ vs = [])) := by
  have hBit : (1 : UInt32) &&& wU = 0 ∨ (1 : UInt32) &&& wU = 1 := by
    have hNat : ((1 : UInt32) &&& wU).toNat = 0 ∨ ((1 : UInt32) &&& wU).toNat = 1 := by
      have : ((1 : UInt32) &&& wU).toNat = 1 &&& wU.toNat := by simp [UInt32.toNat_and]
      rw [this, Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rcases hNat with h0 | h1
    · left; exact UInt32.toNat_inj.mp h0
    · right; exact UInt32.toNat_inj.mp h1
  rcases hD with ⟨hSkip, rfl⟩ | ⟨hNe0, hEven, hRun⟩
  · left
    refine ⟨?_, rfl⟩
    rcases hSkip with rfl | hNe
    · exact .inr rfl
    · rcases hBit with h0 | h1
      · exact absurd h0 hNe
      · exact .inl h1
  · right
    refine ⟨by rw [hEven]; decide, hNe0, hRun⟩

/-- Release one owned `Nat` argument (`v` with concrete word `w`) in both the host
and the linked Wasm module, preserving `R` and `MemRel`. -/
theorem step_nat_dec {n : Wasm.Module} {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop}
    {start g decIdx release recycle : Nat} {tables : ClosureTables} {am : AddrMap}
    {a : Store Host} {b : Store Unit} {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {c : Content} {valNat : Nat} {w : Word32}
    (writing : Writing R ends start g)
    (clean : a.host.failure? = none)
    (functions : Installed n decIdx release recycle g
      (closureProgram decIdx recycle tables.descriptors.toList 0))
    (small : tables.descriptors.size ≤ UInt32.size)
    (rel : R a b)
    (mem : MemRel true tables h a.host.runtime.heap am)
    (hCont : content h v = some c)
    (hNat : (Leaf.read c : Option Nat) = some valNat)
    (hVal : SpecValueRel am (.word32 w) v)
    (hStep : releaseAll h v.loc?.toList = .ok h') :
    ∃ t b',
      releaseNatWords a.host.runtime.heap (copySliceNatWords [w]) = .ok t ∧
      MemRel true tables h' t am ∧
      t.heapCursor = a.host.runtime.heap.heapCursor ∧
      b'.memoryCaps = b.memoryCaps ∧
      b'.mem.pages = b.mem.pages ∧
      (∀ x, heapBase ≤ x → x < start → b'.mem.bytes x = b.mem.bytes x) ∧
      R (replaceHeap a t) b' ∧
      (((1 : UInt32) &&& UInt32.ofNat w.value = 1 ∨ UInt32.ofNat w.value = 0) ∧ b' = b ∨
       ((1 : UInt32) &&& UInt32.ofNat w.value ≠ 1 ∧ UInt32.ofNat w.value ≠ 0 ∧
         Wasm.TerminatesWith {} n decIdx b [.i32 1, .i32 (UInt32.ofNat w.value)]
           (fun st' vs => st' = b' ∧ vs = []))) := by
  cases v with
  | erased => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | scalar _ => simp [content] at hCont; subst hCont; simp [Leaf.read] at hNat
  | object r =>
    cases r with
    | tagged p bp =>
      cases hVal with
      | tagged _ _ =>
        simp only [Spec.Value.loc?, Option.toList_none, releaseAll, List.foldlM_nil] at hStep
        cases hStep
        have hNotHeap : ((Word32.encodeImmediate p bp).classify == .heap) = false := by
          rw [Word32.classify_encodeImmediate p bp]; rfl
        have hOdd : (1 : UInt32) &&& UInt32.ofNat (Word32.encodeImmediate p bp).value = 1 := by
          apply UInt32.toNat_inj.mp
          have hM : WordSize.bits32.maxTaggedPayload = 2147483647 := rfl
          have hU : UInt32.size = 4294967296 := rfl
          have hV : (Word32.encodeImmediate p bp).value = 2 * p + 1 := by
            unfold Word32.encodeImmediate; dsimp only; omega
          rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 by decide,
            hV, UInt32.toNat_ofNat_of_lt' (by omega),
            Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          omega
        refine ⟨a.host.runtime.heap, b, ?_, mem, rfl, rfl, rfl, fun _ _ _ => rfl,
          by rw [replaceHeap_self clean]; exact rel, .inl ⟨.inl hOdd, rfl⟩⟩
        unfold copySliceNatWords releaseNatWords
        simp only [List.filter_cons, hNotHeap, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
          List.foldlM_nil]
        rfl
    | heap l =>
      cases hVal with
      | heap _ _ hMap hHeap =>
        simp only [content, Option.bind_eq_bind, Option.bind_eq_some_iff] at hCont
        obtain ⟨cell, hCell, hOk⟩ := hCont
        split at hOk
        · next liveLeaf =>
          have hLive : cell.live = true := (Bool.and_eq_true_iff.mp liveLeaf).1
          have hLeaf : isLeaf cell.object = true := (Bool.and_eq_true_iff.mp liveLeaf).2
          have hcEq := Option.some.inj hOk
          subst hcEq
          cases hObj : cell.object with
          | natural m =>
            have hNoFields : cell.object.fields = #[] := by rw [hObj]; rfl
            simp only [Spec.Value.loc?, Option.toList_some] at hStep
            have hStep1 : Spec.release h (.object (.heap l)) = .ok h' := by
              rw [releaseAll_cons hCell hNoFields] at hStep
              cases hD : drop cell with
              | none => rw [hD] at hStep; cases hStep
              | some d =>
                rw [hD] at hStep; cases hStep
                rw [release_leaf hCell hNoFields, hD]
            obtain ⟨checks, run⟩ := spec_release_decompose hStep1
            have view₀ : StoreView start g (setHeap a a.host.runtime.heap a.host.runtime.heap.released) b :=
              ⟨(writing.store rel).memory, (writing.store rel).lists, (writing.store rel).frontier⟩
            obtain ⟨r', mem', ok, near, _, state, keeps, ran⟩ := release_linked (held := []) (tables := tables)
              (r := (a.host.runtime.heap, a.host.runtime.heap.released)) functions (closureCode small)
              writing.base h.size (by simp) ⟨mem.1, mem.2, view₀⟩ (.heap l w hMap hHeap)
              (Nat.le_trans mem.1.liveCount_le_fuel (Nat.le_succ _)) checks run
            have hRelW := releaseWords_one mem.1 (.heap l w hMap hHeap) hCell hLive hLeaf ok
            have hR' : R (replaceHeap a { r'.1 with released := r'.2 }) { b with mem := mem' } :=
              writing.replace (s' := { r'.1 with released := r'.2 }) rel
                ⟨near.size, near.cursor, near.blocks, keeps⟩ state.view
            have hDrops : Drops n decIdx b (UInt32.ofNat w.value) { b with mem := mem' } :=
              .inr ⟨(heap_word hHeap).1, (heap_word hHeap).2, ran⟩
            have hNW : NatWords am [w] [l] := .cons (.heap l w hMap hHeap) .nil
            obtain ⟨t', hRelNat, hMem', hCur'⟩ := releaseNatWords_related hNW
              (fun i hi => by simp only [List.mem_singleton] at hi; subst hi; exact ⟨cell, m, hCell, hObj⟩)
              mem hStep
            have hRelEq : releaseWords a.host.runtime.heap [w] = releaseNatWords a.host.runtime.heap [w] := rfl
            rw [hRelEq] at hRelW
            have hTEq : ({ r'.1 with released := r'.2 } : MemoryState) = t' :=
              Except.ok.inj (hRelW.symm.trans hRelNat)
            rw [hTEq] at hR'
            have hFilter : copySliceNatWords [w] = [w] := by
              unfold copySliceNatWords
              simp [hHeap, show (ObjectWordClass.heap == .heap) = true from rfl]
            exact ⟨t', { b with mem := mem' }, by rw [hFilter]; exact hRelNat, hMem', hCur', rfl,
              keeps.pages, fun x hLo hHi => keeps.other x hLo (.inl hHi), hR',
              drops_to_copySlice_dec hDrops⟩
          | _ => rw [hObj] at hNat; simp [Leaf.read] at hNat
        · cases hOk

/-! ## 4. Grow/copy memory equality (`copySlice_copy_runs` ↔ `writeByteArrayWasm`) -/

/-- The two `copyBytes` (`memmoveMem`) calls on a freshly allocated ByteArray block
produce the exact same `Wasm.Mem` as `writeByteArrayWasm b'.data.toList cap bRaw.mem newAddr`. -/
theorem copySlice_grow_mem_eq (bRaw : Wasm.Store Unit) (src dest newAddr : UInt32)
    (srcBA dstBA : ByteArray) (srcOff dstOff len cap : Nat) (exact : Bool)
    (hInBounds : srcOff ≤ srcBA.size)
    (hSrcU32 : src.toNat + headerBytes + srcBA.size < UInt32.size)
    (hDstU32 : dest.toNat + headerBytes + dstBA.size < UInt32.size)
    (hNewSizeLeCap : max dstBA.size (min dstBA.size dstOff + min (srcBA.size - srcOff) len) ≤ cap)
    (hCapShort : cap ≤ maxImmediatePayload)
    (hNewU32 : newAddr.toNat + align8 (headerBytes + cap) < UInt32.size)
    (hSrcDisj : src.toNat + headerBytes + srcBA.size ≤ newAddr.toNat ∨
      newAddr.toNat + align8 (headerBytes + cap) ≤ src.toNat)
    (hDstDisj : dest.toNat + headerBytes + dstBA.size ≤ newAddr.toNat ∨
      newAddr.toNat + align8 (headerBytes + cap) ≤ dest.toNat)
    (hSrcBytes : ∀ i < srcBA.size, bRaw.mem.bytes (src.toNat + headerBytes + i) = srcBA.data.toList.getD i 0)
    (hDstBytes : ∀ i < dstBA.size, bRaw.mem.bytes (dest.toNat + headerBytes + i) = dstBA.data.toList.getD i 0) :
    let copyLen := min (srcBA.size - srcOff) len
    let dOff := min dstBA.size dstOff
    let newSize := max dstBA.size (dOff + copyLen)
    let b1 := byteArrayAllocatedStore bRaw newAddr newSize cap
    let m1 := memmoveMem b1.mem (UInt32.ofNat headerBytes + newAddr)
      (UInt32.ofNat headerBytes + dest) dstBA.size
    let m2 := memmoveMem m1 (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddr))
      (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)) copyLen
    m2 = writeByteArrayWasm (ByteArray.copySlice srcBA srcOff dstBA dstOff len exact).data.toList cap bRaw.mem newAddr := by
  dsimp only
  set copyLen := min (srcBA.size - srcOff) len
  set dOff := min dstBA.size dstOff
  set newSize := max dstBA.size (dOff + copyLen)
  set b' := ByteArray.copySlice srcBA srcOff dstBA dstOff len exact
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have hSrcSzEq : srcBA.data.size = srcBA.size := rfl
  have hDstSzEq : dstBA.data.size = dstBA.size := rfl
  have hDstLeNew : dstBA.size ≤ newSize := Nat.le_max_left _ _
  have hSmall : align8 (headerBytes + cap) < UInt32.size :=
    FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hCapShort
  have hRoom : headerBytes + cap ≤ align8 (headerBytes + cap) := align8_ge _
  have hB'Len : b'.data.toList.length = newSize := copySlice_size_eq srcBA srcOff dstBA dstOff len exact hInBounds
  have hNewLtU : newAddr.toNat + headerBytes + newSize < UInt32.size := by omega
  have hCurNat : (UInt32.ofNat (headerBytes + newSize)).toNat = headerBytes + newSize :=
    UInt32.toNat_ofNat_of_lt' (by omega)
  have hEndNat : (UInt32.ofNat (align8 (headerBytes + cap))).toNat = align8 (headerBytes + cap) :=
    UInt32.toNat_ofNat_of_lt' hSmall
  have hAllocOut : ∀ x, (x < newAddr.toNat ∨ newAddr.toNat + align8 (headerBytes + cap) ≤ x) →
      (byteArrayAllocatedStore bRaw newAddr newSize cap).mem.bytes x = bRaw.mem.bytes x := by
    intro x hx
    simp only [byteArrayAllocatedStore, containerAllocationStore,
      FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill, hCurNat, hEndNat]
    rw [ite_eq_right (by omega)]
    exact writeHeader32Aux2_outside bRaw.mem (by omega) (by omega)
  have hSrcInB1 : ∀ i < srcBA.data.size,
      (byteArrayAllocatedStore bRaw newAddr newSize cap).mem.bytes (src.toNat + headerBytes + i) =
        srcBA.data.toList.getD i 0 := by
    intro i hi
    rw [hAllocOut _ (by rcases hSrcDisj with hL | hR <;> [left; right] <;> omega)]
    exact hSrcBytes i hi
  have hDstInB1 : ∀ i < dstBA.data.size,
      (byteArrayAllocatedStore bRaw newAddr newSize cap).mem.bytes (dest.toNat + headerBytes + i) =
        dstBA.data.toList.getD i 0 := by
    intro i hi
    rw [hAllocOut _ (by rcases hDstDisj with hL | hR <;> [left; right] <;> omega)]
    exact hDstBytes i hi
  have hSrcDisjB : src.toNat + headerBytes + srcBA.data.size ≤ newAddr.toNat + headerBytes ∨
      newAddr.toNat + headerBytes + dstBA.data.size ≤ src.toNat + headerBytes := by
    rcases hSrcDisj with hL | hR
    · left; omega
    · right; omega
  have hCopy := bytes_copySlice_copy (byteArrayAllocatedStore bRaw newAddr newSize cap).mem
    src dest newAddr srcBA dstBA srcOff dstOff len exact
    hInBounds hSrcU32 hDstU32 hNewLtU hSrcDisjB hSrcInB1 hDstInB1
  have hBaseNew : (newAddr + UInt32.ofNat headerBytes).toNat = newAddr.toNat + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
  cases hMem1 : memmoveMem
      (memmoveMem (byteArrayAllocatedStore bRaw newAddr newSize cap).mem
        (UInt32.ofNat headerBytes + newAddr) (UInt32.ofNat headerBytes + dest) dstBA.size)
      (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddr))
      (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)) copyLen with
  | mk p1 bs1 =>
    cases hMem2 : writeByteArrayWasm b'.data.toList cap bRaw.mem newAddr with
    | mk p2 bs2 =>
      have hPages : p1 = p2 := by
        have hp1 : (memmoveMem (memmoveMem (byteArrayAllocatedStore bRaw newAddr newSize cap).mem
            (UInt32.ofNat headerBytes + newAddr) (UInt32.ofNat headerBytes + dest) dstBA.size)
            (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddr))
            (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)) copyLen).pages = bRaw.mem.pages := by
          simp [byteArrayAllocatedStore, containerAllocationStore, memmoveMem_pages]
        have hp2 : (writeByteArrayWasm b'.data.toList cap bRaw.mem newAddr).pages = bRaw.mem.pages :=
          writeByteArrayWasm_pages _ _ _ _
        rw [hMem1] at hp1; rw [hMem2] at hp2; exact hp1.trans hp2.symm
      suffices hBytes : bs1 = bs2 by rw [hPages, hBytes]
      funext x
      have hEqX : (memmoveMem (memmoveMem (byteArrayAllocatedStore bRaw newAddr newSize cap).mem
            (UInt32.ofNat headerBytes + newAddr) (UInt32.ofNat headerBytes + dest) dstBA.size)
            (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddr))
            (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)) copyLen).bytes x =
          (writeByteArrayWasm b'.data.toList cap bRaw.mem newAddr).bytes x := by
        by_cases hInPay : newAddr.toNat + headerBytes ≤ x ∧ x < newAddr.toNat + headerBytes + newSize
        · set i := x - (newAddr.toNat + headerBytes)
          have hi : i < newSize := by omega
          have hXEq : x = newAddr.toNat + headerBytes + i := by omega
          rw [hXEq]
          have hCopyAt : (memmoveMem (memmoveMem (byteArrayAllocatedStore bRaw newAddr newSize cap).mem
              (UInt32.ofNat headerBytes + newAddr) (UInt32.ofNat headerBytes + dest) dstBA.size)
              (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddr))
              (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)) copyLen).bytes
              (newAddr.toNat + headerBytes + i) = b'.data.toList.getD i 0 := hCopy.1 i hi
          rw [hCopyAt]
          unfold writeByteArrayWasm
          have hX2 : newAddr.toNat + headerBytes + i = (newAddr + UInt32.ofNat headerBytes).toNat + i := by
            rw [hBaseNew]
          rw [hX2, writeListBytes_inside _ (by rw [hBaseNew, hB'Len]; omega) (by rw [hB'Len]; omega)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hB'Len]; exact hi), Option.getD_some]
        · have hCopyOut : (memmoveMem (memmoveMem (byteArrayAllocatedStore bRaw newAddr newSize cap).mem
              (UInt32.ofNat headerBytes + newAddr) (UInt32.ofNat headerBytes + dest) dstBA.size)
              (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + newAddr))
              (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + src)) copyLen).bytes x =
              (byteArrayAllocatedStore bRaw newAddr newSize cap).mem.bytes x := hCopy.2 x (by omega)
          rw [hCopyOut]
          unfold writeByteArrayWasm
          rw [writeListBytes_outside _ (by rw [hBaseNew, hB'Len]; omega) (by rw [hBaseNew, hB'Len]; omega)]
          simp only [byteArrayAllocatedStore, containerAllocationStore, hB'Len]
      rw [hMem1] at hEqX; rw [hMem2] at hEqX; exact hEqX

/-! ## 5. Exclusive in-place `ByteArray.copySlice` preserves `R` -/

/-- Exclusive in-place `copySlice` (`aux1 := newSize` followed by `memmoveMem`,
covering both `src = dest` and `src ≠ dest`) preserves `R` via `Allocating.keep`. -/
theorem copySliceInPlace_keeps_rel {V : Type} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g : Nat} {a : Store Host} {b : Store Unit}
    {srcAddr dstAddr : Word32} {hdr : Header}
    {srcBA dstBA : ByteArray} {srcOff dstOff len : Nat} {exact : Bool}
    {t : MemoryState}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (hInBounds : srcOff ≤ srcBA.size)
    (hRead : a.host.runtime.heap.readLiveHeader dstAddr = .ok hdr)
    (hExact : hdr.ExactWords a.host.runtime.heap.memory dstAddr)
    (hFit : (ByteArray.copySlice srcBA srcOff dstBA dstOff len exact).size ≤ hdr.aux2.toNat)
    (hAllocFits : headerBytes + hdr.aux2.toNat ≤ hdr.allocationBytes.toNat)
    (hLimit : dstAddr.value + hdr.allocationBytes.toNat ≤ a.host.runtime.heap.heapCursor)
    (hSrcU32 : srcAddr.value + headerBytes + srcBA.size < UInt32.size)
    (hSrcDest : srcAddr = dstAddr ∨
      srcAddr.value + headerBytes + srcBA.size ≤ dstAddr.value ∨
      dstAddr.value + headerBytes ≤ srcAddr.value + headerBytes)
    (hSrcBytes : ∀ i < srcBA.size,
      b.mem.bytes (srcAddr.value + headerBytes + i) = srcBA.data.toList.getD i 0)
    (hDstBytes : ∀ i < dstBA.size,
      b.mem.bytes (dstAddr.value + headerBytes + i) = dstBA.data.toList.getD i 0)
    (hApart : ∀ blk ∈ a.host.runtime.heap.released, Apart blk ⟨dstAddr, hdr.allocationBytes.toNat⟩)
    (hInPlace : copySliceInPlace a.host.runtime.heap dstAddr
      (ByteArray.copySlice srcBA srcOff dstBA dstOff len exact) = .ok t) :
    let srcW : UInt32 := UInt32.ofNat srcAddr.value
    let dstW : UInt32 := UInt32.ofNat dstAddr.value
    let copyLen := min (srcBA.size - srcOff) len
    let dOff := min dstBA.size dstOff
    let newSize := max dstBA.size (dOff + copyLen)
    let m0 := b.mem.write32 (dstW + UInt32.ofNat headerAux1Offset) (UInt32.ofNat newSize)
    let mem' := memmoveMem m0
      (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + dstW))
      (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + srcW))
      copyLen
    R (setHeap (clearFailure a) t a.host.runtime.heap.released) { b with mem := mem' } := by
  set s := a.host.runtime.heap
  set b' := ByteArray.copySlice srcBA srcOff dstBA dstOff len exact
  set srcW : UInt32 := UInt32.ofNat srcAddr.value
  set dstW : UInt32 := UInt32.ofNat dstAddr.value
  set copyLen := min (srcBA.size - srcOff) len
  set dOff := min dstBA.size dstOff
  set newSize := max dstBA.size (dOff + copyLen)
  set m0 := b.mem.write32 (dstW + UInt32.ofNat headerAux1Offset) (UInt32.ofNat newSize)
  set mem' := memmoveMem m0
    (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + dstW))
    (UInt32.ofNat srcOff + (UInt32.ofNat headerBytes + srcW))
    copyLen
  have hB'Sz : b'.size = newSize := copySlice_size_eq srcBA srcOff dstBA dstOff len exact hInBounds
  have hB'ListLen : b'.data.toList.length = newSize := hB'Sz
  have hSrcSzEq : srcBA.data.size = srcBA.size := rfl
  have hDstSzEq : dstBA.data.size = dstBA.size := rfl
  have hDstLeNew : dstBA.size ≤ newSize := Nat.le_max_left _ _
  have hNewLeCap : newSize ≤ hdr.aux2.toNat := by rw [← hB'Sz]; exact hFit
  have hU : UInt32.size = 4294967296 := rfl
  have hHB : headerBytes = 32 := rfl
  have sv := alloc.store rel
  have hSF := alloc.frontier rel
  have hFacts := MemoryState.PrefixExtension.readLiveHeader_facts s dstAddr hdr hRead
  have hMin : headerBytes ≤ hdr.allocationBytes.toNat := hFacts.2.2.2.1
  have hCurFits : s.heapCursor < UInt32.size := sv.lists.fits
  have hDstNat : dstW.toNat = dstAddr.value := UInt32.toNat_ofNat_of_lt' (by omega)
  have hSrcNat : srcW.toNat = srcAddr.value := UInt32.toNat_ofNat_of_lt' (by omega)
  have hAux1Pos : (dstW + UInt32.ofNat headerAux1Offset).toNat = dstAddr.value + headerAux1Offset := by
    have hAuxOff : headerAux1Offset = 20 := rfl
    rw [UInt32.toNat_add, hDstNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]
  have hDstPtr : (UInt32.ofNat dOff + (UInt32.ofNat headerBytes + dstW)).toNat =
      dstAddr.value + headerBytes + dOff := by
    have h1 : (UInt32.ofNat headerBytes + dstW).toNat = dstAddr.value + headerBytes := by
      rw [UInt32.toNat_add, hDstNat, UInt32.toNat_ofNat_of_lt' (by decide), Nat.mod_eq_of_lt (by omega)]; omega
    rw [UInt32.toNat_add, h1, UInt32.toNat_ofNat_of_lt' (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hReuse := bytes_copySlice_reuse b.mem srcW dstW srcBA dstBA srcOff dstOff len exact
    hInBounds (by rw [hSrcNat]; exact hSrcU32) (by rw [hDstNat]; omega)
    (by
      rcases hSrcDest with rfl | hL | hR
      · exact .inl rfl
      · exact .inr (.inl (by rw [hSrcNat, hDstNat]; exact hL))
      · exact .inr (.inr (by rw [hSrcNat, hDstNat]; exact hR)))
    (by intro i hi; rw [hSrcNat]; exact hSrcBytes i hi)
    (by intro i hi; rw [hDstNat]; exact hDstBytes i hi)
  have hReusePay : ∀ i < newSize, mem'.bytes (dstAddr.value + headerBytes + i) = b'.data.toList.getD i 0 := by
    intro i hi; simpa [mem', m0, hDstNat, b'] using hReuse.1 i hi
  have hReuseOut : ∀ x, (x < dstAddr.value ∨ dstAddr.value + headerBytes + newSize ≤ x) →
      mem'.bytes x = b.mem.bytes x := by
    intro x hx; simpa [mem', m0, hDstNat] using hReuse.2 x (by rw [hDstNat]; exact hx)
  -- Characterize `t` from `copySliceInPlace`
  have hWriteBound : dstAddr.value + headerBytes + 0 + b'.data.toList.length ≤ s.memory.size := by
    have := hSF.cursorInBounds; omega
  obtain ⟨mem1, hWriteS, hPostS⟩ := writeStringBytes_spec s.memory dstAddr.value 0 b'.data.toList hWriteBound
  have hMem1Sz : mem1.size = s.memory.size := hPostS.size
  have hHdrBound : dstAddr.value + headerBytes ≤ mem1.size := by
    have := hSF.cursorInBounds; omega
  let hdr' : Header := { hdr with aux1 := UInt32.ofNat newSize }
  obtain ⟨mem2, hWriteHdr, _⟩ := Header.write_spec mem1 dstAddr hdr' hHdrBound
  have hMem2Sz : mem2.size = s.memory.size :=
    (Header.write_preserves_size mem1 mem2 dstAddr hdr' hHdrBound hWriteHdr).trans hMem1Sz
  have hTEq : t = { s with memory := mem2 } := by
    unfold copySliceInPlace writeLiveHeader at hInPlace
    simp only [liftMemory, hRead, hWriteS, hB'Sz, Bind.bind, Except.bind] at hInPlace
    have hW : Header.write mem1 dstAddr { hdr with aux1 := UInt32.ofNat newSize } = .ok mem2 := hWriteHdr
    rw [hW] at hInPlace
    simp only [pure, Except.pure, Except.ok.injEq] at hInPlace
    exact hInPlace.symm
  subst hTEq
  have hHdrFacts := writeUInt32s_facts hWriteHdr
  -- Mirror `u` and construct `uMem2`
  obtain ⟨u, hRelU, hMirU⟩ := sv.memory
  have hAbove : start ≤ dstAddr.value := hMirU.above hRead
  have hBaseAddr : heapBase ≤ dstAddr.value := Nat.le_trans alloc.startBase hAbove
  have hRegion : ClosureRegion s dstAddr hdr := ⟨hRead, hExact, hLimit, fun blk hBlk => (hApart blk hBlk).symm⟩
  obtain ⟨hReadU, hExactU⟩ := hRegion.mirrored hMirU
  have hCurU : u.heapCursor = s.heapCursor := hMirU.cursor
  have hWriteBoundU : dstAddr.value + headerBytes + 0 + b'.data.toList.length ≤ u.memory.size := by
    have := hMirU.frontier.cursorInBounds; omega
  obtain ⟨uMem1, hUWriteS, hUPost⟩ := writeStringBytes_spec u.memory dstAddr.value 0 b'.data.toList hWriteBoundU
  have hUMem1Sz : uMem1.size = u.memory.size := hUPost.size
  have hUHdrBound : dstAddr.value + headerBytes ≤ uMem1.size := by
    have := hMirU.frontier.cursorInBounds; omega
  obtain ⟨uMem2, hUWriteHdr, _⟩ := Header.write_spec uMem1 dstAddr hdr' hUHdrBound
  have hUMem2Sz : uMem2.size = u.memory.size :=
    (Header.write_preserves_size uMem1 uMem2 dstAddr hdr' hUHdrBound hUWriteHdr).trans hUMem1Sz
  have hUHdrFacts := writeUInt32s_facts hUWriteHdr
  have hPagesEq : mem'.pages = b.mem.pages := by
    simp [mem', m0, memmoveMem_pages, Wasm.Mem.write32]
  have hRelU' : ResidentMemoryRel { u with memory := uMem2 } mem' := by
    refine ⟨by change uMem2.size = _; rw [hUMem2Sz, hPagesEq]; exact hRelU.size_eq,
      by change uMem2.size ≤ _; rw [hUMem2Sz]; exact hRelU.size_le, ?_⟩
    intro x hx
    have hx2 : x < uMem2.size := hx
    symm
    show uMem2[x]'hx2 = mem'.bytes x
    by_cases hOut : x < dstAddr.value ∨ dstAddr.value + headerBytes + newSize ≤ x
    · rw [hReuseOut x hOut]
      have hLtU : x < u.memory.size := by omega
      have hLt1 : x < uMem1.size := by omega
      have h1 := Header.readByte_of_write_eq_ok_other uMem1 uMem2 dstAddr hdr' x hUHdrBound hUWriteHdr (by omega)
      have h2 := hUPost.byteFrame x (by omega)
      have h12 := h1.trans h2
      unfold LinearMemory.readByte at h12
      rw [Array.getElem?_eq_getElem hx2, Array.getElem?_eq_getElem hLtU] at h12
      rw [Except.ok.inj h12]
      exact (hRelU.byte_eq x hLtU).symm
    · by_cases hHdrX : x < dstAddr.value + headerBytes
      · set off := x - dstAddr.value
        have hOffLt : off < headerBytes := by omega
        have hXEq : x = dstAddr.value + 4 * (off / 4) + off % 4 := by omega
        have hj : off / 4 < 8 := by omega
        have hr : off % 4 < 4 := by omega
        have hHdrWord := hUHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
        rw [← hXEq, Array.getElem?_eq_getElem hx2] at hHdrWord
        rw [Option.some.inj hHdrWord]
        -- `memmoveMem` writes only at `[dstAddr + headerBytes + dOff, dstAddr + headerBytes + dOff + copyLen)`
        have hMemMoveHdr : mem'.bytes x = m0.bytes x := by
          unfold mem'
          exact memmoveMem_outside m0 (by rw [hDstPtr]; omega)
        rw [hMemMoveHdr]
        by_cases hIsAux1 : off / 4 = 5
        · have hWord5 : LinearMemory.byte32 hdr'.words[off / 4] (8 * (off % 4)) =
              LinearMemory.byte32 (UInt32.ofNat newSize) (8 * (off % 4)) := by
            congr 1; simp [Header.words, hdr', hIsAux1]
          refine hWord5.trans ?_
          unfold m0
          rw [mem_write32_bytes_eq, hAux1Pos]
          have hInAux1 : dstAddr.value + headerAux1Offset ≤ x ∧ x < dstAddr.value + headerAux1Offset + 4 := by
            unfold headerAux1Offset; omega
          rw [ite_eq_left hInAux1]
          have hShift : x - (dstAddr.value + headerAux1Offset) = off % 4 := by
            unfold headerAux1Offset; omega
          rw [hShift]
          exact byte32_eq_leByte32 (UInt32.ofNat newSize) hr
        · have hWordSame : LinearMemory.byte32 hdr'.words[off / 4] (8 * (off % 4)) =
              LinearMemory.byte32 hdr.words[off / 4] (8 * (off % 4)) := by
            congr 1
            have hCases : off / 4 = 0 ∨ off / 4 = 1 ∨ off / 4 = 2 ∨ off / 4 = 3 ∨
                off / 4 = 4 ∨ off / 4 = 6 ∨ off / 4 = 7 := by omega
            rcases hCases with h | h | h | h | h | h | h <;> simp [Header.words, Header.flags, hdr', h]
          refine hWordSame.trans ?_
          unfold m0
          rw [write32_bytes_outside b.mem _ _ (by rw [hAux1Pos]; unfold headerAux1Offset; omega)]
          have hLtU : x < u.memory.size := by omega
          rw [hRelU.byte_eq x hLtU]
          have hExactW := hExactU.wordAt (off / 4) hdr.words[off / 4]
            (List.getElem?_eq_getElem (by simp [Header.words]; exact hj))
          have hByteEq := readUInt32_byte_eq hExactW hr
          unfold LinearMemory.readByte at hByteEq
          rw [← hXEq, Array.getElem?_eq_getElem hLtU] at hByteEq
          exact (Except.ok.inj hByteEq).symm
      · -- Payload byte `i = x - (dstAddr.value + headerBytes) < newSize`
        set i := x - (dstAddr.value + headerBytes)
        have hi : i < newSize := by omega
        have hXEq : x = dstAddr.value + headerBytes + i := by omega
        have h1 := Header.readByte_of_write_eq_ok_other uMem1 uMem2 dstAddr hdr' x hUHdrBound hUWriteHdr (by omega)
        have hByteAt := hUPost.byteAt i (b'.data.toList[i]'(by rw [hB'ListLen]; exact hi))
          (List.getElem?_eq_getElem (by rw [hB'ListLen]; exact hi))
        rw [Nat.add_zero, ← hXEq] at hByteAt
        have h12 := h1.trans hByteAt
        unfold LinearMemory.readByte at h12
        rw [Array.getElem?_eq_getElem hx2] at h12
        rw [Except.ok.inj h12, hXEq, hReusePay i hi]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hB'ListLen]; exact hi), Option.getD_some]
  have hFrontS2 : ({ s with memory := mem2 } : MemoryState).FrontierInvariant :=
    ⟨hSF.cursorAligned, by simpa [hMem2Sz] using hSF.cursorInBounds, fun p hp1 hp2 => by
      dsimp only at hp1 hp2
      have hLt0 : p < s.memory.size := by omega
      have h1 := Header.readByte_of_write_eq_ok_other mem1 mem2 dstAddr hdr' p hHdrBound hWriteHdr (by omega)
      have h2 := hPostS.byteFrame p (by omega)
      have h12 := h1.trans h2
      unfold LinearMemory.readByte at h12
      rw [Array.getElem?_eq_getElem hp2, Array.getElem?_eq_getElem hLt0] at h12
      rw [Array.getElem?_eq_getElem hp2, Except.ok.inj h12, ← Array.getElem?_eq_getElem hLt0]
      exact hSF.unusedZero p hp1 hLt0⟩
  have hFrontU2 : ({ u with memory := uMem2 } : MemoryState).FrontierInvariant :=
    ⟨hMirU.frontier.cursorAligned, by simpa [hUMem2Sz] using hMirU.frontier.cursorInBounds, fun p hp1 hp2 => by
      dsimp only at hp1 hp2
      have hLt0 : p < u.memory.size := by omega
      have h1 := Header.readByte_of_write_eq_ok_other uMem1 uMem2 dstAddr hdr' p hUHdrBound hUWriteHdr (by omega)
      have h2 := hUPost.byteFrame p (by omega)
      have h12 := h1.trans h2
      unfold LinearMemory.readByte at h12
      rw [Array.getElem?_eq_getElem hp2, Array.getElem?_eq_getElem hLt0] at h12
      rw [Array.getElem?_eq_getElem hp2, Except.ok.inj h12, ← Array.getElem?_eq_getElem hLt0]
      exact hMirU.frontier.unusedZero p hp1 hLt0⟩
  have hMirU' : Mirrors start { s with memory := mem2 } { u with memory := uMem2 } := by
    refine ⟨?_, by change mem2.size ≤ uMem2.size; rw [hMem2Sz, hUMem2Sz]; exact hMirU.size,
      hMirU.cursor, hFrontU2, ?_, hMirU.aligned, hMirU.least⟩
    · intro x hOwn hxLt
      change x < mem2.size at hxLt
      have hxLtS : x < s.memory.size := by omega
      have hxLtU : x < u.memory.size := Nat.lt_of_lt_of_le hxLtS hMirU.size
      have hxLtU2 : x < uMem2.size := by omega
      by_cases hOut : x < dstAddr.value ∨ dstAddr.value + headerBytes + newSize ≤ x
      · have h1 := (Header.readByte_of_write_eq_ok_other mem1 mem2 dstAddr hdr' x hHdrBound hWriteHdr (by omega)).trans
          (hPostS.byteFrame x (by omega))
        have h2 := (Header.readByte_of_write_eq_ok_other uMem1 uMem2 dstAddr hdr' x hUHdrBound hUWriteHdr (by omega)).trans
          (hUPost.byteFrame x (by omega))
        unfold LinearMemory.readByte at h1 h2
        rw [Array.getElem?_eq_getElem hxLt, Array.getElem?_eq_getElem hxLtS] at h1
        rw [Array.getElem?_eq_getElem hxLtU2, Array.getElem?_eq_getElem hxLtU] at h2
        change uMem2[x]? = mem2[x]?
        rw [Array.getElem?_eq_getElem hxLtU2, Array.getElem?_eq_getElem hxLt,
          Except.ok.inj h1, Except.ok.inj h2, ← Array.getElem?_eq_getElem hxLtU,
          ← Array.getElem?_eq_getElem hxLtS]
        exact hMirU.bytes x hOwn hxLtS
      · by_cases hHdrX : x < dstAddr.value + headerBytes
        · set off := x - dstAddr.value
          have hOffLt : off < headerBytes := by omega
          have hXEq : x = dstAddr.value + 4 * (off / 4) + off % 4 := by omega
          have hj : off / 4 < 8 := by omega
          have hr : off % 4 < 4 := by omega
          have hW1 := hHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
          have hW2 := hUHdrFacts.2.2 (off / 4) (by simp [Header.words, hdr']; exact hj) (off % 4) hr
          rw [← hXEq] at hW1 hW2
          change uMem2[x]? = mem2[x]?
          rw [hW1, hW2]
        · set i := x - (dstAddr.value + headerBytes)
          have hi : i < newSize := by omega
          have hXEq : x = dstAddr.value + headerBytes + i := by omega
          have hBi1 := hPostS.byteAt i (b'.data.toList[i]'(by rw [hB'ListLen]; exact hi))
            (List.getElem?_eq_getElem (by rw [hB'ListLen]; exact hi))
          rw [Nat.add_zero, ← hXEq] at hBi1
          have hBi2 := hUPost.byteAt i (b'.data.toList[i]'(by rw [hB'ListLen]; exact hi))
            (List.getElem?_eq_getElem (by rw [hB'ListLen]; exact hi))
          rw [Nat.add_zero, ← hXEq] at hBi2
          have h1 := (Header.readByte_of_write_eq_ok_other mem1 mem2 dstAddr hdr' x hHdrBound hWriteHdr (by omega)).trans hBi1
          have h2 := (Header.readByte_of_write_eq_ok_other uMem1 uMem2 dstAddr hdr' x hUHdrBound hUWriteHdr (by omega)).trans hBi2
          unfold LinearMemory.readByte at h1 h2
          rw [Array.getElem?_eq_getElem hxLt] at h1
          rw [Array.getElem?_eq_getElem hxLtU2] at h2
          change uMem2[x]? = mem2[x]?
          rw [Array.getElem?_eq_getElem hxLtU2, Array.getElem?_eq_getElem hxLt,
            Except.ok.inj h1, Except.ok.inj h2]
    · intro x hxLow v hv
      change mem2[x]? = some v at hv
      have hLt2 : x < mem2.size := (Array.getElem?_eq_some_iff.mp hv).1
      have hLt0 : x < s.memory.size := by omega
      have h1 := (Header.readByte_of_write_eq_ok_other mem1 mem2 dstAddr hdr' x hHdrBound hWriteHdr (.inl (by omega))).trans
        (hPostS.byteFrame x (.inl (by omega)))
      unfold LinearMemory.readByte at h1
      rw [hv, Array.getElem?_eq_getElem hLt0] at h1
      exact hMirU.low x hxLow v (by rw [Array.getElem?_eq_getElem hLt0, ← Except.ok.inj h1])
  have hLists' : FreeLists mem' s.heapCursor s.released := by
    refine free_lists_frame sv.lists (Nat.le_refl _) sv.lists.fits ?_
    intro x hx
    have hOut : x < dstAddr.value ∨ dstAddr.value + headerBytes + newSize ≤ x := by
      rcases hx with hBelow | ⟨blk, hBlkMem, hLo, hHi⟩
      · left; omega
      · have hAp := hApart blk hBlkMem
        have hBlkLe := sv.lists.least blk hBlkMem
        change blk.address.value + blk.bytes ≤ dstAddr.value ∨
          dstAddr.value + hdr.allocationBytes.toNat ≤ blk.address.value at hAp
        rcases hAp with hL | hR
        · left; omega
        · right; omega
    exact hReuseOut x hOut
  have hView' : StoreView start g (setHeap (clearFailure a) { s with memory := mem2 } s.released)
      { b with mem := mem' } := ⟨⟨{ u with memory := uMem2 }, hRelU', hMirU'⟩, hLists', sv.frontier⟩
  have hZero' : ZeroTail { b with mem := mem' } := by
    intro x hx1
    change mem'.pages * wasmPageBytes ≤ x at hx1
    rw [hPagesEq] at hx1
    have hAboveEnd : dstAddr.value + headerBytes + newSize ≤ x := by
      have hSzU : u.memory.size = b.mem.pages * wasmPageBytes := hRelU.size_eq
      have hCurIn : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
        rw [← hSzU, ← hCurU]; exact hMirU.frontier.cursorInBounds
      omega
    change mem'.bytes x = 0
    rw [hReuseOut x (.inr hAboveEnd)]
    exact alloc.zeroTail rel x hx1
  have hCap' : ({ b with mem := mem' } : Store Unit).mem.pages ≤
      ({ b with mem := mem' } : Store Unit).memoryCap n 0 := by
    change mem'.pages ≤ _
    rw [hPagesEq]
    exact alloc.cap rel
  exact alloc.keep rel hView' (alloc.startLe rel) (alloc.releasedAbove rel) hFrontS2
    (by simpa [hMem2Sz] using alloc.pageAlign rel) hZero'
    hCap' rfl rfl (fun _ _ => rfl)
    (fun x _ hxHi => hReuseOut x (.inl (by omega)))

end FirTalos.Binary.ByteArrayCopySliceFrame
