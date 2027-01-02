module

public import Fir.Compiler.NumberAdmission
public import FirTalos.Binary.ArrayEmptyFrame
public import FirTalos.Binary.LinkerFixedWidthNat
public import FirTalos.Binary.LinkerNatAddSubAlloc
public import FirTalos.Binary.LinkerNatMulDiv

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ArrayEmptyFrame

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos FirTalos.Binary FirTalos.Concrete FirTalos.ResidentArrayReads
open FirTalos.Binary.LinkerArrayWrite
open FirTalos.Binary.LinkerArrayWriteFull FirTalos.Binary.LinkerNatAddSubAlloc
open FirTalos.Linking
open FirTalos.Linking.NatMulDiv
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (oomTrapFunction)

/-- A mapped live heap `Nat` capacity has exactly the header facts needed by the two
`Array.mkEmpty` / `Array.emptyWithCapacity` large-capacity OOM paths.  The proof uses the
canonical `NaturalValidatorAdmission` supplied by `MemRel true`, then transports it through the
store's memory mirror so its exact words can be read in Wasm memory. -/
theorem arrayAlloc_bigNat_header_of_memRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {s : MemoryState} {am : AddrMap} {start g : Nat} {a : Store Host} {b : Store Unit}
    {l : Spec.Location} {c : Spec.HeapCell .bits32} {cap : Nat} {w : Word32}
    (hHeap : a.host.runtime.heap = s)
    (sv : StoreView start g a b)
    (hStartBase : heapBase ≤ start)
    (rel : MemRel true tables h s am)
    (hCell : h[l]? = some c) (hLive : c.live = true) (hObj : c.object = .natural cap)
    (hMap : am l = some w) :
    ∃ hdr : Header,
      HeaderAt b.mem (UInt32.ofNat w.value) hdr ∧
      heapBase ≤ (UInt32.ofNat w.value).toNat ∧
      (UInt32.ofNat w.value).toNat % 8 = 0 ∧
      ((hdr.flags = liveFlag ∧ hdr.refCount ≠ 0) ∨
        (hdr.flags = persistentFlag + liveFlag ∧ hdr.refCount = 0)) ∧
      hdr.kind = .natural ∧
      hdr.aux0 = bigNaturalMarker ∧
      hdr.aux3 = 0 ∧
      hdr.aux1 ≠ 0 ∧
      (hdr.aux1 = 1 →
        hdr.allocationBytes = UInt32.ofNat (headerBytes + naturalLimbBytes) ∧
        (UInt32.ofNat w.value).toNat + headerBytes + naturalLimbBytes ≤ b.mem.pages * wasmPageBytes ∧
        (b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat (headerBytes + 4)) = 0 →
          UInt32.ofNat maxImmediatePayload < b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerBytes))) ∧
      maxImmediatePayload < cap := by
  subst hHeap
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
  have hAlign : w.value % 8 = 0 := by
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
  have hHdrAt : HeaderAt b.mem (UInt32.ofNat w.value) hdr :=
    FirTalos.ResidentArrayReads.headerAt hRelT hAdmT.rawHeader hHeaderBound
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
  have hLimbsPos : hdr.aux1 ≠ 0 := by
    intro hZ
    have hLen := hAdm.limbCount
    rw [hZ] at hLen
    simp only [UInt32.toNat_zero] at hLen
    have hPos := FirTalos.Binary.LinkerNatAddSubAlloc.naturalLimbs_length_pos cap
    omega
  refine ⟨hdr, hHdrAt, by rw [hWToNat]; exact hBase,
    by rw [hWToNat]; exact hAlign, hFlagsRc, hAdm.headerKind, hAdm.marker,
    hAdm.reserved3, hLimbsPos, ?_, hAdm.heapBacked⟩
  intro hAux1
  have hLen1 : (naturalLimbs cap).length = 1 := by
    have hLen := hAdm.limbCount
    rw [hAux1] at hLen
    simpa using hLen.symm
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
  have hFitAdmission : w.value + headerBytes + naturalLimbBytes * (naturalLimbs cap).length ≤
      UInt32.size := by simpa [hLen1] using hFit40
  have hReadLo := naturalAdmission_read32 (k := 0) hRelT hAdmT hFitAdmission (by omega)
  have hReadHi := naturalAdmission_read32 (k := 1) hRelT hAdmT hFitAdmission (by omega)
  have hAddr32 : UInt32.ofNat headerBytes + UInt32.ofNat 4 = UInt32.ofNat (headerBytes + 4) := by
    apply UInt32.toNat_inj.mp
    simp [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by decide : 4 < UInt32.size),
      UInt32.toNat_ofNat_of_lt' (by decide : headerBytes + 4 < UInt32.size)]
  have hReadLo' : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerBytes) =
      UInt32.ofNat (natDigit32 cap 0) := by
    simpa [headerBytes] using hReadLo.2.2
  have hReadHi' : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat (headerBytes + 4)) =
      UInt32.ofNat (natDigit32 cap 1) := by
    have hAddr : UInt32.ofNat w.value + UInt32.ofNat headerBytes + UInt32.ofNat 4 =
        UInt32.ofNat w.value + UInt32.ofNat (headerBytes + 4) := by
      rw [UInt32.add_assoc, hAddr32]
    simpa only [hAddr] using hReadHi.2.2
  have hCapLt64 : cap < UInt64.size :=
    (FirTalos.Binary.LinkerNatAddSubAlloc.naturalLimbs_length_eq_one_iff cap).mp hLen1
  -- The high-word premise below supplies the remaining 32-bit bound on `cap`.
  refine ⟨hAlloc40, hInPages, ?_⟩
  intro hHi0
  rw [hReadHi'] at hHi0
  have hDigitZero : natDigit32 cap 1 = 0 := by
    have hEq := congrArg UInt32.toNat hHi0
    rw [UInt32.toNat_ofNat_of_lt' (natDigit32_lt cap 1)] at hEq
    simpa using hEq
  have hDivZero : cap / 2 ^ 32 = 0 := by
    have hQlt : cap / 2 ^ 32 < 2 ^ 32 := by
      have hU64 : UInt64.size = 2 ^ 64 := rfl
      omega
    unfold natDigit32 at hDigitZero
    rw [Nat.mod_eq_of_lt hQlt] at hDigitZero
    exact hDigitZero
  have hCapLt32 : cap < UInt32.size := by
    have hU32 : UInt32.size = 2 ^ 32 := rfl
    omega
  have hLoDigit : natDigit32 cap 0 = cap := by
    unfold natDigit32
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt hCapLt32
  have hReadLoCap : b.mem.read32 (UInt32.ofNat w.value + UInt32.ofNat headerBytes) =
      UInt32.ofNat cap := by
    rw [hReadLo', hLoDigit]
  rw [hReadLoCap, UInt32.lt_iff_toNat_lt,
    UInt32.toNat_ofNat_of_lt' (by decide : maxImmediatePayload < UInt32.size),
    UInt32.toNat_ofNat_of_lt' hCapLt32]
  exact hAdm.heapBacked

/-- Dispatch the canonical large-`Nat` capacity facts directly to the resident marked-OOM proof
for either capacity constructor.  This packages the common operation boundary used by the joint
table entry, so both names consume the same `MemRel true` admission theorem. -/
theorem arrayEmpty_allocating_bigNat_oom {nm : Name} (hOwn :
      nm = ``Array.mkEmpty ∨ nm = ``Array.emptyWithCapacity)
    {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g idx allocEmptyIdx oomIdx allocIdx : Nat}
    {gf gAE gOom : Wasm.Function} {aH : Store Host} {b : Store Unit}
    {tables : ClosureTables} {heap : Spec.Heap .bits32} {am : AddrMap}
    {l : Spec.Location} {cell : Spec.HeapCell .bits32} {cap : Nat} {w : Word32} {erasedW : UInt32}
    {tail : List Wasm.Value}
    (alloc : Allocating n R view full ends start g)
    (rel : R aH b)
    (memRel : MemRel true tables heap aH.host.runtime.heap am)
    (hCell : heap[l]? = some cell) (hLive : cell.live = true)
    (hObj : cell.object = .natural cap) (hMap : am l = some w)
    (hClosed : n.imports = [])
    (hOomCall : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentAllocator.oomTrapName) =
      some oomIdx)
    (hAllocCall : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentAllocator.allocateName) =
      some allocIdx)
    (hAECall : FirTalos.callIndex? sm (.declaration Fir.Wasm.Emit.ResidentArray.allocateEmptyName) =
      some allocEmptyIdx)
    (hWrapAdapt : FirTalos.function sm (arrayWriteHelper nm) = .ok gf)
    (hWrapFound : n.funcs[idx]? = some gf)
    (hAEAdapt : FirTalos.function sm allocateEmptyFn = .ok gAE)
    (hAEFound : n.funcs[allocEmptyIdx]? = some gAE)
    (hOomAdapt : FirTalos.function sm (oomTrapFunction g) = .ok gOom)
    (hOomFound : n.funcs[oomIdx]? = some gOom) :
    full (setFrontierStore b g Fir.Wasm.Emit.ResidentAllocator.oomFrontierMark) ∧
      view (setFrontierStore b g Fir.Wasm.Emit.ResidentAllocator.oomFrontierMark) = view b ∧
      ∃ N, ∀ fuel ≥ N,
        Wasm.run fuel n idx b ([.i32 (UInt32.ofNat w.value), .i32 erasedW] ++ tail) {} =
          .Trap (setFrontierStore b g Fir.Wasm.Emit.ResidentAllocator.oomFrontierMark) "unreachable" := by
  obtain ⟨hdr, hHdr, hBase, hAlign, hLiveHdr, hKind, hAux0, hAux3, hLimbsPos, hOneLimb, _⟩ :=
    arrayAlloc_bigNat_header_of_memRel (hHeap := rfl) (sv := alloc.store rel)
      (hStartBase := alloc.startBase) memRel hCell hLive hObj hMap
  rcases hOwn with hNm | hNm
  · subst nm
    have hAdapt : FirTalos.function sm mkEmptyFn = .ok gf := by
      simpa [arrayWriteHelper] using hWrapAdapt
    exact mkEmpty_allocating_bigNat_oom alloc rel hClosed hOomCall hAllocCall hAECall
      hAdapt hWrapFound hAEAdapt hAEFound hOomAdapt hOomFound
      hHdr hBase hAlign hLiveHdr hKind hAux0 hAux3 hLimbsPos hOneLimb
  · subst nm
    have hAdapt : FirTalos.function sm emptyWithCapacityFn = .ok gf := by
      simpa [arrayWriteHelper] using hWrapAdapt
    exact emptyWithCapacity_allocating_bigNat_oom alloc rel hClosed hOomCall hAllocCall hAECall
      hAdapt hWrapFound hAEAdapt hAEFound hOomAdapt hOomFound
      hHdr hBase hAlign hLiveHdr hKind hAux0 hAux3 hLimbsPos hOneLimb

end FirTalos.Binary.ArrayEmptyFrame
