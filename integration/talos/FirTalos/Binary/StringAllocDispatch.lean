module

public import FirTalos.Binary.LinkerLiteral
public import FirTalos.Binary.ContainerAlloc

/-!
# String allocation for resident writers

Both `USize.repr` and `String.Pos.Raw.extract` allocate the exact size of
their result. One dispatch accounts for the free-list update, bump, and
marked exhaustion. It also proves preservation of any live source, which
the extraction loop needs before reading its bytes.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Resident.Reuse FirTalos.Correctness
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction oomFrontierMark)

/-- The selected block is separate from every live input and the free-list
update leaves all such inputs readable. -/
def StringSourceFrame (s : MemoryState) (before after : Wasm.Mem)
    (addr : Word32) (bytes : Nat) : Prop :=
  ∀ {hSpec : Spec.Heap .bits32} {am : AddrMap} {lS : Spec.Location}
    {cS : Spec.HeapCell .bits32} {ws : Word32} {hdrS : Header},
    SpecHeap.Blocks s.released hSpec s am →
    hSpec[lS]? = some cS → cS.live = true → am lS = some ws →
    s.readLiveHeader ws = .ok hdrS →
    ws.value + hdrS.allocationBytes.toNat ≤ s.heapCursor →
    SpecHeap.Apart ⟨addr, bytes⟩ ⟨ws, hdrS.allocationBytes.toNat⟩ ∧
    ∀ x, ws.value ≤ x → x < ws.value + hdrS.allocationBytes.toNat → after.bytes x = before.bytes x

/-- Dispatch the exact String allocation and retain the evidence needed by
the allocator helper and the caller's store relation. -/
theorem string_allocBlock_dispatch {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {value : String}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hShort : (stringUtf8Bytes value).length ≤ maxImmediatePayload) :
    let s := a.host.runtime.heap
    let bytes := align8 (headerBytes + (stringUtf8Bytes value).length)
    (∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b1 : Store Unit),
      allocateIn (allocateString · value) s.released s = .ok (s', rest, addr) ∧
      addr.value + bytes < UInt32.size ∧
      addr.value + bytes ≤ b1.mem.pages * wasmPageBytes ∧
      b.mem.pages ≤ b1.mem.pages ∧
      addr.value % target.heapAlignment = 0 ∧
      StringSourceFrame s b.mem b1.mem addr bytes ∧
      Wasm.TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
        (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)]) ∧
      R (setHeap (clearFailure a) s' rest)
        { b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat addr.value) value }) ∨
    (ReleasedBlockIndex.takeExact s.released bytes = none ∧
      (UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))) ∧
      (∃ fuel, ∀ more ≥ fuel,
        Wasm.run more n allocFnIdx b [.i32 (UInt32.ofNat bytes)] {} =
          .Trap (setFrontierStore b g oomFrontierMark) "unreachable") ∧
      full (setFrontierStore b g oomFrontierMark) ∧
      view (setFrontierStore b g oomFrontierMark) = view b) := by
  set s := a.host.runtime.heap
  set bytes := align8 (headerBytes + (stringUtf8Bytes value).length)
  have hLeast : headerBytes ≤ bytes := by simp only [bytes, align8]; omega
  have hAligned : bytes % 8 = 0 := by simp only [bytes, align8]; omega
  have sv := alloc.store rel
  have hStartLe := alloc.startLe rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase hStartLe
  have hSF := alloc.frontier rel
  have hAllocSmall := FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32
    (cap := (stringUtf8Bytes value).length) hShort
  have hSpecStr := stringLiteral_objectWriteSpec hShort hAllocSmall
  cases hTake : ReleasedBlockIndex.takeExact s.released bytes with
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    left
    obtain ⟨place, linkVal, hPlace, hBlkBytes, _, hLimBlk, _, _, hLists1, hRuns⟩ :=
      allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound hTake
    obtain ⟨s', hAllocIn, sv', hSF', hPage', hCur', hRestAbove, hZero', hReport'⟩ :=
      storeView_alloc_reuse hSpecStr sv alloc.startBase (alloc.releasedAbove rel) hSF
        (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hPlace hLists1
    obtain ⟨before, after, hRelEq, hRestEq, _, _⟩ := takeExact_split hTake
    have hBlkMem : blk ∈ s.released := by rw [hRelEq]; simp
    have hFitsCur : s.heapCursor < UInt32.size := sv.lists.fits
    have hLimBlkS : blk.address.value + bytes ≤ s.heapCursor := hLimBlk
    obtain ⟨t, hRelT, hMirT⟩ := sv.memory
    have hCurInB : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelT.size_eq, ← hMirT.cursor]; exact hMirT.frontier.cursorInBounds
    let b1 : Store Unit := { b with mem := b.mem.write32 place linkVal }
    have hB1Pages : b1.mem.pages = b.mem.pages := rfl
    have frame : StringSourceFrame s b.mem b1.mem blk.address bytes := by
      intro hSpec am lS cS ws hdrS hBlocks hCellS hLvS hMapS hReadS hWsEndLeCur
      have hWsGeStart : start ≤ ws.value := by
        obtain ⟨t, _, hMir⟩ := sv.memory
        exact hMir.above hReadS
      have hWsGeBase : heapBase ≤ ws.value := Nat.le_trans alloc.startBase hWsGeStart
      have hApartBlk : SpecHeap.Apart ⟨blk.address, bytes⟩ ⟨ws, hdrS.allocationBytes.toNat⟩ := by
        have hA := hBlocks.live blk hBlkMem lS cS ws hdrS hCellS hLvS hMapS hReadS
        rwa [← hBlkBytes]
      refine ⟨hApartBlk, ?_⟩
      intro x hxGe hxLt
      apply mem_write32_byte_outside
      rcases hPlace with rfl | ⟨y, hyRest, rfl⟩
      · have hSlotLt := slot_lt bytes
        have hEntry := entry_toNat hSlotLt
        have hHB : heapBase = 1024 := rfl
        omega
      · have hyMem : y ∈ s.released := by
          rw [hRelEq]
          rw [hRestEq] at hyRest
          rcases List.mem_append.mp hyRest with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hApartY := hBlocks.live y hyMem lS cS ws hdrS hCellS hLvS hMapS hReadS
        dsimp only [SpecHeap.Apart] at hApartY
        have hDeadY := sv.lists.dead y hyMem
        have hLeastY := sv.lists.least y hyMem
        have hAux3 : headerAux3Offset = 28 := rfl
        have hLinkToNat : (linkAt y).toNat = y.address.value + headerAux3Offset := by
          unfold linkAt
          exact UInt32.toNat_ofNat_of_lt' (by
            have : headerBytes = 32 := rfl
            have : y.address.value + y.bytes ≤ s.heapCursor := hDeadY.limit
            have : leastReusable = 32 := rfl
            omega)
        rw [hLinkToNat]
        have hB : headerBytes = 32 := rfl
        have hLR : leastReusable = 32 := rfl
        rcases hApartY with h1 | h2 <;> omega
    have hFront' : ({ s' with released := rest } : MemoryState).FrontierInvariant :=
      ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
    have hCap' : ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).mem.pages ≤
        ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).memoryCap n 0 := by
      simpa only [writeStringBytesWasm_pages, hB1Pages, Wasm.Store.memoryCap] using alloc.cap rel
    have hR' := alloc.keep rel sv' (by rw [hCur']; exact hStartLe) hRestAbove hFront' hPage'
      hZero' hCap' rfl rfl (fun _ _ => rfl) hReport'
    exact ⟨s', rest, blk.address, b1, hAllocIn, by omega, by rw [hB1Pages]; omega,
      Nat.le_of_eq hB1Pages.symm, (sv.lists.dead blk hBlkMem).aligned, frame, hRuns, hR'⟩
  | none =>
    by_cases hOom : UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))
    · right
      have hTrap := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound
        memory32 hTake hLeast hAligned hAllocSmall hOom
      have ⟨hFull, hView⟩ := alloc.oom rel
      exact ⟨hTake, hOom, hTrap, hFull, hView⟩
    · left
      have hFits : s.heapCursor + bytes < UInt32.size := by omega
      have hRoom : pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0 := by
        have hCapOld := alloc.cap rel; omega
      obtain ⟨_, _, hCapB1, hRuns⟩ :=
        allocBlock_storeView_bump sv hBase (alloc.cap rel) allocAdapted allocNotImport allocFound
          memory32 hTake hLeast hAligned hFits hRoom
      obtain ⟨s', hFrontLt, hAllocIn, sv', hSF', hPage', hCur', hZero', hReport'⟩ :=
        storeView_alloc_bump hSpecStr sv alloc.startBase hStartLe hSF (alloc.pageAlign rel)
          (alloc.zeroTail rel) hTake hFits
      let b1 := bumped b g (s.heapCursor + bytes)
      have hB1PagesGe : b.mem.pages ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_left ..
      have hPagesForGe : pagesFor (s.heapCursor + bytes) ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_right ..
      have hEndInB1 : s.heapCursor + bytes ≤ b1.mem.pages * wasmPageBytes := by
        have hP : s.heapCursor + bytes ≤ pagesFor (s.heapCursor + bytes) * wasmPageBytes := by
          unfold pagesFor wasmPageBytes; omega
        exact Nat.le_trans hP (Nat.mul_le_mul_right _ hPagesForGe)
      have frame : StringSourceFrame s b.mem b1.mem ⟨s.heapCursor, hFrontLt⟩ bytes := by
        intro _ _ _ _ _ _ _ _ _ _ _ limit
        exact ⟨Or.inr limit, fun _ _ _ => rfl⟩
      have hFront' : ({ s' with released := s.released } : MemoryState).FrontierInvariant :=
        ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
      have hCap' : ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat s.heapCursor) value } : Store Unit).mem.pages ≤
          ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat s.heapCursor) value } : Store Unit).memoryCap n 0 := by
        simpa only [writeStringBytesWasm_pages, Wasm.Store.memoryCap] using hCapB1
      obtain ⟨_, hGLen, hGOther⟩ :=
        bumped_globals_frame b g (s.heapCursor + bytes)
          (writeStringBytesWasm b1.mem (UInt32.ofNat s.heapCursor) value)
      have hR' := alloc.keep rel sv' (by rw [hCur']; omega) (alloc.releasedAbove rel) hFront' hPage'
        hZero' hCap' rfl hGLen hGOther hReport'
      exact ⟨s', s.released, ⟨s.heapCursor, hFrontLt⟩, b1, hAllocIn, hFits, hEndInB1,
        hB1PagesGe, hSF.cursorAligned, frame, hRuns, hR'⟩

end FirTalos.Linking
