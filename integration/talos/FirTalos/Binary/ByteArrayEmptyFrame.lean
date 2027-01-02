module

public import Fir.Compiler.ByteArrayWriteHost
public import FirTalos.Binary.ContainerAlloc
public import FirTalos.Binary.LinkerLiteral
public import FirTalos.Binary.LinkerStringPosRaw

/-!
# Allocation frame and dispatch for `ByteArray.emptyWithCapacity`

Builds the `ObjectWriteSpec` for `allocateEmptyBytes cap` (`cap ≤ maxImmediatePayload`),
matching `ResidentByteArray.allocateFunction` byte-for-byte on both the 32-byte header
and the zeroed spare capacity + alignment tail `[32 .. align8 (32 + cap))`.

`byteArrayEmpty_allocBlock_dispatch` then handles exact-size recycled-block reuse,
fresh bump allocation, and marked OOM exhaustion uniformly over `Allocating`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ByteArrayEmptyFrame

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.Correctness FirTalos.Linking FirTalos.Resident.Reuse
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open FirTalos.Binary.LinkerStringPosRaw
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction oomFrontierMark)
open Fir.Wasm.Emit.ResidentContainerLayout (maxContainerBytes)

/-- Concrete Wasm memory image produced by `ResidentByteArray.allocateFunction 0 cap`
starting from the allocator's return memory `mem` at `addr`. -/
def writeEmptyByteArrayWasm (cap : Nat) (mem : Wasm.Mem) (addr : UInt32) : Wasm.Mem :=
  FirTalos.Binary.ContainerTail.zeroTailFill
    (writeHeader32Aux2 mem addr ObjectKind.byteArray.code
      ResidentByteArray.byteArrayMarker 0 (UInt32.ofNat cap)
      (UInt32.ofNat (align8 (headerBytes + cap))))
    addr (UInt32.ofNat headerBytes) (UInt32.ofNat (align8 (headerBytes + cap)))

theorem writeEmptyByteArrayWasm_eq_containerAllocationStore (cap : Nat)
    (b1 : Wasm.Store Unit) (addr : UInt32) :
    { b1 with mem := writeEmptyByteArrayWasm cap b1.mem addr } =
      containerAllocationStore b1 addr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker 0 (UInt32.ofNat cap)
        (UInt32.ofNat (align8 (headerBytes + cap))) (UInt32.ofNat headerBytes) :=
  rfl

@[simp] theorem writeEmptyByteArrayWasm_pages (cap : Nat) (mem : Wasm.Mem) (addr : UInt32) :
    (writeEmptyByteArrayWasm cap mem addr).pages = mem.pages := by
  simp [writeEmptyByteArrayWasm, FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill]

theorem writeEmptyByteArrayWasm_byte {cap : Nat} (mem : Wasm.Mem) (addr : UInt32) (x : Nat)
    (hSmall : align8 (headerBytes + cap) < UInt32.size) :
    (writeEmptyByteArrayWasm cap mem addr).bytes x =
      if addr.toNat + headerBytes ≤ x ∧ x < addr.toNat + align8 (headerBytes + cap) then 0
      else (writeHeader32Aux2 mem addr ObjectKind.byteArray.code
        ResidentByteArray.byteArrayMarker 0 (UInt32.ofNat cap)
        (UInt32.ofNat (align8 (headerBytes + cap)))).bytes x := by
  have hLeast : headerBytes ≤ align8 (headerBytes + cap) :=
    Nat.le_trans (Nat.le_add_right headerBytes cap) (align8_ge (headerBytes + cap))
  have hHB : (UInt32.ofNat headerBytes).toNat = headerBytes := by decide
  have hEnd : addr.toNat + headerBytes + (align8 (headerBytes + cap) - headerBytes) =
      addr.toNat + align8 (headerBytes + cap) := by omega
  simp only [writeEmptyByteArrayWasm, FirTalos.Binary.ContainerTail.zeroTailFill, Wasm.Mem.fill,
    hHB, UInt32.toNat_ofNat_of_lt' hSmall, hEnd]

theorem writeEmptyByteArrayWasm_outside {cap : Nat} (mem : Wasm.Mem) {addr : UInt32} {x : Nat}
    (hSmall : align8 (headerBytes + cap) < UInt32.size)
    (hBound : addr.toNat + align8 (headerBytes + cap) ≤ UInt32.size)
    (hOut : x < addr.toNat ∨ addr.toNat + align8 (headerBytes + cap) ≤ x) :
    (writeEmptyByteArrayWasm cap mem addr).bytes x = mem.bytes x := by
  have hLeast : headerBytes ≤ align8 (headerBytes + cap) :=
    Nat.le_trans (Nat.le_add_right headerBytes cap) (align8_ge (headerBytes + cap))
  rw [writeEmptyByteArrayWasm_byte mem addr x hSmall, ite_eq_right (by omega)]
  exact writeHeader32Aux2_outside mem (by omega) (by omega)

theorem writeEmptyByteArrayWasm_in_eq {cap : Nat} (m1 m2 : Wasm.Mem) {a1 a2 : UInt32} {off : Nat}
    (hSmall : align8 (headerBytes + cap) < UInt32.size)
    (h1 : a1.toNat + align8 (headerBytes + cap) ≤ UInt32.size)
    (h2 : a2.toNat + align8 (headerBytes + cap) ≤ UInt32.size)
    (hOff : off < align8 (headerBytes + cap)) :
    (writeEmptyByteArrayWasm cap m1 a1).bytes (a1.toNat + off) =
      (writeEmptyByteArrayWasm cap m2 a2).bytes (a2.toNat + off) := by
  have hLeast : headerBytes ≤ align8 (headerBytes + cap) :=
    Nat.le_trans (Nat.le_add_right headerBytes cap) (align8_ge (headerBytes + cap))
  rw [writeEmptyByteArrayWasm_byte m1 a1 _ hSmall, writeEmptyByteArrayWasm_byte m2 a2 _ hSmall]
  by_cases hHdr : off < headerBytes
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hEq : off = 4 * (off / 4) + off % 4 := by omega
    have hj : off / 4 < 8 := by change off < 32 at hHdr; omega
    have hr : off % 4 < 4 := by omega
    rw [hEq, ← Nat.add_assoc a1.toNat, ← Nat.add_assoc a2.toNat,
      writeHeader32Aux2_inside m1 (by omega) hj hr,
      writeHeader32Aux2_inside m2 (by omega) hj hr]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]

/-- `ObjectWriteSpec` for `allocateEmptyBytes cap` when `cap ≤ maxImmediatePayload`. -/
theorem emptyBytes_objectWriteSpec {cap : Nat} (hShort : cap ≤ maxImmediatePayload) :
    ObjectWriteSpec (align8 (headerBytes + cap)) (allocateEmptyBytes cap)
      (writeEmptyByteArrayWasm cap) := by
  set bytes := align8 (headerBytes + cap)
  have hExt : containerExtent cap = cap := containerExtent_eq hShort
  have hReserve : byteArrayReserveBytes cap = bytes := by
    simp [byteArrayReserveBytes, hExt, bytes]
  have hSmall : bytes < UInt32.size :=
    FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hShort
  have hLeast : headerBytes ≤ bytes :=
    Nat.le_trans (Nat.le_add_right headerBytes cap) (align8_ge (headerBytes + cap))
  have hAligned : bytes % 8 = 0 := by simp [bytes, align8]
  refine
    { least := hLeast
      aligned := hAligned
      small := hSmall
      pages := writeEmptyByteArrayWasm_pages cap
      outside := fun mem {_ _} hB hOut => writeEmptyByteArrayWasm_outside mem hSmall hB hOut
      in_eq := fun m1 m2 {_ _ _} h1 h2 hOff => writeEmptyByteArrayWasm_in_eq m1 m2 hSmall h1 h2 hOff
      alloc_ok := ?_
      cursor := ?_ }
  · intro s hValid hBase hFit
    have hPos : 0 < s.heapCursor := by unfold heapBase at hBase; omega
    have hBudget : s.AddressSpaceBudget bytes := ⟨hPos, by simpa [wordModulus] using hFit⟩
    obtain ⟨t, a, hObj⟩ := s.allocateObject_eq_ok_of_capacity .byteArray cap false
      ResidentContainerLayout.byteArrayMarker 0 (UInt32.ofNat cap) 0
      hValid.cursorAligned (hBudget.allocationCapacity (by rw [align8_align8]))
    have hOk : allocateEmptyBytes cap s = .ok (t, a) := by
      simp [allocateEmptyBytes, hExt, hObj, liftMemory]
    have hAddr : a.value = s.heapCursor := hValid.allocateObject_address hObj
    have hAEq : a = ⟨s.heapCursor, by
        have : UInt32.size = 4294967296 := rfl
        have : wordModulus = 4294967296 := rfl
        have : headerBytes = 32 := rfl
        omega⟩ := by
      cases a; simp only [Word32.mk.injEq]; exact hAddr
    rw [hAEq] at hOk hObj
    obtain ⟨raw, hAllocRaw, hHdrWr, hCurEq, _⟩ :=
      MemoryState.allocateObject_header _ _ _ _ _ _ _ _ _ _ hObj
    have hRelEq : t.released = s.released := by
      unfold MemoryState.allocateObject at hObj
      dsimp only at hObj
      cases hA1 : s.allocate (align8 (headerBytes + cap)) with
      | error _ => rw [hA1] at hObj; cases hObj
      | ok p1 =>
        rw [hA1] at hObj
        simp only [Bind.bind, Except.bind] at hObj
        cases hW1 : (Header.forAllocation .byteArray (align8 (headerBytes + cap)) false
            ResidentContainerLayout.byteArrayMarker 0 (UInt32.ofNat cap) 0).write p1.1.memory p1.2 with
        | error _ => rw [hW1] at hObj; cases hObj
        | ok m1 =>
          rw [hW1] at hObj; simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hObj
          obtain ⟨rfl, _⟩ := hObj
          unfold MemoryState.allocate at hA1
          dsimp only at hA1
          split at hA1
          · cases hA1
          · split at hA1
            · cases hA1
            · cases hW : Word32.ofNat? (align8 s.heapCursor) with
              | none => rw [hW] at hA1; cases hA1
              | some aw =>
                rw [hW] at hA1
                by_cases hCl : aw.classify = .heap
                · simp only [hCl, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hA1
                  rw [← hA1]
                · simp only [hCl, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hA1
                  cases hA1
    have hBump := MemoryState.allocate_spec s raw bytes ⟨s.heapCursor, _⟩ hAllocRaw
    have hAlignS : align8 s.heapCursor = s.heapCursor :=
      align8_eq_of_mod_eq_zero s.heapCursor (by simpa [target] using hValid.cursorAligned)
    have hAlignB : align8 bytes = bytes := align8_eq_of_mod_eq_zero bytes hAligned
    have hCurT : t.heapCursor = s.heapCursor + bytes := by
      rw [hCurEq, hBump.cursor, hAlignS, hAlignB]
    have hHdrFacts := writeUInt32s_facts hHdrWr
    have hMemSz : t.memory.size = (s.memory.growToFit (s.heapCursor + bytes)).size := by
      rw [hHdrFacts.1, hBump.memory, hAlignS, hAlignB]
    have hFrontT : t.FrontierInvariant := hValid.allocateObject hObj
    have hOutside : ∀ x, x < s.heapCursor ∨ s.heapCursor + bytes ≤ x →
        t.memory[x]? = (s.memory.growToFit (s.heapCursor + bytes))[x]? := by
      intro x hx
      have hOutHdr : x < s.heapCursor ∨ s.heapCursor + 4 *
          (Header.forAllocation .byteArray bytes false
            ResidentContainerLayout.byteArrayMarker 0 (UInt32.ofNat cap) 0).words.length ≤ x := by
        simp only [Header.words, Header.forAllocation, List.length_cons, List.length_nil]
        have : headerBytes = 32 := rfl
        omega
      rw [hHdrFacts.2.1 x hOutHdr, hBump.memory, hAlignS, hAlignB]
    refine ⟨t, hOk, hCurT, hRelEq, hMemSz, hFrontT, hOutside, ?_⟩
    intro mem hRelGrow
    have hPagesEq : (writeEmptyByteArrayWasm cap mem (UInt32.ofNat s.heapCursor)).pages = mem.pages :=
      writeEmptyByteArrayWasm_pages cap mem _
    have hSizeEq : t.memory.size =
        (writeEmptyByteArrayWasm cap mem (UInt32.ofNat s.heapCursor)).pages * wasmPageBytes := by
      rw [hPagesEq, ← hRelGrow.size_eq, hMemSz]
    have hBytesPos : 0 < bytes := by have : headerBytes = 32 := rfl; omega
    have hCurToNat : (UInt32.ofNat s.heapCursor).toNat = s.heapCursor :=
      UInt32.toNat_ofNat_of_lt' (by omega)
    refine ⟨hSizeEq, by rw [hMemSz]; exact hRelGrow.size_le, ?_⟩
    intro x hx
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem hx]
    by_cases hOut : x < s.heapCursor ∨ s.heapCursor + bytes ≤ x
    · rw [hOutside x hOut,
        writeEmptyByteArrayWasm_outside mem hSmall (by rw [hCurToNat]; exact hFit) (by rw [hCurToNat]; exact hOut)]
      have hxG : x < (s.memory.growToFit (s.heapCursor + bytes)).size := by rw [← hMemSz]; exact hx
      rw [Array.getElem?_eq_getElem hxG]
      exact congrArg some (hRelGrow.byte_eq x hxG)
    · have hIn : s.heapCursor ≤ x ∧ x < s.heapCursor + bytes := by omega
      set off := x - s.heapCursor
      have hX : x = s.heapCursor + off := by omega
      rw [hX]
      rw [writeEmptyByteArrayWasm_byte mem _ _ hSmall]
      by_cases hHdr : off < headerBytes
      · rw [ite_eq_right (by rw [hCurToNat]; omega)]
        have hEq : off = 4 * (off / 4) + off % 4 := by omega
        have hj : off / 4 < 8 := by change off < 32 at hHdr; omega
        have hr : off % 4 < 4 := by omega
        have hH := hHdrFacts.2.2 (off / 4) (by simp [Header.words, Header.forAllocation]; exact hj) (off % 4) hr
        have hW := writeHeader32Aux2_inside mem (addr := UInt32.ofNat s.heapCursor)
          (kindCode := ObjectKind.byteArray.code) (aux0 := ResidentByteArray.byteArrayMarker)
          (aux1 := 0) (aux2 := UInt32.ofNat cap) (allocBytes := UInt32.ofNat bytes)
          (by rw [hCurToNat]; omega) hj hr
        rw [hCurToNat] at hW
        rw [hEq, ← Nat.add_assoc, hH, hW]
        have hMarker : ResidentContainerLayout.byteArrayMarker = ResidentByteArray.byteArrayMarker := rfl
        have hHdrWords : (Header.forAllocation .byteArray bytes false
            ResidentContainerLayout.byteArrayMarker 0 (UInt32.ofNat cap) 0).words =
            [ObjectKind.byteArray.code, liveFlag, 1, UInt32.ofNat bytes,
              ResidentByteArray.byteArrayMarker, 0, UInt32.ofNat cap, 0] := by
          simp [Header.words, Header.forAllocation, Header.flags, hMarker, liveFlag]
        have hElemEq : ∀ (l1 l2 : List UInt32) (hEq' : l1 = l2) (k : Nat)
            (hk1 : k < l1.length) (hk2 : k < l2.length), l1[k]'hk1 = l2[k]'hk2 :=
          fun _ _ h _ _ _ => by subst h; rfl
        exact (congrArg some (congrArg (fun v => LinearMemory.byte32 v (8 * (off % 4)))
          (hElemEq _ _ hHdrWords (off / 4) _ _))).symm
      · rw [ite_eq_left (by rw [hCurToNat]; omega)]
        have hOutHdr : s.heapCursor + off < s.heapCursor ∨ s.heapCursor + 4 *
            (Header.forAllocation .byteArray bytes false
              ResidentContainerLayout.byteArrayMarker 0 (UInt32.ofNat cap) 0).words.length ≤
            s.heapCursor + off := by
          simp only [Header.words, Header.forAllocation, List.length_cons, List.length_nil]
          have : headerBytes = 32 := rfl
          omega
        rw [hHdrFacts.2.1 _ hOutHdr, hBump.memory, hAlignS, hAlignB]
        have hLtGrow : s.heapCursor + off < (s.memory.growToFit (s.heapCursor + bytes)).size := by
          rw [← hMemSz, ← hX]; exact hx
        by_cases hOld : s.heapCursor + off < s.memory.size
        · have hZeroOld := hValid.unusedZero (s.heapCursor + off) (by omega) hOld
          unfold LinearMemory.growToFit
          split
          · exact hZeroOld.symm
          · rw [Array.getElem?_append_left hOld]; exact hZeroOld.symm
        · unfold LinearMemory.growToFit at hLtGrow ⊢
          split at hLtGrow
          · omega
          · split
            · omega
            · rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate]
              simp only [Array.size_append, Array.size_replicate] at hLtGrow
              simp [show s.heapCursor + off - s.memory.size <
                (s.heapCursor + bytes - s.memory.size + wasmPageBytes - 1) /
                  wasmPageBytes * wasmPageBytes by omega]
  · intro s hValid s' addr hOk
    unfold allocateEmptyBytes at hOk
    cases hObj : s.allocateObject .byteArray (containerExtent cap) false
        ResidentContainerLayout.byteArrayMarker 0 (UInt32.ofNat cap) 0 with
    | error _ => rw [hObj] at hOk; cases hOk
    | ok pair =>
      rw [hObj] at hOk
      simp only [liftMemory, Except.ok.injEq] at hOk
      obtain ⟨rfl, rfl⟩ := hOk
      have hExtS := MemoryState.allocateObject_extent hObj
      have hAddr := hValid.allocateObject_address hObj
      rw [hExtS, hAddr, hExt]

/-- Dispatch `allocateIn (allocateEmptyBytes cap)` over `Allocating`: handles
exact-size recycled-block reuse, fresh bump allocation, and marked OOM exhaustion. -/
theorem byteArrayEmpty_allocBlock_dispatch {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {cap : Nat}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (closed : n.imports = [])
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocFound : n.funcs[allocFnIdx]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hShort : cap ≤ maxImmediatePayload) :
    let s := a.host.runtime.heap
    let bytes := align8 (headerBytes + cap)
    (∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b1 : Store Unit),
      allocateIn (allocateEmptyBytes cap) s.released s = .ok (s', rest, addr) ∧
      addr.value + bytes < UInt32.size ∧
      addr.value + bytes ≤ b1.mem.pages * wasmPageBytes ∧
      0 < b1.mem.pages ∧
      addr.value % target.heapAlignment = 0 ∧
      Wasm.TerminatesWith {} n allocFnIdx b [.i32 (UInt32.ofNat bytes)]
        (fun st' vs => st' = b1 ∧ vs = [.i32 (UInt32.ofNat addr.value)]) ∧
      R (setHeap (clearFailure a) s' rest)
        { b1 with mem := writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat addr.value) }) ∨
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
  set bytes := align8 (headerBytes + cap)
  have hLeast : headerBytes ≤ bytes :=
    Nat.le_trans (Nat.le_add_right headerBytes cap) (align8_ge (headerBytes + cap))
  have hAligned : bytes % 8 = 0 := by simp [bytes, align8]
  have sv := alloc.store rel
  have hStartLe := alloc.startLe rel
  have hBase : heapBase ≤ s.heapCursor := Nat.le_trans alloc.startBase hStartLe
  have hSF := alloc.frontier rel
  have hAllocSmall := FirTalos.Binary.ContainerAlloc.containerAllocation_lt_u32 hShort
  have hSpec := emptyBytes_objectWriteSpec hShort
  have allocNotImport : n.imports[allocFnIdx]? = none := by rw [closed]; rfl
  have allocFound' : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc := by
    rw [closed]; simpa using allocFound
  cases hTake : ReleasedBlockIndex.takeExact s.released bytes with
  | some pair =>
    obtain ⟨blk, rest⟩ := pair
    left
    obtain ⟨place, linkVal, hPlace, hBlkBytes, _, hLimBlk, _, _, hLists1, hRuns⟩ :=
      allocBlock_storeView_reuse sv hBase allocAdapted allocNotImport allocFound' hTake
    obtain ⟨s', hAllocIn, sv', hSF', hPage', hCur', hRestAbove, hZero', hReport'⟩ :=
      storeView_alloc_reuse hSpec sv alloc.startBase (alloc.releasedAbove rel) hSF
        (alloc.pageAlign rel) (alloc.zeroTail rel) hTake hPlace hLists1
    obtain ⟨before, after, hRelEq, _, _, _⟩ := takeExact_split hTake
    have hBlkMem : blk ∈ s.released := by rw [hRelEq]; simp
    have hFitsCur : s.heapCursor < UInt32.size := sv.lists.fits
    obtain ⟨t, hRelT, hMirT⟩ := sv.memory
    have hCurInB : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelT.size_eq, ← hMirT.cursor]; exact hMirT.frontier.cursorInBounds
    let b1 : Store Unit := { b with mem := b.mem.write32 place linkVal }
    have hB1Pages : b1.mem.pages = b.mem.pages := rfl
    have hPosPages : 0 < b1.mem.pages := by
      have hHB : 0 < heapBase := by decide
      have hW : 0 < wasmPageBytes := by decide
      rw [hB1Pages]
      by_contra hLe
      have hZ : b.mem.pages = 0 := by omega
      rw [hZ, Nat.zero_mul] at hCurInB; omega
    have hFront' : ({ s' with released := rest } : MemoryState).FrontierInvariant :=
      ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
    have hCap' : ({ b1 with mem := writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat blk.address.value) } :
        Store Unit).mem.pages ≤
        ({ b1 with mem := writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat blk.address.value) } :
        Store Unit).memoryCap n 0 := by
      simpa only [writeEmptyByteArrayWasm_pages, hB1Pages, Wasm.Store.memoryCap] using alloc.cap rel
    have hR' := alloc.keep rel sv' (by rw [hCur']; exact hStartLe) hRestAbove hFront' hPage'
      hZero' hCap' rfl rfl (fun _ _ => rfl) hReport'
    have hLimBlkS : blk.address.value + bytes ≤ s.heapCursor := hLimBlk
    exact ⟨s', rest, blk.address, b1, hAllocIn, by omega, by rw [hB1Pages]; omega, hPosPages,
      (sv.lists.dead blk hBlkMem).aligned, hRuns, hR'⟩
  | none =>
    by_cases hOom : UInt32.size ≤ s.heapCursor + bytes ∨
        (b.mem.pages < pagesFor (s.heapCursor + bytes) ∧
          b.memoryCap n 0 < pagesFor (s.heapCursor + bytes))
    · right
      have hTrap := allocBlock_storeView_oom sv hBase allocAdapted allocNotImport allocFound'
        memory32 hTake hLeast hAligned hAllocSmall hOom
      have ⟨hFull, hView⟩ := alloc.oom rel
      exact ⟨hTake, hOom, hTrap, hFull, hView⟩
    · left
      have hFits : s.heapCursor + bytes < UInt32.size := by omega
      have hRoom : pagesFor (s.heapCursor + bytes) ≤ b.memoryCap n 0 := by
        have hCapOld := alloc.cap rel; omega
      obtain ⟨_, _, hCapB1, hRuns⟩ :=
        allocBlock_storeView_bump sv hBase (alloc.cap rel) allocAdapted allocNotImport allocFound'
          memory32 hTake hLeast hAligned hFits hRoom
      obtain ⟨s', hFrontLt, hAllocIn, sv', hSF', hPage', hCur', hZero', hReport'⟩ :=
        storeView_alloc_bump hSpec sv alloc.startBase hStartLe hSF (alloc.pageAlign rel)
          (alloc.zeroTail rel) hTake hFits
      let b1 := bumped b g (s.heapCursor + bytes)
      have hPagesForGe : pagesFor (s.heapCursor + bytes) ≤ b1.mem.pages := by
        simp only [b1, bumped, setFrontierStore]; exact Nat.le_max_right ..
      have hEndInB1 : s.heapCursor + bytes ≤ b1.mem.pages * wasmPageBytes := by
        have hP : s.heapCursor + bytes ≤ pagesFor (s.heapCursor + bytes) * wasmPageBytes := by
          unfold pagesFor wasmPageBytes; omega
        exact Nat.le_trans hP (Nat.mul_le_mul_right _ hPagesForGe)
      have hPosPages : 0 < b1.mem.pages := by
        have hHB : 0 < heapBase := by decide
        have hW : 0 < wasmPageBytes := by decide
        by_contra hLe
        have hZ : b1.mem.pages = 0 := by omega
        rw [hZ, Nat.zero_mul] at hEndInB1; omega
      have hFront' : ({ s' with released := s.released } : MemoryState).FrontierInvariant :=
        ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
      have hCap' : ({ b1 with mem := writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat s.heapCursor) } :
          Store Unit).mem.pages ≤
          ({ b1 with mem := writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat s.heapCursor) } :
          Store Unit).memoryCap n 0 := by
        simpa only [writeEmptyByteArrayWasm_pages, Wasm.Store.memoryCap] using hCapB1
      obtain ⟨_, hGLen, hGOther⟩ :=
        bumped_globals_frame b g (s.heapCursor + bytes)
          (writeEmptyByteArrayWasm cap b1.mem (UInt32.ofNat s.heapCursor))
      have hR' := alloc.keep rel sv' (by rw [hCur']; omega) (alloc.releasedAbove rel) hFront' hPage'
        hZero' hCap' rfl hGLen hGOther hReport'
      exact ⟨s', s.released, ⟨s.heapCursor, hFrontLt⟩, b1, hAllocIn, hFits, hEndInB1, hPosPages,
        hSF.cursorAligned, hRuns, hR'⟩

end FirTalos.Binary.ByteArrayEmptyFrame
