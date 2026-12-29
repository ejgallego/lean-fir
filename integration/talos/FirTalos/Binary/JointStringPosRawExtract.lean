import Batteries.Tactic.OpenPrivate
import FirTalos.Binary.JointStringPosRawAlloc

/-!
# Unconditional Allocating `String.Pos.Raw.extract` Entry for the Joint Table (`tableHostIn`)

Completes **5/5 `String.Pos.Raw.*`** primitives (`get`, `isValid`, `next`, `prev`, `extract`)
as unconditional `HelperEntry tablePrimitives tableHostIn` entries with **zero** argument
conditions in `covers`!

- **Reuse-clean alignment padding:** Following the `zeroTailWord8` fix in
  `ResidentString.extractFunction`, `extract_mem_eq_writeStringBytesWasm` proves that the
  emitted Wasm memory after `writeHeader32Aux2` + `zeroTailWord8` + `copyMemBytes` is
  propositionally equal (`Wasm.Mem.ext`) to `LinkerLiteral.writeStringBytesWasm` on **both**
  empty (`out.utf8ByteSize = 0`) and non-empty slices, and on **both** reused dirty free-list
  blocks and freshly bumped allocations.
- **Full `tableHostIn` refinement (`extractOperates`):** Covers ALL canonical `Nat` bounds
  (`bp`, `ep` immediate, 1-limb, or arbitrary multi-limb `≥ 2^64`), free-list reuse
  (`storeView_alloc_reuse`), bump allocation (`storeView_alloc_bump`), and marked OOM traps
  (`setFrontierStore b g oomFrontierMark`) in both observing and bounded `Mode` runs.
- **Joint Table Team Rule:** Exports `extractEntry` and `withAllStringPosRaw`
  (`withStringPosRawRead ∪ extractEntry`, all 5 `String.Pos.Raw.*` ops) as
  `HelperEntry tablePrimitives tableHostIn`, without adding any standalone per-family
  `MeetsContract` theorem.
-/

set_option autoImplicit false

namespace FirTalos.Linking.Joint.StringPosRawExtract

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace FirTalos.Correctness
open FirTalos.Binary FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode
open FirTalos.Binary.CompiledTransport FirTalos.Binary.HelperStays FirTalos.Binary.ExternalSlots
open FirTalos.Binary.ExternalWords FirTalos.Binary.ExternalOracleBridge
open FirTalos.Binary.NonAllocatingCoreContract FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.StringPosRawContract
open FirTalos.Binary.LinkerNatArith (NaturalRep CanonicalNaturalHeap)
open FirTalos.Binary.LinkerNatAddSubAlloc (liveNaturalBlock_of_specValueRel)
open FirTalos.Resident.Reuse FirTalos.Linking FirTalos.Linking.Headroom FirTalos.Linking.Joint
open FirTalos.Linking.Joint.StringPosRaw
open FirTalos.Linking.Joint.StringPosRawAlloc
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)
open Fir.Wasm.Emit.ResidentAllocator (allocateFunction oomFrontierMark)
open Fir.Wasm.Emit.BinaryNames (prepare)

open private externalTypes_signature_params_list from FirTalos.HostedGeneralExternalCall
open private content_of_admits_string content_of_admits_nat allLent_of_borrow callee_mem_of_valid
  from FirTalos.Binary.JointStringPosRaw
open private array_to_three declTargets_eq_of_beq checkInstructions_of_stub
  optSig_eq_of_beq posRawAllocStubMod
  from FirTalos.Binary.JointStringPosRawAlloc
open private tw_mono decoded_helper_of_kept kept_has_member callSignature?_of_closed_same
  from FirTalos.Binary.StringPosRawContract
open private decodePhysicalLanes_error_not_runtime from FirTalos.Binary.LinkerStringRead
open private alloc_post_rel typed_answerIn_observe_none from FirTalos.Binary.JointFixedWidthNat
open private extractAliasFunction from Fir.Wasm.Emit.ResidentString

/-! ## Section 1: Exact byte-level memory equivalence with `LinkerLiteral.writeStringBytesWasm` -/

private theorem writeBytesWasm_inside (mem : Wasm.Mem) {addr : UInt32} {startIdx : Nat}
    {bytes : List UInt8} {i : Nat}
    (hFit : addr.toNat + headerBytes + startIdx + bytes.length ≤ UInt32.size)
    (hi : i < bytes.length) :
    (writeBytesWasm mem addr startIdx bytes).bytes (addr.toNat + headerBytes + startIdx + i) =
      bytes[i] := by
  induction bytes generalizing mem startIdx i with
  | nil => cases hi
  | cons b rest ih =>
    rw [writeBytesWasm]
    have hPos : (addr + UInt32.ofNat (headerBytes + startIdx)).toNat =
        addr.toNat + headerBytes + startIdx := by
      have hU32 : UInt32.size = 4294967296 := rfl
      rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by simp only [List.length_cons] at hFit; omega),
        Nat.mod_eq_of_lt (by simp only [List.length_cons] at hFit; omega)]
      omega
    cases i with
    | zero =>
      rw [writeBytesWasm_outside _ (by simp only [List.length_cons] at hFit; omega)
        (Or.inl (by omega))]
      simp only [Wasm.Mem.write8, Nat.add_zero, List.getElem_cons_zero]
      rw [hPos]; simp
    | succ j =>
      have hStep := ih (mem.write8 (addr + UInt32.ofNat (headerBytes + startIdx)) b)
        (startIdx := startIdx + 1) (i := j)
        (by simp only [List.length_cons] at hFit; omega)
        (by simp only [List.length_cons] at hi; omega)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hStep

/-- Exact propositional equality between `ResidentString.extractFunction`'s output memory
(`writeHeader32Aux2` + `zeroTailWord8` + `copyMemBytes`) and `LinkerLiteral.writeStringBytesWasm`,
holding for **every** initial `Wasm.Mem` `b0` (whether a dirty reused free-list block or a
zeroed bump-allocated region) and **every** empty or non-empty extracted slice! -/
theorem extract_mem_eq_writeStringBytesWasm {b0 : Wasm.Mem} {addr ws : Word32}
    {s : String} {bp ep : Nat}
    (hFit : addr.value + align8 (headerBytes + (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize) < UInt32.size)
    (hSrcBytes : ∀ i (hi : i < (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize),
      b0.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i) =
        (stringUtf8Bytes (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩))[i]'(by
          rw [stringUtf8Bytes_length]; exact hi))
    (hSrcDisjHdr : (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize > 0 →
      addr.value + headerBytes ≤ (UInt32.ofNat ws.value).toNat + headerBytes + bp ∨
      (UInt32.ofNat ws.value).toNat + headerBytes + bp +
        (String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩).utf8ByteSize ≤ addr.value) :
    let out := String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩
    let bytes := align8 (headerBytes + out.utf8ByteSize)
    let mHdr := writeHeader32Aux2 b0 (UInt32.ofNat addr.value) ObjectKind.string.code
      stringUtf8Marker (UInt32.ofNat out.utf8ByteSize) 0 (UInt32.ofNat bytes)
    (if out.utf8ByteSize = 0 then mHdr
     else copyMemBytes (zeroTailWord8 mHdr (UInt32.ofNat addr.value) out.utf8ByteSize)
       (UInt32.ofNat headerBytes + UInt32.ofNat addr.value)
       (fun i => mHdr.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
       out.utf8ByteSize) =
      writeStringBytesWasm b0 (UInt32.ofNat addr.value) out := by
  dsimp only
  set out := String.Pos.Raw.extract s ⟨bp⟩ ⟨ep⟩
  set bytes := align8 (headerBytes + out.utf8ByteSize)
  set addr32 := UInt32.ofNat addr.value
  set mHdr := writeHeader32Aux2 b0 addr32 ObjectKind.string.code
    stringUtf8Marker (UInt32.ofNat out.utf8ByteSize) 0 (UInt32.ofNat bytes)
  have hB : headerBytes = 32 := rfl
  have hU32 : UInt32.size = 4294967296 := rfl
  have hLenEq : (stringUtf8Bytes out).length = out.utf8ByteSize := stringUtf8Bytes_length out
  have hAddrNat : addr32.toNat = addr.value :=
    UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addr.isLt)
  have hAlGe : headerBytes + out.utf8ByteSize ≤ bytes := by unfold bytes align8; omega
  have hDstToNat : (UInt32.ofNat headerBytes + addr32).toNat = addr.value + headerBytes := by
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by decide : headerBytes < UInt32.size),
      hAddrNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hAddrPlusHdr : (addr32 + UInt32.ofNat headerBytes).toNat = addr.value + headerBytes := by
    rw [UInt32.add_comm]; exact hDstToNat
  have hZeroFit : addr32.toNat + bytes ≤ UInt32.size := by rw [hAddrNat]; omega
  have hHdrFit : addr32.toNat + headerBytes ≤ UInt32.size := by rw [hAddrNat]; omega
  have hPayFit : (addr32 + UInt32.ofNat headerBytes).toNat + (stringUtf8Bytes out).length ≤ UInt32.size := by
    rw [hAddrPlusHdr, hLenEq]; omega
  have hWriteHdrSame : ∀ x, addr.value ≤ x → x < addr.value + headerBytes →
      (writeHeader32 (zeroMemWords b0 addr32 (bytes / 4)) addr32
        ObjectKind.string.code stringUtf8Marker (UInt32.ofNat out.utf8ByteSize) (UInt32.ofNat bytes)).bytes x =
      mHdr.bytes x := by
    intro x hGe hLt
    have hOff : x - addr.value < headerBytes := by omega
    have hJ : (x - addr.value) / 4 < 8 := by omega
    have hR : (x - addr.value) % 4 < 4 := by omega
    have hXEq : x = addr32.toNat + 4 * ((x - addr.value) / 4) + (x - addr.value) % 4 := by
      rw [hAddrNat]; omega
    rw [hXEq]
    have hL := writeHeader32Aux2_inside (zeroMemWords b0 addr32 (bytes / 4))
      (kindCode := ObjectKind.string.code) (aux0 := stringUtf8Marker)
      (aux1 := UInt32.ofNat out.utf8ByteSize) (aux2 := 0) (allocBytes := UInt32.ofNat bytes)
      hHdrFit hJ hR
    have hR' := writeHeader32Aux2_inside b0
      (kindCode := ObjectKind.string.code) (aux0 := stringUtf8Marker)
      (aux1 := UInt32.ofNat out.utf8ByteSize) (aux2 := 0) (allocBytes := UInt32.ofNat bytes)
      hHdrFit hJ hR
    change (writeHeader32Aux2 (zeroMemWords b0 addr32 (bytes / 4)) addr32
      ObjectKind.string.code stringUtf8Marker (UInt32.ofNat out.utf8ByteSize) 0 (UInt32.ofNat bytes)).bytes _ = _
    rw [hL, hR']
  have hBytesDiv4 : 4 * (align8 (headerBytes + out.utf8ByteSize) / 4) = bytes := by
    unfold bytes align8; omega
  have hMemExt : ∀ (m1 m2 : Wasm.Mem), m1.pages = m2.pages →
      (∀ x, m1.bytes x = m2.bytes x) → m1 = m2 := by
    rintro ⟨p1, bs1⟩ ⟨p2, bs2⟩ hp hb
    cases hp; congr 1; funext x; exact hb x
  by_cases hZero : out.utf8ByteSize = 0
  · simp only [hZero, ↓reduceIte]
    have hBytes32 : bytes = headerBytes := by
      simp only [bytes, hZero, Nat.add_zero, headerBytes, align8]
    refine hMemExt _ _ (by simp only [mHdr, writeHeader32Aux2_pages, writeStringBytesWasm_pages]) fun x => ?_
    unfold writeStringBytesWasm
    dsimp only
    rw [hLenEq]
    by_cases hIn : addr.value ≤ x ∧ x < addr.value + headerBytes
    · rw [writeBytesWasm_outside _ (by rw [hAddrNat, hLenEq]; omega)
            (Or.inl (by rw [hAddrNat]; omega))]
      have hEq := hWriteHdrSame x hIn.1 hIn.2
      have hAl32 : align8 (headerBytes + 0) = headerBytes := rfl
      simpa only [hZero, hBytes32, mHdr, bytes, hAl32] using hEq.symm
    · rw [writeHeader32Aux2_outside b0 hHdrFit (by rw [hAddrNat]; omega)]
      rw [writeBytesWasm_outside _ (by rw [hAddrNat, hLenEq]; omega)
            (by rw [hAddrNat, hLenEq, hZero]; omega),
          writeHeader32_outside _ hHdrFit (by rw [hAddrNat]; omega),
          zeroMemWords_outside _ (by rw [hAddrNat, hBytesDiv4]; omega)
            (by rw [hAddrNat, hBytesDiv4, hBytes32]; omega)]
  · simp only [hZero, ↓reduceIte]
    have hPos : 0 < out.utf8ByteSize := Nat.pos_of_ne_zero hZero
    have hAlGe40 : 40 ≤ bytes := by unfold bytes align8; omega
    refine hMemExt _ _ (by
      simp only [copyMemBytes_pages, zeroTailWord8_pages, mHdr, writeHeader32Aux2_pages,
        writeStringBytesWasm_pages]) fun x => ?_
    unfold writeStringBytesWasm
    dsimp only
    rw [hLenEq]
    by_cases hOutBlk : x < addr.value ∨ addr.value + bytes ≤ x
    · rw [copyMemBytes_outside _ (by rw [hDstToNat]; omega) (by rw [hDstToNat]; omega),
          zeroTailWord8_outside hPos (by rw [hAddrNat]; exact hFit) (by rw [hAddrNat]; omega),
          writeHeader32Aux2_outside b0 hHdrFit (by rw [hAddrNat]; omega),
          writeBytesWasm_outside _ (by rw [hAddrNat, hLenEq]; omega)
            (by rw [hAddrNat, hLenEq]; omega),
          writeHeader32_outside _ hHdrFit (by rw [hAddrNat]; omega),
          zeroMemWords_outside _ (by rw [hAddrNat, hBytesDiv4]; omega)
            (by rw [hAddrNat, hBytesDiv4]; omega)]
    · by_cases hInHdr : x < addr.value + headerBytes
      · rw [copyMemBytes_outside _ (by rw [hDstToNat]; omega) (Or.inl (by rw [hDstToNat]; omega)),
            zeroTailWord8_outside hPos (by rw [hAddrNat]; exact hFit) (Or.inl (by rw [hAddrNat]; omega)),
            writeBytesWasm_outside _ (by rw [hAddrNat, hLenEq]; omega)
              (Or.inl (by rw [hAddrNat]; omega))]
        exact (hWriteHdrSame x (by omega) hInHdr).symm
      · by_cases hInPay : x < addr.value + headerBytes + out.utf8ByteSize
        · have hI : x - (addr.value + headerBytes) < out.utf8ByteSize := by omega
          have hXDst : x = (UInt32.ofNat headerBytes + addr32).toNat + (x - (addr.value + headerBytes)) := by
            rw [hDstToNat]; omega
          rw [hXDst, copyMemBytes_inside _ (by rw [hDstToNat]; omega) hI]
          rw [show (UInt32.ofNat headerBytes + addr32).toNat + (x - (addr.value + headerBytes)) =
              addr32.toNat + headerBytes + 0 + (x - (addr.value + headerBytes)) by
            rw [hDstToNat, hAddrNat]; omega]
          rw [writeBytesWasm_inside _ (by rw [hAddrNat, hLenEq]; omega) (by rw [hLenEq]; exact hI)]
          have hDisjH := hSrcDisjHdr hPos
          rw [writeHeader32Aux2_outside b0 hHdrFit (by rw [hAddrNat]; omega)]
          exact hSrcBytes (x - (addr.value + headerBytes)) hI
        · -- Trailing alignment-padding byte in `[addr + headerBytes + out.utf8ByteSize .. addr + bytes)`:
          -- both sides equal `0`!
          have hPadGe : addr32.toNat + bytes - 8 ≤ x := by
            rw [hAddrNat]; unfold bytes align8; omega
          have hPadLt : x < addr32.toNat + bytes := by rw [hAddrNat]; omega
          rw [copyMemBytes_outside _ (by rw [hDstToNat]; omega) (Or.inr (by rw [hDstToNat]; omega)),
              zeroTailWord8_inside hPos (by rw [hAddrNat]; exact hFit) hPadGe hPadLt,
              writeBytesWasm_outside _ (by rw [hAddrNat, hLenEq]; omega)
                (Or.inr (by rw [hAddrNat, hLenEq]; omega)),
              writeHeader32_outside _ hHdrFit (Or.inr (by rw [hAddrNat]; omega)),
              zeroMemWords_inside _ (by rw [hAddrNat, hBytesDiv4]; omega)
                (by rw [hAddrNat]; omega) (by rw [hAddrNat, hBytesDiv4]; omega)]

/-! ## Section 2: Allocation dispatch for `allocateString` with live-source disjointness -/

/-- Reuse / bump / OOM allocation dispatch for `allocateString · value` over any
`Allocating` store relation, additionally preserving every byte of any live object `ws`
in `a.host.runtime.heap` and proving block disjointness (`Apart`) between the allocated
block and `ws`. -/
private theorem extract_allocBlock_dispatch {V : Type} {sm : Fir.Wasm.Module} {n : Wasm.Module}
    {R : Store Host → Store Unit → Prop} {view : Store Unit → V}
    {full : Store Unit → Prop} {ends : Store Host → Prop}
    {start g allocFnIdx : Nat} {gAlloc : Wasm.Function}
    {a : Store Host} {b : Store Unit} {value : String}
    {hSpec : Spec.Heap .bits32} {am : AddrMap} {lS : Spec.Location}
    {cS : Spec.HeapCell .bits32} {ws : Word32} {hdrS : Header}
    (alloc : Allocating n R view full ends start g)
    (rel : R a b)
    (allocAdapted : FirTalos.function sm (allocateFunction g) = .ok gAlloc)
    (allocNotImport : n.imports[allocFnIdx]? = none)
    (allocFound : n.funcs[allocFnIdx - n.imports.length]? = some gAlloc)
    (memory32 : n.memIs64 = false)
    (hBlocks : SpecHeap.Blocks a.host.runtime.heap.released hSpec a.host.runtime.heap am)
    (hCellS : hSpec[lS]? = some cS)
    (hLvS : cS.live = true)
    (hMapS : am lS = some ws)
    (hReadS : a.host.runtime.heap.readLiveHeader ws = .ok hdrS)
    (hWsEndLeCur : ws.value + hdrS.allocationBytes.toNat ≤ a.host.runtime.heap.heapCursor)
    (hShort : (stringUtf8Bytes value).length ≤ maxImmediatePayload)
    (hAllocSmall : align8 (headerBytes + (stringUtf8Bytes value).length) < UInt32.size) :
    let s := a.host.runtime.heap
    let bytes := align8 (headerBytes + (stringUtf8Bytes value).length)
    (∃ (s' : MemoryState) (rest : ReleasedBlockIndex) (addr : Word32) (b1 : Store Unit),
      allocateIn (allocateString · value) s.released s = .ok (s', rest, addr) ∧
      addr.value + bytes < UInt32.size ∧
      addr.value + bytes ≤ b1.mem.pages * wasmPageBytes ∧
      b.mem.pages ≤ b1.mem.pages ∧
      SpecHeap.Apart ⟨addr, bytes⟩ ⟨ws, hdrS.allocationBytes.toNat⟩ ∧
      (∀ x, ws.value ≤ x → x < ws.value + hdrS.allocationBytes.toNat → b1.mem.bytes x = b.mem.bytes x) ∧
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
  have hSpecStr := stringLiteral_objectWriteSpec hShort hAllocSmall
  have hWsGeStart : start ≤ ws.value := by
    obtain ⟨t, _, hMir⟩ := sv.memory
    exact hMir.above hReadS
  have hWsGeBase : heapBase ≤ ws.value := Nat.le_trans alloc.startBase hWsGeStart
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
    have hApartBlk : SpecHeap.Apart ⟨blk.address, bytes⟩ ⟨ws, hdrS.allocationBytes.toNat⟩ := by
      have hA := hBlocks.live blk hBlkMem lS cS ws hdrS hCellS hLvS hMapS hReadS
      rwa [← hBlkBytes]
    have hFitsCur : s.heapCursor < UInt32.size := sv.lists.fits
    have hLimBlkS : blk.address.value + bytes ≤ s.heapCursor := hLimBlk
    obtain ⟨t, hRelT, hMirT⟩ := sv.memory
    have hCurInB : s.heapCursor ≤ b.mem.pages * wasmPageBytes := by
      rw [← hRelT.size_eq, ← hMirT.cursor]; exact hMirT.frontier.cursorInBounds
    let b1 : Store Unit := { b with mem := b.mem.write32 place linkVal }
    have hB1Pages : b1.mem.pages = b.mem.pages := rfl
    have hPreserveWs : ∀ x, ws.value ≤ x → x < ws.value + hdrS.allocationBytes.toNat →
        b1.mem.bytes x = b.mem.bytes x := by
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
        have hLinkToNat : (linkAt y).toNat = y.address.value + headerBytes := by
          unfold linkAt
          exact UInt32.toNat_ofNat_of_lt' (by
            have : headerBytes = 32 := rfl
            have : y.address.value + y.bytes ≤ s.heapCursor := hDeadY.limit
            have : leastReusable = 36 := rfl
            omega)
        rw [hLinkToNat]
        have hB : headerBytes = 32 := rfl
        have hLR : leastReusable = 36 := rfl
        rcases hApartY with h1 | h2 <;> omega
    have hFront' : ({ s' with released := rest } : MemoryState).FrontierInvariant :=
      ⟨hSF'.cursorAligned, hSF'.cursorInBounds, hSF'.unusedZero⟩
    have hCap' : ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).mem.pages ≤
        ({ b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat blk.address.value) value } : Store Unit).memoryCap n 0 := by
      simpa only [writeStringBytesWasm_pages, hB1Pages, Wasm.Store.memoryCap] using alloc.cap rel
    have hR' := alloc.keep rel sv' (by rw [hCur']; exact hStartLe) hRestAbove hFront' hPage'
      hZero' hCap' rfl rfl (fun _ _ => rfl) hReport'
    exact ⟨s', rest, blk.address, b1, hAllocIn, by omega, by rw [hB1Pages]; omega,
      Nat.le_of_eq hB1Pages.symm, hApartBlk, hPreserveWs, hRuns, hR'⟩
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
      have hApartBump : SpecHeap.Apart ⟨⟨s.heapCursor, hFrontLt⟩, bytes⟩ ⟨ws, hdrS.allocationBytes.toNat⟩ :=
        Or.inr hWsEndLeCur
      have hPreserveWs : ∀ x, ws.value ≤ x → x < ws.value + hdrS.allocationBytes.toNat →
          b1.mem.bytes x = b.mem.bytes x := fun _ _ _ => rfl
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
        hB1PagesGe, hApartBump, hPreserveWs, hRuns, hR'⟩

/-! ## Section 3: Decoding all helpers for `String.Pos.Raw.extract` -/

/-- Decode all helpers required by `ResidentString.rawExtractFunction` / `extractFunction`
from `Kept art.linked.functions (posRawAllocGroup ``String.Pos.Raw.extract)` and
`site.frontier.allocator`. -/
private theorem decode_extract_suite {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {g : Nat}
    (d : Decoded art.linked art.bytes rows decoded)
    (hStart : Linker.HeapStart art.linked g)
    (hKept : Kept art.linked.functions (posRawAllocGroup ``String.Pos.Raw.extract))
    (hHead : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawExtractFunction.name) :
    ∃ (_ : BigPosCallees art.linked (translated art.linked rows))
      (allocIdx oomIdx valStrIdx expIdx lenIdx bndIdx capIdx strAllocIdx copyIdx extIdx rawExtIdx : Nat)
      (gAlloc gValStr gExp gLen gBnd gCap gStrAlloc gCopy gExt gRawExt : Wasm.Function),
      FirTalos.callIndex? art.linked (.declaration (allocateFunction g).name) = some allocIdx ∧
      FirTalos.function art.linked (allocateFunction g) = .ok gAlloc ∧
      (translated art.linked rows).funcs[allocIdx]? = some gAlloc ∧
      FirTalos.callIndex? art.linked (.declaration ResidentAllocator.oomTrapName) = some oomIdx ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.validateName) = some valStrIdx ∧
      FirTalos.function art.linked ResidentString.validateFunction = .ok gValStr ∧
      (translated art.linked rows).funcs[valStrIdx]? = some gValStr ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.expectedAllocationName) = some expIdx ∧
      FirTalos.function art.linked ResidentString.expectedAllocationFunction = .ok gExp ∧
      (translated art.linked rows).funcs[expIdx]? = some gExp ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.byteLengthName) = some lenIdx ∧
      FirTalos.function art.linked ResidentString.byteLengthFunction = .ok gLen ∧
      (translated art.linked rows).funcs[lenIdx]? = some gLen ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.isBoundaryName) = some bndIdx ∧
      FirTalos.function art.linked ResidentString.isBoundaryFunction = .ok gBnd ∧
      (translated art.linked rows).funcs[bndIdx]? = some gBnd ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.allocateCapacityName) = some capIdx ∧
      FirTalos.function art.linked ResidentString.allocateCapacityFunction = .ok gCap ∧
      (translated art.linked rows).funcs[capIdx]? = some gCap ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.allocateName) = some strAllocIdx ∧
      FirTalos.function art.linked ResidentString.allocateFunction = .ok gStrAlloc ∧
      (translated art.linked rows).funcs[strAllocIdx]? = some gStrAlloc ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.copyBytesName) = some copyIdx ∧
      FirTalos.function art.linked ResidentString.copyBytesFunction = .ok gCopy ∧
      (translated art.linked rows).funcs[copyIdx]? = some gCopy ∧
      FirTalos.callIndex? art.linked (.declaration (ResidentString.externalName `String.Internal.extract)) = some extIdx ∧
      FirTalos.function art.linked ResidentString.extractFunction = .ok gExt ∧
      (translated art.linked rows).funcs[extIdx]? = some gExt ∧
      FirTalos.callIndex? art.linked (.declaration ResidentString.rawExtractFunction.name) = some rawExtIdx ∧
      FirTalos.function art.linked ResidentString.rawExtractFunction = .ok gRawExt ∧
      (translated art.linked rows).funcs[rawExtIdx]? = some gRawExt := by
  set linked := art.linked
  set grp := posRawAllocGroup ``String.Pos.Raw.extract
  have step : ∀ {u : FwFunction} (v : FwFunction), v ∈ grp →
      (∃ k ∈ linked.functions, Same u k) →
      .declaration v.name ∈ FirTalos.Renaming.callees u.body →
      ∃ k ∈ linked.functions, Same v k := by
    intro u v hv ⟨k, hk, hSame⟩ hCal
    have hMemV := callee_mem_of_valid d.valid d.closed hk (hSame.body ▸ hCal)
    exact kept_has_member hKept hv hMemV
  have memN : ∀ f, f ∈ posRawAllocNumHelpers → f ∈ grp := fun f hf => by simp [grp, posRawAllocGroup, hf]
  have memB : ∀ f, f ∈ posRawAllocBigHelpers → f ∈ grp := fun f hf => by simp [grp, posRawAllocGroup, hf]
  have memS : ∀ f, f ∈ extractStrDeps → f ∈ grp := fun f hf => by
    have h1 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.next := by decide
    have h2 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.prev := by decide
    simp [grp, posRawAllocGroup, h1, h2, hf]
  have hRawExtS := kept_has_member hKept (memS _ (by simp [extractStrDeps])) hHead
  have hExtS := step ResidentString.extractFunction (memS _ (by simp [extractStrDeps])) hRawExtS (by
    simp [ResidentString.rawExtractFunction, extractAliasFunction, ResidentString.extractFunction,
      FirTalos.Renaming.callees])
  have hExtCallees : FirTalos.Renaming.callees ResidentString.extractFunction.body = [
      ResidentString.validateName,
      ResidentBigNumeric.validateNaturalName,
      ResidentBigNumeric.validateNaturalName,
      ResidentString.byteLengthName,
      ResidentBigNumeric.naturalCountName,
      ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName,
      ResidentString.allocateName,
      ResidentBigNumeric.naturalCountName,
      ResidentNumeric.naturalLowName,
      ResidentNumeric.naturalHighName,
      ResidentString.allocateName,
      ResidentString.allocateName,
      ResidentString.isBoundaryName,
      ResidentString.allocateName,
      ResidentString.isBoundaryName,
      ResidentString.allocateName,
      ResidentString.copyBytesName].map CallTarget.declaration :=
    declTargets_eq_of_beq (by decide +kernel)
  have hValStrS := step ResidentString.validateFunction (memS _ (by simp [extractStrDeps])) hExtS
    (by rw [hExtCallees]; simp [ResidentString.validateFunction])
  have hExpS := step ResidentString.expectedAllocationFunction (memS _ (by simp [extractStrDeps])) hValStrS
    (by decide +kernel)
  have hLenS := step ResidentString.byteLengthFunction (memS _ (by simp [extractStrDeps])) hExtS
    (by rw [hExtCallees]; simp [ResidentString.byteLengthFunction])
  have hBndS := step ResidentString.isBoundaryFunction (memS _ (by simp [extractStrDeps])) hExtS
    (by rw [hExtCallees]; simp [ResidentString.isBoundaryFunction])
  have hStrAllocS := step ResidentString.allocateFunction (memS _ (by simp [extractStrDeps])) hExtS
    (by rw [hExtCallees]; simp [ResidentString.allocateFunction])
  have hCapS := step ResidentString.allocateCapacityFunction (memS _ (by simp [extractStrDeps])) hStrAllocS
    (by decide +kernel)
  have hCopyS := step ResidentString.copyBytesFunction (memS _ (by simp [extractStrDeps])) hExtS
    (by rw [hExtCallees]; simp [ResidentString.copyBytesFunction])
  have hBVNS := step ResidentBigNumeric.validateNaturalFunction (memB _ (by simp [posRawAllocBigHelpers])) hExtS
    (by rw [hExtCallees]; simp [ResidentBigNumeric.validateNaturalFunction])
  have hBVCS := step ResidentBigNumeric.validateCommonFunction (memB _ (by simp [posRawAllocBigHelpers])) hBVNS
    (by decide +kernel)
  have hBLoS := step ResidentBigNumeric.naturalLowFunction (memB _ (by simp [posRawAllocBigHelpers])) hBVNS
    (by decide +kernel)
  have hBHiS := step ResidentBigNumeric.naturalHighFunction (memB _ (by simp [posRawAllocBigHelpers])) hBVNS
    (by decide +kernel)
  have hBNatCntS := step ResidentBigNumeric.naturalCountFunction (memB _ (by simp [posRawAllocBigHelpers])) hExtS
    (by rw [hExtCallees]; simp [ResidentBigNumeric.naturalCountFunction])
  have hNLoS := step ResidentNumeric.naturalLowFunction (memN _ (by simp [posRawAllocNumHelpers])) hExtS
    (by rw [hExtCallees]; simp [ResidentNumeric.naturalLowFunction])
  have hNHiS := step ResidentNumeric.naturalHighFunction (memN _ (by simp [posRawAllocNumHelpers])) hExtS
    (by rw [hExtCallees]; simp [ResidentNumeric.naturalHighFunction])
  -- Decode allocator + oomTrap
  obtain ⟨allocIdx, gAlloc, hAllocCall, _, hAllocAd, hAllocRow⟩ :=
    decoded_func_of_mem d hStart.allocator
  have hOomMem : ∃ k ∈ linked.functions, k.name = ResidentAllocator.oomTrapName := by
    obtain ⟨kCap, hkCap, hCapSame⟩ := hCapS
    exact callee_mem_of_valid d.valid d.closed hkCap (hCapSame.body ▸ (by decide +kernel))
  obtain ⟨kOom, hkOom, hOomName⟩ := hOomMem
  obtain ⟨oomIdx, _, hOomCall, _, _, _⟩ := decoded_func_of_mem d hkOom
  rw [hOomName] at hOomCall
  -- Decode `BigPosCallees` (keeping `Same` directly for `validateCommon`/`validateNatural`/`bigLow`/`bigHigh`!)
  obtain ⟨kBVC, hkBVC, hBVCSame⟩ := hBVCS
  obtain ⟨bvcIdx, gBVC, hBVCCall, _, hBVCAd, hBVCRow⟩ := decoded_func_of_mem d hkBVC
  rw [hBVCSame.name] at hBVCCall
  obtain ⟨kBVN, hkBVN, hBVNSame⟩ := hBVNS
  obtain ⟨bvnIdx, gBVN, hBVNCall, _, hBVNAd, hBVNRow⟩ := decoded_func_of_mem d hkBVN
  rw [hBVNSame.name] at hBVNCall
  obtain ⟨kBLo, hkBLo, hBLoSame⟩ := hBLoS
  obtain ⟨bLoIdx, gBLo, hBLoCall, _, hBLoAd, hBLoRow⟩ := decoded_func_of_mem d hkBLo
  rw [hBLoSame.name] at hBLoCall
  obtain ⟨kBHi, hkBHi, hBHiSame⟩ := hBHiS
  obtain ⟨bHiIdx, gBHi, hBHiCall, _, hBHiAd, hBHiRow⟩ := decoded_func_of_mem d hkBHi
  rw [hBHiSame.name] at hBHiCall
  obtain ⟨bcntIdx, gBCnt, hBCntCall, hBCntAd, hBCntRow⟩ :=
    decoded_helper_of_kept d hBNatCntS (.inr (.inl rfl))
  obtain ⟨nloIdx, gNLo, hNLoCall, hNLoAd, hNLoRow⟩ :=
    decoded_helper_of_kept d hNLoS (.inr (.inl rfl))
  obtain ⟨nhiIdx, gNHi, hNHiCall, hNHiAd, hNHiRow⟩ :=
    decoded_helper_of_kept d hNHiS (.inr (.inl rfl))
  let pos : BigPosCallees linked (translated linked rows) := {
    bigValCommonIdx := bvcIdx, bigValNatIdx := bvnIdx, bigCountIdx := bcntIdx,
    bigLowIdx := bLoIdx, bigHighIdx := bHiIdx, numLowIdx := nloIdx, numHighIdx := nhiIdx,
    bigValCommonActual := kBVC, bigValNatActual := kBVN, bigLowActual := kBLo, bigHighActual := kBHi,
    bigValCommonFn := gBVC, bigValNatFn := gBVN, bigCountFn := gBCnt,
    bigLowFn := gBLo, bigHighFn := gBHi, numLowFn := gNLo, numHighFn := gNHi,
    bigValCommonCall := hBVCCall, bigValNatCall := hBVNCall, bigCountCall := hBCntCall,
    bigLowCall := hBLoCall, bigHighCall := hBHiCall, numLowCall := hNLoCall, numHighCall := hNHiCall,
    bigValCommonSame := hBVCSame, bigValNatSame := hBVNSame, bigLowSame := hBLoSame, bigHighSame := hBHiSame,
    bigValCommonAdapt := hBVCAd, bigValNatAdapt := hBVNAd, bigCountAdapt := hBCntAd,
    bigLowAdapt := hBLoAd, bigHighAdapt := hBHiAd, numLowAdapt := hNLoAd, numHighAdapt := hNHiAd,
    bigValCommonAt := hBVCRow, bigValNatAt := hBVNRow, bigCountAt := hBCntRow,
    bigLowAt := hBLoRow, bigHighAt := hBHiRow, numLowAt := hNLoRow, numHighAt := hNHiRow }
  -- Signature needed to validate `validateFunction`
  have hExpSig : linked.callSignature? (.declaration ResidentString.expectedAllocationName) =
      some ResidentString.expectedAllocationFunction.signature := by
    obtain ⟨_, hk, hs⟩ := hExpS; exact callSignature?_of_closed_same d.valid d.closed hk hs
  -- Decode all string extract helpers
  obtain ⟨expIdx, gExp, hExpCall, hExpAd, hExpRow⟩ := decoded_helper_of_kept d hExpS (.inl rfl)
  obtain ⟨valStrIdx, gValStr, hValStrCall, hValStrAd, hValStrRow⟩ :=
    decoded_helper_of_kept d hValStrS (.inr (.inr (checkInstructions_of_stub d.hasMemory
      (posRawAllocGroup_still (.inr (.inr rfl)) _ (memS _ (by simp [extractStrDeps])))
      (fun t ht => by
        have : FirTalos.Renaming.callees ResidentString.validateFunction.body =
            [ResidentString.expectedAllocationName].map CallTarget.declaration :=
          declTargets_eq_of_beq (by decide +kernel)
        rw [this] at ht; simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht; subst ht
        rw [hExpSig]; exact optSig_eq_of_beq (by decide +kernel))
      (by decide +kernel))))
  obtain ⟨lenIdx, gLen, hLenCall, hLenAd, hLenRow⟩ :=
    decoded_helper_of_kept d hLenS (.inr (.inl rfl))
  obtain ⟨bndIdx, gBnd, hBndCall, hBndAd, hBndRow⟩ :=
    decoded_helper_of_kept d hBndS (.inr (.inl rfl))
  obtain ⟨capIdx, gCap, hCapCall, hCapAd, hCapRow⟩ :=
    decoded_helper_of_kept d hCapS (.inl rfl)
  obtain ⟨strAllocIdx, gStrAlloc, hStrAllocCall, hStrAllocAd, hStrAllocRow⟩ :=
    decoded_helper_of_kept d hStrAllocS (.inl rfl)
  obtain ⟨copyIdx, gCopy, hCopyCall, hCopyAd, hCopyRow⟩ :=
    decoded_helper_of_kept d hCopyS (.inr (.inl rfl))
  obtain ⟨extIdx, gExt, hExtCall, hExtAd, hExtRow⟩ :=
    decoded_helper_of_kept d hExtS (.inl rfl)
  obtain ⟨rawExtIdx, gRawExt, hRawExtCall, hRawExtAd, hRawExtRow⟩ :=
    decoded_helper_of_kept d hRawExtS (.inl rfl)
  exact ⟨pos, allocIdx, oomIdx, valStrIdx, expIdx, lenIdx, bndIdx, capIdx, strAllocIdx,
    copyIdx, extIdx, rawExtIdx, gAlloc, gValStr, gExp, gLen, gBnd, gCap, gStrAlloc, gCopy, gExt, gRawExt,
    hAllocCall, hAllocAd, hAllocRow, hOomCall, hValStrCall, hValStrAd, hValStrRow,
    hExpCall, hExpAd, hExpRow, hLenCall, hLenAd, hLenRow, hBndCall, hBndAd, hBndRow,
    hCapCall, hCapAd, hCapRow, hStrAllocCall, hStrAllocAd, hStrAllocRow,
    hCopyCall, hCopyAd, hCopyRow, hExtCall, hExtAd, hExtRow, hRawExtCall, hRawExtAd, hRawExtRow⟩

/-! ## Section 4: Helper lemmas for 3-arg import signature & `TypedCall` unpacking -/

private theorem extract_importSig {mod : Spec.Module} {entries : Array Name} {entry : Name}
    {art : BinaryArtifact} {row : Fir.Wasm.Import}
    (acc : Accepted mod entry)
    (comp : compileBinaryArtifact mod.program entries = .ok art)
    (hDecl : ∀ d, mod.program.findDecl? ``String.Pos.Raw.extract = some d →
      ∀ attr, d.value = .extern attr →
        Spec.isPanicCore ``String.Pos.Raw.extract attr = false ∧
        d.params.toList.map (fun p => ImpureType.ofExpr? p.type) =
          [some .object, some .tobject, some .tobject] ∧
        d.params.toList.all (·.borrow) = true ∧
        ImpureType.ofExpr? d.type = some .object)
    (hMem : row ∈ art.source.imports) (hKey : row.key = .external ``String.Pos.Raw.extract) :
    row.signature.params = #[.object, .tobject, .tobject] ∧
    row.signature.results = #[.object] ∧
    (∀ types, row.externalTypes? = some types → types.isPanicCore = false) := by
  obtain ⟨d, attr, found, ext, imported⟩ := sourceExternal_of_key acc comp hMem hKey
  obtain ⟨hNotPanic, hParamTypes, _, hResType⟩ := hDecl d found attr ext
  have dName : d.name = ``String.Pos.Raw.extract := by
    simpa [Fir.LeanIR.Program.findDecl?] using Array.find?_some found
  let types : ExternalTypes := { params := d.params.map (·.type), result := d.type }
  cases hSig : types.signature with
  | error _ => simp [Fir.Wasm.externalImport, types, hSig] at imported
  | ok sig =>
    let meta_ : ExternalTypes :=
      { params := d.params.map (·.type), result := d.type, isPanicCore := Spec.isPanicCore d.name attr }
    let expected : Fir.Wasm.Import := {
      key := .external d.name, moduleName := "lean.extern",
      itemName := Fir.Wasm.Symbol.spelling d.name, signature := sig, externalTypes? := some meta_ }
    have fieldsEq : expected = row := by
      simpa [expected, meta_, Fir.Wasm.externalImport, types, hSig, ext] using imported
    have hSigEq : sig = row.signature := congrArg Fir.Wasm.Import.signature fieldsEq
    have hMetaEq : row.externalTypes? = some meta_ :=
      (congrArg Fir.Wasm.Import.externalTypes? fieldsEq).symm
    let rowTypes : ExternalTypes :=
      { params := d.params.toList.toArray.map (·.type), result := d.type,
        isPanicCore := Spec.isPanicCore d.name attr }
    have hRowSig : rowTypes.signature = .ok row.signature := by
      have hInit : types.signature = .ok row.signature := hSig.trans (congrArg Except.ok hSigEq)
      simpa [rowTypes, ExternalTypes.signature, types, Array.toArray_toList] using hInit
    obtain ⟨hParamAt, hParamSz, hResKinds⟩ :=
      externalTypes_signature_params_list (ps := d.params.toList) (resExpr := d.type)
        (isPanic := Spec.isPanicCore d.name attr) (sig := row.signature) hRowSig
    have hLen : d.params.size = 3 := by
      have := congrArg List.length hParamTypes; simpa using this
    obtain ⟨p0, p1, p2, hPs⟩ := array_to_three hLen
    have hList : d.params.toList = [p0, p1, p2] := by rw [hPs]
    rw [hList] at hParamTypes hParamSz hParamAt
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hParamTypes
    have hP0 : row.signature.params[0]? = some .object := by
      have h := hParamAt 0 p0 .object rfl hParamTypes.1
      simpa [impureTypeToAbiKind?] using h
    have hP1 : row.signature.params[1]? = some .tobject := by
      have h := hParamAt 1 p1 .tobject rfl hParamTypes.2.1
      simpa [impureTypeToAbiKind?] using h
    have hP2 : row.signature.params[2]? = some .tobject := by
      have h := hParamAt 2 p2 .tobject rfl hParamTypes.2.2
      simpa [impureTypeToAbiKind?] using h
    have hParamsEq : row.signature.params = #[.object, .tobject, .tobject] := by
      obtain ⟨k0, k1, k2, hk⟩ := array_to_three (by simpa using hParamSz : row.signature.params.size = 3)
      rw [hk] at hP0 hP1 hP2
      have e0 : k0 = .object := Option.some.inj (by simpa using hP0)
      have e1 : k1 = .tobject := Option.some.inj (by simpa using hP1)
      have e2 : k2 = .tobject := Option.some.inj (by simpa using hP2)
      rw [hk, e0, e1, e2]
    have hResultsEq : row.signature.results = #[.object] := by
      have hRK := hResKinds
      unfold Fir.Wasm.resultKinds at hRK
      rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type _ hResType] at hRK
      exact (Except.ok.inj hRK).symm
    refine ⟨hParamsEq, hResultsEq, fun t ht => ?_⟩
    cases Option.some.inj (ht.symm.trans hMetaEq)
    simpa [meta_, dName] using hNotPanic

private theorem decodePhysicalLanes_three_i32 {args : List Wasm.Value} {lanes : List LaneValue}
    (h : decodePhysicalLanes 0 [.object, .tobject, .tobject] args = .ok lanes) :
    ∃ ws wb we : Word32,
      args = [.i32 (UInt32.ofNat ws.value), .i32 (UInt32.ofNat wb.value), .i32 (UInt32.ofNat we.value)] ∧
      lanes = [.word32 ws, .word32 wb, .word32 we] := by
  cases args with
  | nil => simp [decodePhysicalLanes] at h
  | cons a0 r1 =>
    cases r1 with
    | nil =>
      simp only [decodePhysicalLanes] at h
      cases a0 <;> simp [decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at h
    | cons a1 r2 =>
      cases r2 with
      | nil =>
        simp only [decodePhysicalLanes] at h
        cases a0 <;> cases a1 <;>
          simp [decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at h
      | cons a2 r3 =>
        cases r3 with
        | cons _ _ =>
          simp only [decodePhysicalLanes] at h
          cases a0 <;> cases a1 <;> cases a2 <;>
            simp [decodePhysicalLane, AbiKind.valueType, Bind.bind, Except.bind] at h
        | nil =>
          cases a0 <;> cases a1 <;> cases a2 <;>
            simp only [decodePhysicalLanes, decodePhysicalLane, AbiKind.valueType,
              Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at h
          rename_i u0 u1 u2
          refine ⟨Word32.ofUInt32 u0, Word32.ofUInt32 u1, Word32.ofUInt32 u2, ?_, h.symm⟩
          simp [Word32.ofUInt32]

private theorem naturalRep_of_content_nat {tables : ClosureTables} {start : Nat}
    {h : Spec.Heap .bits32} {s t : MemoryState} {am : AddrMap}
    {w : Word32} {v : Spec.Value .bits32} {c : Content} {n : Nat}
    (hMir : Mirrors start s t)
    (hHeapRel : HeapRel tables h s am)
    (hBlocks : SpecHeap.Blocks s.released h s am)
    (hCanon : CanonicalNaturalHeap h s am)
    (hAd : Spec.ArgType.nat.admits h v = true)
    (hLive : LiveValue h v)
    (hVal : SpecValueRel am (.word32 w) v)
    (hCont : content h v = some c)
    (hRead : Leaf.read (α := Nat) c = some n) :
    NaturalRep t w n := by
  have hDec : (∃ hb, v = .object (.tagged n hb)) ∨
      (∃ l cell, v = .object (.heap l) ∧ h[l]? = some cell ∧ cell.object = .natural n) := by
    cases v with
    | erased | scalar _ => simp [Spec.ArgType.admits, Spec.ArgType.admits.kind] at hAd
    | object ref =>
      cases ref with
      | tagged k hb =>
        simp only [content, Option.some.injEq] at hCont; subst hCont
        have hEq : k = n := by simpa [Leaf.read, instLeafNat] using hRead
        subst hEq; exact .inl ⟨hb, rfl⟩
      | heap loc =>
        obtain ⟨cell, hCell, hLv⟩ := hLive loc rfl
        unfold Spec.ArgType.admits Spec.ArgType.admits.kind at hAd
        rw [hCell] at hAd
        cases hObj : cell.object with
        | natural k =>
          simp [content, hCell, hLv, hObj, isLeaf] at hCont
          subst hCont
          have hEq : k = n := by simpa [Leaf.read, instLeafNat] using hRead
          subst hEq; exact .inr ⟨loc, cell, rfl, hCell, hObj⟩
        | _ => simp [hObj] at hAd
  exact (liveNaturalBlock_of_specValueRel hMir hHeapRel hBlocks hCanon hVal hLive hDec).1

private theorem allocateString_cursor_of_takeNone {s s' : MemoryState} {rest' : ReleasedBlockIndex}
    {addr' : Word32} {val : String}
    (hShort : (stringUtf8Bytes val).length ≤ maxImmediatePayload)
    (hAllocSmall : align8 (headerBytes + (stringUtf8Bytes val).length) < UInt32.size)
    (hTakeNone : ReleasedBlockIndex.takeExact s.released
      (align8 (headerBytes + (stringUtf8Bytes val).length)) = none)
    (hAl : allocateIn (allocateString · val) s.released s = .ok (s', rest', addr')) :
    s.FrontierInvariant → s'.heapCursor =
      s.heapCursor + align8 (headerBytes + (stringUtf8Bytes val).length) := by
  have hSpec := stringLiteral_objectWriteSpec hShort hAllocSmall
  unfold allocateIn at hAl; dsimp only at hAl
  cases hInit : allocateString .initial val with
  | error _ =>
    rw [hInit] at hAl
    cases hA1 : allocateString s val with
    | error _ => rw [hA1] at hAl; cases hAl
    | ok pr =>
      rw [hA1] at hAl
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAl
      obtain ⟨rfl, _, _⟩ := hAl
      exact fun hF => hSpec.cursor s hF hA1
  | ok pr0 =>
    rcases pr0 with ⟨t0, a0⟩
    rw [hInit] at hAl; dsimp only at hAl
    have hCur0 := hSpec.cursor .initial MemoryState.initial_frontierInvariant hInit
    rw [hCur0, Nat.add_sub_cancel_left, hTakeNone] at hAl
    cases hA1 : allocateString s val with
    | error _ => rw [hA1] at hAl; cases hAl
    | ok pr =>
      rw [hA1] at hAl
      simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at hAl
      obtain ⟨rfl, _, _⟩ := hAl
      exact fun hF => hSpec.cursor s hF hA1

/-! ## Section 5: Complete `Operates tableHostIn` for `String.Pos.Raw.extract` -/

/-- Complete `Operates` proof for `String.Pos.Raw.extract` over `tableHostIn` (covering
ALL canonical `Nat` bounds, empty and non-empty slices, free-list reuse with zeroed alignment
padding, bump allocation with/without page growth, and marked OOM in observing and bounded modes). -/
theorem extractOperates :
    Operates tableHostIn (fun m t => ∃ n, t = .declaration n ∧ ExtractTyped m n)
      (posRawAllocMakeFor ``String.Pos.Raw.extract) (fun _ => []) := by
  intro mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts site l row imp orig at_ t
    covered fs made moved _ nMod T start tables j q hit V R view full cut ends env' store mode
  obtain ⟨nm, eq, typed⟩ := covered
  rw [typed.1] at eq
  have key : row.key = .external ``String.Pos.Raw.extract := by
    have eq' : targetOf art.source row = .declaration ``String.Pos.Raw.extract := eq
    unfold targetOf at eq'
    split at eq'
    · next k => cases eq'; exact k
    · cases eq'
  have teq : t = .declaration ``String.Pos.Raw.extract := eq
  rw [teq] at made
  obtain ⟨_, _, call, rfl⟩ := made
  have hSrcAt : art.source.imports[l]? = some row := by rw [← site.imports.same]; exact orig
  obtain ⟨fnIdx, rfl, hIdx⟩ :=
    compiled_prepared_external_call_hit_at site.compiled site.imports.base hSrcAt key hit call
  obtain ⟨kRaw, actualFn, hAtIdx, hMemK, hEqK, hAdaptK, hFnRow⟩ :=
    decoded_func_of_callIndex site.bytes hIdx
  have hKept : Kept art.linked.functions (posRawAllocGroup ``String.Pos.Raw.extract) := by
    intro u hu present
    obtain ⟨h', hMem', hMv⟩ := moved u hu present
    exact ⟨h', hMem', moved_same_of_still hMv (posRawAllocGroup_still (.inr (.inr rfl)) u hu)⟩
  have hRawExtName : (posRawHelper ``String.Pos.Raw.extract).name = ResidentString.rawExtractFunction.name := by
    have h1 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.get := by decide
    have h2 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.isValid := by decide
    have h3 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.next := by decide
    have h4 : (``String.Pos.Raw.extract : Name) ≠ ``String.Pos.Raw.prev := by decide
    simp [posRawHelper, h1, h2, h3, h4]
  have hHeadPresent : ∃ h ∈ art.linked.functions, h.name = ResidentString.rawExtractFunction.name :=
    ⟨kRaw, hMemK, hEqK.trans hRawExtName⟩
  obtain ⟨pos, allocIdx, oomIdx, valStrIdx, expIdx, lenIdx, bndIdx, capIdx, strAllocIdx,
      copyIdx, extIdx, rawExtIdx, gAlloc, gValStr, gExp, gLen, gBnd, gCap, gStrAlloc, gCopy, gExt, gRawExt,
      hAllocCall, hAllocAd, hAllocRow, hOomCall, hValStrCall, hValStrAd, hValStrRow,
      hExpCall, hExpAd, hExpRow, hLenCall, hLenAd, hLenRow, hBndCall, hBndAd, hBndRow,
      hCapCall, hCapAd, hCapRow, hStrAllocCall, hStrAllocAd, hStrAllocRow,
      hCopyCall, hCopyAd, hCopyRow, hExtCall, hExtAd, hExtRow, hRawExtCall, hRawExtAd, hRawExtRow⟩ :=
    decode_extract_suite site.bytes site.frontier hKept hHeadPresent
  have hIdxEq : fnIdx = rawExtIdx := by
    rw [hRawExtName] at hIdx; exact Option.some.inj (hIdx.symm.trans hRawExtCall)
  subst hIdxEq
  have hClosed : nMod.imports = [] := by simp [nMod, translated, site.bytes.closed]
  have hEmitted : FirTalos.ExecSteps.Emitted nMod := BinaryModel.translated_emitted site.bytes
  have hMem32 : nMod.memIs64 = false := by
    simp [nMod, translated, Wasm.Module.memIs64, site.frontier.memory]
  have hAllocNotImp : nMod.imports[allocIdx]? = none := by rw [hClosed]; rfl
  have hAllocFound : nMod.funcs[allocIdx - nMod.imports.length]? = some gAlloc := by
    rw [hClosed, List.length_nil, Nat.sub_zero]; exact hAllocRow
  have hMemImp : row ∈ art.source.imports := by
    rw [← site.imports.same]; exact Array.mem_of_getElem? orig
  obtain ⟨hParams, hResults, hNotPanic⟩ :=
    extract_importSig site.program.accepted site.compiled (typed.1 ▸ typed.2) hMemImp key
  obtain ⟨types, resOpt, hostRow, hMeta, hResRow, _, hHostAt, hHostFn⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at site.resolved orig key
  have hResSome : resOpt = some .object := by
    have hEq := hResRow.symm.trans hResults
    cases resOpt with
    | none => simp at hEq
    | some k => simpa using hEq
  subst hResSome
  have hOrd : types.isPanicCore = false := hNotPanic types hMeta
  let op : ExternalOperation := {
    name := ``String.Pos.Raw.extract, paramTypes := types.params, resultType := types.result,
    signature := row.signature, isPanicCore := types.isPanicCore }
  have hEnvAt : hosts.env.funcs[l]? = some (externalFn op .object) := by
    change (hosts.hosts.map (·.function))[l]? = _
    rw [List.getElem?_map, hHostAt]; simp only [Option.map_some, hHostFn]; rfl
  obtain ⟨hf', hEnv'At, hModeRet, hModeTrap⟩ := mode.row hEnvAt
  have hImpResults : imp.results.length = 1 := by
    obtain ⟨_, _, hModEq⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
    have hMap : hosted.adapted.wasmModule.imports =
        hosted.symbolic.imports.toList.map FirTalos.importDecl :=
      congrArg Wasm.Module.imports hModEq
    rw [hMap, List.getElem?_map, Array.getElem?_toList, orig] at at_
    simp only [Option.map_some, Option.some.injEq] at at_
    rw [← at_]; simp [FirTalos.importDecl, hResults]
  have unpackHost : ∀ {a : Store Host} {b : Store Unit} (rel : R a b) {ws wb we : Word32},
      TypedCall mod tables ``String.Pos.Raw.extract #[.word32 ws, .word32 wb, .word32 we] a.host.runtime.heap →
      ∃ (t : MemoryState) (str : String) (bp ep : Nat)
        (hSpec : Spec.Heap .bits32) (am : AddrMap) (lS : Spec.Location)
        (cS : Spec.HeapCell .bits32) (hdrS : Header),
        ResidentMemoryRel t b.mem ∧
        StringAt b.mem ws str ∧
        NaturalRep t wb bp ∧
        NaturalRep t we ep ∧
        SpecHeap.Blocks a.host.runtime.heap.released hSpec a.host.runtime.heap am ∧
        hSpec[lS]? = some cS ∧ cS.live = true ∧ am lS = some ws ∧
        a.host.runtime.heap.readLiveHeader ws = .ok hdrS ∧
        ws.value + hdrS.allocationBytes.toNat ≤ a.host.runtime.heap.heapCursor ∧
        headerBytes + str.utf8ByteSize ≤ hdrS.allocationBytes.toNat ∧
        tableHostIn mod ``String.Pos.Raw.extract #[.word32 ws, .word32 wb, .word32 we]
            a.host.runtime.heap a.host.runtime.world =
          answerIn a.host.runtime.heap a.host.runtime.world
            (.leaf (.string (String.Pos.Raw.extract str ⟨bp⟩ ⟨ep⟩))) := by
    intro a b rel ws wb we hTC
    obtain ⟨qSpec, hSpec, am, hQName, wf, typedQ, hLive, hMemRel, hVals⟩ := hTC
    have hPub : qSpec.publicIO = false := (request_private site.program wf fun d found attr ext =>
      ((typed.1 ▸ typed.2) d (hQName ▸ found) attr ext).1 |> (hQName ▸ ·)).2
    obtain ⟨_, d', found', ext', params', result', _, mode', _, bound'⟩ := wf
    obtain ⟨_, hParamTys', hBorrow', hResTy'⟩ := (typed.1 ▸ typed.2) d' (hQName ▸ found') _ ext'
    obtain ⟨t, hResMem, hMir⟩ := (store.allocating.store rel).memory
    have hLenArgs : qSpec.args.size = 3 := by
      have hLen := congrArg List.length hParamTys'
      rw [← (Spec.RC.bindParams_typed bound').1, params']
      simpa using hLen
    obtain ⟨v0, v1, v2, hArgsArr⟩ := array_to_three hLenArgs
    have hQArgTypes : Spec.argTypes .bits32 qSpec.name = some [.string, .nat, .nat] := by
      rw [← hQName]; rfl
    simp only [Spec.Request.typed, hPub, hQArgTypes, hArgsArr, Bool.false_or, Bool.and_eq_true,
      List.length_cons, List.length_nil, List.zip_cons_cons, List.zip_nil_right,
      List.all_cons, List.all_nil, Bool.and_true] at typedQ
    have hAd0 : Spec.ArgType.string.admits hSpec v0 = true := by simpa using typedQ.1.2.1
    have hAd1 : Spec.ArgType.nat.admits hSpec v1 = true := by simpa using typedQ.1.2.2.1
    have hAd2 : Spec.ArgType.nat.admits hSpec v2 = true := by simpa using typedQ.1.2.2.2
    have hLive0 : LiveValue hSpec v0 := fun l hp => hLive l (.root (by simp [hArgsArr]) hp)
    have hLive1 : LiveValue hSpec v1 := fun l hp => hLive l (.root (by simp [hArgsArr]) hp)
    have hLive2 : LiveValue hSpec v2 := fun l hp => hLive l (.root (by simp [hArgsArr]) hp)
    obtain ⟨str, hStrC⟩ := content_of_admits_string hAd0 hLive0
    obtain ⟨c1, bp, hBpC, hReadBp⟩ := content_of_admits_nat hAd1 hLive1
    obtain ⟨c2, ep, hEpC, hReadEp⟩ := content_of_admits_nat hAd2 hLive2
    have hReadP1 : Leaf.read (α := String.Pos.Raw) c1 = some ⟨bp⟩ := by
      change (Leaf.read (α := Nat) c1).map String.Pos.Raw.mk = some ⟨bp⟩; rw [hReadBp]; rfl
    have hReadP2 : Leaf.read (α := String.Pos.Raw) c2 = some ⟨ep⟩ := by
      change (Leaf.read (α := Nat) c2).map String.Pos.Raw.mk = some ⟨ep⟩; rw [hReadEp]; rfl
    have hContents : contents hSpec qSpec.args = some [.leaf (.string str), c1, c2] := by
      simp [contents, hArgsArr, hStrC, hBpC, hEpC]
    have hCanon : CanonicalNaturalHeap hSpec a.host.runtime.heap am :=
      canonicalNaturalHeap_of_memRel hMir store.allocating.startBase hMemRel
    have hVal0 : SpecValueRel am (.word32 ws) v0 := by
      have := hVals.2 0 (by simp) (by simp [hArgsArr]); simpa [hArgsArr] using this
    have hVal1 : SpecValueRel am (.word32 wb) v1 := by
      have := hVals.2 1 (by simp) (by simp [hArgsArr]); simpa [hArgsArr] using this
    have hVal2 : SpecValueRel am (.word32 we) v2 := by
      have := hVals.2 2 (by simp) (by simp [hArgsArr]); simpa [hArgsArr] using this
    obtain ⟨lS, cS, rfl, hCellS, hObjStr⟩ :
        ∃ lS cS, v0 = .object (.heap lS) ∧ hSpec[lS]? = some cS ∧ cS.object = .string str := by
      cases v0 with
      | erased | scalar _ => cases hStrC
      | object ref =>
        cases ref with
        | tagged _ _ => cases hStrC
        | heap lS =>
          simp only [content] at hStrC
          cases hAt : hSpec[lS]? with
          | none => simp [hAt] at hStrC
          | some cS =>
            have hLv : cS.live = true := by
              obtain ⟨c', hAt', hL'⟩ := hLive0 lS rfl
              rw [hAt] at hAt'; cases hAt'; exact hL'
            simp only [hAt, hLv, Bool.true_and, Bind.bind, Option.bind] at hStrC
            cases hLeaf : isLeaf cS.object with
            | false => simp [hLeaf] at hStrC
            | true =>
              simp only [hLeaf, ↓reduceIte, Option.some.injEq, Content.leaf.injEq] at hStrC
              exact ⟨lS, cS, rfl, hAt, hStrC⟩
    have hLvS : cS.live = true := by
      obtain ⟨c', hAt', hL'⟩ := hLive0 lS rfl
      rw [hCellS] at hAt'; cases hAt'; exact hL'
    have hMapS : am lS = some ws := by cases hVal0; assumption
    obtain ⟨ws', hMapS', _, hdrS, hReadS, hExtS, _, hObjRelS⟩ := hMemRel.1.live lS cS hCellS hLvS
    cases Option.some.inj (hMapS.symm.trans hMapS')
    have hAllocGeS : headerBytes + str.utf8ByteSize ≤ hdrS.allocationBytes.toNat := by
      have hOR := hObjRelS
      simp only [ObjectRel, hObjStr] at hOR
      have hU : (stringUtf8Bytes str).length = str.utf8ByteSize := stringUtf8Bytes_length str
      have := hOR.2.2.2.2.1; omega
    have hStrAt : StringAt b.mem ws str :=
      stringAt_of_heapRel store.allocating.startBase hResMem hMir hMemRel.2 hMemRel.1
        hCellS hLvS hObjStr hMapS
    have hRepB : NaturalRep t wb bp :=
      naturalRep_of_content_nat hMir hMemRel.1 hMemRel.2.blocks hCanon hAd1 hLive1 hVal1 hBpC hReadBp
    have hRepE : NaturalRep t we ep :=
      naturalRep_of_content_nat hMir hMemRel.1 hMemRel.2.blocks hCanon hAd2 hLive2 hVal2 hEpC hReadEp
    have hSameArgs := arguments_eq hMemRel.1 (fun _ mem => LiveArgs.value hLive mem) bound' hVals
    have hContAt : contentsAt a.host.runtime.heap d'.params #[.word32 ws, .word32 wb, .word32 we] =
        some [.leaf (.string str), c1, c2] := by
      have h1 := hSameArgs.1; rw [params'] at h1; rw [h1, hContents]
    have hAllLentAt : allLentAt d'.params #[.word32 ws, .word32 wb, .word32 we] = true := by
      have h2 := hSameArgs.2; rw [params'] at h2; rw [h2]; exact allLent_of_borrow hBorrow'
    have hOwnedM : (mod.metaOf ``String.Pos.Raw.extract).resultMode = .owned := by
      rw [(Spec.checkModule_sound (accepted_start site.program.accepted).1).mode (hQName ▸ found')]; rfl
    have hTab : scalarTable ``String.Pos.Raw.extract [.leaf (.string str), c1, c2] =
        some (.leaf (.string (String.Pos.Raw.extract str ⟨bp⟩ ⟨ep⟩))) := by
      have hReadS' : Leaf.read (α := String) (.leaf (.string str)) = some str := rfl
      simp [scalarTable, leafTable, natTable, intTable, byteTable, word32Table, word64Table,
        usizeTable, stringTable, fn3, fn3?, hReadS', hReadP1, hReadP2, Leaf.give]
    have hHostEq : tableHostIn mod ``String.Pos.Raw.extract #[.word32 ws, .word32 wb, .word32 we]
        a.host.runtime.heap a.host.runtime.world =
        answerIn a.host.runtime.heap a.host.runtime.world
          (.leaf (.string (String.Pos.Raw.extract str ⟨bp⟩ ⟨ep⟩))) := by
      simp [tableHostIn, show isArrayRead ``String.Pos.Raw.extract = false from rfl,
        leafHostIn, hQName ▸ found', hAllLentAt, hOwnedM, hContAt, hTab, hResTy',
        answerable, isLeaf, hasType, build, Spec.alloc, Spec.Value.matchesType,
        show (Spec.ResultMode.owned == Spec.ResultMode.owned) = true from rfl,
        show (ImpureType.object == ImpureType.object) = true from rfl]
    exact ⟨t, str, bp, ep, hSpec, am, lS, cS, hdrS, hResMem, hStrAt, hRepB, hRepE,
      hMemRel.2.blocks, hCellS, hLvS, hMapS, hReadS, hExtS, hAllocGeS, hHostEq⟩
  refine operation_helper hClosed hEmitted hRawExtRow at_ hEnv'At ?_ ?_
  · -- Returns branch
    intro a a' b args vs tail rel hRet
    obtain ⟨hHostRet, hModeRes⟩ := hModeRet rel hRet
    have hPinned := store.pinned rel
    unfold externalFn externalStep at hHostRet
    dsimp only at hHostRet
    rw [hPinned] at hHostRet
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error e =>
      exfalso
      simp only [hDec, trap] at hHostRet
      cases hHostRet
    | ok lanes =>
      rw [hDec] at hHostRet
      have hDec3 : decodePhysicalLanes 0 [.object, .tobject, .tobject] args = .ok lanes := by
        simpa [op, hParams] using hDec
      obtain ⟨ws, wb, we, rfl, rfl⟩ := decodePhysicalLanes_three_i32 hDec3
      have hArrEq : List.toArray [LaneValue.word32 ws, .word32 wb, .word32 we] =
          #[.word32 ws, .word32 wb, .word32 we] := rfl
      have hMapEq : (List.toArray [LaneValue.word32 ws, .word32 wb, .word32 we]).map ConcreteValue.ofLaneValue =
          #[.word32 ws, .word32 wb, .word32 we] := by simp [ConcreteValue.ofLaneValue]
      have hTC : TypedCall mod tables ``String.Pos.Raw.extract #[.word32 ws, .word32 wb, .word32 we]
          a.host.runtime.heap := by
        by_contra hNot
        simp only [ConcreteExternalImpl.invoke, concreteExternalRequest, hostedServices,
          typedTarget, op, hOrd, hMapEq, hNot, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, Except.bind, pure, Except.pure, trap] at hHostRet
        cases hHostRet
      obtain ⟨t, str, bp, ep, hSpec, am, lS, cS, hdrS, hResMem, hStrAt, hRepB, hRepE,
          hBlocks, hCellS, hLvS, hMapS, hReadS, hExtS, hAllocGeS, hHostEq⟩ := unpackHost rel hTC
      set out := String.Pos.Raw.extract str ⟨bp⟩ ⟨ep⟩
      have hOutLenEq : (stringUtf8Bytes out).length = out.utf8ByteSize := stringUtf8Bytes_length out
      have hSpecExt := extractSliceBounds_spec str bp ep
      dsimp only at hSpecExt
      obtain ⟨hSpecLen, hSpecPos, hSpecByte⟩ := hSpecExt
      obtain ⟨hdrStrW, hSH⟩ := hStrAt
      have hSLenFits : str.utf8ByteSize ≤ UInt32.size - (headerBytes + target.heapAlignment) := hSH.lenFits
      have hOutLeS : out.utf8ByteSize ≤ str.utf8ByteSize := by
        by_cases h0 : out.utf8ByteSize = 0
        · omega
        · have hPos : (extractSliceBounds str bp ep).2 > 0 := by
            change out.utf8ByteSize = (extractSliceBounds str bp ep).2 at hSpecLen; omega
          have ⟨_, hLe⟩ := hSpecPos hPos
          change out.utf8ByteSize = (extractSliceBounds str bp ep).2 at hSpecLen; omega
      have hFitsCap : out.utf8ByteSize ≤ UInt32.size - (headerBytes + target.heapAlignment) :=
        Nat.le_trans hOutLeS hSLenFits
      have hShort : (stringUtf8Bytes out).length ≤ maxImmediatePayload := by
        rw [hOutLenEq]; exact Nat.le_trans hOutLeS hSH.short
      have hBytesSmall : (stringUtf8Bytes out).length < UInt32.size := by
        rw [hOutLenEq]; have : headerBytes = 32 := rfl; have : target.heapAlignment = 8 := rfl
        have : UInt32.size = 4294967296 := rfl; omega
      have hAllocSmall : align8 (headerBytes + (stringUtf8Bytes out).length) < UInt32.size := by
        rw [hOutLenEq]; have : headerBytes = 32 := rfl; have : target.heapAlignment = 8 := rfl
        have : UInt32.size = 4294967296 := rfl; unfold align8; omega
      cases hHostAl : allocateIn (allocateString · out) a.host.runtime.heap.released a.host.runtime.heap with
      | error e =>
        exfalso
        simp only [ConcreteExternalImpl.invoke, concreteExternalRequest, hostedServices,
          typedTarget, op, hOrd, hMapEq, hTC, Bool.false_eq_true, ↓reduceIte, hHostEq, answerIn,
          Primitives.place, show (allocateLeaf · (.string out)) = (allocateString · out) from rfl,
          hHostAl, Bind.bind, Except.bind, pure, Except.pure, trap] at hHostRet
        by_cases hLack : wordModulus - a.host.runtime.heap.heapCursor < cellBytes (.string out) <;>
          simp [hLack] at hHostRet
      | ok triple =>
        obtain ⟨sHost, restHost, addrHost⟩ := triple
        have hHostRet' := hHostRet
        simp only [ConcreteExternalImpl.invoke, concreteExternalRequest, hostedServices,
          typedTarget, op, hOrd, hMapEq, hTC, Bool.false_eq_true, ↓reduceIte, hHostEq, answerIn,
          Primitives.place, show (allocateLeaf · (.string out)) = (allocateString · out) from rfl,
          hHostAl, ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
          show (Fir.Wasm.ValueType.i32 == Fir.Wasm.ValueType.i32) = true from rfl,
          Bind.bind, Except.bind, pure, Except.pure, physicalOfLane,
          ConcreteRuntimeState.applyExternalResponse] at hHostRet'
        obtain ⟨hVsEq, hA'Eq⟩ := HostResult.Return.inj hHostRet'
        rcases extract_allocBlock_dispatch store.allocating rel hAllocAd hAllocNotImp hAllocFound
            hMem32 hBlocks hCellS hLvS hMapS hReadS hExtS hShort hAllocSmall with
          ⟨s', rest, addrOut, b1, hAllocIn, hAddrFit, hAddrIn, hPagesGe, hApart, hPresWs, hAllocRun, hRel1⟩ |
          ⟨hTakeNone, hOomCond, hAllocOom, _, hViewEq⟩
        · -- Target allocated in lockstep (reuse or bump)
          rw [hAllocIn] at hHostAl
          cases hHostAl
          have hAddrNat : (UInt32.ofNat addrHost.value).toNat = addrHost.value :=
            UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using addrHost.isLt)
          have hWsNat : (UInt32.ofNat ws.value).toNat = ws.value :=
            UInt32.toNat_ofNat_of_lt' (by simpa [wordModulus] using ws.isLt)
          have hPagesPos : 0 < b1.mem.pages := by
            have hPosB : 0 < addrHost.value + align8 (headerBytes + (stringUtf8Bytes out).length) := by
              have : headerBytes = 32 := rfl; unfold align8; omega
            by_contra hZ
            have hP0 : b1.mem.pages = 0 := by omega
            rw [hP0, Nat.zero_mul] at hAddrIn; omega
          have hCapRun : Wasm.TerminatesWith {} nMod capIdx b
              [.i32 (UInt32.ofNat out.utf8ByteSize), .i32 (UInt32.ofNat out.utf8ByteSize)]
              (fun st' vs =>
                st' = { b1 with mem := (writeHeader32Aux2 b1.mem (UInt32.ofNat addrHost.value)
                  ObjectKind.string.code stringUtf8Marker
                  (UInt32.ofNat out.utf8ByteSize) 0
                  (UInt32.ofNat (align8 (headerBytes + out.utf8ByteSize)))) } ∧
                vs = [.i32 (UInt32.ofNat addrHost.value)]) := by
            have hRun := stringAllocateCapacity_runs (tail := []) hClosed hOomCall hExpCall hAllocCall
              hCapAd hCapRow hExpAd hExpRow (le_refl _) hFitsCap
              (by simpa only [hOutLenEq] using hAllocRun)
              (by
                rw [hAddrNat]
                have : headerBytes ≤ align8 (headerBytes + out.utf8ByteSize) := by unfold align8; omega
                rw [hOutLenEq] at hAddrIn; omega)
            simpa only [List.append_nil] using hRun
          have hStrAllocRun : Wasm.TerminatesWith {} nMod strAllocIdx b
              [.i32 (UInt32.ofNat out.utf8ByteSize)]
              (fun st' vs =>
                st' = { b1 with mem := (writeHeader32Aux2 b1.mem (UInt32.ofNat addrHost.value)
                  ObjectKind.string.code stringUtf8Marker
                  (UInt32.ofNat out.utf8ByteSize) 0
                  (UInt32.ofNat (align8 (headerBytes + out.utf8ByteSize)))) } ∧
                vs = [.i32 (UInt32.ofNat addrHost.value)]) := by
            have hR := stringAllocate_runs (tail := []) hClosed hCapCall hStrAllocAd hStrAllocRow hCapRun
            simpa only [List.append_nil] using hR
          set bHdr : Store Unit := { b1 with mem := (writeHeader32Aux2 b1.mem (UInt32.ofNat addrHost.value)
            ObjectKind.string.code stringUtf8Marker
            (UInt32.ofNat out.utf8ByteSize) 0
            (UInt32.ofNat (align8 (headerBytes + out.utf8ByteSize)))) }
          have hSrcEndLt : ws.value + headerBytes + str.utf8ByteSize < UInt32.size := by
            have := (store.allocating.store rel).lists.fits; omega
          have hSrcEndPages : ws.value + headerBytes + str.utf8ByteSize ≤ b1.mem.pages * wasmPageBytes := by
            obtain ⟨tM, hRelM, hMirM⟩ := (store.allocating.store rel).memory
            have hCurInB : a.host.runtime.heap.heapCursor ≤ b.mem.pages * wasmPageBytes := by
              rw [← hRelM.size_eq, ← hMirM.cursor]; exact hMirM.frontier.cursorInBounds
            exact Nat.le_trans (by omega) (Nat.le_trans hCurInB (Nat.mul_le_mul_right _ hPagesGe))
          have hBpOutLeS : ∀ (hPos : out.utf8ByteSize > 0), bp + out.utf8ByteSize ≤ str.utf8ByteSize := by
            intro hPos
            have hPosB : (extractSliceBounds str bp ep).2 > 0 := by
              change out.utf8ByteSize = (extractSliceBounds str bp ep).2 at hSpecLen; omega
            have ⟨_, hLe⟩ := hSpecPos hPosB
            change out.utf8ByteSize = (extractSliceBounds str bp ep).2 at hSpecLen; omega
          have hApartOut : ∀ (hPos : out.utf8ByteSize > 0),
              addrHost.value + align8 (headerBytes + out.utf8ByteSize) ≤ ws.value + headerBytes + bp ∨
              ws.value + headerBytes + bp + out.utf8ByteSize ≤ addrHost.value := by
            intro hPos
            have hLeS := hBpOutLeS hPos
            rw [hOutLenEq] at hApart
            dsimp only [SpecHeap.Apart] at hApart
            rcases hApart with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          have hExtRun := extract_runs (tail := []) pos hClosed hValStrCall hLenCall hBndCall
            hStrAllocCall hCopyCall hExpCall hExtAd hExtRow hValStrAd hValStrRow hLenAd hLenRow
            hBndAd hBndRow hCopyAd hCopyRow hExpAd hExpRow hResMem ⟨hdrStrW, hSH⟩ hRepB hRepE
            hStrAllocRun (by simpa [bHdr, writeHeader32Aux2_pages] using hPagesPos)
            (fun _ => ⟨by rw [hAddrNat]; rwa [hOutLenEq] at hAddrFit,
              by rw [hAddrNat]; simpa [bHdr, writeHeader32Aux2_pages, hOutLenEq] using hAddrIn⟩)
            (fun hPos => ⟨by rw [hWsNat]; have := hBpOutLeS hPos; omega,
              by rw [hWsNat]; have := hBpOutLeS hPos
                 simpa [bHdr, writeHeader32Aux2_pages] using Nat.le_trans (by omega) hSrcEndPages⟩)
            (fun hPos => by
              rw [hAddrNat, hWsNat]
              change addrHost.value + align8 (headerBytes + out.utf8ByteSize) ≤ ws.value + headerBytes + bp ∨
                ws.value + headerBytes + bp + out.utf8ByteSize ≤ addrHost.value + headerBytes
              rcases hApartOut hPos with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (by omega))
          have hMemEq : (if out.utf8ByteSize = 0 then bHdr
              else { bHdr with mem := (copyMemBytes
                (zeroTailWord8 bHdr.mem (UInt32.ofNat addrHost.value) out.utf8ByteSize)
                (UInt32.ofNat headerBytes + UInt32.ofNat addrHost.value)
                (fun i => bHdr.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
                out.utf8ByteSize) }) =
              { b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat addrHost.value) out } := by
            have hSrcBytes : ∀ i (hi : i < out.utf8ByteSize),
                b1.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i) =
                  (stringUtf8Bytes out)[i]'(by rw [hOutLenEq]; exact hi) := by
              intro i hi
              have hPos : out.utf8ByteSize > 0 := by omega
              have hPosB : (extractSliceBounds str bp ep).2 > 0 := by
                change out.utf8ByteSize = (extractSliceBounds str bp ep).2 at hSpecLen; omega
              have ⟨hStEq, hBpLe⟩ := hSpecPos hPosB
              change out.utf8ByteSize = (extractSliceBounds str bp ep).2 at hSpecLen
              rw [← hSpecLen] at hBpLe
              rw [hPresWs _ (by rw [hWsNat]; omega) (by rw [hWsNat]; omega)]
              rw [show (UInt32.ofNat ws.value).toNat + headerBytes + bp + i =
                  (UInt32.ofNat ws.value).toNat + headerBytes + (bp + i) by omega]
              rw [hSH.byteAt (bp + i) (by omega)]
              have hB := hSpecByte i (hSpecLen ▸ hi)
              rw [hStEq] at hB
              have hIdxS : bp + i < str.toByteArray.data.size := by
                have hSz : str.toByteArray.data.size = str.utf8ByteSize := String.size_toByteArray
                omega
              have hIdxO : i < out.toByteArray.data.size := by
                have hSz : out.toByteArray.data.size = out.utf8ByteSize := String.size_toByteArray
                omega
              rw [Array.getElem?_eq_getElem hIdxO, Array.getElem?_eq_getElem hIdxS] at hB
              have hEqByte := Option.some.inj hB
              rw [← hEqByte]
              simp [stringUtf8Bytes_eq_toByteArray]
            have hDisjHdr : out.utf8ByteSize > 0 →
                addrHost.value + headerBytes ≤ (UInt32.ofNat ws.value).toNat + headerBytes + bp ∨
                (UInt32.ofNat ws.value).toNat + headerBytes + bp + out.utf8ByteSize ≤ addrHost.value := by
              intro hPos
              rw [hWsNat]
              rcases hApartOut hPos with h1 | h2
              · have : headerBytes ≤ align8 (headerBytes + out.utf8ByteSize) := by unfold align8; omega
                exact Or.inl (by omega)
              · exact Or.inr h2
            have hEqM := extract_mem_eq_writeStringBytesWasm
              (b0 := b1.mem) (addr := addrHost) (ws := ws) (s := str) (bp := bp) (ep := ep)
              (by rwa [hOutLenEq] at hAddrFit) hSrcBytes hDisjHdr
            change (if out.utf8ByteSize = 0 then bHdr.mem
              else copyMemBytes
                (zeroTailWord8 bHdr.mem (UInt32.ofNat addrHost.value) out.utf8ByteSize)
                (UInt32.ofNat headerBytes + UInt32.ofNat addrHost.value)
                (fun i => bHdr.mem.bytes ((UInt32.ofNat ws.value).toNat + headerBytes + bp + i))
                out.utf8ByteSize) =
              writeStringBytesWasm b1.mem (UInt32.ofNat addrHost.value) out at hEqM
            by_cases hZ : out.utf8ByteSize = 0
            · simp only [hZ, ↓reduceIte] at hEqM ⊢
              exact congrArg (fun m => { b1 with mem := m }) hEqM
            · simp only [hZ, ↓reduceIte] at hEqM ⊢
              exact congrArg (fun m => { b1 with mem := m }) hEqM
          have hPostRel : R a' { b1 with mem := writeStringBytesWasm b1.mem (UInt32.ofNat addrHost.value) out } := by
            rw [← hA'Eq]
            refine alloc_post_rel store hRel1 ?_
            simp only [hostedServices, ConcreteExternalRequest.event,
              Bool.false_eq_true, ↓reduceIte, typedTarget, hMapEq]
            rw [hHostEq]
            exact typed_answerIn_observe_none _ _ _ _
          have hRawRun := rawExtract_of_extract (tail := tail)
            (Post := fun b' outVs => outVs = List.take imp.results.length vs ++ tail ∧ R a' b')
            hClosed hExtCall hRawExtAd hRawExtRow
            (tw_mono (by simpa only [List.append_nil] using hExtRun) (by
              rintro b' _ ⟨rfl, rfl⟩
              exact ⟨UInt32.ofNat addrHost.value, rfl, by
                refine ⟨?_, by rw [hMemEq]; exact hPostRel⟩
                simp [← hVsEq, hImpResults]⟩))
          exact .inl hRawRun
        · -- Target OOMed while host succeeded
          rcases hModeRes with ⟨postCursor, cap⟩ | cutOom
          · exfalso
            have hCurEq := allocateString_cursor_of_takeNone hShort hAllocSmall hTakeNone hHostAl
              (store.allocating.frontier rel)
            have hPostCur : a.host.runtime.heap.heapCursor +
                align8 (headerBytes + (stringUtf8Bytes out).length) < UInt32.size := by
              rw [← hCurEq]
              simpa [← hA'Eq, replaceRuntime, ConcreteRuntimeState.applyExternalResponse] using postCursor
            rcases hOomCond with hTooWide | ⟨_, hTooPages⟩
            · omega
            · have hPB : pagesFor (a.host.runtime.heap.heapCursor +
                  align8 (headerBytes + (stringUtf8Bytes out).length)) ≤ 65536 := by
                unfold pagesFor wasmPageBytes
                have : UInt32.size = 4294967296 := rfl; omega
              omega
          · right
            have hCapOom : ∃ N, ∀ fuel ≥ N,
                Wasm.run fuel nMod capIdx b
                  [.i32 (UInt32.ofNat out.utf8ByteSize), .i32 (UInt32.ofNat out.utf8ByteSize)] {} =
                  .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
              have hO := stringAllocateCapacity_oom_runs (tail := []) hClosed hOomCall hExpCall hAllocCall
                hCapAd hCapRow hExpAd hExpRow (le_refl _) hFitsCap
                (by simpa only [hOutLenEq] using hAllocOom)
              simpa only [List.append_nil] using hO
            have hStrAllocOom : ∃ N, ∀ fuel ≥ N,
                Wasm.run fuel nMod strAllocIdx b [.i32 (UInt32.ofNat out.utf8ByteSize)] {} =
                  .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
              have hO := stringAllocate_oom_runs (tail := []) hClosed hCapCall hStrAllocAd hStrAllocRow hCapOom
              simpa only [List.append_nil] using hO
            have hExtOom := extract_oom_runs (tail := []) pos hClosed hValStrCall hLenCall hBndCall
              hStrAllocCall hCopyCall hExpCall hExtAd hExtRow hValStrAd hValStrRow hLenAd hLenRow
              hBndAd hBndRow hExpAd hExpRow hResMem ⟨hdrStrW, hSH⟩ hRepB hRepE hStrAllocOom
            obtain ⟨N, hN⟩ := rawExtract_trap_of_extract (tail := tail) hClosed hExtCall hRawExtAd hRawExtRow
              (by simpa only [List.append_nil] using hExtOom)
            exact ⟨N, setFrontierStore b g oomFrontierMark, "unreachable",
              hN N (Nat.le_refl _), cutOom, hViewEq⟩
  · -- Traps branch
    intro a a' b args tail msg rel hTrap hEnds
    obtain ⟨hHostTrap, cutOom⟩ := hModeTrap rel hTrap hEnds
    have hPinned := store.pinned rel
    have hExh := store.exhausted a' hEnds
    unfold externalFn externalStep at hHostTrap
    dsimp only at hHostTrap
    rw [hPinned] at hHostTrap
    cases hDec : decodePhysicalLanes 0 op.signature.params.toList args with
    | error e =>
      exfalso
      simp only [hDec, trap] at hHostTrap
      obtain ⟨rfl, _⟩ := HostResult.Trap.inj hHostTrap
      have hNR := decodePhysicalLanes_error_not_runtime hDec
      rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩
      · exact (hNR _ (Option.some.inj hF)).elim
      · exact (hNR _ (Option.some.inj hF)).elim
    | ok lanes =>
      rw [hDec] at hHostTrap
      have hDec3 : decodePhysicalLanes 0 [.object, .tobject, .tobject] args = .ok lanes := by
        simpa [op, hParams] using hDec
      obtain ⟨ws, wb, we, rfl, rfl⟩ := decodePhysicalLanes_three_i32 hDec3
      have hMapEq : (List.toArray [LaneValue.word32 ws, .word32 wb, .word32 we]).map ConcreteValue.ofLaneValue =
          #[.word32 ws, .word32 wb, .word32 we] := by simp [ConcreteValue.ofLaneValue]
      have hTC : TypedCall mod tables ``String.Pos.Raw.extract #[.word32 ws, .word32 wb, .word32 we]
          a.host.runtime.heap := by
        by_contra hNot
        simp only [ConcreteExternalImpl.invoke, concreteExternalRequest, hostedServices,
          typedTarget, op, hOrd, hMapEq, hNot, Bool.false_eq_true, ↓reduceIte,
          Bind.bind, Except.bind, pure, Except.pure, trap] at hHostTrap
        obtain ⟨rfl, _⟩ := HostResult.Trap.inj hHostTrap
        rcases hExh with ⟨_, hF⟩ | ⟨_, hF⟩ <;> simp [ConcreteError.toTrap] at hF
      obtain ⟨t, str, bp, ep, hSpec, am, lS, cS, hdrS, hResMem, hStrAt, hRepB, hRepE,
          hBlocks, hCellS, hLvS, hMapS, hReadS, hExtS, hAllocGeS, hHostEq⟩ := unpackHost rel hTC
      set out := String.Pos.Raw.extract str ⟨bp⟩ ⟨ep⟩
      have hOutLenEq : (stringUtf8Bytes out).length = out.utf8ByteSize := stringUtf8Bytes_length out
      have hSpecExt := extractSliceBounds_spec str bp ep
      dsimp only at hSpecExt
      obtain ⟨hSpecLen, hSpecPos, _⟩ := hSpecExt
      obtain ⟨hdrStrW, hSH⟩ := hStrAt
      have hOutLeS : out.utf8ByteSize ≤ str.utf8ByteSize := by
        by_cases h0 : out.utf8ByteSize = 0
        · omega
        · have hPos : (extractSliceBounds str bp ep).2 > 0 := by
            change out.utf8ByteSize = (extractSliceBounds str bp ep).2 at hSpecLen; omega
          have ⟨_, hLe⟩ := hSpecPos hPos
          change out.utf8ByteSize = (extractSliceBounds str bp ep).2 at hSpecLen; omega
      have hFitsCap : out.utf8ByteSize ≤ UInt32.size - (headerBytes + target.heapAlignment) :=
        Nat.le_trans hOutLeS hSH.lenFits
      have hShort : (stringUtf8Bytes out).length ≤ maxImmediatePayload := by
        rw [hOutLenEq]; exact Nat.le_trans hOutLeS hSH.short
      have hBytesSmall : (stringUtf8Bytes out).length < UInt32.size := by
        rw [hOutLenEq]; have : headerBytes = 32 := rfl; have : target.heapAlignment = 8 := rfl
        have : UInt32.size = 4294967296 := rfl; omega
      have hAllocSmall : align8 (headerBytes + (stringUtf8Bytes out).length) < UInt32.size := by
        rw [hOutLenEq]; have : headerBytes = 32 := rfl; have : target.heapAlignment = 8 := rfl
        have : UInt32.size = 4294967296 := rfl; unfold align8; omega
      have hHostErr : ∃ err, allocateIn (allocateString · out)
          a.host.runtime.heap.released a.host.runtime.heap = .error err := by
        cases hA : allocateIn (allocateString · out) a.host.runtime.heap.released a.host.runtime.heap with
        | error err => exact ⟨err, rfl⟩
        | ok triple =>
          exfalso
          simp only [ConcreteExternalImpl.invoke, concreteExternalRequest, hostedServices,
            typedTarget, op, hOrd, hMapEq, hTC, Bool.false_eq_true, ↓reduceIte, hHostEq, answerIn,
            Primitives.place, show (allocateLeaf · (.string out)) = (allocateString · out) from rfl,
            hA, ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType,
            show (Fir.Wasm.ValueType.i32 == Fir.Wasm.ValueType.i32) = true from rfl,
            Bind.bind, Except.bind, pure, Except.pure] at hHostTrap
          cases hHostTrap
      rcases extract_allocBlock_dispatch store.allocating rel hAllocAd hAllocNotImp hAllocFound
          hMem32 hBlocks hCellS hLvS hMapS hReadS hExtS hShort hAllocSmall with
        ⟨_, _, _, _, hAllocIn, _⟩ | ⟨_, _, hAllocOom, _, hViewEq⟩
      · obtain ⟨err, hErr⟩ := hHostErr
        rw [hAllocIn] at hErr; cases hErr
      · have hCapOom : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel nMod capIdx b
              [.i32 (UInt32.ofNat out.utf8ByteSize), .i32 (UInt32.ofNat out.utf8ByteSize)] {} =
              .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
          have hO := stringAllocateCapacity_oom_runs (tail := []) hClosed hOomCall hExpCall hAllocCall
            hCapAd hCapRow hExpAd hExpRow (le_refl _) hFitsCap
            (by simpa only [hOutLenEq] using hAllocOom)
          simpa only [List.append_nil] using hO
        have hStrAllocOom : ∃ N, ∀ fuel ≥ N,
            Wasm.run fuel nMod strAllocIdx b [.i32 (UInt32.ofNat out.utf8ByteSize)] {} =
              .Trap (setFrontierStore b g oomFrontierMark) "unreachable" := by
          have hO := stringAllocate_oom_runs (tail := []) hClosed hCapCall hStrAllocAd hStrAllocRow hCapOom
          simpa only [List.append_nil] using hO
        have hExtOom := extract_oom_runs (tail := []) pos hClosed hValStrCall hLenCall hBndCall
          hStrAllocCall hCopyCall hExpCall hExtAd hExtRow hValStrAd hValStrRow hLenAd hLenRow
          hBndAd hBndRow hExpAd hExpRow hResMem ⟨hdrStrW, hSH⟩ hRepB hRepE hStrAllocOom
        obtain ⟨N, hN⟩ := rawExtract_trap_of_extract (tail := tail) hClosed hExtCall hRawExtAd hRawExtRow
          (by simpa only [List.append_nil] using hExtOom)
        exact ⟨N, setFrontierStore b g oomFrontierMark, "unreachable",
          hN N (Nat.le_refl _), cutOom, hViewEq⟩

/-! ## Section 6: Complete `extractEntry` and 5/5 `withAllStringPosRaw` joint-table entries -/

/-- **Complete unconditional `HelperEntry tablePrimitives tableHostIn` for
`String.Pos.Raw.extract`** across ALL canonical `Nat` bounds, empty and non-empty slices,
free-list reuse with zeroed alignment padding, bump allocation, and marked OOM! -/
noncomputable def extractEntry : HelperEntry tablePrimitives tableHostIn where
  covers m t := ∃ n, t = .declaration n ∧ ExtractTyped m n
  owns t := t = .declaration ``String.Pos.Raw.extract
  owned := by rintro m t ⟨n, rfl, h⟩; rw [h.1]
  make := posRawAllocMakeFor ``String.Pos.Raw.extract
  scratch _ := []
  reserved mem := (List.not_mem_nil mem).elim
  names := by rintro m n ⟨_, eq, h⟩; cases eq; exact allocNames h.toAllocTyped
  ordinary := by rintro m n d attr ⟨_, eq, h⟩ found ext; cases eq; exact allocOrdinary h.toAllocTyped found ext
  free := by
    rintro _ _ _ _ ⟨rfl, _, _, rfl⟩ g mem
    exact posRawAllocGroup_free (.inr (.inr rfl)) g mem
  falls := by
    rintro _ _ _ _ ⟨_, _, rfl, _⟩
    simp [Linker.Falls, Linker.flows, Linker.flowsOne]
  served := {
    total := by rintro m entry tables q h s am w p ⟨_, eq, t⟩; cases eq; exact served_extract.total w p t
    related := by rintro m entry tables q h h' s am args w v p ⟨_, eq, t⟩; cases eq; exact served_extract.related p t }
  installed := extractInstalled
  operates := extractOperates

/-- **All 5/5 `String.Pos.Raw.*` primitives** (`get`, `isValid`, `next`, `prev`, `extract`)
united in a single unconditional `HelperEntry tablePrimitives tableHostIn`! -/
noncomputable def withAllStringPosRaw : HelperEntry tablePrimitives tableHostIn :=
  withStringPosRawRead.union extractEntry (by
    rintro t (⟨n, rfl, h1 | h1⟩ | (h2 | h2)) h3
    · exact absurd (CallTarget.declaration.inj h3) (by rw [h1]; decide)
    · exact absurd (CallTarget.declaration.inj h3) (by rw [h1]; decide)
    · rw [h2] at h3; exact absurd (CallTarget.declaration.inj h3) (by decide)
    · rw [h2] at h3; exact absurd (CallTarget.declaration.inj h3) (by decide))

end FirTalos.Linking.Joint.StringPosRawExtract
