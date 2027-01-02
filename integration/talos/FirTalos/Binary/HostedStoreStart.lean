module

public import FirTalos.Binary.HostedStoreRel
public import FirTalos.Binary.LinkerStart
public import FirTalos.HostedEntry
public import FirTalos.HostedMemRel

/-!
# Initial `HostedStoreRel` on `binaryInitialStore`

The hosted heap masks the private report area, preserves the caller's
live objects and released blocks, and extends to a whole number of pages.
`BinaryBlocks` supplies the canonical headers needed by `MemRel true`
as well as the initial relation between stores.

Only existing hosted globals need distinct slots away from the frontier.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Linking

open Lean Wasm Fir.LeanIR Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.Resident.Reuse
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledTransport FirTalos.Binary.CompiledDecode
open FirTalos.Binary.BinaryPureBridge FirTalos.Linker
open Fir.Wasm.Emit
open FirTalos.Binary.Endless (Observer)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)

/-! ## 1. Sanitizing an arbitrary `BinaryBlocks` heap for the hosted store -/

/-- Build the hosted start `MemoryState` from an arbitrary `BinaryBlocks` caller
memory `ms`: zero the private low range `[0, start)`, preserve every byte in
`[start, ms.memory.size)`, zero-pad to `pages * wasmPageBytes`, and retain
`ms.heapCursor` and `blocks`. -/
def sanitizeStartHeap (start : Nat) (blocks : ReleasedBlockIndex) (ms : MemoryState)
    (pages : Nat) : MemoryState where
  memory := Array.ofFn (n := pages * wasmPageBytes) fun i =>
    if i.val < start then 0 else ms.memory[i.val]?.getD 0
  heapCursor := ms.heapCursor
  released := blocks

@[simp] theorem sanitizeStartHeap_size (start : Nat) (blocks : ReleasedBlockIndex)
    (ms : MemoryState) (pages : Nat) :
    (sanitizeStartHeap start blocks ms pages).memory.size = pages * wasmPageBytes := by
  simp [sanitizeStartHeap]

theorem sanitizeStartHeap_pageAlign (start : Nat) (blocks : ReleasedBlockIndex)
    (ms : MemoryState) (pages : Nat) :
    (sanitizeStartHeap start blocks ms pages).memory.size % wasmPageBytes = 0 := by
  rw [sanitizeStartHeap_size]
  exact Nat.mul_mod_left pages wasmPageBytes

@[simp] theorem sanitizeStartHeap_heapCursor (start : Nat) (blocks : ReleasedBlockIndex)
    (ms : MemoryState) (pages : Nat) :
    (sanitizeStartHeap start blocks ms pages).heapCursor = ms.heapCursor := rfl

@[simp] theorem sanitizeStartHeap_released (start : Nat) (blocks : ReleasedBlockIndex)
    (ms : MemoryState) (pages : Nat) :
    (sanitizeStartHeap start blocks ms pages).released = blocks := rfl

theorem sanitizeStartHeap_getElem?_low {start : Nat} {blocks : ReleasedBlockIndex}
    {ms : MemoryState} {pages x : Nat}
    (hLow : x < start) (hLt : x < pages * wasmPageBytes) :
    (sanitizeStartHeap start blocks ms pages).memory[x]? = some 0 := by
  simp [sanitizeStartHeap, hLt, hLow]

theorem sanitizeStartHeap_getElem?_high {start : Nat} {blocks : ReleasedBlockIndex}
    {ms : MemoryState} {pages x : Nat}
    (hHigh : start ≤ x) (hLt : x < pages * wasmPageBytes) :
    (sanitizeStartHeap start blocks ms pages).memory[x]? = some (ms.memory[x]?.getD 0) := by
  have hNotLow : ¬ x < start := Nat.not_lt.mpr hHigh
  simp [sanitizeStartHeap, hLt, hNotLow]

theorem sanitizeStartHeap_getElem?_inBounds {start : Nat} {blocks : ReleasedBlockIndex}
    {ms : MemoryState} {pages x : Nat}
    (hHigh : start ≤ x) (hLt : x < ms.memory.size)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    (sanitizeStartHeap start blocks ms pages).memory[x]? = ms.memory[x]? := by
  rw [sanitizeStartHeap_getElem?_high hHigh (Nat.lt_of_lt_of_le hLt hSizeLe)]
  simp [Array.getElem?_eq_getElem hLt]

theorem sanitizeStartHeap_readByte_inBounds {start : Nat} {blocks : ReleasedBlockIndex}
    {ms : MemoryState} {pages x : Nat}
    (hHigh : start ≤ x) (hLt : x < ms.memory.size)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    (sanitizeStartHeap start blocks ms pages).memory.readByte x = ms.memory.readByte x :=
  readByte_of_get (sanitizeStartHeap_getElem?_inBounds hHigh hLt hSizeLe) hLt

theorem sanitizeStartHeap_frontierInvariant {start : Nat} {blocks : ReleasedBlockIndex}
    {ms : MemoryState} {pages : Nat}
    (hFront : ms.FrontierInvariant)
    (hStartLe : start ≤ ms.heapCursor)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    (sanitizeStartHeap start blocks ms pages).FrontierInvariant where
  cursorAligned := hFront.cursorAligned
  cursorInBounds := by
    rw [sanitizeStartHeap_heapCursor, sanitizeStartHeap_size]
    exact Nat.le_trans hFront.cursorInBounds hSizeLe
  unusedZero := by
    intro addr hGe hLt
    rw [sanitizeStartHeap_heapCursor] at hGe
    rw [sanitizeStartHeap_size] at hLt
    rw [sanitizeStartHeap_getElem?_high (Nat.le_trans hStartLe hGe) hLt]
    by_cases hIn : addr < ms.memory.size
    · rw [hFront.unusedZero addr hGe hIn]
      rfl
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hIn)]
      rfl

/-- `sanitizeStartHeap` preserves `HeapRel` whenever all live objects and the
heap frontier lie at or above `start` and `pages * wasmPageBytes` covers
`ms.memory.size`. -/
theorem sanitizeStartHeap_heapRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {ms : MemoryState} {addrMap : AddrMap} {start pages : Nat}
    {blocks : ReleasedBlockIndex}
    (rel : HeapRel tables h ms addrMap)
    (hStartLe : start ≤ ms.heapCursor)
    (hAddrs : ∀ l c a, h[l]? = some c → c.live = true → addrMap l = some a → start ≤ a.value)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    HeapRel tables h (sanitizeStartHeap start blocks ms pages) addrMap := by
  let s := sanitizeStartHeap start blocks ms pages
  have hSize : ms.memory.size ≤ s.memory.size := by
    simpa [s] using hSizeLe
  have hKept {l : Spec.Location} {c : Spec.HeapCell .bits32} {w : Word32}
      (atCell : h[l]? = some c) (live : c.live = true) (map : addrMap l = some w) :
      ∃ r, ms.readLiveHeader w = .ok r ∧ s.readLiveHeader w = .ok r ∧
        CellRel tables s addrMap w c := by
    obtain ⟨w', map', _, cellRel⟩ := rel.live l c atCell live
    cases map.symm.trans map'
    have hAbove : start ≤ w.value := hAddrs l c w atCell live map
    have hFrame : ∀ r, ms.readLiveHeader w = .ok r →
        ∀ x, w.value ≤ x → x < w.value + r.allocationBytes.toNat →
          s.memory.readByte x = ms.memory.readByte x := by
      intro r read x lo hi
      have hExt := (MemoryState.PrefixExtension.readLiveHeader_facts ms w r read).2.2.2.2.2
      exact sanitizeStartHeap_readByte_inBounds (Nat.le_trans hAbove lo)
        (Nat.lt_of_lt_of_le hi hExt) hSizeLe
    have hNext := cellRel.of_bytes_eq (t := s) (AddrMap.Extends.refl _)
      (Nat.le_refl _) hSize hFrame
    obtain ⟨r, read, _⟩ := cellRel
    have hLeast := (MemoryState.PrefixExtension.readLiveHeader_facts ms w r read).2.2.2.1
    exact ⟨r, read,
      readLiveHeader_of_bytes_eq hSize read (fun x lo hi => hFrame r read x lo (by omega)),
      hNext⟩
  refine ⟨sanitizeStartHeap_frontierInvariant rel.frontier hStartLe hSizeLe,
    rel.cursorPos, rel.domainBound, ?_, ?_⟩
  · intro l c atCell live
    obtain ⟨w, map, cls, _⟩ := rel.live l c atCell live
    obtain ⟨_, _, _, cellRel⟩ := hKept atCell live map
    exact ⟨w, map, cls, cellRel⟩
  · intro l₁ l₂ c₁ c₂ w₁ w₂ r₁ r₂ ne at₁ live₁ at₂ live₂ map₁ map₂ read₁ read₂
    obtain ⟨_, before₁, after₁, _⟩ := hKept at₁ live₁ map₁
    obtain ⟨_, before₂, after₂, _⟩ := hKept at₂ live₂ map₂
    cases read₁.symm.trans after₁
    cases read₂.symm.trans after₂
    exact rel.disjoint _ _ _ _ _ _ _ _ ne at₁ live₁ at₂ live₂ map₁ map₂ before₁ before₂

theorem sanitizeStartHeap_liveMappedHeapRel {tables : ClosureTables} {h : Spec.Heap .bits32}
    {ms : MemoryState} {addrMap : AddrMap} {start pages : Nat}
    {blocks : ReleasedBlockIndex}
    (rel : LiveMappedHeapRel tables h ms addrMap)
    (hStartLe : start ≤ ms.heapCursor)
    (hAddrs : ∀ l c a, h[l]? = some c → c.live = true → addrMap l = some a → start ≤ a.value)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    LiveMappedHeapRel tables h (sanitizeStartHeap start blocks ms pages) addrMap :=
  ⟨sanitizeStartHeap_heapRel rel.1 hStartLe hAddrs hSizeLe, rel.2⟩

/-- `sanitizeStartHeap` preserves `Blocks` from any `BinaryBlocks` start. -/
theorem sanitizeStartHeap_blocks {tables : ClosureTables} {h : Spec.Heap .bits32}
    {ms : MemoryState} {addrMap : AddrMap} {start pages : Nat}
    {blocks : ReleasedBlockIndex}
    (rel : HeapRel tables h ms addrMap)
    (free : Blocks blocks h ms addrMap)
    (hAddrs : ∀ l c a, h[l]? = some c → c.live = true → addrMap l = some a → start ≤ a.value)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    Blocks blocks h (sanitizeStartHeap start blocks ms pages) addrMap := by
  let s := sanitizeStartHeap start blocks ms pages
  have hSize : ms.memory.size ≤ s.memory.size := by
    simpa [s] using hSizeLe
  refine ⟨free.fits, free.apart, ?_⟩
  intro b mem l c w hdr atCell live map read
  obtain ⟨w', map', _, old, before, _, _⟩ := rel.live l c atCell live
  cases map.symm.trans map'
  have hLeast := (MemoryState.PrefixExtension.readLiveHeader_facts ms w old before).2.2.2.1
  have hExt := (MemoryState.PrefixExtension.readLiveHeader_facts ms w old before).2.2.2.2.2
  have hAbove := hAddrs l c w atCell live map
  have hKept := readLiveHeader_of_bytes_eq hSize before fun x lo hi =>
    sanitizeStartHeap_readByte_inBounds (Nat.le_trans hAbove lo) (by omega) hSizeLe
  cases read.symm.trans hKept
  exact free.live b mem l c w hdr atCell live map before

/-- `sanitizeStartHeap` preserves `CanonicalFrom low` on live headers. -/
theorem sanitizeStartHeap_canonicalFrom {tables : ClosureTables} {h : Spec.Heap .bits32}
    {ms : MemoryState} {addrMap : AddrMap} {low start pages : Nat}
    {blocks : ReleasedBlockIndex}
    (rel : HeapRel tables h ms addrMap)
    (canon : CanonicalFrom low h ms addrMap)
    (hAddrs : ∀ l c a, h[l]? = some c → c.live = true → addrMap l = some a → start ≤ a.value)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    CanonicalFrom low h (sanitizeStartHeap start blocks ms pages) addrMap := by
  let s := sanitizeStartHeap start blocks ms pages
  have hSize : ms.memory.size ≤ s.memory.size := by
    simpa [s] using hSizeLe
  refine ⟨canon.cursor, ?_⟩
  intro l c w hdr atCell live map read
  obtain ⟨w', map', _, old, before, _, _⟩ := rel.live l c atCell live
  cases map.symm.trans map'
  have hLeast := (MemoryState.PrefixExtension.readLiveHeader_facts ms w old before).2.2.2.1
  have hExt := (MemoryState.PrefixExtension.readLiveHeader_facts ms w old before).2.2.2.2.2
  have hAbove := hAddrs l c w atCell live map
  have hBytes : ∀ off, w.value ≤ off → off < w.value + headerBytes →
      s.memory.readByte off = ms.memory.readByte off := fun off lo hi =>
    sanitizeStartHeap_readByte_inBounds (Nat.le_trans hAbove lo) (by omega) hSizeLe
  have hKept := readLiveHeader_of_bytes_eq hSize before hBytes
  cases read.symm.trans hKept
  obtain ⟨hLo, hExact, hZero⟩ := canon.header l c w hdr atCell live map before
  exact ⟨hLo, exactWords_of_bytes_eq hExact hBytes, hZero⟩

/-- `sanitizeStartHeap` preserves the numbers. -/
theorem sanitizeStartHeap_numbers {tables : ClosureTables} {h : Spec.Heap .bits32}
    {ms : MemoryState} {addrMap : AddrMap} {start pages : Nat} {blocks : ReleasedBlockIndex}
    (rel : HeapRel tables h ms addrMap) (numbers : Numbers h ms addrMap)
    (hAddrs : ∀ l c a, h[l]? = some c → c.live = true → addrMap l = some a → start ≤ a.value)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    Numbers h (sanitizeStartHeap start blocks ms pages) addrMap := by
  refine numbers.of_kept rel fun l c w old atCell live map before => ?_
  have hLeast := (MemoryState.PrefixExtension.readLiveHeader_facts ms w old before).2.2.2.1
  have hExt := (MemoryState.PrefixExtension.readLiveHeader_facts ms w old before).2.2.2.2.2
  have hAbove := hAddrs l c w atCell live map
  exact readLiveHeader_of_bytes_eq (by simpa using hSizeLe) before fun x lo hi =>
    sanitizeStartHeap_readByte_inBounds (Nat.le_trans hAbove lo) (by omega) hSizeLe

/-- For `reuse = false`, `sanitizeStartHeap` satisfies `MemRel false` directly
from `BinaryBlocks` alone. -/
theorem sanitizeStartHeap_memRel_frontier {art : BinaryArtifact}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {ms : MemoryState}
    {addrMap : AddrMap} {pages : Nat}
    (related : BinaryBlocks art blocks h ms addrMap)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    MemRel false (ClosureTables.ofModule art.source) h
      (sanitizeStartHeap (linkedReportFinish art.linked) blocks ms pages) addrMap := by
  obtain ⟨hLow, _, _, hAddrs, _⟩ := related.2 fits
  exact sanitizeStartHeap_heapRel related.1 hLow hAddrs hSizeLe

/-- For `reuse = true`, `sanitizeStartHeap` satisfies `MemRel true` from
`BinaryBlocks` using the canonical headers of its live objects (see
`BinaryBlocks.canonical`). -/
theorem sanitizeStartHeap_memRel_reuse {art : BinaryArtifact}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {ms : MemoryState}
    {addrMap : AddrMap} {pages : Nat}
    (related : BinaryBlocks art blocks h ms addrMap)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus)
    (hSizeLe : ms.memory.size ≤ pages * wasmPageBytes) :
    MemRel true (ClosureTables.ofModule art.source) h
      (sanitizeStartHeap (linkedReportFinish art.linked) blocks ms pages) addrMap := by
  obtain ⟨hLow, _, _, hAddrs, hRelBlocks, _⟩ := related.2 fits
  exact ⟨sanitizeStartHeap_heapRel related.1 hLow hAddrs hSizeLe,
    sanitizeStartHeap_blocks related.1 hRelBlocks.free hAddrs hSizeLe,
    sanitizeStartHeap_canonicalFrom related.1 (related.canonical fits) hAddrs hSizeLe,
    sanitizeStartHeap_numbers related.1 (related.numbers fits) hAddrs hSizeLe⟩

/-- `StateRel` lifts from `BinaryBlocks` to `MemRel false` under `sanitizeStartHeap`. -/
theorem sanitizeStartHeap_stateRel_frontier {art : BinaryArtifact}
    {blocks : ReleasedBlockIndex} {addrMap : AddrMap} {rt : Spec.Runtime .bits32}
    {state : InstanceState} {base : List Spec.Location} {hostAddrs : List Word32}
    {pages : Nat}
    (rel : StateRel (BinaryBlocks art blocks) addrMap rt state base hostAddrs)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus)
    (hSizeLe : state.mem.memory.size ≤ pages * wasmPageBytes) :
    StateRel (MemRel false (ClosureTables.ofModule art.source)) addrMap rt
      { state with mem := sanitizeStartHeap (linkedReportFinish art.linked) blocks state.mem pages }
      base hostAddrs :=
  ⟨sanitizeStartHeap_memRel_frontier rel.heap fits hSizeLe, rel.caches, rel.host⟩

/-- `StateRel` lifts from `BinaryBlocks` to `MemRel true`
under `sanitizeStartHeap`. -/
theorem sanitizeStartHeap_stateRel_reuse {art : BinaryArtifact}
    {blocks : ReleasedBlockIndex} {addrMap : AddrMap} {rt : Spec.Runtime .bits32}
    {state : InstanceState} {base : List Spec.Location} {hostAddrs : List Word32}
    {pages : Nat}
    (rel : StateRel (BinaryBlocks art blocks) addrMap rt state base hostAddrs)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus)
    (hSizeLe : state.mem.memory.size ≤ pages * wasmPageBytes) :
    StateRel (MemRel true (ClosureTables.ofModule art.source)) addrMap rt
      { state with mem := sanitizeStartHeap (linkedReportFinish art.linked) blocks state.mem pages }
      base hostAddrs :=
  ⟨sanitizeStartHeap_memRel_reuse rel.heap fits hSizeLe, rel.caches, rel.host⟩

/-! ## 2. Properties of `binaryInitialStore` on a linked module -/

private theorem linkedReportStart_of_empty_data {source : Fir.Wasm.Module}
    (hData : source.dataSegments = #[]) :
    linkedReportStart source = 1024 := by
  simp [linkedReportStart, hData, align8, heapBase]

private theorem linkedReportFinish_of_empty_data {source : Fir.Wasm.Module}
    (hData : source.dataSegments = #[]) :
    linkedReportFinish source = 66568 := by
  simp [linkedReportFinish, linkedReportStart_of_empty_data hData,
    ResidentPanicReport.reportHeaderBytes, floorReportBytes]

private theorem linkedReportFinish_fits_of_empty_data {source : Fir.Wasm.Module}
    (hData : source.dataSegments = #[]) :
    linkedReportFinish source + floorBytes < wordModulus := by
  rw [linkedReportFinish_of_empty_data hData]
  decide

private theorem initialStore_mem_eq_empty2 {source : Fir.Wasm.Module} {rows : List Wasm.Function}
    (hData : source.dataSegments = #[])
    (hMem : source.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 }) :
    ((translated source rows).initialStore : Store Unit).mem =
      { pages := 2, bytes := fun _ => 0 } := by
  simp [Wasm.Module.initialStore, translated, hMem, hData, Wasm.Mem.empty]

private theorem initialStore_memoryCaps_eq {source : Fir.Wasm.Module} {rows : List Wasm.Function}
    (hMem : source.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 }) :
    ((translated source rows).initialStore : Store Unit).memoryCaps =
      [Wasm.Module.memoryHardCap] := by
  simp [Wasm.Module.initialStore, translated, hMem, ResidentRuntime.residentMemory]

private theorem reportDescriptor_translated_eq {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded source bytes rows decoded)
    (hData : source.dataSegments = #[]) :
    (reportDescriptor (translated source rows)).start = 1024 ∧
    (reportDescriptor (translated source rows)).byteLength = 65544 ∧
    (reportDescriptor (translated source rows)).finish = 66568 := by
  have hDescEq : reportDescriptor (translated source rows) = reportDescriptor decoded :=
    (binary_transport_step d).2.1.symm
  obtain ⟨hStart, hFin⟩ := reportDescriptor_eq_linked d
  rw [hDescEq, hStart, hFin, linkedReportStart_of_empty_data hData,
    linkedReportFinish_of_empty_data hData]
  refine ⟨rfl, ?_, rfl⟩
  simp [reportDescriptor, align8, ResidentPanicReport.reportHeaderBytes, floorReportBytes]

private theorem binaryInitialStore_eq_of_blocks {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    binaryInitialStore (translated art.linked rows) [] init =
      setFrontierStore
        { ((translated art.linked rows).initialStore : Store Unit) with
          mem := resetReportHeader
            (loadMemory ((translated art.linked rows).initialStore : Store Unit).mem init.state.mem)
            (reportDescriptor (translated art.linked rows)) }
        k (UInt32.ofNat init.state.mem.heapCursor) := by
  obtain ⟨hLow, hHigh, hSize, _, _⟩ := related.2 (linkedReportFinish_fits_of_empty_data hData)
  exact binaryInitialStore_eq d.closed setter hLow hHigh
    related.1.frontier.cursorAligned related.1.frontier.cursorInBounds hSize

/-- Page, size, and memory-cap bounds on `binaryInitialStore`. Notice that
`b.mem.pages ≤ b.memoryCap n 0` holds unconditionally because `residentMemory`
has `pagesMax = none` (`memoryCap = 65536`) and `init.state.mem.memory.size ≤ wordModulus`. -/
theorem binaryInitialStore_pages_bounds {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    let n := translated art.linked rows
    let b := binaryInitialStore n [] init
    2 ≤ b.mem.pages ∧
    init.state.mem.memory.size ≤ b.mem.pages * wasmPageBytes ∧
    b.mem.pages ≤ 65536 ∧
    b.mem.pages * wasmPageBytes ≤ UInt32.size ∧
    b.mem.pages ≤ b.memoryCap n 0 := by
  dsimp only
  obtain ⟨_, _, hSize, _, _⟩ := related.2 (linkedReportFinish_fits_of_empty_data hData)
  have hStore := binaryInitialStore_eq_of_blocks d setter hData related
  have hBaseMem := initialStore_mem_eq_empty2 (rows := rows) hData hMem
  have hCaps := initialStore_memoryCaps_eq (rows := rows) hMem
  have hPages : (binaryInitialStore (translated art.linked rows) [] init).mem.pages =
      max 2 ((init.state.mem.memory.size + wasmPageBytes - 1) / wasmPageBytes) := by
    rw [hStore]
    simp [setFrontierStore, resetReportHeader_pages, loadMemory, hBaseMem]
  have hGe2 : 2 ≤ (binaryInitialStore (translated art.linked rows) [] init).mem.pages := by
    rw [hPages]; exact Nat.le_max_left ..
  have hSizeLe : init.state.mem.memory.size ≤
      (binaryInitialStore (translated art.linked rows) [] init).mem.pages * wasmPageBytes := by
    rw [hPages]
    have h1 : (init.state.mem.memory.size + wasmPageBytes - 1) / wasmPageBytes ≤
        max 2 ((init.state.mem.memory.size + wasmPageBytes - 1) / wasmPageBytes) :=
      Nat.le_max_right ..
    have h2 : init.state.mem.memory.size ≤
        ((init.state.mem.memory.size + wasmPageBytes - 1) / wasmPageBytes) * wasmPageBytes := by
      simp only [wasmPageBytes]; omega
    exact Nat.le_trans h2 (Nat.mul_le_mul_right wasmPageBytes h1)
  have hLe65536 : (binaryInitialStore (translated art.linked rows) [] init).mem.pages ≤ 65536 := by
    rw [hPages]
    simp only [wasmPageBytes, wordModulus] at hSize ⊢
    omega
  have hMulLe : (binaryInitialStore (translated art.linked rows) [] init).mem.pages * wasmPageBytes ≤
      UInt32.size := by
    simp only [wasmPageBytes, UInt32.size]
    omega
  have hCapEq : (binaryInitialStore (translated art.linked rows) [] init).memoryCap
      (translated art.linked rows) 0 = 65536 := by
    rw [hStore]
    simp [Wasm.Store.memoryCap, setFrontierStore, hCaps, Wasm.Module.memoryHardCap]
  exact ⟨hGe2, hSizeLe, hLe65536, hMulLe, by rw [hCapEq]; exact hLe65536⟩

/-- Above the report range (`66568 ≤ x`), `binaryInitialStore` has the exact
bytes of `init.state.mem` padded with zeros. -/
theorem binaryInitialStore_bytes_ge_start {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    {x : Nat} (hGe : linkedReportFinish art.linked ≤ x) :
    (binaryInitialStore (translated art.linked rows) [] init).mem.bytes x =
      init.state.mem.memory[x]?.getD 0 := by
  have hStore := binaryInitialStore_eq_of_blocks d setter hData related
  have hBaseMem := initialStore_mem_eq_empty2 (rows := rows) hData hMem
  obtain ⟨_, hLen, hFin⟩ := reportDescriptor_translated_eq d hData
  have hFinishVal : linkedReportFinish art.linked = 66568 := linkedReportFinish_of_empty_data hData
  rw [hStore]
  simp only [setFrontierStore]
  rw [resetReportHeader_bytes (by rw [hLen]; decide) (by rw [hFin]; decide)
    (.inr (by rw [hFin, ← hFinishVal]; exact hGe))]
  simp only [loadMemory, hBaseMem]
  cases init.state.mem.memory[x]? <;> rfl

/-- `binaryInitialStore` satisfies `ZeroTail` unconditionally on any
`BinaryBlocks` start. -/
theorem binaryInitialStore_zeroTail {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    ZeroTail (binaryInitialStore (translated art.linked rows) [] init) := by
  intro x hOut
  obtain ⟨hGe2, hSizeLe, _, _, _⟩ := binaryInitialStore_pages_bounds d setter hData hMem related
  have hFinish : linkedReportFinish art.linked = 66568 := linkedReportFinish_of_empty_data hData
  have hGeStart : linkedReportFinish art.linked ≤ x := by
    rw [hFinish]
    simp only [wasmPageBytes] at hOut
    omega
  rw [binaryInitialStore_bytes_ge_start d setter hData hMem related hGeStart]
  rw [Array.getElem?_eq_none (Nat.le_trans hSizeLe hOut)]
  rfl

/-- `binaryInitialStore` satisfies `ReportImage ... #[]` unconditionally on any
`BinaryBlocks` start because `resetReportHeader` zeroes the report header. -/
theorem binaryInitialStore_reportImage {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {observe : ConcreteExternalEvent → Option Observed}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    ReportImage (translated art.linked rows) observe
      (binaryInitialStore (translated art.linked rows) [] init).mem.bytes #[] := by
  have hStore := binaryInitialStore_eq_of_blocks d setter hData related
  have hBaseMem := initialStore_mem_eq_empty2 (rows := rows) hData hMem
  obtain ⟨hStart, _, hFin⟩ := reportDescriptor_translated_eq d hData
  have hLoadPages : (loadMemory ((translated art.linked rows).initialStore : Store Unit).mem
      init.state.mem).pages ≥ 2 := by
    simp [loadMemory, hBaseMem]
  have hFits : (reportDescriptor (translated art.linked rows)).finish ≤
      (loadMemory ((translated art.linked rows).initialStore : Store Unit).mem init.state.mem).pages *
        wasmPageBytes := by
    rw [hFin]
    simp only [wasmPageBytes]
    omega
  have hMemEq : (binaryInitialStore (translated art.linked rows) [] init).mem =
      ((loadMemory ((translated art.linked rows).initialStore : Store Unit).mem init.state.mem).write32
        (UInt32.ofNat (reportDescriptor (translated art.linked rows)).start) 0).write32
        (UInt32.ofNat ((reportDescriptor (translated art.linked rows)).start +
          ResidentPanicReport.overflowOffset)) 0 := by
    rw [hStore]
    simp [setFrontierStore, resetReportHeader, hFits]
  refine ReportImage.empty ?_ ?_
  · rw [hMemEq, hStart]
    simp [Wasm.Mem.read32, Wasm.Mem.write32, ResidentPanicReport.overflowOffset]
  · rw [hMemEq, hStart]
    simp [Wasm.Mem.read32, Wasm.Mem.write32, ResidentPanicReport.overflowOffset]

/-- `sanitizeStartHeap` mirrors the linear memory of `binaryInitialStore`. -/
theorem binaryInitialStore_mirrors {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    let n := translated art.linked rows
    let b := binaryInitialStore n [] init
    let s := sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem b.mem.pages
    let t : MemoryState := { memory := readLinearMemory b.mem, heapCursor := init.state.mem.heapCursor }
    ResidentMemoryRel t b.mem ∧
    Mirrors (linkedReportFinish art.linked) s t := by
  dsimp only
  let n := translated art.linked rows
  let b := binaryInitialStore n [] init
  let s := sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem b.mem.pages
  let t : MemoryState := { memory := readLinearMemory b.mem, heapCursor := init.state.mem.heapCursor }
  obtain ⟨hLow, _, _, _, hRelBlocks, _⟩ := related.2 (linkedReportFinish_fits_of_empty_data hData)
  obtain ⟨_, hSizeLe, _, hMulLe, _⟩ := binaryInitialStore_pages_bounds d setter hData hMem related
  have hRes : ResidentMemoryRel t b.mem := {
    size_eq := by simp [t, readLinearMemory]
    size_le := by simpa [t, readLinearMemory] using hMulLe
    byte_eq := fun addr hIn => by simp [t, readLinearMemory]
  }
  have hTFront : t.FrontierInvariant := {
    cursorAligned := related.1.frontier.cursorAligned
    cursorInBounds := by
      show init.state.mem.heapCursor ≤ (readLinearMemory b.mem).size
      rw [show (readLinearMemory b.mem).size = b.mem.pages * wasmPageBytes by simp [readLinearMemory]]
      exact Nat.le_trans related.1.frontier.cursorInBounds hSizeLe
    unusedZero := fun addr hGe hLt => by
      change (readLinearMemory b.mem)[addr]? = some 0
      have hLtPages : addr < b.mem.pages * wasmPageBytes := by
        simpa [t, readLinearMemory] using hLt
      rw [show (readLinearMemory b.mem)[addr]? = some (b.mem.bytes addr) by
        simp [readLinearMemory, hLtPages]]
      rw [binaryInitialStore_bytes_ge_start d setter hData hMem related (Nat.le_trans hLow hGe)]
      by_cases hIn : addr < init.state.mem.memory.size
      · rw [related.1.frontier.unusedZero addr hGe hIn]; rfl
      · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hIn)]; rfl
  }
  have hMir : Mirrors (linkedReportFinish art.linked) s t := {
    bytes := fun x hOwn hLt => by
      have hLtPages : x < b.mem.pages * wasmPageBytes := by
        simpa [s] using hLt
      rw [sanitizeStartHeap_getElem?_high hOwn.1 hLtPages]
      change (readLinearMemory b.mem)[x]? = some (init.state.mem.memory[x]?.getD 0)
      rw [show (readLinearMemory b.mem)[x]? = some (b.mem.bytes x) by
        simp [readLinearMemory, hLtPages]]
      rw [binaryInitialStore_bytes_ge_start d setter hData hMem related hOwn.1]
    size := by simp [s, t, readLinearMemory]
    cursor := rfl
    frontier := hTFront
    low := fun x hLowX v hGot => by
      have hLtPages : x < b.mem.pages * wasmPageBytes := by
        have hLt := (Array.getElem?_eq_some_iff.mp hGot).1
        simpa [s] using hLt
      rw [sanitizeStartHeap_getElem?_low hLowX hLtPages] at hGot
      exact (Option.some.inj hGot).symm
    aligned := linkedReportFinish_mod art.linked
    least := hRelBlocks.lists.least
  }
  exact ⟨hRes, hMir⟩

/-- `StoreView` holds between any hosted store `a₀` carrying `sanitizeStartHeap`
and `binaryInitialStore (translated art.linked rows) [] init`. -/
theorem binaryInitialStore_storeView {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {a₀ : Store Host}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hHeap : a₀.host.runtime.heap =
      sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem
        (binaryInitialStore (translated art.linked rows) [] init).mem.pages) :
    StoreView (linkedReportFinish art.linked) k a₀
      (binaryInitialStore (translated art.linked rows) [] init) := by
  obtain ⟨hLists, hFront⟩ :=
    binaryInitialStore_ready d setter (linkedReportFinish_fits_of_empty_data hData) related
  obtain ⟨hRes, hMir⟩ := binaryInitialStore_mirrors d setter hData hMem related
  refine ⟨⟨_, hRes, ?_⟩, ?_, ?_⟩
  · rw [hHeap]; exact hMir
  · rw [hHeap]; exact hLists
  · rw [hHeap]; exact hFront.global

/-- Non-frontier globals agree after `binaryInitialStore` whenever `a₀`'s globals
match `n.initialStore.globals` via `T.global` and stay disjoint from the
frontier global `k` on `a₀`'s finite global range. -/
theorem binaryInitialStore_globals_transport {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table} {a₀ : Store Host}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hGlobals : ∀ i v, T.live i → a₀.globals.globals[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v)
    (hSep : ∀ i, T.live i → i < a₀.globals.globals.length → T.global i ≠ k) :
    ∀ i v, T.live i → a₀.globals.globals[i]? = some v →
      (binaryInitialStore (translated art.linked rows) [] init).globals.globals[T.global i]? = some v := by
  intro i v alive hAt
  have hLt : i < a₀.globals.globals.length := (List.getElem?_eq_some_iff.mp hAt).1
  rw [binaryInitialStore_eq_of_blocks d setter hData related]
  simp only [setFrontierStore]
  rw [List.getElem?_set_ne (Ne.symm (hSep i alive hLt))]
  exact hGlobals i v alive hAt

/-! ## 3. Main initial `HostedStoreRel`, `ObserverView`, and `Related` theorems -/

/-- Main initial-store theorem: on ANY `BinaryBlocks` start (arbitrary live heap
and arbitrary released blocks), `HostedStoreRel` holds between a hosted store
`a₀` carrying `sanitizeStartHeap` and `binaryInitialStore (translated art.linked rows) [] init`. -/
theorem binaryInitialStore_hostedStoreRel {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed} {a₀ : Store Host}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hHeap : a₀.host.runtime.heap =
      sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem
        (binaryInitialStore (translated art.linked rows) [] init).mem.pages)
    (hWorld : a₀.host.runtime.world = init.world)
    (hTrace : a₀.host.runtime.trace = #[])
    (hDispatch : a₀.host.closureDispatch = dispatch)
    (hDescriptors : a₀.host.closureDescriptors = descriptors)
    (hNoFailure : a₀.host.failure? = none)
    (hGlobals : ∀ i v, T.live i → a₀.globals.globals[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v)
    (hDistinct : ∀ i j, T.live i → T.live j → i < a₀.globals.globals.length → j < a₀.globals.globals.length →
      T.global i = T.global j → i = j)
    (hSep : ∀ i, T.live i → i < a₀.globals.globals.length → T.global i ≠ k) :
    HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) k
      init.world dispatch descriptors (ReportImage (translated art.linked rows) observe)
      a₀ (binaryInitialStore (translated art.linked rows) [] init) := by
  obtain ⟨hLow, _, _, _, hRelBlocks, _⟩ := related.2 (linkedReportFinish_fits_of_empty_data hData)
  obtain ⟨_, hSizeLe, _, _, hCap⟩ := binaryInitialStore_pages_bounds d setter hData hMem related
  refine {
    store := binaryInitialStore_storeView d setter hData hMem related hHeap
    startBase := linkedReportFinish_ge_heapBase art.linked
    startLe := by rw [hHeap]; exact hLow
    releasedAbove := by rw [hHeap]; exact hRelBlocks.above
    frontier := by
      rw [hHeap]
      exact sanitizeStartHeap_frontierInvariant related.1.frontier hLow hSizeLe
    pageAlign := by
      rw [hHeap]
      exact sanitizeStartHeap_pageAlign ..
    zeroTail := binaryInitialStore_zeroTail d setter hData hMem related
    cap := hCap
    separate := hSep
    distinct := hDistinct
    globals := binaryInitialStore_globals_transport d setter hData related hGlobals hSep
    world := hWorld
    low := by
      rw [hTrace]
      exact binaryInitialStore_reportImage d setter hData hMem related
    dispatchEq := hDispatch
    descriptorsEq := hDescriptors
    noFailure := hNoFailure
  }

/-- Compiled-artifact specialization: for every artifact produced by
`compileBinaryArtifact`, `Linker.compiled_frontierSetter` provides the
frontier global `k` and `HeapStart art.linked k`, discharging `setter`,
`dataSegments = #[]`, and `memory = some { residentMemory with pagesMin := 2 }`
automatically. -/
theorem compiled_hostedStoreRel_start {program : Fir.LeanIR.ImpureProgram}
    {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit} {T : Table}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed} {a₀ : Store Host}
    (ok : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hHeap : a₀.host.runtime.heap =
      sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem
        (binaryInitialStore (translated art.linked rows) [] init).mem.pages)
    (hWorld : a₀.host.runtime.world = init.world)
    (hTrace : a₀.host.runtime.trace = #[])
    (hDispatch : a₀.host.closureDispatch = dispatch)
    (hDescriptors : a₀.host.closureDescriptors = descriptors)
    (hNoFailure : a₀.host.failure? = none)
    (hGlobals : ∀ i v, T.live i → a₀.globals.globals[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v)
    (hDistinct : ∀ i j, T.live i → T.live j → i < a₀.globals.globals.length → j < a₀.globals.globals.length →
      T.global i = T.global j → i = j)
    (hSep : ∀ k, HeapStart art.linked k → ∀ i, T.live i → i < a₀.globals.globals.length → T.global i ≠ k) :
    ∃ k, HeapStart art.linked k ∧
      HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) k
        init.world dispatch descriptors (ReportImage (translated art.linked rows) observe)
        a₀ (binaryInitialStore (translated art.linked rows) [] init) := by
  obtain ⟨k, setter, hStart⟩ := compiled_frontierSetter ok d
  exact ⟨k, hStart, binaryInitialStore_hostedStoreRel d setter hStart.data hStart.memory related
    hHeap hWorld hTrace hDispatch hDescriptors hNoFailure hGlobals hDistinct (hSep k hStart)⟩

/-! ## 4. The warm start -/

open FirTalos.HostedSteps (initializationFailure)
open FirTalos.HostedSteps (initializeCacheSlot)
open FirTalos.HostedSteps (initializeCacheSlots)

private theorem initializeCacheSlots_failed (caches : List (Name × ConcreteValue)) :
    ∀ (declarations : List (Name × AbiKind)) (store : Store Host) (index : Nat), store.host.failure?.isSome = true →
      initializeCacheSlots store declarations caches index = store
  | [], _, _, _ => rfl
  | (_, _) :: _, _, _, failed => by rw [initializeCacheSlots, ite_eq_left failed]

/-- An initialization that does not fail puts the caches in the slots of the declared constants, as `installSlots`
does, and changes besides only the host's record of the constants. -/
theorem initializeCacheSlots_installed (caches : List (Name × ConcreteValue)) :
    ∀ (declarations : List (Name × AbiKind)) (store : Store Host) (index : Nat),
      (initializeCacheSlots store declarations caches index).host.failure? = none →
      ∃ record, initializeCacheSlots store declarations caches index =
        { store with
          globals := ⟨installSlots caches (declarations.map Prod.fst) index store.globals.globals⟩
          host := { store.host with runtime := { store.host.runtime with globals := record } } }
  | [], store, _, _ => ⟨store.host.runtime.globals, rfl⟩
  | (name, kind) :: rest, store, index, clean => by
    rw [initializeCacheSlots] at clean ⊢
    split at clean
    · next failed => rw [clean] at failed; cases failed
    · next ok =>
      rw [ite_eq_right ok]
      dsimp only at clean ⊢
      obtain ⟨record, eq⟩ := initializeCacheSlots_installed caches rest _ _ clean
      rw [eq]
      simp only [List.map_cons, installSlots]
      cases found : caches.lookup name with
      | none => exact ⟨record, rfl⟩
      | some value =>
        rw [found] at clean
        dsimp only at clean ⊢
        unfold initializeCacheSlot at clean ⊢
        dsimp only at clean ⊢
        split at clean
        · rw [initializeCacheSlots_failed _ _ _ _ rfl] at clean; cases clean
        · split at clean
          · rw [initializeCacheSlots_failed _ _ _ _ rfl] at clean; cases clean
          · next lane _ globals written =>
            exact ⟨record, rfl⟩

/-- A hosted start that does not fail is the start with empty slots, with the caches installed. -/
theorem initializeInstance_installed {art : HostedArtifact} {init : TargetInit} {externals : ConcreteExternalImpl}
    (ready : (initializeInstance art init externals).host.failure? = none) :
    ∃ record, initializeInstance art init externals =
      { entryStore art init externals with
        globals := ⟨installSlots init.state.caches ((cacheDeclarations art.symbolic).map Prod.fst) 0
          (entryStore art init externals).globals.globals⟩
        host := { (entryStore art init externals).host with
          runtime := { (entryStore art init externals).host.runtime with globals := record } } } :=
  initializeCacheSlots_installed _ _ _ _ ready

/-- A hosted start has as many globals as the module. -/
theorem initializeInstance_globals_length {art : HostedArtifact} {init : TargetInit} {externals : ConcreteExternalImpl}
    (ready : (initializeInstance art init externals).host.failure? = none) :
    (initializeInstance art init externals).globals.globals.length =
      (art.adapted.wasmModule.initialStore : Store Host).globals.globals.length := by
  obtain ⟨record, eq⟩ := initializeInstance_installed ready
  rw [eq]
  exact installSlots_length ..

/-- The hosted module has the two globals of each of its constants. -/
theorem hosted_slots_range (hosted : HostedArtifact) :
    2 * (cacheDeclarations hosted.symbolic).length ≤
      (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length := by
  have valid := FirTalos.Correctness.adapt_source_valid hosted.adaptedFromSource
  obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout hosted.adaptedFromSource
  have kinds := cacheGlobalKinds_size valid
  have declared : (cacheDeclarations hosted.symbolic).length ≤ hosted.symbolic.initializers.size := by
    unfold cacheDeclarations
    exact (List.length_filterMap_le _ _).trans (Nat.le_of_eq (Array.length_toList ..))
  rw [layout]
  simp only [Wasm.Module.initialStore, globalDecls, List.length_map, List.length_append, Array.length_toList]
  omega

/-- **The warm start.** The hosted instance with the caller's caches in the slots of its constants is related to the
binary with the same caches in its own slots. The premises on the globals are those of the start with empty slots.
`places` says where the slots are. -/
theorem compiled_hostedStoreRel_warm {program : Fir.LeanIR.ImpureProgram}
    {entries : Array Name} {art : BinaryArtifact} {hosted : HostedArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init input : TargetInit} {T : Table} {externals : ConcreteExternalImpl} {slots : List Name}
    {observe : ConcreteExternalEvent → Option Observed}
    (ok : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap)
    (hHeap : input.state.mem =
      sanitizeStartHeap (linkedReportFinish art.linked) blocks init.state.mem
        (binaryInitialStore (translated art.linked rows) [] init).mem.pages)
    (hWorld : input.world = init.world) (hCaches : input.state.caches = init.state.caches)
    (ready : (initializeInstance hosted input externals).host.failure? = none)
    (places : SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) slots)
    (hGlobals : ∀ i v, T.live i → (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v)
    (hDistinct : ∀ i j, T.live i → T.live j →
      i < (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length →
      j < (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length →
      T.global i = T.global j → i = j)
    (hSep : ∀ k, HeapStart art.linked k → ∀ i, T.live i →
      i < (hosted.adapted.wasmModule.initialStore : Store Host).globals.globals.length → T.global i ≠ k) :
    ∃ k, HeapStart art.linked k ∧
      HostedStoreRel (translated art.linked rows) T (linkedReportFinish art.linked) k
        init.world (closureDispatch hosted.symbolic) (closureDescriptors hosted.symbolic)
        (ReportImage (translated art.linked rows) observe)
        (initializeInstance hosted input externals) (binaryInitialStore (translated art.linked rows) slots init) := by
  obtain ⟨k, hStart, rel⟩ := compiled_hostedStoreRel_start (a₀ := entryStore hosted input externals)
    (dispatch := closureDispatch hosted.symbolic) (descriptors := closureDescriptors hosted.symbolic)
    (observe := observe) (T := T) (init := init) ok d related
    (by rw [← hHeap]; rfl) hWorld rfl rfl rfl rfl hGlobals hDistinct hSep
  obtain ⟨record, eq⟩ := initializeInstance_installed ready
  refine ⟨k, hStart, ?_⟩
  rw [binaryInitialStore_installed, eq, ← hCaches]
  exact hostedStoreRel_installed rel places (by rw [List.length_map]; exact hosted_slots_range hosted) rfl rfl rfl rfl rfl rfl rfl

/-- The start of a compiled binary has the globals of the linked module, with or without filled slots. -/
theorem compiled_start_globals_length {program : Fir.LeanIR.ImpureProgram} {entries : Array Name} {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap} {init : TargetInit}
    (ok : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (related : BinaryBlocks art blocks h init.state.mem addrMap) (slots : List Name) :
    (binaryInitialStore (translated art.linked rows) slots init).globals.globals.length =
      art.linked.cacheGlobalKinds.size + art.linked.globals.size := by
  obtain ⟨k, setter, hStart⟩ := compiled_frontierSetter ok d
  rw [binaryInitialStore_installed]
  show (installSlots _ _ _ _).length = _
  rw [installSlots_length, binaryInitialStore_eq_of_blocks d setter hStart.data related]
  simp [setFrontierStore, Wasm.Module.initialStore, translated, globalDecls]

end FirTalos.Linking
