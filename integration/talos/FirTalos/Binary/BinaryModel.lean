import FirTalos.Binary.CompiledTransport
import FirTalos.Binary.CompiledEntry
import FirTalos.ConcreteResidentMemory
import FirTalos.HostedModel

/-!
# Tier 3 binary target model

Concrete decoded-Wasm execution semantics and `TargetModel` laws for closed
`.wasm` binaries (`Fir.Compiler.Contract.binaryBackend`).

Design invariants:
1. `binaryRuns` and `binaryValidCut` inspect **only** `art.bytes`: they decode
   the binary via `WasmBinaryDecoder.decodeWasmModule`, derive the resident
   panic-report range from the decoded module's memory data segments, initialize
   Talos linear memory and allocator frontier, execute `Wasm.run` with an empty
   host environment (`{}`), and drain committed panic-report records (turning
   the overflow flag into `Behavior.exhausted` with `ResourceKind.other "panic report"`).
2. `BytesOnlyRuns binaryModel` therefore holds by construction.
3. `binarySlots`, `binaryClosures`, and `binaryHeapRel` project source-level
   metadata from `art.linked`, matching `HostedModel`. Because core `.wasm`
   binaries carry no global name section, `BytesOnlyRuns` together with
   `TargetModel.slotted` forces `binaryRuns` not to fabricate new cache slot
   names beyond `init.state.caches`; multi-call caching of newly filled internal
   lazy constants requires either a name-carrying section or a slot-free ABI.
4. `binaryImports` decodes imports strictly from `art.bytes`, discharging
   `SelfContained binaryModel` via `CompilerImports.binaryBackend_selfContained`.
5. `binary_transport_step`, `binaryRuns_eq_translated`, and `binaryRuns_eq_adapted`
   connect `binaryRuns` on `art.bytes` directly to `moduleRuns` on
   `CompiledTransport.translated art.linked rows` (and `adapted.wasmModule` when
   `FirTalos.adapt` accepts `art.linked`) via `CompiledTransport`.
-/

set_option autoImplicit false

namespace FirTalos.Binary.BinaryModel

open Lean
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode
  FirTalos.Binary.CompiledTransport FirTalos.Binary.CompilerImports

/-! ## 1. Binary backend metadata and heap relation -/

/-- The Tier 3 binary backend instantiated with decoded typed export lookup. -/
abbrev typedBinaryBackend : TargetBackend .bits32 :=
  Fir.Compiler.Contract.binaryBackend CompiledDecode.typedExportLookup

/-- Constants with a cache slot in the linked symbolic module. -/
def binarySlots (art : BinaryArtifact) : List Name :=
  (cacheDeclarations art.linked).map Prod.fst

/-- Closure shapes packed by the linked symbolic module. -/
def binaryClosures (art : BinaryArtifact) : List (Name × Array AbiKind) :=
  moduleClosures art.linked

/-- Function imports expected by the decoded `.wasm` binary (bytes-only). -/
def binaryImports (art : BinaryArtifact) : List Name :=
  decodedImportNames Lean.Name.mkSimple art.bytes

/-- Live-mapped heap relation parameterized by the linked module's closure tables. -/
def binaryHeapRel (art : BinaryArtifact) : HeapRelation :=
  LiveMappedHeapRel (ClosureTables.ofModule art.linked)

theorem binaryHeapRel_mapped {art : BinaryArtifact} {h : Spec.Heap .bits32}
    {mem : MemoryState} {addrMap : AddrMap} {l : Spec.Location}
    (rel : binaryHeapRel art h mem addrMap) (live : Spec.LiveAt h l) :
    ∃ addr, addrMap l = some addr ∧ addr.classify = .heap :=
  HeapRel.mapped rel.1 live

theorem binaryHeapRel_represents {art : BinaryArtifact} {m : Spec.Module}
    {rt : Spec.Runtime .bits32} {roots : Spec.Roots}
    (own : Spec.Ownership m rt roots Spec.noSlots)
    (small : heapBytes rt.heap ≤ floorBytes)
    (known : ∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true →
      Known (binaryClosures art) c.object) :
    ∃ mem addrMap, binaryHeapRel art rt.heap mem addrMap :=
  liveMappedHeap_represents (ClosureTables.ofModule_cover art.linked) own small known

/-! ## 2. Resident panic-report range and linear memory conversion -/

/-- Start offset of the resident panic-report range, computed purely from the
decoded module's linear memory data segments. -/
def reportRangeStart (m : Wasm.Module) : Nat :=
  let low := match m.memory with
    | none => heapBase
    | some decl =>
      decl.data.foldl (fun acc seg =>
        match seg.offset with
        | some off => max acc (off.toNat + seg.bytes.length)
        | none => acc) heapBase
  align8 low

/-- Resident panic-report descriptor derived purely from a decoded `Wasm.Module`. -/
def reportDescriptor (m : Wasm.Module) : ResidentPanicReport.Descriptor where
  start := reportRangeStart m
  byteLength := align8 (ResidentPanicReport.reportHeaderBytes + floorReportBytes)

theorem reportDescriptor_eq_of_memory_eq {m₁ m₂ : Wasm.Module}
    (hMem : m₁.memory = m₂.memory) :
    reportDescriptor m₁ = reportDescriptor m₂ := by
  simp [reportDescriptor, reportRangeStart, hMem]

open private alignUp segmentEnd from Fir.Wasm.Emit.ResidentPanicReport

private theorem alignUp_eq_align8 (value : Nat) : alignUp value = align8 value := by
  simp [alignUp, align8, target]

private theorem foldl_dataSegments_eq (segments : Array Fir.Wasm.DataSegment) (init : Nat) :
    (segments.toList.map FirTalos.dataSegment).foldl
        (fun acc seg => match seg.offset with
          | some off => max acc (off.toNat + seg.bytes.length)
          | none => acc) init =
      segments.foldl (fun low segment => max low (segmentEnd segment)) init := by
  rw [← Array.foldl_toList, List.foldl_map]
  rfl

/-- On any decoded compiled module, `reportDescriptor decoded` equals the exact
`ResidentPanicReport.Descriptor` computed by `ResidentPanicReport.place`. -/
theorem reportDescriptor_eq_residentPlace {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    {desc : ResidentPanicReport.Descriptor}
    (d : Decoded source bytes rows decoded)
    (placed : ResidentPanicReport.place { capacity := floorReportBytes } source.dataSegments =
      .ok desc) :
    reportDescriptor decoded = desc := by
  obtain ⟨memDecl, hMem⟩ := Option.isSome_iff_exists.mp d.hasMemory
  have hDecMem : decoded.memory = some {
      pagesMin := memDecl.pagesMin
      pagesMax := memDecl.pagesMax
      data := source.dataSegments.toList.map FirTalos.dataSegment } := by
    rw [d.layout.memory, hMem]
    rfl
  unfold ResidentPanicReport.place at placed
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at placed
  split at placed
  · cases placed
    have hMax : max heapBase 0 = heapBase := Nat.max_eq_left (Nat.zero_le _)
    simp only [reportDescriptor, reportRangeStart, hDecMem, foldl_dataSegments_eq,
      alignUp_eq_align8, hMax]
  · cases placed

/-- Read `len` consecutive bytes starting at `base` from a Talos linear memory. -/
def readMemSlice (mem : Wasm.Mem) (base len : Nat) : ByteArray :=
  ⟨Array.ofFn fun (i : Fin len) => mem.bytes (base + i.val)⟩

/-- Scan length-prefixed UTF-8 panic report records in `[offset, endOffset)`
relative to `rangeStart`. -/
def decodeReportRecords (mem : Wasm.Mem) (rangeStart endOffset : Nat) :
    Nat → Array Observed → Except String (Array Observed)
  | offset, acc =>
    if _hLt : offset < endOffset then
      if _hHdr : ResidentPanicReport.recordHeaderBytes ≤ endOffset - offset then
        let len := (mem.read32 (UInt32.ofNat (rangeStart + offset))).toNat
        let payloadStart := offset + ResidentPanicReport.recordHeaderBytes
        if _hPay : len ≤ endOffset - payloadStart then
          match String.fromUTF8? (readMemSlice mem (rangeStart + payloadStart) len) with
          | some msg =>
              decodeReportRecords mem rangeStart endOffset (payloadStart + len)
                (acc.push (.report msg))
          | none => .error "invalid UTF-8 in panic report record"
        else
          .error "truncated panic report record payload"
      else
        .error "truncated panic report record header"
    else
      .ok acc
termination_by offset => endOffset - offset
decreasing_by
  simp only [ResidentPanicReport.recordHeaderBytes]
  omega

/-- Drain committed panic-report records and overflow flag from `mem` at `desc`. -/
def readPanicReports (mem : Wasm.Mem) (desc : ResidentPanicReport.Descriptor) :
    Except String (Array Observed × Bool) := do
  unless desc.finish ≤ mem.pages * wasmPageBytes do
    throw "panic report range exceeds linear memory"
  let used := (mem.read32 (UInt32.ofNat desc.start)).toNat
  let flag := (mem.read32 (UInt32.ofNat (desc.start + ResidentPanicReport.overflowOffset))).toNat
  let endOffset := ResidentPanicReport.reportHeaderBytes + used
  unless endOffset ≤ desc.byteLength && flag ≤ 1 do
    throw "malformed panic report header"
  let reports ← decodeReportRecords mem desc.start endOffset
    ResidentPanicReport.reportHeaderBytes #[]
  return (reports, flag == 1)

theorem readPanicReports_empty {mem : Wasm.Mem} {desc : ResidentPanicReport.Descriptor}
    (fits : desc.finish ≤ mem.pages * wasmPageBytes)
    (headerRoom : ResidentPanicReport.reportHeaderBytes ≤ desc.byteLength)
    (zeroUsed : mem.read32 (UInt32.ofNat desc.start) = 0)
    (zeroFlag : mem.read32 (UInt32.ofNat (desc.start + ResidentPanicReport.overflowOffset)) = 0) :
    readPanicReports mem desc = .ok (#[], false) := by
  unfold readPanicReports
  simp only [fits, zeroUsed, zeroFlag, UInt32.toNat_zero, Nat.add_zero, headerRoom,
    Nat.zero_le, Bool.and_self, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rw [decodeReportRecords.eq_def]
  simp

/-- Overlay caller linear memory `ms` onto the module's initial `Wasm.Mem`. -/
def loadMemory (base : Wasm.Mem) (ms : MemoryState) : Wasm.Mem :=
  let pages := max base.pages ((ms.memory.size + wasmPageBytes - 1) / wasmPageBytes)
  { pages
    bytes := fun addr =>
      match ms.memory[addr]? with
      | some b => b
      | none => base.bytes addr }

/-- Clear the panic-report header (`used := 0`, `overflow := 0`) before a call
so only reports emitted during this call are observed. -/
def resetReportHeader (mem : Wasm.Mem) (desc : ResidentPanicReport.Descriptor) : Wasm.Mem :=
  if desc.finish ≤ mem.pages * wasmPageBytes then
    (mem.write32 (UInt32.ofNat desc.start) 0).write32
      (UInt32.ofNat (desc.start + ResidentPanicReport.overflowOffset)) 0
  else
    mem

/-- Advance the module's resident heap frontier global to `cursor` when the
module exports `fir_heap_set_frontier` and `cursor` is a valid frontier. -/
def syncInitialFrontier (m : Wasm.Module) (store : Wasm.Store Unit) (cursor : Nat) :
    Wasm.Store Unit :=
  match m.findExport ResidentAllocator.setFrontierName.toString with
  | none => store
  | some setIdx =>
    match Wasm.run 64 m setIdx store [.i32 (UInt32.ofNat cursor)] {} with
    | .Success _ updated => updated
    | _ => store

/-- Build the initial Talos store for executing a decoded binary from `init`. -/
def binaryInitialStore (m : Wasm.Module) (init : TargetInit) : Wasm.Store Unit :=
  let base : Wasm.Store Unit := m.initialStore
  let mem := resetReportHeader (loadMemory base.mem init.state.mem) (reportDescriptor m)
  syncInitialFrontier m { base with mem } init.state.mem.heapCursor

/-- Convert caller arguments into Talos operand-stack order (last argument on top). -/
def binaryEntryArgs (init : TargetInit) : List Wasm.Value :=
  (init.args.toList.map fun c => physicalOfLane c.toLaneValue).reverse

/-- Read the current heap frontier from `fir_heap_frontier` if exported. -/
def readFrontier (m : Wasm.Module) (store : Wasm.Store Unit) (fallback : Nat) : Nat :=
  match m.findExport ResidentAllocator.frontierName.toString with
  | none => fallback
  | some idx =>
    match Wasm.run 16 m idx store [] {} with
    | .Success [.i32 w] _ => w.toNat
    | _ => fallback

/-- Snapshot the in-bounds linear memory `[0, mem.pages * wasmPageBytes)` into a
finite W6 `LinearMemory`. -/
def readLinearMemory (mem : Wasm.Mem) : LinearMemory :=
  Array.ofFn fun (i : Fin (mem.pages * wasmPageBytes)) => mem.bytes i.val

/-- Reconstruct a W6 `MemoryState` from a post-call Talos store. -/
def readMemoryState (m : Wasm.Module) (store : Wasm.Store Unit) (fallbackCursor : Nat) :
    MemoryState where
  memory := readLinearMemory store.mem
  heapCursor := readFrontier m store fallbackCursor

theorem readMemoryState_residentMemoryRel (m : Wasm.Module) (store : Wasm.Store Unit)
    (fallback : Nat) (fits : store.mem.pages * wasmPageBytes ≤ UInt32.size) :
    ResidentMemoryRel (readMemoryState m store fallback) store.mem where
  size_eq := by simp [readMemoryState, readLinearMemory]
  size_le := by simpa [readMemoryState, readLinearMemory] using fits
  byte_eq := by
    intro addr inBounds
    simp [readMemoryState, readLinearMemory]

/-! ## 3. Decoded-Wasm execution semantics (`moduleRuns`, `binaryRuns`, `binaryValidCut`) -/

/-- Boolean test distinguishing fuel exhaustion from any definite `Wasm.run` outcome. -/
def isTerminatingResult {α : Type} : Wasm.Result α → Bool
  | .OutOfFuel => false
  | _ => true

theorem isTerminatingResult_eq_true_iff {α : Type} {res : Wasm.Result α} :
    isTerminatingResult res = true ↔ res ≠ .OutOfFuel := by
  cases res <;> simp [isTerminatingResult]

theorem isTerminatingResult_eq_false_iff {α : Type} {res : Wasm.Result α} :
    isTerminatingResult res = false ↔ res = .OutOfFuel := by
  cases res <;> simp [isTerminatingResult]

/-- Exhaustion witness emitted when the resident panic-report range overflows. -/
def panicReportOverflowWitness (desc : ResidentPanicReport.Descriptor) (stepIndex : Nat) :
    ExhaustionWitness where
  kind := .other "panic report"
  operation := "fir_panic_report_append"
  stepIndex := stepIndex
  requested := desc.capacity + 1
  available := desc.capacity
  exceeded := Nat.lt_succ_self desc.capacity

/-- Interpret one definite `Wasm.run` result into a `RawTargetBehavior`,
extracting panic reports from the resident report range in linear memory. -/
def interpretResult (m : Wasm.Module) (init : TargetInit) (stepIndex : Nat) :
    Wasm.Result Unit → RawTargetBehavior
  | .Success values finalStore =>
    let desc := reportDescriptor m
    match readPanicReports finalStore.mem desc with
    | .error _ => .goesWrong #[]
    | .ok (reports, true) =>
      .exhausted reports init.world (panicReportOverflowWitness desc stepIndex)
    | .ok (reports, false) =>
      match values with
      | [val] =>
        match returnedLane val with
        | some concreteVal =>
          let finalMem := readMemoryState m finalStore init.state.mem.heapCursor
          .terminates reports init.world ⟨⟨finalMem, init.state.caches⟩, concreteVal⟩
        | none => .goesWrong reports
      | _ => .goesWrong reports
  | .Trap trapStore _ =>
    let desc := reportDescriptor m
    match readPanicReports trapStore.mem desc with
    | .error _ => .goesWrong #[]
    | .ok (reports, true) =>
      .exhausted reports init.world (panicReportOverflowWitness desc stepIndex)
    | .ok (reports, false) => .goesWrong reports
  | .Invalid _ => .goesWrong #[]
  | .Thrown _ _ _ => .goesWrong #[]
  | .OutOfFuel => .silentDiverges #[] init.world

/-- Canonical least fuel at which `Wasm.run` produces a non-`OutOfFuel` result. -/
def MinTerminatingFuel (m : Wasm.Module) (exp : Nat) (store : Wasm.Store Unit)
    (args : List Wasm.Value) (fuel : Nat) : Prop :=
  isTerminatingResult (Wasm.run fuel m exp store args {}) = true ∧
    ∀ k < fuel, isTerminatingResult (Wasm.run k m exp store args {}) = false

theorem MinTerminatingFuel.unique {m : Wasm.Module} {exp : Nat}
    {store : Wasm.Store Unit} {args : List Wasm.Value} {f₁ f₂ : Nat}
    (h₁ : MinTerminatingFuel m exp store args f₁)
    (h₂ : MinTerminatingFuel m exp store args f₂) : f₁ = f₂ := by
  by_contra hNe
  rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
  · have hFalse := h₂.2 f₁ hLt
    rw [h₁.1] at hFalse
    cases hFalse
  · have hFalse := h₁.2 f₂ hGt
    rw [h₂.1] at hFalse
    cases hFalse

theorem MinTerminatingFuel.exists_of_terminating {m : Wasm.Module} {exp : Nat}
    {store : Wasm.Store Unit} {args : List Wasm.Value} {fuel : Nat}
    (hTerm : isTerminatingResult (Wasm.run fuel m exp store args {}) = true) :
    ∃ minFuel, minFuel ≤ fuel ∧ MinTerminatingFuel m exp store args minFuel ∧
      Wasm.run minFuel m exp store args {} = Wasm.run fuel m exp store args {} := by
  classical
  have hEx : ∃ k, isTerminatingResult (Wasm.run k m exp store args {}) = true := ⟨fuel, hTerm⟩
  let minFuel := Nat.find hEx
  have hSpec : isTerminatingResult (Wasm.run minFuel m exp store args {}) = true :=
    Nat.find_spec hEx
  have hMin : ∀ k < minFuel, isTerminatingResult (Wasm.run k m exp store args {}) = false := by
    intro k hLt
    cases hEq : isTerminatingResult (Wasm.run k m exp store args {}) with
    | false => rfl
    | true => exact False.elim (Nat.find_min hEx hLt hEq)
  have hLe : minFuel ≤ fuel := Nat.find_min' hEx hTerm
  have hNe : Wasm.run minFuel m exp store args {} ≠ .OutOfFuel :=
    isTerminatingResult_eq_true_iff.mp hSpec
  have hEq := Wasm.run_fuel_mono (m := m) (env := ({} : Wasm.HostEnv Unit))
    (id := exp) (initial := store) (args := args) hLe hNe
  exact ⟨minFuel, hLe, ⟨hSpec, hMin⟩, hEq.symm⟩

/-- Maximal behavior of executing export index `exp` on a `Wasm.Module` with an
empty host environment (`{}`). -/
def moduleRuns (m : Wasm.Module) (exp : Nat) (init : TargetInit)
    (raw : RawTargetBehavior) : Prop :=
  let store := binaryInitialStore m init
  let args := binaryEntryArgs init
  (∃ fuel, MinTerminatingFuel m exp store args fuel ∧
    raw = interpretResult m init fuel (Wasm.run fuel m exp store args {})) ∨
  ((∀ fuel, isTerminatingResult (Wasm.run fuel m exp store args {}) = false) ∧
    raw = .silentDiverges #[] init.world)

/-- Tier 3 decoded-Wasm execution semantics. Inspects **only** `art.bytes`. -/
def binaryRuns (_tgt : TargetOracle) (art : BinaryArtifact) (exp : Nat)
    (init : TargetInit) (raw : RawTargetBehavior) : Prop :=
  match decodeWasmModule art.bytes with
  | .error _ => raw = .goesWrong #[]
  | .ok decoded => moduleRuns decoded exp init raw

/-- Concrete exhaustion cut on a `Wasm.Module`: execution terminates (`.Success`
or `.Trap`) at minimal fuel `fuel` with the panic-report overflow flag set. -/
def moduleValidCut (m : Wasm.Module) (exp : Nat) (init : TargetInit)
    (tr : Array Observed) (world : Nat) (ev : ExhaustionWitness) : Prop :=
  let store := binaryInitialStore m init
  let args := binaryEntryArgs init
  let desc := reportDescriptor m
  ∃ fuel finalStore,
    MinTerminatingFuel m exp store args fuel ∧
    ((∃ vs, Wasm.run fuel m exp store args {} = .Success vs finalStore) ∨
     (∃ msg, Wasm.run fuel m exp store args {} = .Trap finalStore msg)) ∧
    readPanicReports finalStore.mem desc = .ok (tr, true) ∧
    world = init.world ∧
    ev = panicReportOverflowWitness desc fuel

/-- Tier 3 valid exhaustion cut. Inspects **only** `art.bytes`. -/
def binaryValidCut (_tgt : TargetOracle) (art : BinaryArtifact) (exp : Nat)
    (init : TargetInit) (tr : Array Observed) (world : Nat) (ev : ExhaustionWitness) : Prop :=
  match decodeWasmModule art.bytes with
  | .error _ => False
  | .ok decoded => moduleValidCut decoded exp init tr world ev

theorem moduleRuns_total (m : Wasm.Module) (exp : Nat) (init : TargetInit) :
    ∃ b, moduleRuns m exp init b := by
  classical
  let store := binaryInitialStore m init
  let args := binaryEntryArgs init
  by_cases hEx : ∃ fuel, isTerminatingResult (Wasm.run fuel m exp store args {}) = true
  · obtain ⟨fuel, hTerm⟩ := hEx
    obtain ⟨minFuel, _, hMin, _⟩ := MinTerminatingFuel.exists_of_terminating hTerm
    exact ⟨interpretResult m init minFuel (Wasm.run minFuel m exp store args {}),
      .inl ⟨minFuel, hMin, rfl⟩⟩
  · refine ⟨.silentDiverges #[] init.world, .inr ⟨?_, rfl⟩⟩
    intro fuel
    cases hRes : isTerminatingResult (Wasm.run fuel m exp store args {}) with
    | false => rfl
    | true => exact False.elim (hEx ⟨fuel, hRes⟩)

theorem moduleRuns_deterministic {m : Wasm.Module} {exp : Nat} {init : TargetInit}
    {b c : RawTargetBehavior}
    (hb : moduleRuns m exp init b) (hc : moduleRuns m exp init c) : b = c := by
  rcases hb with ⟨f₁, hMin₁, rfl⟩ | ⟨hDiv₁, rfl⟩
  · rcases hc with ⟨f₂, hMin₂, rfl⟩ | ⟨hDiv₂, rfl⟩
    · cases hMin₁.unique hMin₂; rfl
    · have hFalse := hDiv₂ f₁
      rw [hMin₁.1] at hFalse
      cases hFalse
  · rcases hc with ⟨f₂, hMin₂, rfl⟩ | ⟨_, rfl⟩
    · have hFalse := hDiv₁ f₂
      rw [hMin₂.1] at hFalse
      cases hFalse
    · rfl

theorem binaryRuns_total (tgt : TargetOracle) (art : BinaryArtifact) (exp : Nat)
    (init : TargetInit) : ∃ b, binaryRuns tgt art exp init b := by
  unfold binaryRuns
  cases decodeWasmModule art.bytes with
  | error _ => exact ⟨.goesWrong #[], rfl⟩
  | ok decoded => exact moduleRuns_total decoded exp init

theorem binaryRuns_deterministic {tgt : TargetOracle} {art : BinaryArtifact} {exp : Nat}
    {init : TargetInit} {b c : RawTargetBehavior}
    (hb : binaryRuns tgt art exp init b) (hc : binaryRuns tgt art exp init c) : b = c := by
  unfold binaryRuns at hb hc
  cases hDec : decodeWasmModule art.bytes with
  | error _ =>
    rw [hDec] at hb hc
    exact hb.trans hc.symm
  | ok decoded =>
    rw [hDec] at hb hc
    exact moduleRuns_deterministic hb hc

private theorem interpretResult_terminates_caches {m : Wasm.Module} {init : TargetInit}
    {stepIndex : Nat} {res : Wasm.Result Unit} {t : Array Observed} {w : Nat}
    {r : RawTargetResult}
    (hEq : .terminates t w r = interpretResult m init stepIndex res) :
    r.final.caches = init.state.caches := by
  cases res with
  | Success values finalStore =>
    simp only [interpretResult] at hEq
    cases hRep : readPanicReports finalStore.mem (reportDescriptor m) with
    | error _ => simp [hRep] at hEq
    | ok pair =>
      rcases pair with ⟨reports, overflow⟩
      cases overflow with
      | true => simp [hRep] at hEq
      | false =>
        simp only [hRep] at hEq
        cases values with
        | nil => simp at hEq
        | cons val rest =>
          cases rest with
          | cons _ _ => simp at hEq
          | nil =>
            cases hLane : returnedLane val with
            | none => simp [hLane] at hEq
            | some concreteVal =>
              simp only [hLane] at hEq
              cases hEq
              rfl
  | Trap trapStore _ =>
    simp only [interpretResult] at hEq
    cases hRep : readPanicReports trapStore.mem (reportDescriptor m) with
    | error _ => simp [hRep] at hEq
    | ok pair =>
      rcases pair with ⟨reports, overflow⟩
      cases overflow <;> simp [hRep] at hEq
  | Invalid _ | Thrown _ _ _ | OutOfFuel =>
    simp [interpretResult] at hEq

theorem moduleRuns_slotted {m : Wasm.Module} {exp : Nat} {init : TargetInit}
    {t : Array Observed} {w : Nat} {r : RawTargetResult} {slots : List Name}
    (hInit : ∀ c ∈ init.state.caches, c.1 ∈ slots)
    (hRun : moduleRuns m exp init (.terminates t w r)) :
    ∀ c ∈ r.final.caches, c.1 ∈ slots := by
  rcases hRun with ⟨fuel, _, hEq⟩ | ⟨_, hEq⟩
  · rw [interpretResult_terminates_caches hEq]
    exact hInit
  · cases hEq

theorem binaryRuns_slotted {tgt : TargetOracle} {art : BinaryArtifact} {exp : Nat}
    {init : TargetInit} {t : Array Observed} {w : Nat} {r : RawTargetResult}
    (hInit : ∀ c ∈ init.state.caches, c.1 ∈ binarySlots art)
    (hRun : binaryRuns tgt art exp init (.terminates t w r)) :
    ∀ c ∈ r.final.caches, c.1 ∈ binarySlots art := by
  unfold binaryRuns at hRun
  cases hDec : decodeWasmModule art.bytes with
  | error _ => rw [hDec] at hRun; cases hRun
  | ok decoded =>
    rw [hDec] at hRun
    exact moduleRuns_slotted hInit hRun

/-- Any terminating fuel that succeeds without panic-report overflow directly
witnesses `moduleRuns` (independent of computing the minimal fuel). -/
theorem moduleRuns_of_run_success {m : Wasm.Module} {exp : Nat} {init : TargetInit}
    {fuel : Nat} {val : Wasm.Value} {finalStore : Wasm.Store Unit}
    {reports : Array Observed} {concreteVal : ConcreteValue}
    (hRun : Wasm.run fuel m exp (binaryInitialStore m init) (binaryEntryArgs init) {} =
      .Success [val] finalStore)
    (hReports : readPanicReports finalStore.mem (reportDescriptor m) = .ok (reports, false))
    (hLane : returnedLane val = some concreteVal) :
    moduleRuns m exp init
      (.terminates reports init.world
        ⟨⟨readMemoryState m finalStore init.state.mem.heapCursor, init.state.caches⟩,
          concreteVal⟩) := by
  have hTerm : isTerminatingResult
      (Wasm.run fuel m exp (binaryInitialStore m init) (binaryEntryArgs init) {}) = true := by
    rw [hRun]; rfl
  obtain ⟨minFuel, _, hMin, hMinEq⟩ := MinTerminatingFuel.exists_of_terminating hTerm
  refine .inl ⟨minFuel, hMin, ?_⟩
  rw [hMinEq, hRun]
  simp [interpretResult, hReports, hLane]

theorem moduleValidCut_iff_exhausted {m : Wasm.Module} {exp : Nat} {init : TargetInit}
    {tr : Array Observed} {world : Nat} {ev : ExhaustionWitness} :
    moduleValidCut m exp init tr world ev ↔ moduleRuns m exp init (.exhausted tr world ev) := by
  constructor
  · rintro ⟨fuel, finalStore, hMin, hOutcome, hRep, rfl, rfl⟩
    refine .inl ⟨fuel, hMin, ?_⟩
    rcases hOutcome with ⟨vs, hRun⟩ | ⟨msg, hRun⟩
    · rw [hRun]; simp [interpretResult, hRep]
    · rw [hRun]; simp [interpretResult, hRep]
  · intro hRun
    rcases hRun with ⟨fuel, hMin, hEq⟩ | ⟨_, hEq⟩
    · cases hRes : Wasm.run fuel m exp (binaryInitialStore m init) (binaryEntryArgs init) {} with
      | Success vs finalStore =>
        rw [hRes] at hEq
        simp only [interpretResult] at hEq
        cases hRep : readPanicReports finalStore.mem (reportDescriptor m) with
        | error _ => simp [hRep] at hEq
        | ok pair =>
          rcases pair with ⟨reports, overflow⟩
          cases overflow with
          | true =>
            simp only [hRep] at hEq
            cases hEq
            exact ⟨fuel, finalStore, hMin, .inl ⟨vs, hRes⟩, hRep, rfl, rfl⟩
          | false =>
            simp only [hRep] at hEq
            cases vs with
            | nil => simp at hEq
            | cons v rest =>
              cases rest with
              | cons _ _ => simp at hEq
              | nil =>
                cases hLane : returnedLane v <;> simp [hLane] at hEq
      | Trap finalStore msg =>
        rw [hRes] at hEq
        simp only [interpretResult] at hEq
        cases hRep : readPanicReports finalStore.mem (reportDescriptor m) with
        | error _ => simp [hRep] at hEq
        | ok pair =>
          rcases pair with ⟨reports, overflow⟩
          cases overflow with
          | true =>
            simp only [hRep] at hEq
            cases hEq
            exact ⟨fuel, finalStore, hMin, .inr ⟨msg, hRes⟩, hRep, rfl, rfl⟩
          | false => simp [hRep] at hEq
      | Invalid _ | Thrown _ _ _ | OutOfFuel =>
        rw [hRes] at hEq
        simp [interpretResult] at hEq
    · cases hEq

/-! ## 4. Complete `TargetModel` and `CompilerV2Goal` side-conditions -/

/-- Sufficient headroom certificate for Tier 3, matching `HostedModel`'s `chargedBudget`. -/
abbrev binaryHeadroom :
    TargetOracle → Spec.Module → Name → SourceInput → TargetInit → Prop :=
  chargedBudget

theorem binaryHeadroom_roomy {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    {prims : Primitives} {src : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {input : SourceInput}
    (hosts : Hosts m prims (binaryHeapRel art.artifact) src tgt)
    (frugal : Frugal m (binaryHeapRel art.artifact) src tgt)
    (legal : LegalInput m entry (binarySlots art.artifact) src (binaryHeapRel art.artifact)
      HostedAbiMatches art.abi input)
    (small : SmallRun m src entry input) :
    ∃ init, RelatedStart (binaryHeapRel art.artifact) art input init ∧
      binaryHeadroom tgt m entry input init := by
  obtain ⟨start, related, budget, _⟩ := live_roomy_start art legal small
  exact ⟨start, related, budget, _, _, _, hosts, frugal, small⟩

/-- `TargetModel.abi` for the Tier 3 binary model, directly from `CompiledEntry.binary_abi`. -/
theorem binary_abi {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    (checked : Spec.checkModule .bits32 m) :
    HostedAbiMatches art.abi m entry :=
  FirTalos.Binary.CompiledEntry.binary_abi art checked

/-- Concrete decoded-Wasm Tier 3 `TargetModel` for `binaryBackend typedExportLookup`. -/
def binaryModel : TargetModel typedBinaryBackend where
  HeapRel := binaryHeapRel
  AbiMatches := HostedAbiMatches
  Runs := binaryRuns
  ValidCut := binaryValidCut
  FitsHeadroom := binaryHeadroom
  imports := binaryImports
  slots := binarySlots
  mapped := binaryHeapRel_mapped
  closures := binaryClosures
  represents := binaryHeapRel_represents
  abi := binary_abi
  total := binaryRuns_total
  deterministic := binaryRuns_deterministic
  slotted := binaryRuns_slotted
  roomy := binaryHeadroom_roomy

/-- Execution of `binaryModel` depends strictly on `art.bytes`. -/
theorem bytesOnly_binaryRuns : BytesOnlyRuns binaryModel := by
  intro tgt a b exp init beh hBytes
  simp [binaryModel, binaryRuns, hBytes]

/-- `binaryModel` has no private runtime imports on any compiled binary. -/
theorem binary_selfContained : SelfContained binaryModel :=
  binaryBackend_selfContained binaryModel Lean.Name.mkSimple (fun _ => rfl)

/-- Structural self-containment invariants established by `compileBinaryArtifact`. -/
theorem compileBinaryArtifact_invariants {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} (h : compileBinaryArtifact program entries = .ok art) :
    art.linked.memory.isSome = true ∧
    art.linked.runtimeOperations.isEmpty = true ∧
    art.linked.imports = #[] ∧
    art.linked.imports.all (·.operation?.isNone) = true ∧
    binaryImports art = [] ∧
    art.linked.imports.toList.filterMap (·.declaration?) = [] ∧
    art.bytes.size ≤ maxBinaryBytes := by
  obtain ⟨hClosed, hMem, _⟩ :=
    compileBinaryArtifact_success_has_closed_encoded_module program entries art h
  have hSize := compileBinaryArtifact_size_le h
  have hBin : compileBinary program entries = .ok art.bytes :=
    compileBinary_eq_ok_iff.mpr ⟨art, h, rfl⟩
  have hDecImports : binaryImports art = [] :=
    compileBinary_success_decodedImportNames_empty Lean.Name.mkSimple program entries art.bytes hBin
  have hRuntimeEmpty : art.linked.runtimeOperations.isEmpty = true := by
    unfold compileBinaryArtifact at h
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at h
    repeat' first
      | split at h
      | cases h
    assumption
  refine ⟨hMem, hRuntimeEmpty, hClosed, ?_, hDecImports, ?_, hSize⟩
  · simp [hClosed]
  · simp [hClosed]

/-- Structural self-containment invariants for every `CompiledArtifact` of `typedBinaryBackend`. -/
theorem binaryArtifact_selfContained_invariants {program : ImpureProgram}
    {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend program entries entry) :
    art.artifact.linked.memory.isSome = true ∧
    art.artifact.linked.runtimeOperations.isEmpty = true ∧
    art.artifact.linked.imports = #[] ∧
    art.artifact.linked.imports.all (·.operation?.isNone) = true ∧
    binaryImports art.artifact = [] ∧
    art.artifact.linked.imports.toList.filterMap (·.declaration?) = [] ∧
    art.artifact.bytes.size ≤ maxBinaryBytes := by
  have hArt : compileBinaryArtifact program entries = .ok art.artifact := by
    have hComp := art.compiled
    unfold typedBinaryBackend binaryBackend at hComp
    dsimp only at hComp
    cases hCA : compileBinaryArtifact program entries with
    | error e => simp [hCA, Bind.bind, Except.bind] at hComp
    | ok built =>
      simp only [hCA, Bind.bind, Except.bind] at hComp
      split at hComp
      · cases hComp; rfl
      · simp [throw, throwThe, MonadExceptOf.throw] at hComp
  exact compileBinaryArtifact_invariants hArt

/-- Every `binaryModel.ValidCut` witnesses an actual `.exhausted` behavior of `binaryModel`. -/
theorem binaryModel_cut_real {tgt : TargetOracle} {art : BinaryArtifact} {exp : Nat}
    {init : TargetInit} {tr : Array Observed} {world : Nat} {ev : ExhaustionWitness}
    (cut : binaryModel.ValidCut tgt art exp init tr world ev) :
    binaryModel.Behaves tgt art exp init (.exhausted tr world ev) := by
  refine ⟨.exhausted tr world ev, ?_, rfl⟩
  change binaryRuns tgt art exp init (.exhausted tr world ev)
  change binaryValidCut tgt art exp init tr world ev at cut
  unfold binaryRuns
  unfold binaryValidCut at cut
  cases hDec : decodeWasmModule art.bytes with
  | error _ => rw [hDec] at cut; exact False.elim cut
  | ok decoded =>
    rw [hDec] at cut
    exact moduleValidCut_iff_exhausted.mp cut

/-- `ValidCutIsReal` holds unconditionally for `binaryModel` on every compiled artifact. -/
theorem binaryModel_validCutIsReal {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    (src : Spec.ExternalOracle .bits32) (tgt : TargetOracle) :
    ValidCutIsReal art (binaryModel.ValidCut tgt art.artifact art.exportSymbol)
      (fun abi input => LegalInput m entry (binaryModel.slots art.artifact) src
        (binaryModel.HeapRel art.artifact) binaryModel.AbiMatches abi input)
      (RelatedStart (binaryModel.HeapRel art.artifact))
      (binaryModel.Behaves tgt) := by
  intro _ _ _ _ tr world ev cut
  exact binaryModel_cut_real cut

/-! ## 5. Transport between decoded `.wasm` bytes and translated/adapted modules -/

/-- Every `BinaryArtifact` produced by `compileBinaryArtifact` decodes into a
Talos module matching `CompiledTransport.translated art.linked rows`. -/
theorem compileBinaryArtifact_decodes {program : ImpureProgram} {entries : Array Name}
    {art : BinaryArtifact} (h : compileBinaryArtifact program entries = .ok art) :
    ∃ rows decoded, Decoded art.linked art.bytes rows decoded := by
  obtain ⟨hClosed, hMem, hEnc⟩ :=
    compileBinaryArtifact_success_has_closed_encoded_module program entries art h
  exact decodes_of_encoded hClosed hMem hEnc (compileBinaryArtifact_size_le h)

/-- Step-level and initialization-level transport connecting a decoded binary
module to `CompiledTransport.translated source rows`. -/
theorem binary_transport_step {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded source bytes rows decoded) :
    (decoded.initialStore : Wasm.Store Unit) = (translated source rows).initialStore ∧
    reportDescriptor decoded = reportDescriptor (translated source rows) ∧
    (∀ init, binaryInitialStore decoded init =
      binaryInitialStore (translated source rows) init) ∧
    (∀ store fb, readMemoryState decoded store fb =
      readMemoryState (translated source rows) store fb) ∧
    (∀ fuel index (store : Wasm.Store Unit) args,
      Wasm.run fuel decoded index store args {} =
        Wasm.run fuel (translated source rows) index store args {}) := by
  have hInitStore : (decoded.initialStore : Wasm.Store Unit) =
      (translated source rows).initialStore := initialStore_eq d
  have hMem : decoded.memory = (translated source rows).memory := d.layout.memory
  have hExports : decoded.exports = (translated source rows).exports := d.layout.exports
  have hFindExport : ∀ name, decoded.findExport name = (translated source rows).findExport name := by
    intro name
    simp [Wasm.Module.findExport, hExports]
  have hDesc : reportDescriptor decoded = reportDescriptor (translated source rows) :=
    reportDescriptor_eq_of_memory_eq hMem
  have hRun : ∀ fuel index (store : Wasm.Store Unit) args,
      Wasm.run fuel decoded index store args {} =
        Wasm.run fuel (translated source rows) index store args {} :=
    fun fuel index store args => run_eq d {} fuel index store args
  have hBinInit : ∀ init, binaryInitialStore decoded init =
      binaryInitialStore (translated source rows) init := by
    intro init
    simp only [binaryInitialStore, hInitStore, hDesc, syncInitialFrontier, hFindExport]
    cases (translated source rows).findExport ResidentAllocator.setFrontierName.toString with
    | none => rfl
    | some idx => dsimp only; rw [hRun]
  have hReadMem : ∀ store fb, readMemoryState decoded store fb =
      readMemoryState (translated source rows) store fb := by
    intro store fb
    simp only [readMemoryState, readFrontier, hFindExport]
    cases (translated source rows).findExport ResidentAllocator.frontierName.toString with
    | none => rfl
    | some idx => dsimp only; rw [hRun]
  exact ⟨hInitStore, hDesc, hBinInit, hReadMem, hRun⟩

/-- Full execution equivalence between `decoded` and `CompiledTransport.translated source rows`. -/
theorem moduleRuns_eq_translated {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded source bytes rows decoded) (exp : Nat) (init : TargetInit)
    (raw : RawTargetBehavior) :
    moduleRuns decoded exp init raw ↔
      moduleRuns (translated source rows) exp init raw := by
  obtain ⟨_, hDesc, hInit, hReadMem, hRun⟩ := binary_transport_step d
  have hInterp : ∀ fuel res,
      interpretResult decoded init fuel res =
        interpretResult (translated source rows) init fuel res := by
    intro fuel res
    cases res with
    | Success values finalStore =>
      simp only [interpretResult, hDesc, hReadMem]
    | Trap trapStore msg =>
      simp only [interpretResult, hDesc]
    | Invalid _ | Thrown _ _ _ | OutOfFuel => rfl
  simp only [moduleRuns, MinTerminatingFuel, hInit, hRun, hInterp]

/-- `binaryRuns` on `art.bytes` agrees identically with `moduleRuns` on
`CompiledTransport.translated art.linked rows`. -/
theorem binaryRuns_eq_translated {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} (d : Decoded art.linked art.bytes rows decoded)
    (tgt : TargetOracle) (exp : Nat) (init : TargetInit) (raw : RawTargetBehavior) :
    binaryRuns tgt art exp init raw ↔
      moduleRuns (translated art.linked rows) exp init raw := by
  simp only [binaryRuns, d.parsed]
  exact moduleRuns_eq_translated d exp init raw

/-- When `FirTalos.adapt art.linked = .ok adapted`, `binaryRuns` on `art.bytes`
agrees identically with `moduleRuns` on `adapted.wasmModule`. -/
theorem binaryRuns_eq_adapted {art : BinaryArtifact} {adapted : FirTalos.AdaptedModule}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded art.linked art.bytes rows decoded)
    (hAdapt : FirTalos.adapt art.linked = .ok adapted)
    (tgt : TargetOracle) (exp : Nat) (init : TargetInit) (raw : RawTargetBehavior) :
    binaryRuns tgt art exp init raw ↔
      moduleRuns adapted.wasmModule exp init raw := by
  rw [translated_of_adapt hAdapt d.translated]
  exact binaryRuns_eq_translated d tgt exp init raw

/-- Every compiled artifact of `typedBinaryBackend` decodes and transports
`binaryRuns` to `CompiledTransport.translated art.artifact.linked rows`. -/
theorem compileBinary_binaryRuns_eq_translated {program : ImpureProgram}
    {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend program entries entry) :
    ∃ rows decoded, Decoded art.artifact.linked art.artifact.bytes rows decoded ∧
      ∀ tgt init raw,
        binaryRuns tgt art.artifact art.exportSymbol init raw ↔
          moduleRuns (translated art.artifact.linked rows) art.exportSymbol init raw := by
  have hArt : compileBinaryArtifact program entries = .ok art.artifact := by
    have hComp := art.compiled
    unfold typedBinaryBackend binaryBackend at hComp
    dsimp only at hComp
    cases hCA : compileBinaryArtifact program entries with
    | error e => simp [hCA, Bind.bind, Except.bind] at hComp
    | ok built =>
      simp only [hCA, Bind.bind, Except.bind] at hComp
      split at hComp
      · cases hComp; rfl
      · simp [throw, throwThe, MonadExceptOf.throw] at hComp
  obtain ⟨rows, decoded, d⟩ := compileBinaryArtifact_decodes hArt
  exact ⟨rows, decoded, d, fun tgt init raw => binaryRuns_eq_translated d tgt _ init raw⟩

/-- Lifted `TargetModel.Behaves` transport to `CompiledTransport.translated`. -/
theorem binaryModel_behaves_eq_translated {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} (d : Decoded art.linked art.bytes rows decoded)
    (tgt : TargetOracle) (exp : Nat) (init : TargetInit) (b : TargetBehavior) :
    binaryModel.Behaves tgt art exp init b ↔
      ∃ raw, moduleRuns (translated art.linked rows) exp init raw ∧ b = keepHost init raw := by
  simp only [TargetModel.Behaves, binaryModel, binaryRuns_eq_translated d]

end FirTalos.Binary.BinaryModel
