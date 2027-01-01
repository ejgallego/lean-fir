module

public import FirTalos.Binary.CompiledTransport
public import FirTalos.Binary.CompiledEntry
public import FirTalos.ConcreteResidentMemory
public import FirTalos.HostedModel
public import FirTalos.Binary.EndlessTransport
public import FirTalos.Resident.FreeLists
import all Fir.Wasm.Emit.ResidentPanicReport

/-!
# Tier 3 binary target model

Concrete decoded-Wasm execution semantics and `TargetModel` laws for closed
`.wasm` binaries (`Fir.Compiler.Contract.binaryBackend`).

Design invariants:
1. `binaryRuns` and `binaryValidCut` inspect **only** `art.bytes`: they decode
   the binary via `WasmBinaryDecoder.decodeWasmModule`, derive the resident
   panic-report range from the decoded module's memory data segments, initialize
   Talos linear memory and allocator frontier, and run the step machine of the
   hosted model with an empty host environment (`{}`). A run that ends reads the
   panic reports from its last memory, and a run without an end from its settled
   states (`Endless`). A report without room is `Behavior.exhausted`, and so is a
   trap that leaves `exhaustedFrontier` in the heap frontier. Other traps are wrong.
2. `BytesOnlyRuns binaryModel` therefore holds by construction, for equal slot names.
3. `binaryClosures` and `binaryHeapRel` project source-level metadata from
   `art.source`, matching `HostedModel`. `binarySlots` names the cache slots
   that survive linking, in slot order. Core `.wasm` binaries carry no global
   name section, so `binaryRuns` also reads these names: it installs the filled
   caches of `init.state.caches` in the globals of their slots before the call
   and reads the filled slots back after it. `BytesOnlyRuns` therefore compares
   artifacts with the same slots.
4. `binaryImports` decodes imports strictly from `art.bytes`, discharging
   `SelfContained binaryModel` via `CompilerImports.binaryBackend_selfContained`.
5. `binary_transport_step`, `binaryRuns_eq_translated`, and `binaryRuns_eq_adapted`
   connect `binaryRuns` on `art.bytes` directly to `moduleRuns` on
   `CompiledTransport.translated art.linked rows` (and `adapted.wasmModule` when
   `FirTalos.adapt` accepts `art.linked`) via `CompiledTransport`.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.BinaryModel

open Lean
open Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Binary.WasmBinaryDecoder FirTalos.Binary.CompiledDecode
  FirTalos.Binary.CompiledTransport FirTalos.Binary.CompilerImports
open FirTalos.Binary.Endless (Observer)
open FirTalos.Resident.Reuse (FreeLists Watched free_lists_frame free_lists_empty)

/-! ## 1. Binary backend metadata and heap relation -/

/-- The Tier 3 binary backend instantiated with decoded typed export lookup. -/
abbrev typedBinaryBackend : TargetBackend .bits32 :=
  Fir.Compiler.Contract.binaryBackend CompiledDecode.typedExportLookup

/-- Constants whose cache slot survives linking, with their source names, in slot order.
The linker keeps the order of the renamed initializers and drops the dead ones. Slot `i` is
the flag global `2 * i` and the value global `2 * i + 1` of the binary. -/
def binarySlots (art : BinaryArtifact) : List Name :=
  ((cacheDeclarations art.source).map Prod.fst).filter fun name =>
    art.linked.initializers.contains (BinaryNames.reference art.source name)

/-- A program without lazy constants has no slots. -/
theorem binarySlots_empty {art : BinaryArtifact} (empty : art.source.initializers = #[]) :
    binarySlots art = [] := by
  simp [binarySlots, cacheDeclarations, empty]

/-- Every slot is a lazy constant of the program. -/
theorem binarySlots_declared {art : BinaryArtifact} {name : Name} (slot : name ∈ binarySlots art) :
    name ∈ (cacheDeclarations art.source).map Prod.fst :=
  (List.mem_filter.mp slot).1

/-- The renamed constant of a slot is an initializer of the linked module. -/
theorem binarySlots_linked {art : BinaryArtifact} {name : Name} (slot : name ∈ binarySlots art) :
    BinaryNames.reference art.source name ∈ art.linked.initializers := by
  simpa using (List.mem_filter.mp slot).2

/-- Closure shapes that the program builds. The linked module has no operations that name them. -/
def binaryClosures (art : BinaryArtifact) : List (Name × Array AbiKind) :=
  moduleClosures art.source

/-- Function imports expected by the decoded `.wasm` binary (bytes-only). -/
def binaryImports (art : BinaryArtifact) : List Name :=
  decodedImportNames Lean.Name.mkSimple art.bytes

/-- Start offset of the resident panic-report range computed from a symbolic
`Fir.Wasm.Module`'s static data segments. Matches `reportRangeStart` on any
decoded `Wasm.Module` of `m`. -/
def linkedReportStart (m : Fir.Wasm.Module) : Nat :=
  align8 (m.dataSegments.foldl
    (fun low seg => max low (seg.offset.toNat + seg.bytes.size)) heapBase)

/-- End offset (exclusive) of the resident panic-report range on `m`. -/
def linkedReportFinish (m : Fir.Wasm.Module) : Nat :=
  linkedReportStart m + align8 (ResidentPanicReport.reportHeaderBytes + floorReportBytes)

private theorem foldl_max_ge {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun acc x => max acc (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem linkedReportStart_ge_heapBase (m : Fir.Wasm.Module) :
    heapBase ≤ linkedReportStart m := by
  unfold linkedReportStart
  rw [← Array.foldl_toList]
  exact Nat.le_trans (foldl_max_ge _ _ heapBase) (align8_ge _)

theorem linkedReportStart_mod (m : Fir.Wasm.Module) :
    linkedReportStart m % 8 = 0 :=
  align8_mod _

theorem linkedReportFinish_pos (m : Fir.Wasm.Module) :
    0 < linkedReportFinish m := by
  have hGe := linkedReportStart_ge_heapBase m
  unfold linkedReportFinish heapBase at *
  omega

theorem linkedReportFinish_mod (m : Fir.Wasm.Module) :
    linkedReportFinish m % 8 = 0 := by
  unfold linkedReportFinish
  have h1 := linkedReportStart_mod m
  have h2 := align8_mod (ResidentPanicReport.reportHeaderBytes + floorReportBytes)
  omega

theorem linkedReportFinish_ge_heapBase (m : Fir.Wasm.Module) :
    heapBase ≤ linkedReportFinish m :=
  Nat.le_trans (linkedReportStart_ge_heapBase m) (Nat.le_add_right ..)

/-- The Wasm memory with the bytes of a model memory. All other bytes are zero. -/
def image (ms : MemoryState) : Wasm.Mem where
  pages := ms.memory.size / wasmPageBytes
  bytes n := ms.memory[n]?.getD 0

theorem image_congr {s t : MemoryState} {n : Nat}
    (same : t.memory.readByte n = s.memory.readByte n) : (image t).bytes n = (image s).bytes n := by
  unfold LinearMemory.readByte at same
  change t.memory[n]?.getD 0 = s.memory[n]?.getD 0
  cases x : t.memory[n]? <;> cases y : s.memory[n]? <;> simp_all

/-- The free lists in a model memory. The table at address 0 and the links describe exactly
`blocks`. These blocks lie apart from the live objects and start at `base` or above.
The last condition keeps them away from the report range, which every call writes. -/
structure ReleasedBlocks (base : Nat) (h : Spec.Heap .bits32) (mem : MemoryState) (addrMap : AddrMap)
    (blocks : ReleasedBlockIndex) : Prop where
  lists : FreeLists (image mem) mem.heapCursor blocks
  free : Blocks blocks h mem addrMap
  above : ∀ b ∈ blocks, base ≤ b.address.value

/-- With zeros in the table there are no released blocks. -/
theorem ReleasedBlocks.empty {base : Nat} {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    (fits : mem.heapCursor < wordModulus) (zero : ∀ n < heapBase, mem.memory[n]? = some 0) :
    ReleasedBlocks base h mem addrMap [] where
  lists := free_lists_empty fits fun n lt => by
    change mem.memory[n]?.getD 0 = 0
    rw [zero n lt]
    rfl
  free := .none
  above := by simp

/-- The allocator reads only bytes below the report range or above it, and only below the frontier. -/
theorem ReleasedBlocks.watched {base n : Nat} {h : Spec.Heap .bits32} {mem : MemoryState} {addrMap : AddrMap}
    {blocks : ReleasedBlockIndex} (free : ReleasedBlocks base h mem addrMap blocks)
    (low : heapBase ≤ base) (room : base ≤ mem.heapCursor) (at_ : Watched blocks n) :
    (n < heapBase ∨ base ≤ n) ∧ n < mem.heapCursor := by
  rcases at_ with table | ⟨b, member, lo, hi⟩
  · exact ⟨.inl table, by omega⟩
  · have above := free.above b member
    have least := free.lists.least b member
    have limit := (free.free.fits b member).2.1
    exact ⟨.inr (by omega), by omega⟩

/-- The free lists stay when no byte changes below `heapBase` or from `base` on. -/
theorem ReleasedBlocks.frame {tables : ClosureTables} {base : Nat} {h : Spec.Heap .bits32} {s t : MemoryState}
    {addrMap : AddrMap} {blocks : ReleasedBlockIndex} (free : ReleasedBlocks base h s addrMap blocks)
    (rel : HeapRel tables h s addrMap) (low : heapBase ≤ base) (room : base ≤ s.heapCursor)
    (addrs : ∀ l c a, h[l]? = some c → c.live = true → addrMap l = some a → base ≤ a.value)
    (cursor : t.heapCursor = s.heapCursor) (size : s.memory.size ≤ t.memory.size)
    (same : ∀ n, n < heapBase ∨ base ≤ n → n < s.memory.size →
      t.memory.readByte n = s.memory.readByte n) :
    ReleasedBlocks base h t addrMap blocks := by
  have inside := rel.frontier.cursorInBounds
  refine ⟨?_, ⟨fun b member => by rw [cursor]; exact free.free.fits b member, free.free.apart, ?_⟩, free.above⟩
  · refine free_lists_frame free.lists (Nat.le_of_eq cursor.symm) (cursor ▸ free.lists.fits) fun n at_ => ?_
    obtain ⟨place, lt⟩ := free.watched low room at_
    exact image_congr (same n place (by omega))
  · intro b member l c a hdr atCell live map read
    obtain ⟨a', map', _, hdr', read', bound, _⟩ := rel.live l c atCell live
    cases map.symm.trans map'
    have least := (MemoryState.PrefixExtension.readLiveHeader_facts s a hdr' read').2.2.2.1
    have above := addrs l c a atCell live map
    have kept := readLiveHeader_of_bytes_eq size read' fun n lo hi => same n (.inr (by omega)) (by omega)
    cases read.symm.trans kept
    exact free.free.live b member l c a hdr atCell live map read'

/-- The free lists, and the lower bound of the live objects, stay when the header of a live object is written. -/
theorem ReleasedBlocks.stable {tables : ClosureTables} {base : Nat} {addrMap : AddrMap}
    {blocks : ReleasedBlockIndex} (low : heapBase ≤ base) :
    CountStable tables addrMap fun h s => ReleasedBlocks base h s addrMap blocks ∧
      ∀ l c a, h[l]? = some c → c.live = true → addrMap l = some a → base ≤ a.value := by
  intro h s l c a hdr next new t rel atCell alive map read post counted ok ⟨free, addrs⟩
  have cursor := writeLiveHeader_cursor ok
  refine ⟨⟨?_, Blocks.stable rel atCell alive map read post counted ok free.free, free.above⟩,
    fun k d b at_ live place => if same : l = k then addrs l c b atCell alive (same ▸ place)
      else addrs k d b (by rwa [Array.getElem?_setIfInBounds_ne same] at at_) live place⟩
  refine free_lists_frame free.lists (Nat.le_of_eq cursor.symm) (cursor ▸ free.lists.fits) fun n at_ => ?_
  obtain ⟨_, _, _, least, _, inside⟩ := MemoryState.PrefixExtension.readLiveHeader_facts s a hdr read
  have bound : a.value + headerBytes ≤ s.memory.size := by omega
  have away : n < a.value ∨ a.value + headerBytes ≤ n := by
    rcases at_ with table | ⟨b, member, lo, hi⟩
    · have := addrs l c a atCell alive map
      exact .inl (by omega)
    · have big := free.lists.least b member
      rcases free.free.live b member l c a hdr atCell alive map read with before | after
      · exact .inl (by simp only at before; omega)
      · exact .inr (by simp only at after; omega)
  apply image_congr
  unfold writeLiveHeader at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, liftMemory] at ok
  cases written : Header.write s.memory a new with
  | error e => simp [written] at ok
  | ok memory =>
    simp only [written, Except.ok.injEq] at ok
    subst ok
    exact Header.readByte_of_write_eq_ok_other s.memory memory a new n bound written away

/-- Heap relation for Tier 3 binaries, with the list of released blocks as an
argument: in addition to `HeapRel`, whenever the resident panic-report range leaves
at least `floorBytes` of wasm32 address space above it, the addresses of all live objects and the
allocator frontier lie in `[linkedReportFinish linked, wordModulus)` and
linear memory fits in `wordModulus` bytes. This keeps live Lean objects
disjoint from the resident panic-report header/payload and prevents 32-bit
frontier wraparound in `syncInitialFrontier`.

A released object may keep its address, as in the hosted model. An accepted program calls the host
while a live object still points to a released one. With a map of live objects only, no memory would be
related to that heap, so the laws of the host would say nothing about the call. All conditions are
about live objects, so the address of a released one may lie anywhere. The heaps with no open field
have the same starts and results as with a map of live objects only (`BinaryLiveMap`).
See `bugs/FIR-BUG-wasm-none-binary-open-field-at-external-call.md`.

The free lists of the emitted allocator also describe `blocks` (`ReleasedBlocks`). The
allocator follows them without a check of their origin, so a start with other
bytes there would trap at the first allocation.

The headers of live objects have exactly the words that FIR writes (`CanonicalFrom`). `HeapRel`
ignores the count of a persistent object and unknown bits of the flags, but the emitted array and
number helpers trap when that count is not zero.

Live numbers have the least count of limbs (`Numbers`). `HeapRel` accepts any limbs with the right
value, but the emitted number helpers trap on, for example, `2^31` stored as the limbs `[2^31, 0]`. -/
def BinaryBlocks (art : BinaryArtifact) (blocks : ReleasedBlockIndex) : HeapRelation :=
  fun h mem addrMap =>
    HeapRel (ClosureTables.ofModule art.source) h mem addrMap ∧
    (linkedReportFinish art.linked + floorBytes < wordModulus →
      linkedReportFinish art.linked ≤ mem.heapCursor ∧
      mem.heapCursor < wordModulus ∧
      mem.memory.size ≤ wordModulus ∧
      (∀ l c addr, h[l]? = some c → c.live = true → addrMap l = some addr →
        linkedReportFinish art.linked ≤ addr.value) ∧
      ReleasedBlocks (linkedReportFinish art.linked) h mem addrMap blocks ∧
      CanonicalFrom 0 h mem addrMap ∧
      Numbers h mem addrMap)

/-- A start of the binary has canonical headers. Without this field of the relation, every artifact had a
related start with a persistent string whose count is 1. -/
theorem BinaryBlocks.canonical {art : BinaryArtifact} {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32}
    {mem : MemoryState} {addrMap : AddrMap} (related : BinaryBlocks art blocks h mem addrMap)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus) : CanonicalFrom 0 h mem addrMap :=
  (related.2 fits).2.2.2.2.2.1

/-- A start of the binary has canonical numbers. -/
theorem BinaryBlocks.numbers {art : BinaryArtifact} {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32}
    {mem : MemoryState} {addrMap : AddrMap} (related : BinaryBlocks art blocks h mem addrMap)
    (fits : linkedReportFinish art.linked + floorBytes < wordModulus) : Numbers h mem addrMap :=
  (related.2 fits).2.2.2.2.2.2

/-- The heap relation of the binary model: `BinaryBlocks` for some list of released blocks. -/
def binaryHeapRel (art : BinaryArtifact) : HeapRelation :=
  fun h mem addrMap => ∃ blocks, BinaryBlocks art blocks h mem addrMap

/-- The states in which the laws of the host are asked. This is the relation that the hosted run keeps, with
the list `mem.released` in which the host allocates. `binaryHeapRel` does not fit here: it says nothing
about that list, and it wants the frontier below `2^32`, but the host may fill the memory to the end. See
`bugs/FIR-BUG-wasm-none-headroom-certificate-heap-relation.md`.

The two relations are incomparable. This one says nothing about the free lists in memory and the report
range. That is enough because a linked binary has no imports (`binaryArtifact_selfContained_invariants`),
so no host runs on its memory. A binary with imports would need these conditions for the reply too. -/
abbrev binaryHostRel (art : BinaryArtifact) : HeapRelation :=
  MemRel true (ClosureTables.ofModule art.source)

theorem binaryHeapRel_mapped {art : BinaryArtifact} {h : Spec.Heap .bits32}
    {mem : MemoryState} {addrMap : AddrMap} {l : Spec.Location}
    (rel : binaryHeapRel art h mem addrMap) (live : Spec.LiveAt h l) :
    ∃ addr, addrMap l = some addr ∧ addr.classify = .heap :=
  let ⟨_, related⟩ := rel
  HeapRel.mapped related.1 live

/-- Place each live location sequentially starting at `base`. -/
private def placeFromBase (base : Nat) (h : Spec.Heap .bits32) : AddrMap := fun l =>
  match h[l]? with
  | some c => if c.live then Word32.ofNat? (base + offset h l) else none
  | none => none

/-- Pack a small owned heap starting at any aligned `base` with room for `floorBytes`. -/
private theorem packFromBase {tables : ClosureTables} {m : Spec.Module}
    {rt : Spec.Runtime .bits32} {roots : Spec.Roots} {base : Nat}
    (basePos : 0 < base) (baseMod : base % 8 = 0)
    (baseRoom : base + floorBytes < wordModulus)
    (own : Spec.Ownership m rt roots Spec.noSlots)
    (small : heapBytes rt.heap ≤ floorBytes)
    (known : ∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true →
      LayoutAvailable tables c.object) :
    ∃ mem addrMap,
      LiveMappedHeapRel tables rt.heap mem addrMap ∧
      base ≤ mem.heapCursor ∧
      mem.heapCursor ≤ base + heapBytes rt.heap ∧
      mem.memory.size = mem.heapCursor ∧
      (∀ l addr, addrMap l = some addr → base ≤ addr.value) ∧
      (∀ n < base, mem.memory[n]? = some 0) ∧
      CanonicalFrom 0 rt.heap mem addrMap ∧ Numbers rt.heap mem addrMap := by
  generalize eh : rt.heap = h at small known
  have total : offset h h.size ≤ floorBytes := Nat.le_trans (offset_le h) small
  have lt_size : ∀ {l : Nat} {c : Spec.HeapCell .bits32}, h[l]? = some c → l < h.size :=
    fun e => (Array.getElem?_eq_some_iff.mp e).1
  have span : ∀ {l : Nat} {c : Spec.HeapCell .bits32}, h[l]? = some c → c.live = true →
      spanAt h l = cellBytes c.object := by
    intro l c e a; simp [spanAt, e, a]
  have placed : ∀ {l : Nat} {c : Spec.HeapCell .bits32}, h[l]? = some c → c.live = true →
      ∃ addr, placeFromBase base h l = some addr ∧ addr.value = base + offset h l ∧
        addr.classify = .heap := by
    intro l c e a
    have next := offset_next h (lt_size e)
    have mod := offset_mod h l
    have fits : base + offset h l < wordModulus := by omega
    refine ⟨⟨base + offset h l, fits⟩, by simp [placeFromBase, e, a, Word32.ofNat?, fits], rfl, ?_⟩
    have nonzero : ¬ base + offset h l = 0 := by omega
    have even : ¬ (base + offset h l) % 2 = 1 := by omega
    have aligned : (base + offset h l) % target.heapAlignment = 0 := by
      simp only [target]; omega
    unfold Word32.classify
    exact (ite_eq_right nonzero).trans ((ite_eq_right even).trans (ite_eq_left aligned))
  have image : ∀ l : Nat, ∃ bs : List UInt8, bs.length = spanAt h l ∧
      ∀ c, h[l]? = some c → c.live = true → ∃ s : Shape, ∀ (state : MemoryState) (addr : Word32),
        addr.classify = .heap → state.heapCursor ≤ state.memory.size →
        addr.value + cellBytes c.object ≤ state.heapCursor → Stored state.memory addr.value bs →
        state.readLiveHeader addr = .ok (s.header c) ∧
          (s.header c).allocationBytes.toNat = cellBytes c.object ∧
          CellRel tables state (placeFromBase base h) addr c ∧
          (s.header c).ExactWords state.memory addr ∧ ((s.header c).persistent = true → (s.header c).refCount = 0) ∧
          NumberShape c.object (s.header c) := by
    intro l
    cases e : h[l]? with
    | none => exact ⟨[], by simp [spanAt, e], by simp⟩
    | some c =>
      cases a : c.live with
      | false => exact ⟨[], by simp [spanAt, e, a], by simp [a]⟩
      | true =>
        have coh := own.coherent l c (by rw [eh]; exact e) a
        have bound : cellBytes c.object < 2 ^ 32 := by
          have := offset_next h (lt_size e); rw [span e a] at this
          simp only [wordModulus] at baseRoom; omega
        obtain ⟨s, len, made⟩ := object_image (am := placeFromBase base h) coh.1
          (known l c e a) bound (by
            intro v hv child hc
            obtain ⟨j, hj⟩ := Array.getElem?_of_mem hv
            obtain ⟨rank, edge⟩ := own.graph
            obtain ⟨d, hd, live, _⟩ := edge l c j v child (by rw [eh]; exact e) a hj rfl hc
            obtain ⟨x, hx, _, heap⟩ := placed (by rw [← eh]; exact hd) live
            exact ⟨x, hx, heap⟩)
        have room : headerBytes + payloadBytes c.object ≤ cellBytes c.object := align8_ge _
        refine ⟨headerImage (s.header c) ++
          (s.payload ++ List.replicate (cellBytes c.object - (headerBytes + payloadBytes c.object)) 0),
          ?_, ?_⟩
        · rw [span e a]
          simp only [List.length_append, headerImage_length, List.length_replicate, len]; omega
        rintro _ ⟨⟩ _
        refine ⟨s, ?_⟩
        intro state addr heap within inside stored
        have alloc : (s.header c).allocationBytes.toNat = cellBytes c.object := by
          simp only [Shape.header, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt bound
        have read : state.readLiveHeader addr = .ok (s.header c) := by
          have aligned : cellBytes c.object % 8 = 0 := align8_mod _
          have top : headerBytes ≤ cellBytes c.object := by omega
          have fit : addr.value + cellBytes c.object ≤ state.memory.size := by omega
          have alive : (s.header c).live = true := rfl
          simp [MemoryState.readLiveHeader, heap, stored.left.header, alive, alloc, target,
            aligned, top, fit, bind, Except.bind, pure, Except.pure]
        have rc := rcRel (s := s) coh.2
        have ⟨rel, shape⟩ := made state addr read heap inside rc stored.right.left
        exact ⟨read, alloc, ⟨_, read, by rw [alloc]; exact inside, rc, rel⟩, stored.left.exactWords,
          (fun p => by have p : c.persistent = true := p; simp [Shape.header, rcWord, p]), shape⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice image
  let bytes := List.replicate base (0 : UInt8) ++ (List.range h.size).flatMap g
  have width : ∀ n, ((List.range n).flatMap g).length = offset h n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [offset, (hg n).1]
  let state : MemoryState := ⟨bytes.toArray, base + offset h h.size, []⟩
  have size : state.memory.size = state.heapCursor := by simp [state, bytes, width]
  have stored : ∀ {l : Nat}, l < h.size → Stored state.memory (base + offset h l) (g l) := by
    intro l lt
    have all : Stored state.memory 0 bytes := by intro i b e; simpa [state] using e
    have cells := all.right
    rw [List.length_replicate, Nat.zero_add] at cells
    exact cells.piece rfl (fun i => by simp [offset, (hg i).1]) lt
  have cell : ∀ {l : Nat} {c : Spec.HeapCell .bits32} {addr : Word32},
      h[l]? = some c → c.live = true → placeFromBase base h l = some addr →
      addr.value = base + offset h l ∧ ∃ hdr, state.readLiveHeader addr = .ok hdr ∧
        hdr.allocationBytes.toNat = spanAt h l ∧ addr.classify = .heap ∧
        CellRel tables state (placeFromBase base h) addr c ∧
        hdr.ExactWords state.memory addr ∧ (hdr.persistent = true → hdr.refCount = 0) ∧
        NumberShape c.object hdr := by
    intro l c addr e a at_
    obtain ⟨x, hx, val, heap⟩ := placed e a
    obtain rfl : x = addr := Option.some.inj (hx.symm.trans at_)
    obtain ⟨s, ok⟩ := (hg l).2 c e a
    have next := offset_next h (lt_size e)
    rw [span e a] at next
    obtain ⟨read, alloc, rel, canonical⟩ := ok state x heap (by omega)
      (by simp only [state]; omega) (by rw [val]; exact stored (lt_size e))
    exact ⟨val, _, read, by rw [alloc, span e a], heap, rel, canonical⟩
  have hHeapRel : HeapRel tables h state (placeFromBase base h) := by
    refine ⟨⟨?_, by omega, fun a lo hi => by omega⟩, by simp only [state]; omega, ?_, ?_, ?_⟩
    · have := offset_mod h h.size; simp only [state, target]; omega
    · intro l addr e
      unfold placeFromBase at e
      split at e
      · next c at_ => exact lt_size at_
      · cases e
    · intro l c e a
      obtain ⟨addr, at_, _⟩ := placed e a
      obtain ⟨_, _, _, _, heap, rel, _⟩ := cell e a at_
      exact ⟨addr, at_, heap, rel⟩
    · intro l₁ l₂ c₁ c₂ a₁ a₂ h₁ h₂ ne e₁ v₁ e₂ v₂ p₁ p₂ r₁ r₂
      obtain ⟨x₁, k₁, s₁, n₁, _⟩ := cell e₁ v₁ p₁
      obtain ⟨x₂, k₂, s₂, n₂, _⟩ := cell e₂ v₂ p₂
      obtain rfl := Except.ok.inj (s₁.symm.trans r₁)
      obtain rfl := Except.ok.inj (s₂.symm.trans r₂)
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · have := offset_next h lt; left; omega
      · have := offset_next h lt; right; omega
  have hLiveMap : ∀ l addr, placeFromBase base h l = some addr →
      Spec.LiveAt h l ∧ base ≤ addr.value := by
    intro l addr e
    unfold placeFromBase at e
    cases at_ : h[l]? with
    | none => simp [at_] at e
    | some c =>
      rw [at_] at e
      cases live : c.live with
      | false => simp [live] at e
      | true =>
        simp only [live, ↓reduceIte, Word32.ofNat?] at e
        split at e
        · cases e
          exact ⟨⟨c, at_, live⟩, Nat.le_add_right base _⟩
        · cases e
  refine ⟨state, placeFromBase base h,
    ⟨by simpa [eh] using hHeapRel, fun l addr e => by
      simpa [eh] using (hLiveMap l addr e).1⟩,
    Nat.le_add_right base _,
    by simpa [state, eh] using Nat.add_le_add_left (offset_le h) base,
    size,
    fun l addr e => (hLiveMap l addr e).2,
    fun n lt => by simp [state, bytes, List.getElem?_append_left, lt],
    ⟨Nat.zero_le _, fun l c a hdr e live at_ read => ?_⟩, fun l c a hdr e live at_ read => ?_⟩
  all_goals
    obtain ⟨_, _, read', _, _, _, words, zero, shape⟩ :=
      cell (c := c) (l := l) (by first | exact e | (rw [eh] at e; exact e)) live at_
    cases read'.symm.trans read
  · exact ⟨Nat.zero_le _, words, zero⟩
  · exact shape

theorem binaryHeapRel_represents {art : BinaryArtifact} {m : Spec.Module}
    {rt : Spec.Runtime .bits32} {roots : Spec.Roots}
    (own : Spec.Ownership m rt roots Spec.noSlots)
    (small : heapBytes rt.heap ≤ floorBytes)
    (known : ∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true →
      Known (binaryClosures art) c.object) :
    ∃ mem addrMap, binaryHeapRel art rt.heap mem addrMap := by
  by_cases hFits : linkedReportFinish art.linked + floorBytes < wordModulus
  · obtain ⟨mem, addrMap, hLive, hGe, hLe, hSize, hAddr, hZero, hCanon⟩ :=
      packFromBase (tables := ClosureTables.ofModule art.source)
        (linkedReportFinish_pos art.linked) (linkedReportFinish_mod art.linked) hFits own small
        (fun l c e live => .of_known (ClosureTables.ofModule_cover art.source) (known l c e live))
    refine ⟨mem, addrMap, [], hLive.1, fun _ => ⟨hGe, by omega, by omega, fun l _ a _ _ => hAddr l a,
      .empty (by omega) (fun n lt => hZero n (Nat.lt_of_lt_of_le lt (linkedReportFinish_ge_heapBase _))), hCanon⟩⟩
  · obtain ⟨mem, addrMap, hLive⟩ :=
      liveMappedHeap_represents (ClosureTables.ofModule_cover art.source) own small known
    exact ⟨mem, addrMap, [], hLive.1, fun h => False.elim (hFits h)⟩

/-! ## 2. Resident panic-report range and linear memory conversion -/

/-- Every small well-formed heap also has a memory in which the laws of the host hold. -/
theorem binaryHostRel_represents {art : BinaryArtifact} {m : Spec.Module}
    {rt : Spec.Runtime .bits32} {roots : Spec.Roots}
    (own : Spec.Ownership m rt roots Spec.noSlots) (small : heapBytes rt.heap ≤ floorBytes)
    (known : ∀ (l : Spec.Location) c, rt.heap[l]? = some c → c.live = true →
      Known (binaryClosures art) c.object) :
    ∃ mem addrMap, binaryHostRel art rt.heap mem addrMap :=
  have ⟨_, map, rel⟩ := HeapRel.represents_canonical (ClosureTables.ofModule_cover art.source) own small known
  ⟨_, map, MemRel.emptied true rel.1 rel.2.1 rel.2.2⟩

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

/-- On any decoded compiled module, `reportDescriptor decoded` agrees with
`linkedReportStart source` and `linkedReportFinish source`. -/
theorem reportDescriptor_eq_linked {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded source bytes rows decoded) :
    (reportDescriptor decoded).start = linkedReportStart source ∧
    (reportDescriptor decoded).finish = linkedReportFinish source := by
  obtain ⟨memDecl, hMem⟩ := Option.isSome_iff_exists.mp d.hasMemory
  have hDecMem : decoded.memory = some {
      pagesMin := memDecl.pagesMin
      pagesMax := memDecl.pagesMax
      data := source.dataSegments.toList.map FirTalos.dataSegment } := by
    rw [d.layout.memory, hMem]
    rfl
  have hStart : (reportDescriptor decoded).start = linkedReportStart source := by
    simp only [reportDescriptor, reportRangeStart, linkedReportStart, hDecMem,
      foldl_dataSegments_eq, segmentEnd]
  refine ⟨hStart, ?_⟩
  rw [ResidentPanicReport.Descriptor.finish, linkedReportFinish, hStart]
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

/-- `resetReportHeader` changes only bytes of the report range. -/
theorem resetReportHeader_bytes {mem : Wasm.Mem} {desc : ResidentPanicReport.Descriptor} {n : Nat}
    (room : ResidentPanicReport.reportHeaderBytes ≤ desc.byteLength) (fits : desc.finish ≤ UInt32.size)
    (out : n < desc.start ∨ desc.finish ≤ n) : (resetReportHeader mem desc).bytes n = mem.bytes n := by
  unfold resetReportHeader
  split
  · unfold ResidentPanicReport.Descriptor.finish ResidentPanicReport.reportHeaderBytes at *
    have first : (UInt32.ofNat desc.start).toNat = desc.start := UInt32.toNat_ofNat_of_lt' (by omega)
    have second : (UInt32.ofNat (desc.start + ResidentPanicReport.overflowOffset)).toNat = desc.start + 4 :=
      UInt32.toNat_ofNat_of_lt' (by unfold ResidentPanicReport.overflowOffset; omega)
    simp only [Wasm.Mem.write32, first, second]
    repeat rw [ite_eq_right (by omega)]
  · rfl

theorem loadMemory_image {base : Wasm.Mem} {ms : MemoryState} {n : Nat} (lt : n < ms.memory.size) :
    (loadMemory base ms).bytes n = (image ms).bytes n := by
  simp [loadMemory, image, Array.getElem?_eq_getElem lt]

/-- The memory before a call has the same free lists as the related start. -/
theorem ReleasedBlocks.loaded {tables : ClosureTables} {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module} (d : Decoded source bytes rows decoded)
    {h : Spec.Heap .bits32} {ms : MemoryState} {addrMap : AddrMap} {blocks : ReleasedBlockIndex}
    (free : ReleasedBlocks (linkedReportFinish source) h ms addrMap blocks)
    (rel : HeapRel tables h ms addrMap) (room : linkedReportFinish source ≤ ms.heapCursor) (base : Wasm.Mem) :
    FreeLists (resetReportHeader (loadMemory base ms) (reportDescriptor decoded)) ms.heapCursor blocks := by
  obtain ⟨first, last⟩ := reportDescriptor_eq_linked d
  have low := linkedReportStart_ge_heapBase source
  have inside := rel.frontier.cursorInBounds
  have fits := free.lists.fits
  refine free_lists_frame free.lists (Nat.le_refl _) fits fun n at_ => ?_
  obtain ⟨place, lt⟩ := free.watched (linkedReportFinish_ge_heapBase source) room at_
  rw [resetReportHeader_bytes (by simp only [reportDescriptor]; exact Nat.le_trans (by decide) (align8_ge _))
    (by omega) (by omega)]
  exact loadMemory_image (by omega)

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

/-! ### Cache slots

Slot `i` of a list of names is the flag global `2 * i` and the value global `2 * i + 1`.
These functions see only the list of globals, so they fit every host type. -/

/-- The globals with the filled caches in their slots, from slot `index` on. A slot without a
value in `caches` stays as it is. -/
def installSlots (caches : List (Name × ConcreteValue)) : List Name → Nat → List Wasm.Value → List Wasm.Value
  | [], _, globals => globals
  | name :: rest, index, globals =>
    installSlots caches rest (index + 1) <| match caches.lookup name with
      | none => globals
      | some value => (globals.set (2 * index + 1) (physicalOfLane value.toLaneValue)).set (2 * index) (.i32 1)

/-- The filled slots of the globals in slot order, from slot `index` on. -/
def readSlots : List Name → Nat → List Wasm.Value → List (Name × ConcreteValue)
  | [], _, _ => []
  | name :: rest, index, globals =>
    let tail := readSlots rest (index + 1) globals
    match globals[2 * index]?, globals[2 * index + 1]? with
    | some (.i32 1), some physical =>
      match returnedLane physical with
      | some value => (name, value) :: tail
      | none => tail
    | _, _ => tail

/-- A store with the filled caches of the caller in their slots. -/
def installCaches (slots : List Name) (caches : List (Name × ConcreteValue)) (store : Wasm.Store Unit) :
    Wasm.Store Unit :=
  { store with globals := ⟨installSlots caches slots 0 store.globals.globals⟩ }

/-- The caches after a call: what the filled slots hold, in slot order. A cache of the caller
without a slot has no place in the instance and is not returned. -/
def returnedCaches (slots : List Name) (store : Wasm.Store Unit) : List (Name × ConcreteValue) :=
  readSlots slots 0 store.globals.globals

theorem installCaches_nil (caches : List (Name × ConcreteValue)) (store : Wasm.Store Unit) :
    installCaches [] caches store = store := rfl

/-- Slots without a value in the caches stay as they are. -/
theorem installSlots_cold {caches : List (Name × ConcreteValue)} {slots : List Name}
    (cold : ∀ name ∈ slots, caches.lookup name = none) (index : Nat) (globals : List Wasm.Value) :
    installSlots caches slots index globals = globals := by
  induction slots generalizing index with
  | nil => rfl
  | cons name rest ih =>
    rw [installSlots, cold name (List.mem_cons_self ..)]
    exact ih (fun n mem => cold n (List.mem_cons_of_mem _ mem)) _

/-- A start without filled slots does not change the store. -/
theorem installCaches_cold {caches : List (Name × ConcreteValue)} {slots : List Name}
    (cold : ∀ name ∈ slots, caches.lookup name = none) (store : Wasm.Store Unit) :
    installCaches slots caches store = store := by
  unfold installCaches
  rw [installSlots_cold cold]

theorem returnedCaches_nil (store : Wasm.Store Unit) : returnedCaches [] store = [] := rfl

theorem installSlots_length (caches : List (Name × ConcreteValue)) (slots : List Name) (index : Nat)
    (globals : List Wasm.Value) : (installSlots caches slots index globals).length = globals.length := by
  induction slots generalizing index globals with
  | nil => rfl
  | cons name rest ih =>
    rw [installSlots, ih]
    cases caches.lookup name <;> simp

/-- Slots from `index` on do not write the globals of earlier slots, or globals that are not slots. -/
theorem installSlots_other (caches : List (Name × ConcreteValue)) (slots : List Name) (index : Nat)
    (globals : List Wasm.Value) {k : Nat} (out : k < 2 * index ∨ 2 * (index + slots.length) ≤ k) :
    (installSlots caches slots index globals)[k]? = globals[k]? := by
  induction slots generalizing index globals with
  | nil => rfl
  | cons name rest ih =>
    rw [installSlots, ih _ _ (by simp only [List.length_cons] at out; omega)]
    simp only [List.length_cons] at out
    cases caches.lookup name with
    | none => rfl
    | some value =>
      dsimp only
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

/-- Every name that `readSlots` returns is a slot. -/
theorem readSlots_names {slots : List Name} {index : Nat} {globals : List Wasm.Value}
    {cache : Name × ConcreteValue} (member : cache ∈ readSlots slots index globals) : cache.1 ∈ slots := by
  induction slots generalizing index with
  | nil => simp [readSlots] at member
  | cons name rest ih =>
    unfold readSlots at member
    dsimp only at member
    split at member
    · split at member
      · rcases List.mem_cons.mp member with rfl | tail
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih tail)
      · exact List.mem_cons_of_mem _ (ih member)
    · exact List.mem_cons_of_mem _ (ih member)

/-- Every cache after a call belongs to a slot. -/
theorem returnedCaches_slotted {slots : List Name} {store : Wasm.Store Unit} :
    ∀ c ∈ returnedCaches slots store, c.1 ∈ slots :=
  fun _ member => readSlots_names member

/-- Reading right after the installation gives the installed values in slot order. The slots must
be globals, and a slot without a value must not have a set flag before. -/
theorem readSlots_installSlots {caches : List (Name × ConcreteValue)} {slots : List Name} {index : Nat}
    {globals : List Wasm.Value} (range : 2 * (index + slots.length) ≤ globals.length)
    (clear : ∀ k, index ≤ k → k < index + slots.length → globals[2 * k]? ≠ some (.i32 1)) :
    readSlots slots index (installSlots caches slots index globals) =
      slots.filterMap fun name => (caches.lookup name).map fun value => (name, value) := by
  induction slots generalizing index globals with
  | nil => rfl
  | cons name rest ih =>
    simp only [List.length_cons] at range clear
    rw [installSlots, readSlots]
    dsimp only
    rw [installSlots_other _ _ _ _ (.inl (by omega)), installSlots_other _ _ _ _ (.inl (by omega))]
    cases found : caches.lookup name with
    | none =>
      dsimp only
      rw [ih (by omega) (fun k lo hi => clear k (by omega) (by omega))]
      have flag := clear index (Nat.le_refl _) (by omega)
      rw [List.filterMap_cons, found]
      split
      · next eq _ => exact (flag eq).elim
      · rfl
    | some value =>
      dsimp only
      rw [ih (by simp only [List.length_set]; omega) (fun k lo hi => by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
        exact clear k (by omega) (by omega))]
      rw [List.getElem?_set_self (by simp only [List.length_set]; omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
      simp only [returnedLane_physical, List.filterMap_cons, found, Option.map_some]

/-- A repeated name, a slot without a value and a cache without a slot: the first value of the
repeated name comes back, and nothing else. -/
example (a b c : Name) (ab : (b == a) = false) (bc : (b == c) = false) (v w u : ConcreteValue) :
    let zeros : List Wasm.Value := [.i32 0, .i32 0, .i32 0, .i32 0]
    readSlots [a, b] 0 (installSlots [(a, v), (a, w), (c, u)] [a, b] 0 zeros) = [(a, v)] := by
  intro zeros
  rw [readSlots_installSlots (by simp [zeros]) (fun k _ hi => by
    have : k = 0 ∨ k = 1 := by simp only [List.length_cons, List.length_nil] at hi; omega
    rcases this with rfl | rfl <;> simp [zeros])]
  simp [List.lookup, ab, bc]

/-- One entry per name, all of them slots: the installed values are the given caches, up to order. -/
theorem installed_perm {caches : List (Name × ConcreteValue)} {slots : List Name}
    (single : (caches.map Prod.fst).Nodup) (named : ∀ c ∈ caches, c.1 ∈ slots) (distinct : slots.Nodup) :
    (slots.filterMap fun name => (caches.lookup name).map fun value => (name, value)).Perm caches := by
  induction caches generalizing slots with
  | nil => simp
  | cons cache rest ih =>
    obtain ⟨key, value⟩ := cache
    obtain ⟨before, after, rfl⟩ := List.append_of_mem (named _ (List.mem_cons_self ..))
    simp only [List.map_cons, List.nodup_cons] at single
    have apart : key ∉ before ∧ key ∉ after := by
      have := List.nodup_append.mp distinct
      refine ⟨fun mem => this.2.2 key mem key (List.mem_cons_self ..) rfl, (List.nodup_cons.mp this.2.1).1⟩
    have other : ∀ part : List Name, key ∉ part →
        (part.filterMap fun name => (List.lookup name ((key, value) :: rest)).map fun v => (name, v)) =
          part.filterMap fun name => (rest.lookup name).map fun v => (name, v) := by
      intro part out
      induction part with
      | nil => rfl
      | cons name tail ih =>
        have ne : (name == key) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; rintro rfl; exact out (List.mem_cons_self ..)
        rw [List.filterMap_cons, List.filterMap_cons, ih fun mem => out (List.mem_cons_of_mem _ mem),
          List.lookup_cons, ne]
    rw [List.filterMap_append, List.filterMap_cons, other before apart.1, other after apart.2]
    simp only [List.lookup_cons, beq_self_eq_true, Option.map_some]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    rw [← List.filterMap_append]
    refine ih single.2 (fun c mem => ?_) ?_
    · have at_ := named c (List.mem_cons_of_mem _ mem)
      have ne : c.1 ≠ key := fun eq => single.1 (eq ▸ List.mem_map_of_mem mem)
      simp only [List.mem_append, List.mem_cons] at at_ ⊢
      rcases at_ with l | e | r
      · exact .inl l
      · exact (ne e).elim
      · exact .inr r
    · have := List.nodup_append.mp distinct
      refine List.nodup_append.mpr ⟨this.1, (List.nodup_cons.mp this.2.1).2, fun a l b r => ?_⟩
      exact this.2.2 a l b (List.mem_cons_of_mem _ r)

open FirTalos.HostedSteps (readDeclaredCachesFrom readDeclaredCaches)

/-- The hosted model reads its declared slots with the same function. -/
theorem readDeclaredCachesFrom_eq (declarations : List (Name × AbiKind)) (store : Wasm.Store Host) (index : Nat) :
    readDeclaredCachesFrom declarations store index =
      readSlots (declarations.map Prod.fst) index store.globals.globals := by
  induction declarations generalizing index with
  | nil => rfl
  | cons declaration rest ih =>
    obtain ⟨name, kind⟩ := declaration
    simp only [readDeclaredCachesFrom, List.map_cons, readSlots, ih]
    rfl

/-- The caches that the hosted model returns, by the functions of this file. The hosted
slots are all lazy constants of the program, and the binary keeps only the live ones. -/
theorem readInstance_eq (art : HostedArtifact) (init : TargetInit) (store : Wasm.Store Host) :
    readInstance art init store =
      readSlots ((cacheDeclarations art.symbolic).map Prod.fst) 0 store.globals.globals ++
        init.state.caches.filter fun cache => decide (cache.1 ∉ (cacheDeclarations art.symbolic).map Prod.fst) := by
  simp only [readInstance, readDeclaredCaches, readDeclaredCachesFrom_eq]

private theorem foldl_size_two {α β : Type} (f : Array β → α → Array β) (xs : List α) (acc : Array β)
    (step : ∀ kinds, ∀ x ∈ xs, (f kinds x).size = kinds.size + 2) :
    (xs.foldl f acc).size = acc.size + 2 * xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, ih _ (fun kinds y mem => step kinds y (List.mem_cons_of_mem _ mem)),
      step acc x (List.mem_cons_self ..), List.length_cons]
    omega

/-- A valid module has a flag global and a value global for each of its initializers. -/
theorem cacheGlobalKinds_size {m : Fir.Wasm.Module} (valid : Fir.Wasm.validateModule m = .ok ()) :
    m.cacheGlobalKinds.size = 2 * m.initializers.size := by
  have summary := Fir.Wasm.lazyCacheInitializersValid_of_validateModule valid
  simp only [Fir.Wasm.Module.lazyCacheInitializersValid, Bool.and_eq_true] at summary
  unfold Fir.Wasm.Module.cacheGlobalKinds
  rw [← Array.foldl_toList, foldl_size_two]
  · simp
  · intro kinds name mem
    have ok := (Array.all_eq_true'.mp summary.2) name (by simpa using mem)
    cases found : m.callSignature? (.declaration name) with
    | none => simp [found] at ok
    | some signature =>
      simp only [found, Bool.and_eq_true, beq_iff_eq] at ok
      have first : signature.results[0]? = some (signature.results[0]'(by omega)) :=
        Array.getElem?_eq_getElem _
      simp only [first, Array.size_push]

/-- The slots of a compiled binary are globals of the decoded module. The premise says that the
initializers of the linked module are the renamed slots, in order. -/
theorem binarySlots_range {art : BinaryArtifact} {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded art.linked art.bytes rows decoded)
    (kept : art.linked.initializers.toList = (binarySlots art).map (BinaryNames.reference art.source)) :
    2 * (binarySlots art).length ≤ decoded.globals.length := by
  have count := congrArg List.length d.layout.globals
  have size := cacheGlobalKinds_size d.valid
  have same := congrArg List.length kept
  simp only [List.length_map, FirTalos.globalDecls, List.length_append, Array.length_toList] at count same
  omega

/-- Build the initial Talos store for executing a decoded binary from `init`. The filled caches
of the caller go to the slots of their names. -/
def binaryInitialStore (m : Wasm.Module) (slots : List Name) (init : TargetInit) : Wasm.Store Unit :=
  let base : Wasm.Store Unit := m.initialStore
  let mem := resetReportHeader (loadMemory base.mem init.state.mem) (reportDescriptor m)
  installCaches slots init.state.caches (syncInitialFrontier m { base with mem } init.state.mem.heapCursor)

/-- The start with warm caches is the start without slots, with the caches installed. -/
theorem binaryInitialStore_installed (m : Wasm.Module) (slots : List Name) (init : TargetInit) :
    binaryInitialStore m slots init = installCaches slots init.state.caches (binaryInitialStore m [] init) := rfl

/-- Without slots, the start is the module's store with the caller's memory and frontier. -/
theorem binaryInitialStore_nil (m : Wasm.Module) (init : TargetInit) :
    binaryInitialStore m [] init =
      syncInitialFrontier m { (m.initialStore : Wasm.Store Unit) with
        mem := resetReportHeader (loadMemory (m.initialStore : Wasm.Store Unit).mem init.state.mem)
          (reportDescriptor m) } init.state.mem.heapCursor := rfl

/-- A cold start does not depend on the slots. -/
theorem binaryInitialStore_cold {m : Wasm.Module} {slots : List Name} {init : TargetInit}
    (cold : ∀ name ∈ slots, init.state.caches.lookup name = none) :
    binaryInitialStore m slots init = binaryInitialStore m [] init := by
  rw [binaryInitialStore_installed, installCaches_cold cold]

/-- Installed caches change only globals. -/
theorem binaryInitialStore_mem (m : Wasm.Module) (slots : List Name) (init : TargetInit) :
    (binaryInitialStore m slots init).mem = (binaryInitialStore m [] init).mem := rfl

/-- A slot without a value, and every global that is not a slot, is as in the start without slots. -/
theorem binaryInitialStore_global (m : Wasm.Module) (slots : List Name) (init : TargetInit) {k : Nat}
    (out : 2 * slots.length ≤ k) :
    (binaryInitialStore m slots init).globals.globals[k]? = (binaryInitialStore m [] init).globals.globals[k]? :=
  installSlots_other _ _ 0 _ (.inr (by omega))

/-- Reading back right after the start gives the installed caches in slot order: for each slot
the first cache of the caller with its name, if there is one. The slots must be globals with clear flags in the start without slots. -/
theorem returnedCaches_start {m : Wasm.Module} {slots : List Name} {init : TargetInit}
    (range : 2 * slots.length ≤ (binaryInitialStore m [] init).globals.globals.length)
    (clear : ∀ k < slots.length, (binaryInitialStore m [] init).globals.globals[2 * k]? ≠ some (.i32 1)) :
    returnedCaches slots (binaryInitialStore m slots init) =
      slots.filterMap fun name => (init.state.caches.lookup name).map fun value => (name, value) := by
  unfold returnedCaches
  rw [binaryInitialStore_installed]
  exact readSlots_installSlots (by omega) (fun k _ hi => clear k (by omega))

/-- The round trip: with one cache per name and all names slots, reading back right after the
start gives the caches of the caller, up to order. No condition on the lanes is needed, because
`returnedLane` inverts `physicalOfLane` on every value. -/
theorem returnedCaches_start_perm {m : Wasm.Module} {slots : List Name} {init : TargetInit}
    (range : 2 * slots.length ≤ (binaryInitialStore m [] init).globals.globals.length)
    (clear : ∀ k < slots.length, (binaryInitialStore m [] init).globals.globals[2 * k]? ≠ some (.i32 1))
    (single : (init.state.caches.map Prod.fst).Nodup) (named : ∀ c ∈ init.state.caches, c.1 ∈ slots)
    (distinct : slots.Nodup) :
    (returnedCaches slots (binaryInitialStore m slots init)).Perm init.state.caches := by
  rw [returnedCaches_start range clear]
  exact installed_perm single named distinct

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

/-- Exhaustion witness emitted when the resident panic-report range overflows. -/
def panicReportOverflowWitness (desc : ResidentPanicReport.Descriptor) (stepIndex : Nat) :
    ExhaustionWitness where
  kind := .other "panic report"
  operation := "fir_panic_report_append"
  stepIndex := stepIndex
  requested := desc.capacity + 1
  available := desc.capacity
  exceeded := Nat.lt_succ_self desc.capacity

/-- The emitted code leaves this heap frontier before it traps for lack of memory.
It is not aligned, so no other code writes it. -/
def exhaustedFrontier : Nat := wordModulus - 1

/-- Evidence for a trap that leaves `exhaustedFrontier`. -/
def heapExhaustionWitness (stepIndex : Nat) : ExhaustionWitness where
  kind := .heapMemory
  operation := "fir_heap_allocate"
  stepIndex := stepIndex
  requested := wordModulus + 1
  available := wordModulus
  exceeded := Nat.lt_succ_self wordModulus

/-- A trap with a complete report. `marked` says that memory ran out. -/
def trapBehavior (reports : Array Observed) (world stepIndex : Nat) : Bool → RawTargetBehavior
  | true => .exhausted reports world (heapExhaustionWitness stepIndex)
  | false => .goesWrong reports

theorem trapBehavior_ne {reports t : Array Observed} {world stepIndex w : Nat} {r : RawTargetResult}
    {marked : Bool} (h : .terminates t w r = trapBehavior reports world stepIndex marked) : False := by
  cases marked <;> cases h

/-- A run that returned `values`, read from its last memory. -/
def returnedBehavior (m : Wasm.Module) (slots : List Name) (init : TargetInit) (store : Wasm.Store Unit)
    (values : List Wasm.Value) : RawTargetBehavior :=
  match readPanicReports store.mem (reportDescriptor m) with
  | .error _ => .goesWrong #[]
  | .ok (reports, true) =>
    .exhausted reports init.world (panicReportOverflowWitness (reportDescriptor m) 0)
  | .ok (reports, false) =>
    match values with
    | [value] =>
      match returnedLane value with
      | some result =>
        .terminates reports init.world
          ⟨⟨readMemoryState m store init.state.mem.heapCursor, returnedCaches slots store⟩, result⟩
      | none => .goesWrong reports
    | _ => .goesWrong reports

/-- Without slots, a run returns no caches. -/
theorem returnedBehavior_nil (m : Wasm.Module) (init : TargetInit) (store : Wasm.Store Unit)
    (values : List Wasm.Value) :
    returnedBehavior m [] init store values =
      match readPanicReports store.mem (reportDescriptor m) with
      | .error _ => .goesWrong #[]
      | .ok (reports, true) =>
        .exhausted reports init.world (panicReportOverflowWitness (reportDescriptor m) 0)
      | .ok (reports, false) =>
        match values with
        | [value] =>
          match returnedLane value with
          | some result =>
            .terminates reports init.world
              ⟨⟨readMemoryState m store init.state.mem.heapCursor, []⟩, result⟩
          | none => .goesWrong reports
        | _ => .goesWrong reports := by
  unfold returnedBehavior
  rw [returnedCaches_nil]

/-- A run that trapped, read from the memory at the trap. -/
def trappedBehavior (m : Wasm.Module) (init : TargetInit) (stepIndex : Nat)
    (store : Wasm.Store Unit) : RawTargetBehavior :=
  match readPanicReports store.mem (reportDescriptor m) with
  | .error _ => .goesWrong #[]
  | .ok (reports, true) =>
    .exhausted reports init.world (panicReportOverflowWitness (reportDescriptor m) stepIndex)
  | .ok (reports, false) =>
    trapBehavior reports init.world stepIndex (readFrontier m store 0 == exhaustedFrontier)

/-- What is observed of a run of `m`. -/
def observer (m : Wasm.Module) (slots : List Name) (init : TargetInit) : Observer Observed RawTargetResult where
  world := init.world
  events store := match readPanicReports store.mem (reportDescriptor m) with
    | .ok (reports, _) => reports
    | .error _ => #[]
  full store := ∃ reports, readPanicReports store.mem (reportDescriptor m) = .ok (reports, true)
  witness := panicReportOverflowWitness (reportDescriptor m)
  returned := returnedBehavior m slots init
  trapped := trappedBehavior m init

/-- Maximal behavior of executing export index `exp` on a `Wasm.Module` with an
empty host environment (`{}`). `slots` names the cache slots of the module. -/
def moduleRuns (m : Wasm.Module) (slots : List Name) (exp : Nat) (init : TargetInit)
    (raw : RawTargetBehavior) : Prop :=
  (observer m slots init).Runs m (Observer.start exp (binaryInitialStore m slots init) (binaryEntryArgs init)) raw

/-- Tier 3 decoded-Wasm execution semantics. Inspects only `art.bytes` and the names of the slots. -/
def binaryRuns (_tgt : TargetOracle) (art : BinaryArtifact) (exp : Nat)
    (init : TargetInit) (raw : RawTargetBehavior) : Prop :=
  match decodeWasmModule art.bytes with
  | .error _ => raw = .goesWrong #[]
  | .ok decoded => moduleRuns decoded (binarySlots art) exp init raw

/-- A run ends with this evidence: the panic report is full, or a trap left
`exhaustedFrontier`. -/
def moduleValidCut (m : Wasm.Module) (slots : List Name) (exp : Nat) (init : TargetInit)
    (tr : Array Observed) (world : Nat) (ev : ExhaustionWitness) : Prop :=
  moduleRuns m slots exp init (.exhausted tr world ev)

/-- Tier 3 valid exhaustion cut. Inspects only `art.bytes` and the names of the slots. -/
def binaryValidCut (_tgt : TargetOracle) (art : BinaryArtifact) (exp : Nat)
    (init : TargetInit) (tr : Array Observed) (world : Nat) (ev : ExhaustionWitness) : Prop :=
  match decodeWasmModule art.bytes with
  | .error _ => False
  | .ok decoded => moduleValidCut decoded (binarySlots art) exp init tr world ev

theorem moduleRuns_total (m : Wasm.Module) (slots : List Name) (exp : Nat) (init : TargetInit) :
    ∃ b, moduleRuns m slots exp init b :=
  Observer.runs_total _ _ _

theorem moduleRuns_deterministic {m : Wasm.Module} {slots : List Name} {exp : Nat} {init : TargetInit}
    {b c : RawTargetBehavior}
    (hb : moduleRuns m slots exp init b) (hc : moduleRuns m slots exp init c) : b = c :=
  Observer.runs_unique hb hc

theorem binaryRuns_total (tgt : TargetOracle) (art : BinaryArtifact) (exp : Nat)
    (init : TargetInit) : ∃ b, binaryRuns tgt art exp init b := by
  unfold binaryRuns
  cases decodeWasmModule art.bytes with
  | error _ => exact ⟨.goesWrong #[], rfl⟩
  | ok decoded => exact moduleRuns_total decoded _ exp init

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

theorem returnedBehavior_caches {m : Wasm.Module} {slots : List Name} {init : TargetInit}
    {store : Wasm.Store Unit} {values : List Wasm.Value} {t : Array Observed} {w : Nat} {r : RawTargetResult}
    (h : .terminates t w r = returnedBehavior m slots init store values) :
    r.final.caches = returnedCaches slots store := by
  unfold returnedBehavior at h
  split at h
  · nomatch h
  · nomatch h
  · split at h
    · split at h
      · rw [(Behavior.terminates.inj h).2.2]
      · nomatch h
    · nomatch h

theorem trappedBehavior_ne {m : Wasm.Module} {init : TargetInit} {n : Nat} {store : Wasm.Store Unit}
    {t : Array Observed} {w : Nat} {r : RawTargetResult} :
    .terminates t w r ≠ trappedBehavior m init n store := by
  intro h
  unfold trappedBehavior at h
  split at h
  · nomatch h
  · nomatch h
  · exact trapBehavior_ne h

theorem moduleRuns_slotted {m : Wasm.Module} {exp : Nat} {init : TargetInit}
    {t : Array Observed} {w : Nat} {r : RawTargetResult} {slots : List Name}
    (hRun : moduleRuns m slots exp init (.terminates t w r)) :
    ∀ c ∈ r.final.caches, c.1 ∈ slots := by
  rcases Observer.runs_ends hRun with ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
  · rw [returnedBehavior_caches hEq]; exact returnedCaches_slotted
  · exact (trappedBehavior_ne hEq).elim

theorem binaryRuns_slotted {tgt : TargetOracle} {art : BinaryArtifact} {exp : Nat}
    {init : TargetInit} {t : Array Observed} {w : Nat} {r : RawTargetResult}
    (hRun : binaryRuns tgt art exp init (.terminates t w r)) :
    ∀ c ∈ r.final.caches, c.1 ∈ binarySlots art := by
  unfold binaryRuns at hRun
  cases hDec : decodeWasmModule art.bytes with
  | error _ => rw [hDec] at hRun; cases hRun
  | ok decoded =>
    rw [hDec] at hRun
    exact moduleRuns_slotted hRun

/-- A run of emitted code that returns without filling the panic report. -/
theorem moduleRuns_of_run_success {m : Wasm.Module} {slots : List Name} {exp : Nat} {init : TargetInit}
    {fuel : Nat} {val : Wasm.Value} {finalStore : Wasm.Store Unit}
    {reports : Array Observed} {concreteVal : ConcreteValue}
    (emitted : ExecSteps.Emitted m)
    (hRun : Wasm.run fuel m exp (binaryInitialStore m slots init) (binaryEntryArgs init) {} =
      .Success [val] finalStore)
    (hReports : readPanicReports finalStore.mem (reportDescriptor m) = .ok (reports, false))
    (hLane : returnedLane val = some concreteVal) :
    moduleRuns m slots exp init
      (.terminates reports init.world
        ⟨⟨readMemoryState m finalStore init.state.mem.heapCursor, returnedCaches slots finalStore⟩,
          concreteVal⟩) := by
  have seen : (observer m slots init).returned finalStore [val] = .terminates reports init.world
      ⟨⟨readMemoryState m finalStore init.state.mem.heapCursor, returnedCaches slots finalStore⟩,
        concreteVal⟩ := by
    change returnedBehavior m slots init finalStore [val] = _
    unfold returnedBehavior
    rw [hReports]; dsimp only; rw [hLane]
  exact seen ▸ Observer.runs_of_success (o := observer m slots init) emitted hRun

/-- A trap of emitted code that marks the heap as full is an exhaustion. -/
theorem moduleRuns_of_run_exhausted {m : Wasm.Module} {slots : List Name} {exp : Nat} {init : TargetInit}
    {fuel : Nat} {trapStore : Wasm.Store Unit} {msg : String} {reports : Array Observed}
    (emitted : ExecSteps.Emitted m) (closed : m.imports = [])
    (hRun : Wasm.run fuel m exp (binaryInitialStore m slots init) (binaryEntryArgs init) {} =
      .Trap trapStore msg)
    (hReports : readPanicReports trapStore.mem (reportDescriptor m) = .ok (reports, false))
    (mark : (readFrontier m trapStore 0 == exhaustedFrontier) = true) :
    ∃ n, moduleRuns m slots exp init (.exhausted reports init.world (heapExhaustionWitness n)) := by
  obtain ⟨n, h⟩ := Observer.runs_of_trap (o := observer m slots init) emitted closed hRun
  have seen : (observer m slots init).trapped n trapStore =
      .exhausted reports init.world (heapExhaustionWitness n) := by
    change trappedBehavior m init n trapStore = _
    unfold trappedBehavior
    rw [hReports]; dsimp only; rw [mark]; rfl
  exact ⟨n, seen ▸ h⟩

theorem moduleValidCut_iff_exhausted {m : Wasm.Module} {slots : List Name} {exp : Nat} {init : TargetInit}
    {tr : Array Observed} {world : Nat} {ev : ExhaustionWitness} :
    moduleValidCut m slots exp init tr world ev ↔ moduleRuns m slots exp init (.exhausted tr world ev) :=
  Iff.rfl

/-! ## 4. Complete `TargetModel` and `CompilerV2Goal` side-conditions -/

/-- Sufficient headroom certificate for Tier 3: the initial heap cursor sits
within the source-heap charge above an aligned base leaving room for
`floorBytes` inside `wordModulus`, and the run of the source is small.
The binary imports nothing, so the certificate asks nothing of the target host. -/
def binaryHeadroom (source : Spec.ExternalOracle .bits32) (m : Spec.Module) (entry : Name)
    (src : SourceInput) (init : TargetInit) : Prop :=
  (∃ base : Nat, base + floorBytes < wordModulus ∧
      init.state.mem.heapCursor ≤ base + heapBytes src.rt.heap) ∧
  SmallRun m source entry src

theorem binaryHeadroom_roomy {m : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact typedBinaryBackend m.program entries entry)
    {src : Spec.ExternalOracle .bits32} {input : SourceInput}
    (legal : LegalInput m entry (binarySlots art.artifact) src (binaryHeapRel art.artifact)
      HostedAbiMatches art.abi input)
    (small : SmallRun m src entry input) :
    ∃ init, RelatedStart (binaryHeapRel art.artifact) art input init ∧
      binaryHeadroom src m entry input init := by
  have limit : heapBytes input.rt.heap ≤ floorBytes := by
    exact small.heap (n := 0) rfl
  by_cases hFits : linkedReportFinish art.artifact.linked + floorBytes < wordModulus
  · obtain ⟨_, _, _, old⟩ := legal.representable
    obtain ⟨mem, addrMap, hLive, hGe, hLe, hSize, hAddr, hZero, hCanon⟩ :=
      packFromBase (tables := ClosureTables.ofModule art.artifact.source)
        (linkedReportFinish_pos art.artifact.linked) (linkedReportFinish_mod art.artifact.linked)
        hFits legal.owned.heap limit (fun l c e live => by
          obtain ⟨_, _, _, _, _, _, _, obj⟩ := old.1.live l c e live
          exact obj.layout)
    have hLe' : mem.heapCursor ≤ linkedReportFinish art.artifact.linked + heapBytes input.rt.heap := by
      simpa [Spec.start] using hLe
    let bounded : HeapRelation := fun h mem am =>
      binaryHeapRel art.artifact h mem am ∧
        mem.heapCursor ≤ linkedReportFinish art.artifact.linked + heapBytes h
    have hBin : binaryHeapRel art.artifact input.rt.heap mem addrMap :=
      ⟨[], hLive.1, fun _ => ⟨hGe, by omega, by omega, fun l _ a _ _ => hAddr l a,
      .empty (by omega) (fun n lt => hZero n (Nat.lt_of_lt_of_le lt (linkedReportFinish_ge_heapBase _))), hCanon⟩⟩
    have valid : LegalInput m entry (binarySlots art.artifact) src bounded
        HostedAbiMatches art.abi input :=
      ⟨legal.abi, legal.trace, legal.args, legal.owned, legal.caches, legal.entrySlot,
        mem, addrMap, hBin, hLe'⟩
    obtain ⟨init, world, map, state, args⟩ :=
      relatedStart_exists (H := bounded) (fun r => binaryHeapRel_mapped r.1) art input valid
    obtain ⟨image, fits⟩ := state.heap
    exact ⟨init, ⟨world, map, ⟨image, state.caches, state.host⟩, args⟩,
      ⟨linkedReportFinish art.artifact.linked, hFits, fits⟩, small⟩
  · have liveLegal : LegalInput m entry (binarySlots art.artifact) src
        (HeapRel (ClosureTables.ofModule art.artifact.source))
        HostedAbiMatches art.abi input :=
      ⟨legal.abi, legal.trace, legal.args, legal.owned, legal.caches, legal.entrySlot,
        let ⟨mem, am, _, r⟩ := legal.representable; ⟨mem, am, r.1⟩⟩
    obtain ⟨start, ⟨world, map, state, args⟩, budget, _⟩ :=
      live_roomy_start art (live_legal_iff.mpr liveLegal) small
    refine ⟨start, ⟨world, map, ⟨⟨[], state.heap.1, fun h => False.elim (hFits h)⟩,
        state.caches, state.host⟩, args⟩,
      ⟨heapBase, by decide, budget⟩, small⟩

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
  FitsHeadroom _ source _ := binaryHeadroom source
  imports := binaryImports
  slots := binarySlots
  mapped := binaryHeapRel_mapped
  closures := binaryClosures
  represents := binaryHeapRel_represents
  abi := binary_abi
  total := binaryRuns_total
  deterministic := binaryRuns_deterministic
  slotted := fun _ => binaryRuns_slotted
  HostRel := binaryHostRel
  roomy := by
    intro _ _ _ art _ _ _ _ _ _ legal small
    exact binaryHeadroom_roomy art legal small

/-- Execution of `binaryModel` depends only on `art.bytes` and the names of the slots. -/
theorem bytesOnly_binaryRuns : BytesOnlyRuns binaryModel := by
  intro tgt a b exp init beh hBytes hSlots
  change binarySlots a = binarySlots b at hSlots
  simp [binaryModel, binaryRuns, hBytes, hSlots]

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
    (∀ slots init, binaryInitialStore decoded slots init =
      binaryInitialStore (translated source rows) slots init) ∧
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
  have hBinInit : ∀ slots init, binaryInitialStore decoded slots init =
      binaryInitialStore (translated source rows) slots init := by
    intro slots init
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

/-- The report descriptor transported from any decoded source binary starts
above the heap base and ends at the source module's linked report boundary. -/
theorem translatedReportDescriptor_bounds {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded source bytes rows decoded) :
    heapBase ≤ (reportDescriptor (translated source rows)).start ∧
      (reportDescriptor (translated source rows)).finish = linkedReportFinish source := by
  constructor
  · rw [← (binary_transport_step d).2.1, (reportDescriptor_eq_linked d).1]
    exact linkedReportStart_ge_heapBase source
  · rw [← (binary_transport_step d).2.1, (reportDescriptor_eq_linked d).2]

/-- The translated functions of a compiled module are emitted code. -/
theorem translated_emitted {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded source bytes rows decoded) : ExecSteps.Emitted (translated source rows) :=
  ExecSteps.functions_fit d.translated

/-- Full execution equivalence between `decoded` and `CompiledTransport.translated source rows`. -/
theorem moduleRuns_eq_translated {source : Fir.Wasm.Module} {bytes : ByteArray}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded source bytes rows decoded) (slots : List Name) (exp : Nat) (init : TargetInit)
    (raw : RawTargetBehavior) :
    moduleRuns decoded slots exp init raw ↔
      moduleRuns (translated source rows) slots exp init raw := by
  obtain ⟨_, hDesc, hInit, hReadMem, _⟩ := binary_transport_step d
  have hFrontier : ∀ store fb, readFrontier decoded store fb =
      readFrontier (translated source rows) store fb :=
    fun store fb => congrArg MemoryState.heapCursor (hReadMem store fb)
  have hReturned : returnedBehavior decoded slots init = returnedBehavior (translated source rows) slots init := by
    funext store values; unfold returnedBehavior; simp only [hDesc, hReadMem]
  have hTrapped : trappedBehavior decoded init = trappedBehavior (translated source rows) init := by
    funext n store; unfold trappedBehavior; simp only [hDesc, hFrontier]
  have hObserver : observer decoded slots init = observer (translated source rows) slots init := by
    unfold observer; rw [hReturned, hTrapped, hDesc]
  have hClosed : (translated source rows).imports = [] := by simp [translated, d.closed]
  simp only [moduleRuns, hObserver, hInit]
  exact (Observer.runs_same (agreement d) hClosed (translated_emitted d) exp _ _ raw).symm

/-- `binaryRuns` on `art.bytes` agrees identically with `moduleRuns` on
`CompiledTransport.translated art.linked rows`. -/
theorem binaryRuns_eq_translated {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} (d : Decoded art.linked art.bytes rows decoded)
    (tgt : TargetOracle) (exp : Nat) (init : TargetInit) (raw : RawTargetBehavior) :
    binaryRuns tgt art exp init raw ↔
      moduleRuns (translated art.linked rows) (binarySlots art) exp init raw := by
  simp only [binaryRuns, d.parsed]
  exact moduleRuns_eq_translated d _ exp init raw

/-- `binaryRuns_eq_translated` for a program without lazy constants. -/
theorem binaryRuns_eq_translated_empty {art : BinaryArtifact} {rows : List Wasm.Function}
    {decoded : Wasm.Module} (d : Decoded art.linked art.bytes rows decoded)
    (empty : art.source.initializers = #[])
    (tgt : TargetOracle) (exp : Nat) (init : TargetInit) (raw : RawTargetBehavior) :
    binaryRuns tgt art exp init raw ↔
      moduleRuns (translated art.linked rows) [] exp init raw := by
  rw [binaryRuns_eq_translated d, binarySlots_empty empty]

/-- When `FirTalos.adapt art.linked = .ok adapted`, `binaryRuns` on `art.bytes`
agrees identically with `moduleRuns` on `adapted.wasmModule`. -/
theorem binaryRuns_eq_adapted {art : BinaryArtifact} {adapted : FirTalos.AdaptedModule}
    {rows : List Wasm.Function} {decoded : Wasm.Module}
    (d : Decoded art.linked art.bytes rows decoded)
    (hAdapt : FirTalos.adapt art.linked = .ok adapted)
    (tgt : TargetOracle) (exp : Nat) (init : TargetInit) (raw : RawTargetBehavior) :
    binaryRuns tgt art exp init raw ↔
      moduleRuns adapted.wasmModule (binarySlots art) exp init raw := by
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
          moduleRuns (translated art.artifact.linked rows) (binarySlots art.artifact) art.exportSymbol init raw := by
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
      ∃ raw, moduleRuns (translated art.linked rows) (binarySlots art) exp init raw ∧ b = keepHost init raw := by
  simp only [TargetModel.Behaves, binaryModel, binaryRuns_eq_translated d]

end FirTalos.Binary.BinaryModel
