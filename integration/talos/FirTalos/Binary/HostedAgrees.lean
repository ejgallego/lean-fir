import FirTalos.Binary.ProjectedIdeal
import FirTalos.Binary.HostedView
import FirTalos.Binary.BinaryPureBridge
import FirTalos.Binary.PanicReportProof

/-!
# Reading a linked store at the end of a run

The resident observer reads the report area and calls the exported frontier
function. Its result contains a snapshot of linear memory, including the free
lists. Transport the hosted result relation through that snapshot, dropping
dead addresses only at the closed return boundary.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.BinaryModel FirTalos.Resident.Reuse
open Fir.Wasm.Emit.ResidentAllocator (frontierName oomFrontierMark)
open FirTalos.Concrete.ResidentAllocator (setFrontierStore)

variable {start g : Nat} {a : Store Host} {b : Store Unit} {slots : List Lean.Name}
  {n : Wasm.Module} {init : TargetInit} {observe : ConcreteExternalEvent → Option Observed}

/-- The raw result preserves the returned lane, and each of its caches is a cache of the hosted
result. The order can differ and the hosted result can have more. Released blocks are
encoded in the resident memory, so the two memory records need not be equal. -/
structure LinkedResult (start : Nat) (out hosted : RawTargetResult) : Prop where
  lane : out.returned = hosted.returned
  caches : ∀ c ∈ out.final.caches, c ∈ hosted.final.caches
  mirror : Mirrors start hosted.final.mem out.final.mem
  size : out.final.mem.memory.size ≤ UInt32.size
  low : start ≤ out.final.mem.heapCursor
  above : ∀ r ∈ hosted.final.mem.released, start ≤ r.address.value
  lists : FreeLists (image out.final.mem) out.final.mem.heapCursor hosted.final.mem.released

/-- The same live header is read in both memories. In particular the extent
used in the disjointness proof for a free block has not changed. -/
private theorem Mirrors.blocks {s t : MemoryState} {h : Spec.Heap .bits32} {am : AddrMap}
    {tables : ClosureTables} (mirror : Mirrors start s t) (heap : HeapRel tables h s am)
    (free : Blocks s.released h s am) : Blocks s.released h t am := by
  refine ⟨fun r mem => by rw [mirror.cursor]; exact free.fits r mem, free.apart, ?_⟩
  intro r mem l c w hdr atCell live map read
  obtain ⟨w', map', _, old, before, bound, _⟩ := heap.live l c atCell live
  cases map.symm.trans map'
  have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ before).2.2.2.1
  have inside := heap.frontier.cursorInBounds
  have kept := readLiveHeader_of_bytes_eq mirror.size before fun x lo hi =>
    readByte_of_get (mirror.bytes x (mirror.own free atCell live map before lo (by omega))
      (by omega)) (by omega)
  cases read.symm.trans kept
  exact free.live r mem l c w hdr atCell live map before

/-- The headers of live objects have the same words in both memories. -/
private theorem Mirrors.canonical {s t : MemoryState} {h : Spec.Heap .bits32} {am : AddrMap}
    {tables : ClosureTables} (mirror : Mirrors start s t) (heap : HeapRel tables h s am)
    (free : Blocks s.released h s am) (canonical : CanonicalFrom 0 h s am) : CanonicalFrom 0 h t am := by
  refine ⟨Nat.zero_le _, fun l c w hdr atCell live map read => ?_⟩
  obtain ⟨w', map', _, old, before, bound, _⟩ := heap.live l c atCell live
  cases map.symm.trans map'
  have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ before).2.2.2.1
  have inside := heap.frontier.cursorInBounds
  have frame : ∀ x, w.value ≤ x → x < w.value + old.allocationBytes.toNat →
      t.memory.readByte x = s.memory.readByte x := fun x lo hi =>
    readByte_of_get (mirror.bytes x (mirror.own free atCell live map before lo (by omega)) (by omega)) (by omega)
  cases read.symm.trans (readLiveHeader_of_bytes_eq mirror.size before fun x lo hi => frame x lo (by omega))
  obtain ⟨_, words, zero⟩ := canonical.header l c w _ atCell live map before
  exact ⟨Nat.zero_le _, exactWords_of_bytes_eq words fun x lo hi => frame x lo (by omega), zero⟩

/-- The live numbers have the same headers in both memories. -/
theorem Mirrors.numbers {s t : MemoryState} {h : Spec.Heap .bits32} {am : AddrMap}
    {tables : ClosureTables} (mirror : Mirrors start s t) (heap : HeapRel tables h s am)
    (free : Blocks s.released h s am) (numbers : Numbers h s am) : Numbers h t am := by
  refine numbers.of_kept heap fun l c w old atCell live map before => ?_
  obtain ⟨_, read, bound, _⟩ := heap.at_live atCell live map
  cases before.symm.trans read
  have least := (MemoryState.PrefixExtension.readLiveHeader_facts _ _ _ before).2.2.2.1
  have inside := heap.frontier.cursorInBounds
  exact readLiveHeader_of_bytes_eq mirror.size before fun x lo hi =>
    readByte_of_get (mirror.bytes x (mirror.own free atCell live map before lo (by omega)) (by omega)) (by omega)

/-- A list with one related entry of `gs` for each entry of `cs`, in the order of `cs`. -/
private theorem pick_related {α β : Type} {R : α → β → Prop} {gs : List α} : ∀ cs : List β,
    (∀ c ∈ cs, ∃ g ∈ gs, R g c) → ∃ gs', Fir.Compiler.Contract.ListRel R gs' cs ∧ ∀ g ∈ gs', g ∈ gs
  | [], _ => ⟨[], ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => by cases h⟩
  | c :: cs, all => by
    obtain ⟨g, mem, rel⟩ := all c (List.mem_cons_self ..)
    obtain ⟨gs', ⟨len, each⟩, among⟩ := pick_related cs fun x h => all x (List.mem_cons_of_mem _ h)
    refine ⟨g :: gs', ⟨by simp [len], fun i h₁ h₂ => ?_⟩, fun x h => ?_⟩
    · cases i with
      | zero => exact rel
      | succ i => exact each i (by simpa using h₁) (by simpa using h₂)
    · rcases List.mem_cons.mp h with rfl | h
      · exact mem
      · exact among x h

/-- Transfer a closed hosted result to the public binary result relation. The runtime of the
result has the globals that the binary returns: for each of its caches the related global of the
hosted result.
This includes the caller's retained shares and the free lists required at
the next call. -/
theorem LinkedResult.resultRel {art : BinaryArtifact} {out hosted : RawTargetResult}
    {m : Spec.Module} {src : Spec.ExternalOracle .bits32} {host : List Word32} {s : SourceResult}
    (link : LinkedResult (linkedReportFinish art.linked) out hosted)
    (rel : ResultRel m src (MemRel true (ClosureTables.ofModule art.source)) ⟨hosted, host⟩ s) :
    ResultRel m src (binaryHeapRel art) ⟨out, host⟩ s := by
  obtain ⟨rt, v, base, am, state, val, world, trace, owned, genuine, same, held⟩ := rel
  have ok : Spec.Ownership m rt
      (Spec.Roots.add {owned := base} v (s.mode == .borrowed)) Spec.noSlots := owned.heap
  have caller : ∀ l ∈ base, Spec.LiveAt rt.heap l := by
    intro l mem
    apply ok.rootsLive
    unfold Spec.Roots.add
    split
    · exact List.mem_append_left _ mem
    · split <;> simp [mem]
  have mapped := restrict_state ok caller
    (state := hosted.final) (am := am) (host := host)
    (tables := ClosureTables.ofModule art.source) ⟨state.heap.1, state.caches, state.host⟩
  have free : Blocks hosted.final.mem.released rt.heap hosted.final.mem
      (restrictAddrMapToLive rt.heap am) := by
    have old := state.heap.2.blocks
    refine ⟨old.fits, old.apart, ?_⟩
    intro r mem l c w hdr atCell live map read
    rw [restrictAddrMapToLive_preserves ⟨c, atCell, live⟩] at map
    exact old.live r mem l c w hdr atCell live map read
  have canonical : CanonicalFrom 0 rt.heap hosted.final.mem (restrictAddrMapToLive rt.heap am) := by
    refine ⟨Nat.zero_le _, fun l c w hdr atCell live map read => ?_⟩
    rw [restrictAddrMapToLive_preserves ⟨c, atCell, live⟩] at map
    exact state.heap.2.headers.header l c w hdr atCell live map read
  have numbers : Numbers rt.heap hosted.final.mem (restrictAddrMapToLive rt.heap am) := by
    intro l c w hdr atCell live map read
    rw [restrictAddrMapToLive_preserves ⟨c, atCell, live⟩] at map
    exact state.heap.2.numbers l c w hdr atCell live map read
  obtain ⟨globals, picked, among⟩ := pick_related
      (R := fun g c => c.1 = g.1 ∧ SpecValueRel (restrictAddrMapToLive rt.heap am) c.2 g.2) (gs := rt.globals)
      out.final.caches fun c mem => by
    obtain ⟨i, hi, at_⟩ := List.getElem_of_mem (link.caches c mem)
    have hi' : i < rt.globals.length := mapped.caches.1 ▸ hi
    exact ⟨_, List.getElem_mem hi', at_ ▸ mapped.caches.2 i hi' hi⟩
  refine ⟨{ rt with globals := globals }, v, base, restrictAddrMapToLive rt.heap am, ⟨?_, picked, mapped.host⟩,
    ?_, world, trace, ⟨owned.aligned, { owned.heap with global := fun p mem => owned.heap.global p (among p mem) }⟩,
    fun g mem => genuine g (among g mem), same, held⟩
  · refine ⟨hosted.final.mem.released, ⟨link.mirror.heapRel mapped.heap.1 free, mapped.heap.2⟩,
      fun _ => ⟨link.low, link.lists.fits, link.size, ?_,
        ⟨link.lists, link.mirror.blocks mapped.heap.1 free, link.above⟩,
        link.mirror.canonical mapped.heap.1 free canonical,
        link.mirror.numbers mapped.heap.1 free numbers⟩⟩
    intro l w map
    obtain ⟨c, atCell, live⟩ := mapped.heap.2 l w map
    obtain ⟨w', map', _, hdr, read, _⟩ := mapped.heap.1.live l c atCell live
    cases map.symm.trans map'
    exact link.mirror.above read
  · change SpecValueRel _ out.returned v
    rw [link.lane]
    exact SpecValueRel.restrictAtLive val fun l point => ok.rootsLive l (Spec.Roots.add_live point)

/-! ## Report area and exhaustion marker -/

/-- The bytes of the report area account for each public event until
overflow. A larger memory with the same bytes gives the same answer. -/
def ReportImage (n : Wasm.Module) (observe : ConcreteExternalEvent → Option Observed)
    (bytes : Nat → UInt8) (trace : Array ConcreteExternalEvent) : Prop :=
  ∃ reports overflow,
    (∀ pages, (reportDescriptor n).finish ≤ pages * wasmPageBytes →
      readPanicReports ⟨pages, bytes⟩ (reportDescriptor n) = .ok (reports, overflow)) ∧
    TracePrefixRel Eq reports (trace.filterMap observe) ∧
    (overflow = false → reports.size = (trace.filterMap observe).size)

theorem ReportImage.frame {bytes bytes' : Nat → UInt8} {trace : Array ConcreteExternalEvent}
    (rep : ReportImage n observe bytes trace)
    (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start) (fits : start ≤ UInt32.size)
    (same : ∀ i, heapBase ≤ i → i < start → bytes' i = bytes i) :
    ReportImage n observe bytes' trace := by
  obtain ⟨reports, overflow, read, pre, complete⟩ := rep
  refine ⟨reports, overflow, fun pages bound => ?_, pre, complete⟩
  refine Eq.trans ?_ (read pages bound)
  exact Binary.PanicReportProof.readPanicReports_congr rfl (high.trans fits)
    fun i lo hi => same i (low.trans lo) (lt_of_lt_of_le hi high)

theorem ReportImage.empty {mem : Wasm.Mem}
    (used : mem.read32 (UInt32.ofNat (reportDescriptor n).start) = 0)
    (flag : mem.read32 (UInt32.ofNat ((reportDescriptor n).start +
      Fir.Wasm.Emit.ResidentPanicReport.overflowOffset)) = 0) :
    ReportImage n observe mem.bytes #[] := by
  refine ⟨#[], false, fun pages bound => ?_, (by simp [TracePrefixRel]), fun _ => rfl⟩
  exact readPanicReports_empty bound ((Nat.le_add_right _ _).trans (align8_ge _)) used flag

/-- A private reply adds one hosted log entry without consuming a report
slot, even if the report area has already overflowed. -/
theorem ReportImage.silent {bytes : Nat → UInt8} {trace : Array ConcreteExternalEvent}
    {e : ConcreteExternalEvent} (rep : ReportImage n observe bytes trace)
    (silent : observe e = none) : ReportImage n observe bytes (trace.push e) := by
  unfold ReportImage
  rw [Array.filterMap_push (by simp), silent]
  exact rep

def FrontierMarked (g : Nat) (b : Store Unit) : Prop :=
  b.globals.globals[g]? = some (.i32 oomFrontierMark)

/-- This is the observation required from each allocator on exhaustion. -/
theorem StoreView.mark (view : StoreView start g a b) (n : Wasm.Module) (init : TargetInit) :
    FrontierMarked g (setFrontierStore b g oomFrontierMark) ∧
      shows (observer n slots init) (setFrontierStore b g oomFrontierMark) = shows (observer n slots init) b := by
  have bound := (List.getElem?_eq_some_iff.mp view.frontier).1
  exact ⟨by simp [FrontierMarked, setFrontierStore, bound], rfl⟩

/-- The actual getter found by the binary observer. Its index need not be
the index of the frontier global. -/
def FrontierExport (n : Wasm.Module) (g : Nat) : Prop :=
  ∃ idx, n.findExport frontierName.toString = some idx ∧ n.imports[idx]? = none ∧
    n.funcs[idx - n.imports.length]? =
      some { params := [], results := [.i32], locals := [], body := [.globalGet g, .ret] }

open private functionTerminal_eq_nil_of_getLast_ret from FirTalos.Binary.BinaryPureBridge

theorem FrontierExport.of_adapted {sm : Fir.Wasm.Module} {idx : Nat} {fn : Wasm.Function}
    (lookup : n.findExport frontierName.toString = some idx) (localFn : n.imports[idx]? = none)
    (row : n.funcs[idx - n.imports.length]? = some fn)
    (ok : FirTalos.function sm (Fir.Wasm.Emit.ResidentAllocator.frontierFunction g) = .ok fn) :
    FrontierExport n g := by
  refine ⟨idx, lookup, localFn, ?_⟩
  have term := functionTerminal_eq_nil_of_getLast_ret sm (Fir.Wasm.Emit.ResidentAllocator.frontierFunction g) rfl
  unfold FirTalos.function at ok
  rw [term] at ok
  simp [Fir.Wasm.Emit.ResidentAllocator.frontierFunction, FirTalos.instructions, FirTalos.instruction,
    FirTalos.abiKind, FirTalos.valueType, Fir.Wasm.AbiKind.valueType,
    Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
  rw [row, ← ok]

theorem FrontierExport.read (front : FrontierExport n g) {w : UInt32}
    (slot : b.globals.globals[g]? = some (.i32 w)) (fallback : Nat) :
    readFrontier n b fallback = w.toNat := by
  obtain ⟨idx, lookup, localFn, row⟩ := front
  have run : Wasm.run 16 n idx b [] {} = .Success [.i32 w] b := by
    unfold Wasm.run
    simp only [localFn, row, Wasm.Function.numParams, List.length_nil, List.drop_zero,
      List.take_zero, List.reverse_nil]
    rw [Binary.BinaryPureBridge.exec_globalGet slot, Binary.BinaryPureBridge.exec_ret]
    rfl
  simp [readFrontier, lookup, run]


/-- Reading back a store preserves every in-bounds byte. The hosted
model stores the released blocks separately, whereas the observer reads the
links left in memory. -/
theorem StoreView.readResult (view : StoreView start g a b)
    (base : heapBase ≤ start) (low : start ≤ a.host.runtime.heap.heapCursor)
    (above : ∀ r ∈ a.host.runtime.heap.released, start ≤ r.address.value)
    (front : FrontierExport n g) {cache : CacheProjection} {kept : List (Lean.Name × ConcreteValue)}
    (caches : ∀ c ∈ kept, c ∈ cache a) (v : ConcreteValue) :
    LinkedResult start
      ⟨⟨readMemoryState n b init.state.mem.heapCursor, kept⟩, v⟩
      ⟨⟨a.host.runtime.heap, cache a⟩, v⟩ := by
  obtain ⟨t, resident, mirror⟩ := view.memory
  have bytes : readLinearMemory b.mem = t.memory := by
    apply Array.ext
    · simpa [readLinearMemory] using resident.size_eq.symm
    intro i _ hi
    simpa [readLinearMemory] using resident.byte_eq i hi
  have cursor : readFrontier n b init.state.mem.heapCursor = a.host.runtime.heap.heapCursor :=
    (front.read view.frontier _).trans (UInt32.toNat_ofNat_of_lt' view.lists.fits)
  simp only [readMemoryState, bytes, cursor]
  refine ⟨rfl, caches, ?_, resident.size_le, low, above, ?_⟩
  · exact ⟨mirror.bytes, mirror.size, rfl, mirror.frontier.congr rfl mirror.cursor.symm,
      mirror.low, mirror.aligned, mirror.least⟩
  · refine free_lists_frame view.lists (Nat.le_refl _) view.lists.fits fun i watched => ?_
    have lt : i < a.host.runtime.heap.heapCursor := by
      rcases watched with table | ⟨r, mem, _, hi⟩
      · exact lt_of_lt_of_le table (base.trans low)
      · have := view.lists.least r mem
        have := (view.lists.dead r mem).limit
        omega
    have inside := mirror.frontier.cursorInBounds
    rw [mirror.cursor] at inside
    have fits := lt_of_lt_of_le lt inside
    change t.memory[i]?.getD 0 = b.mem.bytes i
    rw [Array.getElem?_eq_getElem fits, resident.byte_eq i fits]
    rfl

/-- The memory, world and host facts needed to observe a related pair.
Cache agreement is needed only when a complete report can be returned: the caches that the
binary returns for its slots are the projection of the hosted store. -/
structure ObserverView (n : Wasm.Module) (slots : List Lean.Name) (init : TargetInit)
    (observe : ConcreteExternalEvent → Option Observed) (cache : CacheProjection)
    (start g : Nat) (a : Store Host) (b : Store Unit) : Prop where
  store : StoreView start g a b
  base : heapBase ≤ start
  low : start ≤ a.host.runtime.heap.heapCursor
  above : ∀ r ∈ a.host.runtime.heap.released, start ≤ r.address.value
  reports : ReportImage n observe b.mem.bytes a.host.runtime.trace
  world : a.host.runtime.world = init.world
  clean : a.host.failure? = none
  caches : ¬ (observer n slots init).full b → ∀ c ∈ returnedCaches slots b, c ∈ cache a

variable {cache : CacheProjection}

theorem StoreView.readReports (view : StoreView start g a b)
    (low : start ≤ a.host.runtime.heap.heapCursor)
    (rep : ReportImage n observe b.mem.bytes a.host.runtime.trace)
    (high : (reportDescriptor n).finish ≤ start) :
    ∃ reports overflow,
      readPanicReports b.mem (reportDescriptor n) = .ok (reports, overflow) ∧
      TracePrefixRel Eq reports (a.host.runtime.trace.filterMap observe) ∧
      (overflow = false → reports.size = (a.host.runtime.trace.filterMap observe).size) := by
  obtain ⟨t, resident, mirror⟩ := view.memory
  have fit := mirror.frontier.cursorInBounds
  rw [mirror.cursor, resident.size_eq] at fit
  obtain ⟨reports, overflow, read, pre, complete⟩ := rep
  exact ⟨reports, overflow, read _ (high.trans (low.trans fit)), pre, complete⟩

theorem ObserverView.returned (view : ObserverView n slots init observe cache start g a b)
    (front : FrontierExport n g) (high : (reportDescriptor n).finish ≤ start)
    {vs : List Wasm.Value} (safe : (readReturn cache a vs).isSafe) :
    Behavior.Refines Eq (LinkedResult start) (fun _ _ _ => True)
      (returnedBehavior n slots init b vs) (projectOutcome observe init.world (readReturn cache a vs)) := by
  obtain ⟨reports, overflow, read, pre, complete⟩ := view.store.readReports view.low view.reports high
  unfold returnedBehavior
  rw [read]
  cases overflow with
  | true =>
    obtain ⟨r, eq⟩ := readReturn_safe_terminates cache safe
    rw [eq]
    exact ⟨trivial, pre, fun _ => rfl⟩
  | false =>
    have clear : ¬ (observer n slots init).full b := by
      rintro ⟨other, h⟩
      rw [read] at h; cases h
    have trace : TraceRel Eq reports (a.host.runtime.trace.filterMap observe) :=
      ⟨complete rfl, pre.2⟩
    match vs with
    | [w] =>
      cases lane : returnedLane w with
      | none => simp [readReturn, lane, Behavior.isSafe] at safe
      | some v =>
        simp only [readReturn, lane]
        exact ⟨trace, rfl, view.store.readResult view.base view.low view.above
          front (view.caches clear) v⟩
    | [] | _ :: _ :: _ => exact False.elim safe


/-- A malformed area and an empty one both display no events. Require a
successful read for exhaustion, since the actual trap handler rejects the
malformed case. -/
def ReadableMarked (n : Wasm.Module) (g : Nat) (b : Store Unit) : Prop :=
  FrontierMarked g b ∧ ∃ reports overflow,
    readPanicReports b.mem (reportDescriptor n) = .ok (reports, overflow)

theorem StoreView.mark_readable (view : StoreView start g a b)
    (low : start ≤ a.host.runtime.heap.heapCursor)
    (reports : ReportImage n observe b.mem.bytes a.host.runtime.trace)
    (high : (reportDescriptor n).finish ≤ start) (init : TargetInit) :
    ReadableMarked n g (setFrontierStore b g oomFrontierMark) ∧
      shows (observer n slots init) (setFrontierStore b g oomFrontierMark) = shows (observer n slots init) b := by
  obtain ⟨marked, same⟩ := view.mark n init
  obtain ⟨events, overflow, read, _⟩ := view.readReports low reports high
  exact ⟨⟨marked, events, overflow, read⟩, same⟩

theorem ReadableMarked.trapped {st : Store Unit} (mark : ReadableMarked n g st)
    (front : FrontierExport n g) (same : shows (observer n slots init) st = shows (observer n slots init) b)
    (k : Nat) : ∃ e, trappedBehavior n init k st =
      .exhausted ((observer n slots init).events b) init.world e := by
  obtain ⟨slot, reports, overflow, read⟩ := mark
  have events : (observer n slots init).events b = reports := by
    have eq : (observer n slots init).events b = (observer n slots init).events st :=
      congrArg Prod.fst same.symm
    rw [eq]; simp [observer, read]
  rw [events]
  unfold trappedBehavior
  rw [read]
  cases overflow with
  | true => exact ⟨_, rfl⟩
  | false =>
    have getter : readFrontier n st 0 = exhaustedFrontier := front.read slot 0
    simp [getter, trapBehavior]

def HostedExhausted (a : Store Host) : Prop :=
  (∃ request, a.host.failure? = some (.runtime (.target (.memory (.addressSpaceExhausted request))))) ∨
    (∃ witness, a.host.failure? = some (.runtime (.target (.hostExhausted witness))))

variable {R : Store Host → Store Unit → Prop} {fallback : Nat → Store Host → HostedOutcome}

/-- All six observation clauses for the actual resident observer and the
hosted return machine. -/
theorem hostedAgrees {m : Wasm.Module} {env : HostEnv Host}
    (views : ∀ {a b}, R a b → ObserverView n slots init observe cache start g a b)
    (front : FrontierExport n g) (high : (reportDescriptor n).finish ≤ start)
    (unsafeFallback : UnsafeTrapFallback fallback) :
    Agrees (observer n slots init) ((hostedIdeal cache fallback).project observe init.world)
      m env R (ReadableMarked n g)
      HostedExhausted Eq (LinkedResult start) where
  unique h h' := h.trans h'.symm
  world _ := rfl
  report {a b} rel := by
    have view := views rel
    obtain ⟨reports, overflow, read, pre, complete⟩ :=
      view.store.readReports view.low view.reports high
    have events : (observer n slots init).events b = reports := by simp [observer, read]
    rw [events]
    refine ⟨pre, fun clear => complete ?_⟩
    cases overflow with
    | false => rfl
    | true => exact False.elim (clear ⟨reports, read⟩)
  returned _ rel safe := (views rel).returned front high (projectOutcome_safe.mp safe)
  trapped k _ mark same := mark.trapped front same k
  classified rel kind trap safe :=
    hostedIdeal_trap_classified unsafeFallback (views rel).clean kind trap (projectOutcome_safe.mp safe)

open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless

/-- A binary module run against the concrete observer. The machine laws,
observation agreement, initial frame fit and every cut witness follow from
the machines and the given run, including for infinite runs. -/
theorem Linked.hosted_runs {T : Table} {art : HostedArtifact} {reuse : Hosting} {hosts : FirTalos.Concrete.ResolvedHosts}
    (link : Linked T art.adapted.wasmModule n hosts.env R (shows (observer n slots init))
      (ReadableMarked n g) HostedExhausted)
    (resolved : resolveHostsIn reuse art.symbolic = .ok hosts)
    (views : ∀ {a b}, R a b → ObserverView n slots init observe cache start g a b)
    (front : FrontierExport n g) (high : (reportDescriptor n).finish ≤ start)
    (unsafeFallback : UnsafeTrapFallback fallback) (emitted : Emitted n)
    {s : StructuredWasmState Host} {exp : Nat}
    (rel : Related T art.adapted.wasmModule R s
      (Observer.start exp (binaryInitialStore n slots init) (binaryEntryArgs init)))
    (enough : ∀ i x, atTime (returnMachine cache fallback art.adapted.wasmModule hosts.env) s i =
      .inr x → Supplied art.adapted.wasmModule x)
    {c : HostedOutcome} {d : RawTargetBehavior}
    (hosted : TraceRuns (returnMachine cache fallback art.adapted.wasmModule hosts.env)
      hostedTrace hostedWorld s c) (safe : c.isSafe)
    (binary : moduleRuns n slots exp init d) :
    Behavior.Refines Eq (LinkedResult start) (moduleValidCut n slots exp init)
      d (projectOutcome observe init.world c) := by
  have laws := hostedArtifact_ideal_laws art cache resolved unsafeFallback.safe
  have sim := link.runs laws.project (hostedAgrees views front high unsafeFallback) emitted rel
    (Observer.start_fits ..) (fun i x at_ => enough i x (by
      rw [Ideal.project_atTime] at at_
      cases eq : atTime ((hostedIdeal cache fallback).step art.adapted.wasmModule hosts.env) s i <;> rw [eq] at at_ <;> cases at_
      exact eq))
    (laws.project_runs hosted) (projectOutcome_safe.mpr safe) binary
  generalize projectOutcome observe init.world c = result at sim ⊢
  cases d <;> cases result <;> first | exact sim | exact ⟨binary, sim.2⟩

end FirTalos.Linking
