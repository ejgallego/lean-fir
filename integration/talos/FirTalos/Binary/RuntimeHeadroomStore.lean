module

public import FirTalos.Binary.RuntimeHeadroomTransfer
import all FirTalos.Binary.HostedInstanceRuns
import all FirTalos.Binary.HostedStoreRuns
import all FirTalos.Binary.HostedStoreStart

/-!
# Headroom on the decoded initial store

The bounded run leaves a complete panic-report area. It may contain any
number of reports. Private calls do not add records, and writes above the
descriptor preserve both the header and the payload. This excludes report
exhaustion on finite returns and on settled states of infinite executions.
-/

@[expose] public section

set_option autoImplicit false

open Lean Wasm Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives Fir.Wasm.Concrete
open Fir.Wasm.Emit.ResidentAllocator FirTalos.Resident.Reuse
open FirTalos.Concrete FirTalos.Correctness FirTalos.Binary.BinaryModel
open FirTalos.HostedSteps
open FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport FirTalos.Binary.BinaryPureBridge
open Fir.Wasm.Emit Fir.Wasm.Emit.ResidentPanicReport

open private binaryInitialStore_eq_of_blocks reportDescriptor_translated_eq initialStore_memoryCaps_eq
  initialStore_mem_eq_empty2
  from FirTalos.Binary.HostedStoreStart

namespace FirTalos.Linking.Headroom

/-- The panic service reads its message independently of the external
oracle. Declining all ordinary calls selects precisely that service. -/
def panicObservation := hostedServices.observe (fun _ _ _ _ => .refuse "")

theorem panicObservation_eq {tgt : TargetOracle} {e : ConcreteExternalEvent}
    (panic : e.isPanicCore = true) : panicObservation e = hostedServices.observe tgt e := by
  simp only [panicObservation, hostedServices, panic, ↓reduceIte]

/-- Every panic recorded by the host is readable and the overflow flag is clear. -/
def RoomLowInv (n : Wasm.Module) (bytes : Nat → UInt8) (trace : Array ConcreteExternalEvent) : Prop :=
  ∀ pages, (reportDescriptor n).finish ≤ pages * wasmPageBytes →
    readPanicReports ⟨pages, bytes⟩ (reportDescriptor n) = .ok (trace.filterMap panicObservation, false)

theorem RoomLowInv.silent {n : Wasm.Module} {bytes : Nat → UInt8}
    {trace : Array ConcreteExternalEvent} {e : ConcreteExternalEvent} {tgt : TargetOracle}
    (inv : RoomLowInv n bytes trace) (hidden : hostedServices.observe tgt e = none) :
    RoomLowInv n bytes (trace.push e) := by
  have quiet : panicObservation e = none := by
    cases panic : e.isPanicCore with
    | true => exact (panicObservation_eq panic).trans hidden
    | false => simp [panicObservation, hostedServices, panic, ExternalOracleReply]
  unfold RoomLowInv
  rw [Array.filterMap_push (by simp), quiet]
  exact inv

theorem RoomLowInv.image {n : Wasm.Module} {bytes : Nat → UInt8}
    {trace : Array ConcreteExternalEvent} (inv : RoomLowInv n bytes trace) :
    ReportImage n panicObservation bytes trace :=
  ⟨_, false, inv, ⟨le_rfl, fun _ _ _ => rfl⟩, fun _ => rfl⟩

theorem RoomLowInv.frame {n : Wasm.Module} {bytes bytes' : Nat → UInt8} {trace : Array ConcreteExternalEvent}
    (inv : RoomLowInv n bytes trace) (fits : (reportDescriptor n).finish ≤ UInt32.size)
    (same : ∀ i, (reportDescriptor n).start ≤ i → i < (reportDescriptor n).finish → bytes' i = bytes i) :
    RoomLowInv n bytes' trace := by
  intro pages bound
  exact (Binary.PanicReportProof.readPanicReports_congr
    (m₁ := ⟨pages, bytes'⟩) (m₂ := ⟨pages, bytes⟩) rfl fits same).trans (inv pages bound)

def RoomStore (n : Wasm.Module) (T : Table) (start g world0 : Nat)
    (dispatch : ClosureDispatchTable) (descriptors : ClosureDescriptorTable)
    (a : Store Host) (b : Store Unit) : Prop :=
  HostedStoreRel n T start g world0 dispatch descriptors (RoomLowInv n) a b ∧
    b.memoryCap n 0 = Wasm.Module.memoryHardCap

theorem roomLowCongr {n : Wasm.Module} {start : Nat}
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (_hHeaderRoom : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size) :
    LowCongr start (RoomLowInv n) := by
  intro m₁ m₂ trace same inv
  exact inv.frame (hHigh.trans hFits) fun i lo hi => same i (hLow.trans lo) (Nat.lt_of_lt_of_le hi hHigh)

theorem roomReading {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable} :
    Reading (RoomStore n T start g world0 dispatch descriptors)
      (fun _ : Store Host => False) start g where
  store := fun r => r.1.store
  clear := fun r => ⟨hostedStoreRel_clear r.1, r.2⟩
  refusal := by intro a bad; exact bad

theorem roomWriting {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHeaderRoom : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size) :
    Writing (RoomStore n T start g world0 dispatch descriptors)
      (fun _ : Store Host => False) start g where
  store := fun r => r.1.store
  clear := fun r => ⟨hostedStoreRel_clear r.1, r.2⟩
  refusal := by intro a bad; exact bad
  base := hStartBase
  replace := by
    intro a b s' mem r quiet view
    have w := hostedStoreRel_writing (n := n) (T := T) (start := start) (g := g)
      (world0 := world0) (dispatch := dispatch) (descriptors := descriptors)
      (lowInv := RoomLowInv n) hStartBase
      (roomLowCongr hLow hHeaderRoom hHigh hFits)
    refine ⟨w.replace r.1 quiet view, ?_⟩
    simpa only [Wasm.Store.memoryCap] using r.2

theorem roomAllocating {n : Wasm.Module} {T : Table} {init : TargetInit}
    {start g world0 : Nat} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHeaderRoom : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size) :
    Allocating n (RoomStore n T start g world0 dispatch descriptors)
      (shows (observer n [] init)) (fun _ : Store Unit => True)
      (fun _ : Store Host => False) start g := by
  let baseAlloc : Allocating n
    (HostedStoreRel n T start g world0 dispatch descriptors (RoomLowInv n))
    (shows (observer n [] init)) (fun _ : Store Unit => True) HostedExhausted start g :=
    hostedStoreRel_allocating
    (n := n) (T := T) (start := start) (g := g) (world0 := world0)
    (dispatch := dispatch) (descriptors := descriptors)
    (lowInv := RoomLowInv n)
    (V := Array Observed × Prop) (view := shows (observer n [] init))
    (full := fun _ : Store Unit => True)
    hStartBase (roomLowCongr hLow hHeaderRoom hHigh hFits)
    (fun _ => ⟨True.intro, rfl⟩)
  refine (show Allocating n (RoomStore n T start g world0 dispatch descriptors)
      (shows (observer n [] init)) (fun _ : Store Unit => True)
      (fun _ : Store Host => False) start g from {
    store := fun r => r.1.store
    startBase := hStartBase
    startLe := fun r => r.1.startLe
    releasedAbove := fun r => r.1.releasedAbove
    frontier := fun r => r.1.frontier
    pageAlign := fun r => r.1.pageAlign
    zeroTail := fun r => r.1.zeroTail
    cap := fun r => r.1.cap
    clear := fun r => ⟨baseAlloc.clear r.1, r.2⟩
    keep := ?_
    oom := ?_
    endsIsOom := by intro a impossible; exact False.elim impossible
  })
  · intro a b b' heap blocks r view' startLe released inv pageAlign zero cap eq glen other low
    have kept := baseAlloc.keep r.1 view' startLe released inv pageAlign zero cap eq glen other low
    refine ⟨kept, ?_⟩
    have caps : b'.memoryCaps = b.memoryCaps := by rw [eq]
    simpa only [Wasm.Store.memoryCap, caps] using r.2
  · intro a b r
    refine ⟨True.intro, ?_⟩
    rfl

theorem roomGlobalGet {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} (i : Nat) (v : Value) (alive : T.live i)
    (r : RoomStore n T start g world0 dispatch descriptors a b)
    (found : a.globals.globals[i]? = some v) :
    b.globals.globals[T.global i]? = some v := r.1.globals i v alive found

theorem roomGlobalSet {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} (i : Nat) (v : Value) {old : Value} (alive : T.live i)
    (r : RoomStore n T start g world0 dispatch descriptors a b)
    (found : a.globals.globals[i]? = some old) :
    RoomStore n T start g world0 dispatch descriptors
      { a with globals := { globals := a.globals.globals.set i v } }
      { b with globals := { globals := b.globals.globals.set (T.global i) v } } := by
  refine ⟨hostedStoreRel_globalSet i v alive r.1 found, ?_⟩
  simpa only [Wasm.Store.memoryCap] using r.2

theorem roomPages {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable} {a : Store Host} {b : Store Unit}
    (r : RoomStore n T start g world0 dispatch descriptors a b)
    (hHigh : (reportDescriptor n).finish ≤ start) :
    (reportDescriptor n).finish ≤ b.mem.pages * wasmPageBytes := by
  obtain ⟨t, resident, mirrors⟩ := r.1.store.memory
  calc
    (reportDescriptor n).finish ≤ start := hHigh
    _ ≤ a.host.runtime.heap.heapCursor := r.1.startLe
    _ = t.heapCursor := mirrors.cursor.symm
    _ ≤ t.memory.size := mirrors.frontier.cursorInBounds
    _ = b.mem.pages * wasmPageBytes := resident.size_eq

theorem roomReportOpen {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable} {a : Store Host} {b : Store Unit}
    (r : RoomStore n T start g world0 dispatch descriptors a b)
    (hHigh : (reportDescriptor n).finish ≤ start) :
    readPanicReports b.mem (reportDescriptor n) = .ok (a.host.runtime.trace.filterMap panicObservation, false) :=
  r.1.low b.mem.pages (roomPages r hHigh)

theorem roomReturned_ne_exhausted {n : Wasm.Module} {T : Table} {init : TargetInit}
    {start g world0 : Nat} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} (r : RoomStore n T start g world0 dispatch descriptors a b)
    (hHigh : (reportDescriptor n).finish ≤ start) (vs : List Value)
    (t : Array Observed) (w : Nat) (e : ExhaustionWitness) :
    (observer n [] init).returned b vs ≠ .exhausted t w e := by
  change returnedBehavior n [] init b vs ≠ .exhausted t w e
  unfold returnedBehavior
  rw [roomReportOpen r hHigh]
  cases vs with
  | nil => simp
  | cons head tail =>
    cases tail with
    | nil => cases lane : returnedLane head <;> simp [lane]
    | cons _ _ => simp

theorem binaryInitialStore_reportHeader {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { Fir.Wasm.Emit.ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    (Wasm.Mem.read32 ⟨0, (binaryInitialStore (translated art.linked rows) [] init).mem.bytes⟩
      (UInt32.ofNat (reportDescriptor (translated art.linked rows)).start) = 0) ∧
    (Wasm.Mem.read32 ⟨0, (binaryInitialStore (translated art.linked rows) [] init).mem.bytes⟩
      (UInt32.ofNat ((reportDescriptor (translated art.linked rows)).start +
        ResidentPanicReport.overflowOffset)) = 0) := by
  have hStore := binaryInitialStore_eq_of_blocks d setter hData related
  obtain ⟨hDescStart, _, hDescFin⟩ := reportDescriptor_translated_eq d hData
  have hBasePages : ((translated art.linked rows).initialStore : Store Unit).mem.pages = 2 := by
    rw [initialStore_mem_eq_empty2 (rows := rows) hData hMem]
  let base : Wasm.Mem := ((translated art.linked rows).initialStore : Store Unit).mem
  have loadPages : (loadMemory base init.state.mem).pages =
      max 2 ((init.state.mem.memory.size + wasmPageBytes - 1) / wasmPageBytes) := by
    change max ((translated art.linked rows).initialStore.mem.pages)
      ((init.state.mem.memory.size + wasmPageBytes - 1) / wasmPageBytes) = _
    rw [hBasePages]
  have fitLoad : (reportDescriptor (translated art.linked rows)).finish ≤
      (loadMemory base init.state.mem).pages * wasmPageBytes := by
    rw [loadPages, hDescFin]
    have atLeastTwo : 2 ≤ max 2 ((init.state.mem.memory.size + wasmPageBytes - 1) / wasmPageBytes) :=
      Nat.le_max_left ..
    simp only [wasmPageBytes]
    omega
  have memEq : (binaryInitialStore (translated art.linked rows) [] init).mem =
      resetReportHeader (loadMemory base init.state.mem)
        (reportDescriptor (translated art.linked rows)) := by
    rw [hStore]
    rfl
  rw [memEq]
  unfold resetReportHeader
  rw [ite_eq_left fitLoad]
  simp [Wasm.Mem.read32, Wasm.Mem.write32, hDescStart, ResidentPanicReport.overflowOffset]

theorem binaryInitialStore_roomCap {art : BinaryArtifact}
    {rows : List Wasm.Function} {decoded : Wasm.Module} {k : Nat}
    {blocks : ReleasedBlockIndex} {h : Spec.Heap .bits32} {addrMap : AddrMap}
    {init : TargetInit}
    (d : Decoded art.linked art.bytes rows decoded)
    (setter : FrontierSetter art.linked rows k)
    (hData : art.linked.dataSegments = #[])
    (hMem : art.linked.memory = some { Fir.Wasm.Emit.ResidentRuntime.residentMemory with pagesMin := 2 })
    (related : BinaryBlocks art blocks h init.state.mem addrMap) :
    (binaryInitialStore (translated art.linked rows) [] init).memoryCap
      (translated art.linked rows) 0 = Wasm.Module.memoryHardCap := by
  have hStore := binaryInitialStore_eq_of_blocks d setter hData related
  have hMemCap := initialStore_memoryCaps_eq (rows := rows) hMem
  simp [Wasm.Store.memoryCap, hStore, FirTalos.Concrete.ResidentAllocator.setFrontierStore,
    hMemCap]

theorem roomStore_of_hostedStoreRel {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed} {a : Store Host} {b : Store Unit}
    (r : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (cap : b.memoryCap n 0 = Wasm.Module.memoryHardCap)
    (zeroUsed : Wasm.Mem.read32 ⟨0, b.mem.bytes⟩ (UInt32.ofNat (reportDescriptor n).start) = 0)
    (zeroFlag : Wasm.Mem.read32 ⟨0, b.mem.bytes⟩
      (UInt32.ofNat ((reportDescriptor n).start + ResidentPanicReport.overflowOffset)) = 0)
    (fresh : a.host.runtime.trace = #[]) :
    RoomStore n T start g world0 dispatch descriptors a b := by
  refine ⟨?_, cap⟩
  exact {
    store := r.store
    startBase := r.startBase
    startLe := r.startLe
    releasedAbove := r.releasedAbove
    frontier := r.frontier
    pageAlign := r.pageAlign
    zeroTail := r.zeroTail
    cap := r.cap
    separate := r.separate
    distinct := r.distinct
    globals := r.globals
    world := r.world
    low := by
      rw [fresh]
      intro pages bound
      exact readPanicReports_empty bound ((Nat.le_add_right _ _).trans (align8_ge _)) zeroUsed zeroFlag
    dispatchEq := r.dispatchEq
    descriptorsEq := r.descriptorsEq
    noFailure := r.noFailure
  }


end FirTalos.Linking.Headroom

namespace FirTalos.Linking.Headroom

open Lean Wasm Fir.LeanIR Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Correctness FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.GenericTargetMachine FirTalos.ExecSteps FirTalos.Binary.Endless
open FirTalos.Binary.BinaryModel FirTalos.Binary.CompiledDecode FirTalos.Binary.CompiledTransport
open Fir.Wasm.Emit.BinaryNames (prepare)
open private rows_of_decoded from FirTalos.Binary.HostedStoreRuns
open private no_slots from FirTalos.Binary.HostedInstanceRuns

/-- Success-only version of the resident operation table. Use the ordinary
allocation invariant for the heap update, discharging its failure branch
from the cursor bound and the decoded memory capacity. -/
def RoomOperationsAt (before : Linker.Mod) (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (init : TargetInit) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => RoomStore n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic)
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) (fun _ => False) start g →
      Writing (R g) (fun _ => False) start g →
      Allocating n (R g) (shows (observer n [] init)) (fun _ => True) (fun _ => False) start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n (boundedEnv hosts.env) (R g) (shows (observer n [] init))
          (fun _ => False) (fun _ => False) (T.shape j) l q

/-- Specialization to the prepared source without further rewrites. -/
def RoomOperations (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (init : TargetInit) : Prop :=
  RoomOperationsAt (prepare art.source) art hosted code ρ rows hosts init

variable {entry : Name} {entries : Array Name} {program : ImpureProgram}
  {art : BinaryArtifact} {hosted : HostedArtifact} {sym : HostedExport}
  {code : Linker.Code} {ρ : Nat → Nat} {tgt : TargetOracle} {init : TargetInit}
  {rows : List Wasm.Function} {decoded : Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}

/-- Use the original caller store and cache projection after a change of
import indices. Only the closure tables and initial global values enter
the linker's initial-state relation. -/
theorem binary_excludes_at {before : Linker.Mod} {origin : HostedArtifact}
    {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32} {am : AddrMap}
    {k : Nat} {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (slots : (origin.adapted.wasmModule.initialStore : Wasm.Store Host).globals.globals = [])
    (dispatch : closureDispatch origin.symbolic = closureDispatch hosted.symbolic)
    (descriptors : closureDescriptors origin.symbolic = closureDescriptors hosted.symbolic)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ops : RoomOperationsAt before art hosted code ρ rows hosts init)
    (noSlots : binarySlots art = []) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let input := binaryHostedInit art rows blocks init
    let initial := entryStore origin input (hostedServices.externals tgt)
    T.kept k →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance origin input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall k initial init) i)) →
    binaryRuns tgt art (T.func k) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro m T input initial kept bound run
  let n := translated art.linked rows
  let start := linkedReportFinish art.linked
  have initialSlots : initial.globals.globals = [] := slots
  obtain ⟨g, startG, rel⟩ := compiled_hostedStoreRel_start (a₀ := initial)
    (dispatch := closureDispatch hosted.symbolic) (descriptors := closureDescriptors hosted.symbolic)
    (observe := hostedServices.observe tgt) (T := T) (init := init) compiled d related
    rfl rfl rfl dispatch descriptors rfl (by simp [initialSlots]) (by simp [initialSlots])
    (by simp [initialSlots])
  obtain ⟨_, setter, base⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨used, flag⟩ := binaryInitialStore_reportHeader (init := init) d setter base.data base.memory related
  have ready := roomStore_of_hostedStoreRel rel
    (binaryInitialStore_roomCap (init := init) d setter base.data base.memory related)
    used flag rfl
  have fits : start ≤ UInt32.size := rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits)
  have reportBounds := FirTalos.Binary.BinaryModel.translatedReportDescriptor_bounds d
  have first : heapBase ≤ (reportDescriptor n).start := reportBounds.1
  have last : (reportDescriptor n).finish ≤ start := by
    rw [reportBounds.2]
  have header : Fir.Wasm.Emit.ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength := by
    rw [(reportDescriptor_translated_eq d base.data).2.1]
    decide
  have linked := Linker.linked_of_layout layout beforeRows (rows_of_decoded d)
    (ops g startG roomReading (roomWriting rel.startBase first header last fits)
      (roomAllocating rel.startBase first header last fits)) roomGlobalGet roomGlobalSet
  have enough := supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init)
    (cache := readInstance origin input) (fallback := hostedServices.trap tgt)
    (art := hosted) resolved localFn row (by simp [binaryEntryArgs, args])
  refine bounded_no_exhaust (hosted := hosted) (tgt := tgt) (cache := readInstance origin input)
    (o := observer n [] init) resolved linked (translated_emitted d)
    (hostedCall_related localFn kept ready init) (Observer.start_fits _ _ _) ?_ ?_ enough bound
    (noSlots ▸ (binaryRuns_eq_translated d tgt _ init out).mp run)
  · intro a b r
    have clear := roomReportOpen r last
    rintro ⟨_, full⟩
    cases clear.symm.trans full
  · intro a b vs tr w ev r
    exact roomReturned_ne_exhausted r last vs tr w ev

/-- A bounded hosted run excludes exhaustion of the binary run.

This is the form for a hosted module without constants and a binary without slots (`noSlots`).
`binary_excludes_warm` is the form with constants and filled slots. -/
theorem binary_excludes {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32} {am : AddrMap}
    {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : EntryLink art entry hosted sym)
    (layout : Linker.Layout (prepare art.source) art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (localFn : hosted.adapted.wasmModule.imports[sym.functionIndex]? = none)
    (row : hosted.adapted.wasmModule.funcs[sym.functionIndex -
      hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ops : RoomOperations art hosted code ρ rows hosts init)
    (noSlots : binarySlots art = []) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table (prepare art.source) art.linked code ρ
    let input := binaryHostedInit art rows blocks init
    let initial := entryStore hosted input (hostedServices.externals tgt)
    T.kept sym.functionIndex →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance hosted input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall sym.functionIndex initial init) i)) →
    binaryRuns tgt art (T.func sym.functionIndex) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev :=
  binary_excludes_at (origin := hosted) (hosted := hosted) (init := init) (tgt := tgt)
    compiled d link.rows layout resolved related (no_slots link) rfl rfl localFn row args ops noSlots

/-! ## The warm start -/

/-- `roomReturned_ne_exhausted` for the observer of a binary with slots. -/
theorem roomReturned_ne_exhausted_slots {n : Wasm.Module} {T : Table} {init : TargetInit} {slots : List Name}
    {start g world0 : Nat} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    {a : Store Host} {b : Store Unit} (r : RoomStore n T start g world0 dispatch descriptors a b)
    (hHigh : (reportDescriptor n).finish ≤ start) (vs : List Value)
    (t : Array Observed) (w : Nat) (e : ExhaustionWitness) :
    (observer n slots init).returned b vs ≠ .exhausted t w e := by
  change returnedBehavior n slots init b vs ≠ .exhausted t w e
  unfold returnedBehavior
  rw [roomReportOpen r hHigh]
  cases vs with
  | nil => simp
  | cons head tail =>
    cases tail with
    | nil => cases lane : returnedLane head <;> simp [lane]
    | cons _ _ => simp

/-- `roomAllocating` for the observer of a binary with slots. -/
theorem roomAllocating_slots {n : Wasm.Module} {T : Table} {init : TargetInit} {slots : List Name}
    {start g world0 : Nat} {dispatch : ClosureDispatchTable}
    {descriptors : ClosureDescriptorTable}
    (hStartBase : heapBase ≤ start)
    (hLow : heapBase ≤ (reportDescriptor n).start)
    (hHeaderRoom : ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength)
    (hHigh : (reportDescriptor n).finish ≤ start)
    (hFits : start ≤ UInt32.size) :
    Allocating n (RoomStore n T start g world0 dispatch descriptors)
      (shows (observer n slots init)) (fun _ : Store Unit => True)
      (fun _ : Store Host => False) start g := by
  let baseAlloc : Allocating n
    (HostedStoreRel n T start g world0 dispatch descriptors (RoomLowInv n))
    (shows (observer n slots init)) (fun _ : Store Unit => True) HostedExhausted start g :=
    hostedStoreRel_allocating
    (n := n) (T := T) (start := start) (g := g) (world0 := world0)
    (dispatch := dispatch) (descriptors := descriptors)
    (lowInv := RoomLowInv n)
    (V := Array Observed × Prop) (view := shows (observer n slots init))
    (full := fun _ : Store Unit => True)
    hStartBase (roomLowCongr hLow hHeaderRoom hHigh hFits)
    (fun _ => ⟨True.intro, rfl⟩)
  refine (show Allocating n (RoomStore n T start g world0 dispatch descriptors)
      (shows (observer n slots init)) (fun _ : Store Unit => True)
      (fun _ : Store Host => False) start g from {
    store := fun r => r.1.store
    startBase := hStartBase
    startLe := fun r => r.1.startLe
    releasedAbove := fun r => r.1.releasedAbove
    frontier := fun r => r.1.frontier
    pageAlign := fun r => r.1.pageAlign
    zeroTail := fun r => r.1.zeroTail
    cap := fun r => r.1.cap
    clear := fun r => ⟨baseAlloc.clear r.1, r.2⟩
    keep := ?_
    oom := ?_
    endsIsOom := by intro a impossible; exact False.elim impossible
  })
  · intro a b b' heap blocks r view' startLe released inv pageAlign zero cap eq glen other low
    have kept := baseAlloc.keep r.1 view' startLe released inv pageAlign zero cap eq glen other low
    refine ⟨kept, ?_⟩
    have caps : b'.memoryCaps = b.memoryCaps := by rw [eq]
    simpa only [Wasm.Store.memoryCap, caps] using r.2
  · intro a b r
    refine ⟨True.intro, ?_⟩
    rfl

/-- The operations of `RoomOperationsAt` for the warm start: the observer of the binary has its slots, and the stores
have the globals of the two modules. -/
def RoomOperationsWarmAt (before : Linker.Mod) (art : BinaryArtifact) (hosted : HostedArtifact)
    (code : Linker.Code) (ρ : Nat → Nat) (rows : List Wasm.Function)
    (hosts : FirTalos.Concrete.ResolvedHosts) (init : TargetInit) : Prop :=
    let n := translated art.linked rows
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let start := linkedReportFinish art.linked
    let R := fun g => Sized (RoomStore n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic))
      (m.initialStore : Store Host).globals.globals.length (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
    let slots := binarySlots art
    ∀ g, Linker.HeapStart art.linked g →
      Reading (R g) (fun _ => False) start g →
      Writing (R g) (fun _ => False) start g →
      Allocating n (R g) (shows (observer n slots init)) (fun _ => True) (fun _ => False) start g →
      ∀ j l imp q, T.code j l q → m.imports[l]? = some imp →
        Operation m n (boundedEnv hosts.env) (R g) (shows (observer n slots init))
          (fun _ => False) (fun _ => False) (T.shape j) l q

/-- **A bounded run of the warm hosted instance excludes exhaustion of the binary run.** The hosted instance starts
with the caches of the caller in the slots of its constants, and the binary with the same caches in its own slots.
There is no premise that the binary has no slots, and none on the caches of the caller.

`ready` says that the hosted start does not fail. `SlotPlaces` says where the slots are; `compiled_hostedPlaces` gives
it for every compiled binary. The three premises on the globals are the linker's placing. -/
theorem binary_excludes_warm_at {before : Linker.Mod}
    {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32} {am : AddrMap}
    {k : Nat} {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (beforeRows : Linker.Rows before hosted.adapted.wasmModule)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (localFn : hosted.adapted.wasmModule.imports[k]? = none)
    (row : hosted.adapted.wasmModule.funcs[k - hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none)
    (ops : RoomOperationsWarmAt before art hosted code ρ rows hosts init) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let gs := (m.initialStore : Store Host).globals.globals
    let input := binaryHostedInit art rows blocks init
    let initial := initializeInstance hosted input (hostedServices.externals tgt)
    T.kept k →
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) (binarySlots art) →
    (∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance hosted input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall k initial init) i)) →
    binaryRuns tgt art (T.func k) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev := by
  intro m T gs input initial kept places globals distinct sep bound run
  let n := translated art.linked rows
  let start := linkedReportFinish art.linked
  let slots := binarySlots art
  obtain ⟨g, startG, rel⟩ := compiled_hostedStoreRel_warm (hosted := hosted) (input := input)
    (externals := hostedServices.externals tgt) (observe := hostedServices.observe tgt) (T := T) (init := init)
    (slots := slots) compiled d related rfl rfl rfl ready places globals distinct sep
  obtain ⟨_, setter, base⟩ := Linker.compiled_frontierSetter compiled d
  obtain ⟨used, flag⟩ := binaryInitialStore_reportHeader (init := init) d setter base.data base.memory related
  have room := roomStore_of_hostedStoreRel rel
    (binaryInitialStore_roomCap (init := init) d setter base.data base.memory related)
    used flag (initializeInstance_trace _ _ _)
  have sized : Sized (RoomStore n T start g init.world (closureDispatch hosted.symbolic)
      (closureDescriptors hosted.symbolic)) gs.length (art.linked.cacheGlobalKinds.size + art.linked.globals.size)
      initial (binaryInitialStore n slots init) :=
    ⟨room, initializeInstance_globals_length ready, compiled_start_globals_length compiled d related slots⟩
  have fits : start ≤ UInt32.size := rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits)
  have reportBounds := FirTalos.Binary.BinaryModel.translatedReportDescriptor_bounds d
  have first : heapBase ≤ (reportDescriptor n).start := reportBounds.1
  have last : (reportDescriptor n).finish ≤ start := by
    rw [reportBounds.2]
  have header : Fir.Wasm.Emit.ResidentPanicReport.reportHeaderBytes ≤ (reportDescriptor n).byteLength := by
    rw [(reportDescriptor_translated_eq d base.data).2.1]
    decide
  have linked := Linker.linked_of_layout layout beforeRows (rows_of_decoded d)
    (ops g startG roomReading.sized (roomWriting rel.startBase first header last fits).sized
      (roomAllocating_slots rel.startBase first header last fits).sized)
    (fun i v alive r at_ => roomGlobalGet i v alive r.rel at_)
    (fun i v _ alive r at_ => ⟨roomGlobalSet i v alive r.rel at_,
      (List.length_set ..).trans r.size, (List.length_set ..).trans r.size'⟩)
  have enough := supplied_of_hosted_topCall_run (store := initial) (args := binaryEntryArgs init)
    (cache := readInstance hosted input) (fallback := hostedServices.trap tgt)
    (art := hosted) resolved localFn row (by simp [binaryEntryArgs, args])
  refine bounded_no_exhaust (hosted := hosted) (tgt := tgt) (cache := readInstance hosted input)
    (o := observer n slots init) resolved linked (translated_emitted d)
    (hostedCall_related localFn kept sized init) (Observer.start_fits _ _ _) ?_ ?_ enough bound
    ((binaryRuns_eq_translated d tgt _ init out).mp run)
  · intro a b r
    have clear := roomReportOpen r.rel last
    rintro ⟨_, full⟩
    cases clear.symm.trans full
  · intro a b vs tr w ev r
    exact roomReturned_ne_exhausted_slots r.rel last vs tr w ev

/-- `binary_excludes_warm_at` for the prepared source and the selected export. -/
theorem binary_excludes_warm {blocks : ReleasedBlockIndex} {heap : Spec.Heap .bits32} {am : AddrMap}
    {before : Linker.Mod}
    {f : Wasm.Function} {out : RawTargetBehavior}
    (compiled : compileBinaryArtifact program entries = .ok art)
    (d : Decoded art.linked art.bytes rows decoded)
    (link : InstanceLinkAt before art entry hosted sym)
    (layout : Linker.Layout before art.linked code ρ)
    (resolved : resolveHostsIn (.lists CallGuard.strict) hosted.symbolic = .ok hosts)
    (related : BinaryBlocks art blocks heap init.state.mem am)
    (localFn : hosted.adapted.wasmModule.imports[sym.functionIndex]? = none)
    (row : hosted.adapted.wasmModule.funcs[sym.functionIndex -
      hosted.adapted.wasmModule.imports.length]? = some f)
    (args : init.args.size = f.numParams)
    (ready : (initializeInstance hosted (binaryHostedInit art rows blocks init)
      (hostedServices.externals tgt)).host.failure? = none)
    (ops : RoomOperationsWarmAt before art hosted code ρ rows hosts init) :
    let m := hosted.adapted.wasmModule
    let T := Linker.table before art.linked code ρ
    let gs := (m.initialStore : Store Host).globals.globals
    let input := binaryHostedInit art rows blocks init
    let initial := initializeInstance hosted input (hostedServices.externals tgt)
    T.kept sym.functionIndex →
    SlotPlaces T ((cacheDeclarations hosted.symbolic).map Prod.fst) (binarySlots art) →
    (∀ i v, T.live i → gs[i]? = some v →
      ((translated art.linked rows).initialStore : Store Unit).globals.globals[T.global i]? = some v) →
    (∀ i j, T.live i → T.live j → i < gs.length → j < gs.length → T.global i = T.global j → i = j) →
    (∀ g, Linker.HeapStart art.linked g → ∀ i, T.live i → i < gs.length → T.global i ≠ g) →
    (∀ i, Bounded (atTime
      (returnMachine (readInstance hosted input) (hostedServices.trap tgt) m hosts.env)
      (hostedCall sym.functionIndex initial init) i)) →
    binaryRuns tgt art (T.func sym.functionIndex) init out →
    ∀ tr w ev, out ≠ .exhausted tr w ev :=
  binary_excludes_warm_at (hosted := hosted) (init := init) (tgt := tgt)
    compiled d link.rows layout resolved related localFn row args ready ops

end FirTalos.Linking.Headroom
