module

public import FirTalos.Binary.RuntimeHeadroomStore
public import FirTalos.Binary.PanicCoreLinked
import all FirTalos.Binary.PanicReportImage

/-! Accounting for the resident report buffer on bounded executions. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos FirTalos.HostedSteps FirTalos.Linking.Joint FirTalos.Binary.CompiledTransport
open private readPanicReports_pages_irrel from FirTalos.Binary.PanicReportImage
open Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Linking FirTalos.Linking.Headroom
open FirTalos.Binary.BinaryModel
open FirTalos.Binary.PanicReportProof
open Fir.Wasm.Emit.ResidentPanicReport

def payloadBytes (trace : Array Observed) : Nat :=
  trace.foldl (fun n e => match e with
    | .report s => n + recordHeaderBytes + s.utf8ByteSize
    | .io _ => n) 0

theorem payloadBytes_public (m : Spec.Module) (t : Array (Spec.Event .bits32)) :
    payloadBytes ((Spec.publicTrace m t).map (observed m)) = reportBytes m t := by
  unfold payloadBytes reportBytes
  rw [Array.foldl_map]
  rfl

private theorem payloadBytes_push (trace : Array Observed) (msg : String) :
    payloadBytes (trace.push (.report msg)) =
      payloadBytes trace + recordHeaderBytes + msg.utf8ByteSize := by
  simp [payloadBytes]

/-- Ordinary oracle responses can add observations but never reduce the
space charged for panic reports. -/
private theorem panicBytes_le (trace : Array ConcreteExternalEvent) (tgt : TargetOracle) :
    payloadBytes (trace.filterMap panicObservation) ≤
      payloadBytes (trace.filterMap (hostedServices.observe tgt)) := by
  obtain ⟨events⟩ := trace
  induction events using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton init e ih =>
    rw [show (⟨init ++ [e]⟩ : Array ConcreteExternalEvent) = (Array.mk init).push e by
      simp [Array.push]]
    rw [Array.filterMap_push (by simp), Array.filterMap_push (by simp)]
    cases panic : e.isPanicCore with
    | true =>
      rw [panicObservation_eq (tgt := tgt) panic]
      cases hostedServices.observe tgt e with
      | none => exact ih
      | some o =>
        cases o with
        | report msg =>
          simp only [payloadBytes_push]
          omega
        | io _ => simpa [payloadBytes] using ih
    | false =>
      have quiet : panicObservation e = none := by simp [panicObservation, hostedServices, panic]
      rw [quiet]
      cases hostedServices.observe tgt e with
      | none => exact ih
      | some o =>
        cases o with
        | report msg =>
          simp only [payloadBytes_push]
          omega
        | io _ => simpa [payloadBytes] using ih

theorem panicBytes_le_source {m : Spec.Module} {t : Array (Spec.Event .bits32)}
    {trace : Array ConcreteExternalEvent} {tgt : TargetOracle}
    (rel : TraceRel Eq (trace.filterMap (hostedServices.observe tgt))
      (Simulation.publicObservedTrace m t)) :
    payloadBytes (trace.filterMap panicObservation) ≤ reportBytes m t := by
  have eq := Array.ext rel.1 rel.2
  rw [← payloadBytes_public, ← show _ = (Spec.publicTrace m t).map (observed m) from eq]
  exact panicBytes_le trace tgt

private theorem slice_length {mem : Wasm.Mem} {base len : Nat} {s : String}
    (read : String.fromUTF8? (readMemSlice mem base len) = some s) :
    s.utf8ByteSize = len := by
  unfold String.fromUTF8? at read
  split at read
  · cases read
    change (Array.ofFn fun i : Fin len => mem.bytes (base + i.val)).size = len
    simp
  · cases read

private theorem decoded_bytes {mem : Wasm.Mem} {start stop offset : Nat}
    {acc out : Array Observed} (le : offset ≤ stop)
    (read : decodeReportRecords mem start stop offset acc = .ok out) :
    payloadBytes out + offset = payloadBytes acc + stop := by
  rw [decodeReportRecords.eq_def] at read
  dsimp only at read
  split at read
  · split at read
    · split at read
      · split at read
        · next msg valid =>
          have len := slice_length valid
          have recEq := decoded_bytes (by omega) read
          rw [payloadBytes_push, len] at recEq
          omega
        · cases read
      · cases read
    · cases read
  · cases read
    omega
termination_by stop - offset
decreasing_by simp only [recordHeaderBytes] at *; omega

theorem used_eq_payloadBytes {mem : Wasm.Mem} {desc : Descriptor}
    {reports : Array Observed} {overflow : Bool}
    (read : readPanicReports mem desc = .ok (reports, overflow)) :
    (mem.read32 (UInt32.ofNat desc.start)).toNat = payloadBytes reports := by
  have eq := decoded_bytes (Nat.le_add_right ..)
    (reportHeaderValid_of_readPanicReports read).records
  have zero : payloadBytes #[] = 0 := rfl
  rw [zero] at eq
  omega

/-- If the post-call trace fits, the emitted append commits a complete record.
The bound counts encoded bytes, including every record header. -/
theorem ReportStep.room {n : Wasm.Module} {start : Nat}
    {trace : Array ConcreteExternalEvent} {e : ConcreteExternalEvent} {msg : String}
    (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start)
    (fits : start ≤ UInt32.size)
    (observed : panicObservation e = some (.report msg))
    (charge : payloadBytes ((trace.filterMap panicObservation).push (.report msg)) ≤ floorReportBytes) :
    ReportStep n start (RoomLowInv n) trace e msg where
  congr := roomLowCongr low (by simp only [reportDescriptor]; decide) high fits
  readable := fun {initial} inv space => ⟨_, false, inv initial.pages space⟩
  push := by
    intro initial final prior space bound same effect pages enough
    have read : readPanicReports initial (reportDescriptor n) =
        .ok (trace.filterMap panicObservation, false) := prior _ space
    have written := effect _ _ read
    rw [used_eq_payloadBytes read] at written
    rw [payloadBytes_push] at charge
    have fits' : payloadBytes (trace.filterMap panicObservation) + recordHeaderBytes +
        msg.utf8ByteSize ≤ (reportDescriptor n).capacity := charge
    have space' : (reportDescriptor n).finish ≤ final.pages * wasmPageBytes := same ▸ space
    rw [readPanicReports_pages_irrel enough space' bound, Array.filterMap_push (by simp), observed]
    simpa only [Bool.false_eq_true, ↓reduceIte, fits'] using written

/-- The source and target add exactly the same number of bytes at a report.
Only the increase needs to fit alongside the preceding target reports. -/
theorem linked_room_of_charge {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import} {code : Wasm.Program}
    (slot : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .external panicFunction.name)
    (hit : (Linker.table before art.linked c ρ).code j l code)
    {xs : Array (Spec.Value .bits32)} {q : Spec.Request .bits32}
    {src : Spec.ExternalOracle .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    (sent : Spec.Dispatched mod panicFunction.name xs q)
    (run : Spec.external src q rt = .ok (rt', v))
    {a : Wasm.Store Host} {b : Wasm.Store Unit} {am : AddrMap} {args : List ConcreteValue}
    {tgt : TargetOracle} {world0 : Nat} {guard : FirTalos.Concrete.CallGuard}
    (impl : a.host.externals = hostedServices.externals tgt)
    (heap : MemRel (Hosting.lists guard) (ClosureTables.ofModule hosted.symbolic)
      rt.heap a.host.runtime.heap am)
    (related : TraceRel (SpecValueRel am) args.toArray q.args)
    (charge : payloadBytes (a.host.runtime.trace.filterMap panicObservation) + reportBytes mod rt'.trace ≤
      floorReportBytes + reportBytes mod rt.trace)
    (rel : RoomStore (translated art.linked rows) (Linker.table before art.linked c ρ)
      (linkedReportFinish art.linked) g world0 hosted.symbolic.closureDispatch
      hosted.symbolic.closureDescriptors a b)
    (stack : List Wasm.Value) :
    let actual := args.map (fun x => physicalOfLane x.toLaneValue)
    ∃ (idx : Nat) (hf : Wasm.HostFn Host) (word : Word32) (a' : Wasm.Store Host) (b' : Wasm.Store Unit) (am' : AddrMap)
      (e : Spec.Event .bits32) (ev : ConcreteExternalEvent),
      code = [.call idx] ∧
      hosts.env.funcs[l]? = some hf ∧
      hf.invoke a actual = .Return [.i32 (UInt32.ofNat word.value)] a' ∧
      Wasm.TerminatesWith {} (translated art.linked rows) idx b (actual.reverse ++ stack)
        (fun final values => final = b' ∧ values = .i32 (UInt32.ofNat word.value) :: stack) ∧
      RoomStore (translated art.linked rows) (Linker.table before art.linked c ρ)
        (linkedReportFinish art.linked) g world0 hosted.symbolic.closureDispatch
        hosted.symbolic.closureDescriptors a' b' ∧
      payloadBytes (a'.host.runtime.trace.filterMap panicObservation) + reportBytes mod rt.trace =
        payloadBytes (a.host.runtime.trace.filterMap panicObservation) + reportBytes mod rt'.trace ∧
      ReportFrame a a' b b' ∧
      Spec.publicTrace mod rt'.trace = (Spec.publicTrace mod rt.trace).push e ∧
      e.name = q.name ∧
      a'.host.runtime.trace = a.host.runtime.trace.push ev ∧
      hostedServices.observe tgt ev = some (observed mod e) ∧
      a'.host.runtime.world = a.host.runtime.world ∧
      am.Extends am' ∧ SpecValueRel am' (.word32 word) v ∧
      MemRel (Hosting.lists guard) (ClosureTables.ofModule hosted.symbolic)
        rt'.heap a'.host.runtime.heap am' := by
  obtain ⟨idx, rowEq, ⟨installed⟩⟩ := installation_of_hit site slot key hit
  obtain ⟨decl, op, found, external, panic, result, name, isPanic, params, _, selected⟩ :=
    resolved_report site slot key sent
  obtain ⟨input, e, argsEq, amEq, vEq, nextEq, event, named, obs⟩ :=
    input_of_external found external panic result run name isPanic heap related
  obtain ⟨low, high⟩ := translatedReportDescriptor_bounds site.bytes
  have cost : payloadBytes ((a.host.runtime.trace.filterMap panicObservation).push
      (.report input.message)) + reportBytes mod rt.trace =
      payloadBytes (a.host.runtime.trace.filterMap panicObservation) + reportBytes mod rt'.trace := by
    rw [← payloadBytes_public mod rt'.trace, event, Array.map_push, obs, payloadBytes_push, payloadBytes_push,
      payloadBytes_public]
    omega
  have fits := rel.1.startLe.trans (Nat.le_of_lt rel.1.store.lists.fits)
  have visible : panicObservation input.event = hostedServices.observe tgt input.event :=
    panicObservation_eq input.isPanic
  obtain ⟨word, a', b', am', arg, physical, ran, rel', cap, frame, trace, observed', world, extension, after⟩ :=
    input.linked_step installed rel.1 low high.le
      (fun seen => ReportStep.room low high.le fits (visible.trans seen) (Nat.le_of_add_le_add_right (cost.le.trans charge)))
      impl params rfl stack
  have shape : args = [.word32 Word32.zero, .word32 word, .word32 input.ptr] := by
    exact argsEq.trans (by rw [arg])
  refine ⟨idx, _, word, a', b', am', e, input.event, rowEq, selected,
    ?_, ?_, ⟨rel', cap.trans rel.2⟩, ?_, frame, event, named, trace, ?_, world, amEq ▸ extension, ?_, ?_⟩
  · rw [shape]
    exact physical
  · rw [shape]
    exact ran
  · rw [trace, Array.filterMap_push (by simp), visible, observed']
    exact cost
  · rw [obs]
    exact observed'
  · rw [← vEq, ← arg]
    exact SpecValueRel.mono extension input.defaultRel
  · rw [← nextEq]
    exact after

/-- A successful dispatch whose successor meets the source report budget
preserves the bounded store and the source bound for the next call. -/
theorem linked_room_of_hit {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
    (site : Site mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts)
    {l j : Nat} {row : Fir.Wasm.Import} {code : Wasm.Program}
    (slot : hosted.symbolic.imports[l]? = some row)
    (key : row.key = .external panicFunction.name)
    (hit : (Linker.table before art.linked c ρ).code j l code)
    {xs : Array (Spec.Value .bits32)} {q : Spec.Request .bits32}
    {src : Spec.ExternalOracle .bits32} {rt rt' : Spec.Runtime .bits32} {v : Spec.Value .bits32}
    (sent : Spec.Dispatched mod panicFunction.name xs q)
    (run : Spec.external src q rt = .ok (rt', v))
    {a : Wasm.Store Host} {b : Wasm.Store Unit} {am : AddrMap} {args : List ConcreteValue}
    {tgt : TargetOracle} {world0 : Nat} {guard : FirTalos.Concrete.CallGuard}
    (impl : a.host.externals = hostedServices.externals tgt)
    (heap : MemRel (Hosting.lists guard) (ClosureTables.ofModule hosted.symbolic)
      rt.heap a.host.runtime.heap am)
    (related : TraceRel (SpecValueRel am) args.toArray q.args)
    (sync : payloadBytes (a.host.runtime.trace.filterMap panicObservation) ≤ reportBytes mod rt.trace)
    (charge : reportBytes mod rt'.trace ≤ floorReportBytes)
    (rel : RoomStore (translated art.linked rows) (Linker.table before art.linked c ρ)
      (linkedReportFinish art.linked) g world0 hosted.symbolic.closureDispatch
      hosted.symbolic.closureDescriptors a b)
    (stack : List Wasm.Value) :
    let actual := args.map (fun x => physicalOfLane x.toLaneValue)
    ∃ (idx : Nat) (hf : Wasm.HostFn Host) (word : Word32) (a' : Wasm.Store Host) (b' : Wasm.Store Unit) (am' : AddrMap)
      (e : Spec.Event .bits32) (ev : ConcreteExternalEvent),
      code = [.call idx] ∧
      hosts.env.funcs[l]? = some hf ∧
      hf.invoke a actual = .Return [.i32 (UInt32.ofNat word.value)] a' ∧
      Wasm.TerminatesWith {} (translated art.linked rows) idx b (actual.reverse ++ stack)
        (fun final values => final = b' ∧ values = .i32 (UInt32.ofNat word.value) :: stack) ∧
      RoomStore (translated art.linked rows) (Linker.table before art.linked c ρ)
        (linkedReportFinish art.linked) g world0 hosted.symbolic.closureDispatch
        hosted.symbolic.closureDescriptors a' b' ∧
      payloadBytes (a'.host.runtime.trace.filterMap panicObservation) ≤ reportBytes mod rt'.trace ∧
      ReportFrame a a' b b' ∧
      Spec.publicTrace mod rt'.trace = (Spec.publicTrace mod rt.trace).push e ∧
      e.name = q.name ∧
      a'.host.runtime.trace = a.host.runtime.trace.push ev ∧
      hostedServices.observe tgt ev = some (observed mod e) ∧
      a'.host.runtime.world = a.host.runtime.world ∧
      am.Extends am' ∧ SpecValueRel am' (.word32 word) v ∧
      MemRel (Hosting.lists guard) (ClosureTables.ofModule hosted.symbolic)
        rt'.heap a'.host.runtime.heap am' := by
  obtain ⟨i, hf, w, a', b', am', e, ev, code', host, call, term, store, cost, rest⟩ :=
    linked_room_of_charge site slot key hit sent run impl heap related (by omega) rel stack
  exact ⟨i, hf, w, a', b', am', e, ev, code', host, call, term, store, by omega, rest⟩

end FirTalos.Binary.PanicCoreService
