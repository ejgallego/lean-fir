module

public import FirTalos.Binary.PanicReportDynamic
public import FirTalos.Binary.PanicReportFrame

/-! The installed appender keeps the hosted heap relation and records the
observation of this call. The descriptor may already be full. -/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Linking
open FirTalos.Binary.BinaryModel FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.PanicReportDynamic
open Fir.Wasm.Emit.ResidentPanicReport

/-- The store invariant needed by a single call. The bounded case can use
the charge for this particular event to exclude the overflow branch. -/
structure ReportStep (n : Wasm.Module) (start : Nat)
    (lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop)
    (trace : Array ConcreteExternalEvent) (e : ConcreteExternalEvent) (msg : String) : Prop where
  congr : LowCongr start lowInv
  readable : ∀ {initial : Wasm.Mem}, lowInv initial.bytes trace →
    (reportDescriptor n).finish ≤ initial.pages * wasmPageBytes →
    ∃ reports overflow, readPanicReports initial (reportDescriptor n) = .ok (reports, overflow)
  push : ∀ {initial final : Wasm.Mem}, lowInv initial.bytes trace →
    (reportDescriptor n).finish ≤ initial.pages * wasmPageBytes →
    (reportDescriptor n).finish ≤ UInt32.size →
    final.pages = initial.pages →
    (∀ reports overflow, readPanicReports initial (reportDescriptor n) = .ok (reports, overflow) →
      readPanicReports final (reportDescriptor n) =
        if overflow then .ok (reports, true)
        else if (initial.read32 (UInt32.ofNat (reportDescriptor n).start)).toNat +
            recordHeaderBytes + msg.utf8ByteSize ≤ (reportDescriptor n).capacity then
          .ok (reports.push (.report msg), false)
        else .ok (reports, true)) →
    lowInv final.bytes (trace.push e)

theorem ReportStep.image {n : Wasm.Module} {start : Nat}
    {observe : ConcreteExternalEvent → Option Observed} {e : ConcreteExternalEvent}
    {msg : String} {trace : Array ConcreteExternalEvent}
    (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start)
    (fits : start ≤ UInt32.size) (observed : observe e = some (.report msg)) :
    ReportStep n start (ReportImage n observe) trace e msg where
  congr := reportImage_lowCongr low high fits
  readable := by
    rintro initial ⟨reports, overflow, read, _⟩ space
    exact ⟨_, _, read _ space⟩
  push := fun prior space bound same effect =>
    ReportImage.append prior space bound observed same effect

theorem append_report
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop} {e : ConcreteExternalEvent}
    {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {a : Wasm.Store Host} {b : Wasm.Store Unit} {ptr : Word32} {msg : String}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors lowInv a b)
    (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start)
    (step : ReportStep n start lowInv a.host.runtime.trace e msg)
    (stringAt : StringAt b.mem ptr msg) (above : start ≤ ptr.value)
    (adapted : FirTalos.function sm (appendFunction (reportDescriptor n)) = .ok tf)
    (closed : n.imports = []) (found : n.funcs[idx]? = some tf) :
    ∃ b', Wasm.TerminatesWith {} n idx b [.i32 (UInt32.ofNat ptr.value)]
        (fun final values => final = b' ∧ values = []) ∧
      HostedStoreRel n T start g world0 dispatch descriptors lowInv
        (replaceRuntime a {a.host.runtime with trace := a.host.runtime.trace.push e}) b' ∧
      b'.globals = b.globals ∧ b'.memoryCap n 0 = b.memoryCap n 0 := by
  obtain ⟨hdr, string⟩ := stringAt
  have fits := high.trans (rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits))
  have space : (reportDescriptor n).finish ≤ b.mem.pages * wasmPageBytes := by
    obtain ⟨_, resident, mirror⟩ := rel.store.memory
    have size := mirror.frontier.cursorInBounds
    rw [mirror.cursor, resident.size_eq] at size
    exact high.trans (rel.startLe.trans size)
  obtain ⟨reports, overflow, read⟩ := step.readable rel.low space
  obtain ⟨fuel, runs⟩ := appendFunction_runs (module := n) (env := ({} : Wasm.HostEnv Unit))
    (idx := idx) (st := b) (tail := []) adapted (by simp [closed])
    (by simpa [closed] using found) fits read string (high.trans above)
  obtain ⟨values, final, run, rfl, mem, rfl, same, frame, _, effect⟩ := runs fuel le_rfl
  refine ⟨_, Wasm.TerminatesWith.of_run fuel _ _ run ⟨rfl, rfl⟩, ?_, rfl, rfl⟩
  apply hostedStoreRel_report_push rel low high same frame
  apply step.push rel.low space fits same
  intro reports' overflow' read'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (read.symm.trans read'))
  unfold PanicAppendNext at effect
  split_ifs at effect ⊢ <;> exact effect

end FirTalos.Binary.PanicCoreService
