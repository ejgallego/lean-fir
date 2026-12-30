import FirTalos.Binary.PanicReportDynamic
import FirTalos.Binary.PanicReportFrame

/-! The installed appender keeps the hosted heap relation and records the
observation of this call. The descriptor may already be full. -/

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Compiler Fir.Compiler.Contract
open FirTalos.Concrete FirTalos.Linking
open FirTalos.Binary.BinaryModel FirTalos.Binary.LinkerStringPosRaw
open FirTalos.Binary.PanicReportDynamic
open Fir.Wasm.Emit.ResidentPanicReport

theorem append_report
    {n : Wasm.Module} {T : Table} {start g world0 : Nat}
    {dispatch : ClosureDispatchTable} {descriptors : ClosureDescriptorTable}
    {observe : ConcreteExternalEvent → Option Observed} {e : ConcreteExternalEvent}
    {sm : Fir.Wasm.Module} {tf : Wasm.Function} {idx : Nat}
    {a : Wasm.Store Host} {b : Wasm.Store Unit} {ptr : Word32} {msg : String}
    (rel : HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe) a b)
    (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start)
    (observed : observe e = some (.report msg))
    (stringAt : StringAt b.mem ptr msg) (above : start ≤ ptr.value)
    (adapted : FirTalos.function sm (appendFunction (reportDescriptor n)) = .ok tf)
    (closed : n.imports = []) (found : n.funcs[idx]? = some tf) :
    ∃ b', Wasm.TerminatesWith {} n idx b [.i32 (UInt32.ofNat ptr.value)]
        (fun final values => final = b' ∧ values = []) ∧
      HostedStoreRel n T start g world0 dispatch descriptors (ReportImage n observe)
        (replaceRuntime a {a.host.runtime with trace := a.host.runtime.trace.push e}) b' ∧
      b'.globals = b.globals := by
  obtain ⟨hdr, string⟩ := stringAt
  have fits := high.trans (rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits))
  obtain ⟨reports, overflow, read, _, _⟩ :=
    rel.store.readReports rel.startLe rel.low high
  obtain ⟨fuel, runs⟩ := appendFunction_runs (module := n) (env := ({} : Wasm.HostEnv Unit))
    (idx := idx) (st := b) (tail := []) adapted (by simp [closed])
    (by simpa [closed] using found) fits read string (high.trans above)
  obtain ⟨values, final, run, rfl, mem, rfl, same, frame, _, effect⟩ := runs fuel le_rfl
  refine ⟨_, Wasm.TerminatesWith.of_run fuel _ _ run ⟨rfl, rfl⟩, ?_, rfl⟩
  apply hostedStoreRel_reportImage_push rel low high observed same frame
  intro reports' overflow' read'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (read.symm.trans read'))
  unfold PanicAppendNext at effect
  split_ifs at effect ⊢ <;> exact effect

end FirTalos.Binary.PanicCoreService
