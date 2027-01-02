module

public import FirTalos.Binary.PanicCoreRow
public import FirTalos.Binary.PanicCoreJoint
public import FirTalos.Binary.PanicCoreInput

/-!
A successful source panic call at an actual compiled import gives both
executions of that call, including the observation, heap and returned value.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open Fir.Wasm.Emit.ResidentPanicReport
open FirTalos FirTalos.Concrete FirTalos.HostedSteps
open FirTalos.Linking FirTalos.Linking.Joint FirTalos.Binary.BinaryModel
open FirTalos.Binary.CompiledTransport

/-- The selected host function and the linked function at a used report
import agree with the source call on every related argument list and every
caller stack. This includes a message that does not fit in the descriptor. -/
theorem linked_report_of_hit {mod entries entry art hosted before p s d c ρ g₀ g rows decoded hosts}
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
    (rel : HostedStoreRel (translated art.linked rows) (Linker.table before art.linked c ρ)
      (linkedReportFinish art.linked) g world0 hosted.symbolic.closureDispatch
      hosted.symbolic.closureDescriptors
      (ReportImage (translated art.linked rows) (hostedServices.observe tgt)) a b)
    (stack : List Wasm.Value) :
    let actual := args.map (fun x => physicalOfLane x.toLaneValue)
    ∃ (idx : Nat) (hf : Wasm.HostFn Host) (word : Word32) (a' : Wasm.Store Host) (b' : Wasm.Store Unit) (am' : AddrMap)
      (e : Spec.Event .bits32) (ev : ConcreteExternalEvent),
      code = [.call idx] ∧
      hosts.env.funcs[l]? = some hf ∧
      hf.invoke a actual = .Return [.i32 (UInt32.ofNat word.value)] a' ∧
      Wasm.TerminatesWith {} (translated art.linked rows) idx b (actual.reverse ++ stack)
        (fun final values => final = b' ∧ values = .i32 (UInt32.ofNat word.value) :: stack) ∧
      HostedStoreRel (translated art.linked rows) (Linker.table before art.linked c ρ)
        (linkedReportFinish art.linked) g world0 hosted.symbolic.closureDispatch
        hosted.symbolic.closureDescriptors
        (ReportImage (translated art.linked rows) (hostedServices.observe tgt)) a' b' ∧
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
  obtain ⟨word, a', b', am', arg, physical, ran, rel', frame, trace, observed', world, extension, after⟩ :=
    input.linked installed rel low high.le impl params rfl stack
  have shape : args = [.word32 Word32.zero, .word32 word, .word32 input.ptr] := by
    exact argsEq.trans (by rw [arg])
  refine ⟨idx, _, word, a', b', am', e, input.event, rowEq, selected,
    ?_, ?_, rel', frame, event, named, trace, ?_, world, amEq ▸ extension, ?_, ?_⟩
  · rw [shape]
    exact physical
  · rw [shape]
    exact ran
  · rw [obs]
    exact observed'
  · rw [← vEq, ← arg]
    exact SpecValueRel.mono extension input.defaultRel
  · rw [← nextEq]
    exact after

end FirTalos.Binary.PanicCoreService
