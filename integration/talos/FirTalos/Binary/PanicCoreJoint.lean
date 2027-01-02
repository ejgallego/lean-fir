module

public import FirTalos.Binary.PanicCoreService
public import FirTalos.Binary.PanicCoreIncrement
public import FirTalos.Binary.PanicCoreAppend
public import FirTalos.Binary.PanicCoreRelease
public import FirTalos.Binary.PanicCoreInstalled

/-!
The linked `panicCore` call first retains its default, appends the message
from that heap, then drops the message. The two arguments may alias.
The installation facts are independent of the particular call and store.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.Compiler.Primitives Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap Fir.Wasm.Emit
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Linking
open FirTalos.Binary.BinaryModel FirTalos.Binary.PanicCoreRun
open FirTalos.Binary.PanicCoreIncrement

/-- A report changes the heap and external trace. The global vectors,
selected external implementation and closure cursor survive the call. -/
structure ReportFrame (a a' : Wasm.Store Host) (b b' : Wasm.Store Unit) : Prop where
  program : a'.globals = a.globals
  linked : b'.globals = b.globals
  pinned : a'.host.externals = a.host.externals
  remaining : a'.host.closureRemaining = a.host.closureRemaining

/-- Compose the three store updates without normalizing a nested store. -/
private theorem report_frame {a : Wasm.Store Host} {b b' : Wasm.Store Unit}
    {mid mem : MemoryState} {rt : ConcreteRuntimeState} {blocks : ReleasedBlockIndex}
    (same : b'.globals = b.globals) :
    ReportFrame a (setHeap (replaceRuntime (replaceHeap a mid) rt) mem blocks) b b' := by
  have heap (s : Wasm.Store Host) (m : MemoryState) :
      ReportFrame s (replaceHeap s m) b b' := ⟨rfl, same, rfl, rfl⟩
  have runtime (s : Wasm.Store Host) :
      ReportFrame s (replaceRuntime s rt) b b' := ⟨rfl, same, rfl, rfl⟩
  have compose {x y z : Wasm.Store Host}
      (xy : ReportFrame x y b b') (yz : ReportFrame y z b b') : ReportFrame x z b b' :=
    ⟨yz.program.trans xy.program, same, yz.pinned.trans xy.pinned, yz.remaining.trans xy.remaining⟩
  exact compose (compose (heap a mid) (runtime _)) (heap _ {mem with released := blocks})

/-- Source call evidence fixes the actual default value, observation and
heap successor. The linked call returns that value to any caller stack.
The report image tracks both a successful write and a full descriptor. -/
theorem Input.linked_step
    {mod : Spec.Module} {guard : FirTalos.Concrete.CallGuard}
    {req : ConcreteExternalRequest} {op : ExternalOperation} {tgt : TargetOracle}
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {idx start g world0 : Nat}
    {tables : ClosureTables} {a : Wasm.Store Host} {b : Wasm.Store Unit}
    {lowInv : (Nat → UInt8) → Array ConcreteExternalEvent → Prop}
    (p : Input mod tables guard req a.host.runtime)
    (code : Installation sm n tables idx g)
    (rel : HostedStoreRel n T start g world0 tables.dispatch tables.descriptors
      lowInv a b)
    (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start)
    (advance : hostedServices.observe tgt p.event = some (.report p.message) →
      ReportStep n start lowInv a.host.runtime.trace p.event p.message)
    (impl : a.host.externals = hostedServices.externals tgt)
    (params : op.signature.params = #[.erased, .tobject, .object])
    (request : concreteExternalRequest op .tobject req.args = req)
    (stack : List Wasm.Value) :
    ∃ (d : Word32) (a' : Wasm.Store Host) (b' : Wasm.Store Unit) (am' : AddrMap),
      p.defaultArg = .word32 d ∧
      externalStep op .tobject a
        [.i32 0, .i32 (UInt32.ofNat d.value), .i32 (UInt32.ofNat p.ptr.value)] =
        .Return [.i32 (UInt32.ofNat d.value)] a' ∧
      Wasm.TerminatesWith {} n idx b
        ([.i32 (UInt32.ofNat p.ptr.value), .i32 (UInt32.ofNat d.value), .i32 0] ++ stack)
        (fun final values => final = b' ∧ values = .i32 (UInt32.ofNat d.value) :: stack) ∧
      HostedStoreRel n T start g world0 tables.dispatch tables.descriptors
        lowInv a' b' ∧
      b'.memoryCap n 0 = b.memoryCap n 0 ∧
      ReportFrame a a' b b' ∧
      a'.host.runtime.trace = a.host.runtime.trace.push p.event ∧
      hostedServices.observe tgt p.event = some (.report p.message) ∧
      a'.host.runtime.world = a.host.runtime.world ∧
      p.am.Extends am' ∧ MemRel (Hosting.lists guard) tables p.nextHeap a'.host.runtime.heap am' := by
  obtain ⟨d, mid, finalMem, blocks, am', hdr, loc, arg, obj, inc, kept, heapMsg, releasedSrc,
    view, class_, read, kind, released, invoke, observed, extends_, after⟩ := p.run tgt
  have step := advance observed
  have defaultObj : SpecObjectRel p.am (Word32.ofUInt32 (UInt32.ofNat d.value)) p.value := by
    rwa [Word32.ofUInt32_ofNat_value]
  obtain ⟨_, _, _, _, made, same, adapted, found⟩ := code.increment
  obtain ⟨mid', b1, inc', runInc, rel1, incGlobals, incCap⟩ :=
    panicCore_increment_run rel p.heap defaultObj p.retain step.congr
      made same adapted code.closed found
  rw [Word32.ofUInt32_ofNat_value] at inc'
  have eq := Except.ok.inj (inc'.symm.trans inc)
  subst mid'
  obtain ⟨stringAt, above⟩ := view rfl rel1.store rel1.startBase
  obtain ⟨_, app, appAt⟩ := code.append
  obtain ⟨b2, runAppend, rel2, appGlobals, appCap⟩ :=
    append_report rel1 low high step stringAt above app code.closed appAt
  obtain ⟨_, _, _, _, _, _, dec, own, decAdapt, decAt, installed, closure⟩ := code.decrement
  obtain ⟨b3, runDec, rel3, decGlobals, decCap⟩ :=
    panicMessageRelease_runs rel2 step.congr kept heapMsg releasedSrc
      class_ read kind (released tables.descriptors) dec own decAdapt code.closed decAt installed closure
  have physical := p.physical (mid := mid) impl params request arg invoke
  have ran := panicFunction_runs_of_shape (erased := 0) (stack := stack) code.linked code.adapted
    code.closed code.found code.incCall code.appendCall code.decCall runInc runAppend runDec
  refine ⟨d, _, b3, am', arg, physical, ran, rel3, decCap.trans (appCap.trans incCap),
    ?_, rfl, observed, rfl, extends_, after⟩
  exact report_frame (decGlobals.trans (appGlobals.trans incGlobals))

theorem Input.linked
    {mod : Spec.Module} {guard : FirTalos.Concrete.CallGuard}
    {req : ConcreteExternalRequest} {op : ExternalOperation} {tgt : TargetOracle}
    {sm : Fir.Wasm.Module} {n : Wasm.Module} {T : Table} {idx start g world0 : Nat}
    {tables : ClosureTables} {a : Wasm.Store Host} {b : Wasm.Store Unit}
    (p : Input mod tables guard req a.host.runtime)
    (code : Installation sm n tables idx g)
    (rel : HostedStoreRel n T start g world0 tables.dispatch tables.descriptors
      (ReportImage n (hostedServices.observe tgt)) a b)
    (low : heapBase ≤ (reportDescriptor n).start)
    (high : (reportDescriptor n).finish ≤ start)
    (impl : a.host.externals = hostedServices.externals tgt)
    (params : op.signature.params = #[.erased, .tobject, .object])
    (request : concreteExternalRequest op .tobject req.args = req)
    (stack : List Wasm.Value) :
    ∃ (d : Word32) (a' : Wasm.Store Host) (b' : Wasm.Store Unit) (am' : AddrMap),
      p.defaultArg = .word32 d ∧
      externalStep op .tobject a
        [.i32 0, .i32 (UInt32.ofNat d.value), .i32 (UInt32.ofNat p.ptr.value)] =
        .Return [.i32 (UInt32.ofNat d.value)] a' ∧
      Wasm.TerminatesWith {} n idx b
        ([.i32 (UInt32.ofNat p.ptr.value), .i32 (UInt32.ofNat d.value), .i32 0] ++ stack)
        (fun final values => final = b' ∧ values = .i32 (UInt32.ofNat d.value) :: stack) ∧
      HostedStoreRel n T start g world0 tables.dispatch tables.descriptors
        (ReportImage n (hostedServices.observe tgt)) a' b' ∧
      ReportFrame a a' b b' ∧
      a'.host.runtime.trace = a.host.runtime.trace.push p.event ∧
      hostedServices.observe tgt p.event = some (.report p.message) ∧
      a'.host.runtime.world = a.host.runtime.world ∧
      p.am.Extends am' ∧ MemRel (Hosting.lists guard) tables p.nextHeap a'.host.runtime.heap am' := by
  have fits := rel.startLe.trans (Nat.le_of_lt rel.store.lists.fits)
  obtain ⟨d, a', b', am', arg, physical, ran, rel', _, rest⟩ :=
    p.linked_step code rel low high (ReportStep.image low high fits) impl params request stack
  exact ⟨d, a', b', am', arg, physical, ran, rel', rest⟩

end FirTalos.Binary.PanicCoreService
