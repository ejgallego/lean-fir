import FirTalos.Binary.PanicReportMessage

/-!
A successful source report determines the three operations of the installed
panic helper. The host law supplies the exact final heap and the observation.
The live string in the retained heap supplies the byte range for the middle
operation and makes the last operation independent of closure descriptors.
-/

set_option autoImplicit false

namespace FirTalos.Binary.PanicCoreService

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler.Primitives Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Linking
open FirTalos.Binary.LinkerStringPosRaw FirTalos.Binary.PanicReportMessage

open private readStringPayload_header_kind releaseOnce_string_eq
  from FirTalos.HostedExternalServiceBridge

/-- Inputs of the list-based reporter law, before the host makes the call. -/
structure Input (mod : Spec.Module) (tables : ClosureTables) (guard : FirTalos.Concrete.CallGuard)
    (req : ConcreteExternalRequest) (rt : ConcreteRuntimeState) where
  decl : Spec.Decl
  attr : ExternAttrData
  am : AddrMap
  sourceHeap : Spec.Heap .bits32
  retainedHeap : Spec.Heap .bits32
  nextHeap : Spec.Heap .bits32
  value : Spec.Value .bits32
  msg : Spec.Value .bits32
  defaultArg : ConcreteValue
  ptr : Word32
  message : String
  found : mod.program.findDecl? req.name = some decl
  external : decl.value = .extern attr
  panic : Spec.isPanicCore req.name attr = true
  isPanic : req.isPanicCore = true
  args : req.args = #[.word32 Word32.zero, defaultArg.toLaneValue, .word32 ptr]
  read : readStringPayload rt.heap ptr = .ok (stringUtf8Bytes message)
  heap : MemRel (Hosting.lists guard) tables sourceHeap rt.heap am
  defaultRel : SpecValueRel am defaultArg value
  messageRel : SpecValueRel am (.word32 ptr) msg
  retain : Spec.retains sourceHeap value = .ok retainedHeap
  release : Spec.release retainedHeap msg = .ok nextHeap

variable {mod : Spec.Module} {tables : ClosureTables} {guard : FirTalos.Concrete.CallGuard}
  {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState}

/-- This is the actual event pushed by `ConcreteExternalImpl.invoke`. -/
def Input.event (p : Input mod tables guard req rt) : ConcreteExternalEvent :=
  req.event rt.heap rt.world p.defaultArg.toLaneValue rt.world

theorem Input.run (p : Input mod tables guard req rt) (tgt : TargetOracle) :
    ∃ (defaultWord : Word32) (mid finalMem : MemoryState) (blocks : ReleasedBlockIndex)
      (am' : AddrMap) (hdr : Header) (loc : Spec.Location),
      p.defaultArg = .word32 defaultWord ∧ SpecObjectRel p.am defaultWord p.value ∧
      incrementReference rt.heap defaultWord 1 true = .ok mid ∧
      MemRel (Hosting.lists guard) tables p.retainedHeap mid p.am ∧
      SpecObjectRel p.am p.ptr (.object (.heap loc)) ∧
      Spec.releaseAt p.retainedHeap.size p.retainedHeap (.object (.heap loc)) = .ok p.nextHeap ∧
      (∀ {start g : Nat} {a : Wasm.Store Host} {b : Wasm.Store Unit},
        a.host.runtime.heap = mid → StoreView start g a b → heapBase ≤ start →
        StringAt b.mem p.ptr p.message ∧ start ≤ p.ptr.value) ∧
      p.ptr.classify = .heap ∧ mid.readLiveHeader p.ptr = .ok hdr ∧ hdr.kind = .string ∧
      (∀ descriptors, releaseOnce (mid, mid.released) p.ptr true descriptors =
        .ok (finalMem, blocks)) ∧
      (hostedServices.externals tgt).invoke req rt =
        .ok ({rt with heap := {finalMem with released := blocks}, trace := rt.trace.push p.event},
          p.defaultArg.toLaneValue) ∧
      hostedServices.observe tgt p.event = some (.report p.message) ∧
      p.am.Extends am' ∧ MemRel (Hosting.lists guard) tables p.nextHeap
        {finalMem with released := blocks} am' := by
  obtain ⟨defaultWord, mid, loc, cell, arg, defRel, inc, _, _, kept, msgEq, mapped, at_, live, str, view⟩ :=
    hostedServices_panicReport_lists_increment_message (_tgt := tgt)
      p.found p.external p.panic p.isPanic p.args p.read p.heap p.defaultRel p.messageRel
      p.retain p.release
  obtain ⟨⟨mem, am', call, extends_, after, _⟩, observed⟩ :=
    (hostedServices_panicCoreReporterLaw mod tables tgt (.lists guard)).reportCall
      p.decl p.attr req rt p.am p.sourceHeap p.retainedHeap p.nextHeap p.value p.msg
      p.defaultArg p.ptr p.message p.found p.external p.panic p.isPanic p.args p.read
      p.heap p.defaultRel p.messageRel p.retain p.release
  obtain ⟨classify, _⟩ := readStringPayload_header_kind p.read
  obtain ⟨hdr, read, _, _, obj⟩ := kept.heap.at_live at_ live mapped
  have kind : hdr.kind = .string := by
    simp only [ObjectRel, str] at obj
    exact obj.1
  have invoke : (hostedServices.externals tgt).invoke req rt =
      .ok ({rt with heap := mem, trace := rt.trace.push p.event}, p.defaultArg.toLaneValue) := by
    unfold ConcreteExternalImpl.invoke
    rw [call]
    rfl
  simp [hostedServices, p.isPanic, p.args, arg, ConcreteValue.toLaneValue, inc,
    Bind.bind, Except.bind, pure, Except.pure] at call
  cases done : releaseOnce (mid, mid.released) p.ptr true #[] with
  | error err =>
      simp [done] at call
  | ok pair =>
      obtain ⟨finalMem, blocks⟩ := pair
      have same : {finalMem with released := blocks} = mem := by simpa [done] using call
      subst mem
      refine ⟨defaultWord, mid, finalMem, blocks, am', hdr, loc, arg, defRel, inc, kept,
        .heap loc p.ptr mapped classify, ?_, view, classify, read,
        kind, ?_, invoke, observed, extends_, after⟩
      · rw [← msgEq]
        exact p.release
      intro descriptors
      rw [releaseOnce_string_eq mid mid.released p.ptr true descriptors #[] classify hdr read kind]
      exact done

/-- The hosted import consumes its lanes in parameter order. It pushes the
same event as the call above even when the borrowed result aliases the message.
The three stores match the linked retain, append and release steps in order. -/
theorem Input.physical {a : Wasm.Store Host} {op : ExternalOperation}
    {tgt : TargetOracle} {defaultWord : Word32} {mid finalMem : MemoryState}
    {blocks : ReleasedBlockIndex} (p : Input mod tables guard req a.host.runtime)
    (impl : a.host.externals = hostedServices.externals tgt)
    (params : op.signature.params = #[.erased, .tobject, .object])
    (request : concreteExternalRequest op .tobject req.args = req)
    (arg : p.defaultArg = .word32 defaultWord)
    (invoke : (hostedServices.externals tgt).invoke req a.host.runtime =
      .ok ({a.host.runtime with
        heap := {finalMem with released := blocks}
        trace := a.host.runtime.trace.push p.event}, p.defaultArg.toLaneValue)) :
    let retained := replaceHeap a mid
    let reported := replaceRuntime retained
      {retained.host.runtime with trace := retained.host.runtime.trace.push p.event}
    externalStep op .tobject a
      [.i32 0, .i32 (UInt32.ofNat defaultWord.value), .i32 (UInt32.ofNat p.ptr.value)] =
      .Return [.i32 (UInt32.ofNat defaultWord.value)] (setHeap reported finalMem blocks) := by
  have decoded : decodePhysicalLanes 0 op.signature.params.toList
      [.i32 0, .i32 (UInt32.ofNat defaultWord.value), .i32 (UInt32.ofNat p.ptr.value)] =
      .ok req.args.toList := by
    rw [params, p.args, arg]
    change Except.ok [LaneValue.word32 Word32.zero,
      .word32 (Word32.ofUInt32 (UInt32.ofNat defaultWord.value)),
      .word32 (Word32.ofUInt32 (UInt32.ofNat p.ptr.value))] =
      Except.ok [LaneValue.word32 Word32.zero, .word32 defaultWord, .word32 p.ptr]
    rw [Word32.ofUInt32_ofNat_value, Word32.ofUInt32_ofNat_value]
  unfold externalStep
  simp only [decoded, Array.toArray_toList, request, impl, invoke, arg,
    ConcreteValue.toLaneValue, LaneValue.valueType, AbiKind.valueType, physicalOfLane,
    setHeap, replaceHeap, replaceRuntime, clearFailure,
    show (ValueType.i32 == ValueType.i32) = true from rfl, ↓reduceIte]

end FirTalos.Binary.PanicCoreService
