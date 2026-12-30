import FirTalos.HostedExternalServiceBridge
import FirTalos.Binary.HostedView
import FirTalos.Binary.LinkerStringPosRaw

set_option autoImplicit false

namespace FirTalos.Binary.PanicReportMessage

open Lean Fir.LeanIR Fir.LeanIR.Spec Fir.Compiler Fir.Compiler.Primitives Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Linking
open FirTalos.Binary.LinkerStringPosRaw

open private specObjectRel_of_retains release_not_scalar specObjectRel_of_word32
  readStringPayload_header_kind objectRel_string_of_header_kind
  retains_preserves_object_and_live release_heap_live
  from FirTalos.HostedExternalServiceBridge

/-- The `incrementReference` step in the concrete `.lists` panic reporter
retains the reported string at its original source location. The final clause
also packages the binary string precondition for every StoreView of the
intermediate state. No separation premise is needed: the default result and
the message may alias. -/
theorem hostedServices_panicReport_lists_increment_message
    {mod : Spec.Module} {tables : ClosureTables} {_tgt : TargetOracle}
    {guard : FirTalos.Concrete.CallGuard} {decl : Spec.Decl} {attr : ExternAttrData}
    {req : ConcreteExternalRequest} {runtime : ConcreteRuntimeState} {am : AddrMap}
    {sourceHeap retainedHeap nextHeap : Spec.Heap .bits32}
    {v msg : Spec.Value .bits32} {defaultArg : ConcreteValue} {ptr : Word32}
    {message : String}
    (_found : mod.program.findDecl? req.name = some decl)
    (_external : decl.value = .extern attr)
    (_panic : Spec.isPanicCore req.name attr = true)
    (_requestPanic : req.isPanicCore = true)
    (args : req.args = #[.word32 Word32.zero, defaultArg.toLaneValue, .word32 ptr])
    (read : readStringPayload runtime.heap ptr = .ok (stringUtf8Bytes message))
    (heap : MemRel (Hosting.lists guard) tables sourceHeap runtime.heap am)
    (defaultRel : SpecValueRel am defaultArg v)
    (messageRel : SpecValueRel am (.word32 ptr) msg)
    (retain : Spec.retains sourceHeap v = .ok retainedHeap)
    (release : Spec.release retainedHeap msg = .ok nextHeap) :
    ∃ (defaultWord : Word32) (mid : MemoryState) (loc : Spec.Location)
      (cell : Spec.HeapCell .bits32),
      defaultArg = .word32 defaultWord ∧
      SpecObjectRel am defaultWord v ∧
      incrementReference runtime.heap defaultWord 1 true = .ok mid ∧
      mid.heapCursor = runtime.heap.heapCursor ∧
      mid.released = runtime.heap.released ∧
      MemRel (Hosting.lists guard) tables retainedHeap mid am ∧
      msg = .object (.heap loc) ∧ am loc = some ptr ∧
      retainedHeap[loc]? = some cell ∧ cell.live = true ∧
      cell.object = .string message ∧
      ∀ {start g : Nat} {a : Wasm.Store Host} {b : Wasm.Store Unit},
        a.host.runtime.heap = mid → StoreView start g a b → heapBase ≤ start →
        StringAt b.mem ptr message ∧ start ≤ ptr.value := by
  obtain ⟨ptrHeap, hdr0, readHdr0, kind0⟩ := readStringPayload_header_kind read
  obtain ⟨defaultWord, defaultWordEq, defaultObj⟩ := specObjectRel_of_retains defaultRel retain
  have messageObj : SpecObjectRel am ptr msg :=
    specObjectRel_of_word32 messageRel (release_not_scalar release)
  have msgLoc : ∃ loc, msg = .object (.heap loc) ∧ am loc = some ptr := by
    cases messageObj with
    | erased => simp [Word32.classify, Word32.zero] at ptrHeap
    | tagged payload fit =>
      have immediate : (Word32.encodeImmediate payload fit).classify = .immediate :=
        Word32.classify_encodeImmediate payload fit
      rw [immediate] at ptrHeap
      cases ptrHeap
    | heap loc _ mapped _ => exact ⟨loc, rfl, mapped⟩
  obtain ⟨loc, msgEq, mapped⟩ := msgLoc
  obtain ⟨cellRet, cellRetAt, cellRetLive⟩ := release_heap_live (msgEq ▸ release)
  obtain ⟨cellSrc, cellSrcAt, cellSrcLive, objectKept⟩ :=
    retains_preserves_object_and_live retain cellRetAt cellRetLive
  obtain ⟨addr0, map0, _, hdrSrc, readHdrSrc, _, _, objectRelSrc⟩ :=
    heap.heap.live loc cellSrc cellSrcAt cellSrcLive
  have addr0Eq : addr0 = ptr := Option.some.inj (map0.symm.trans mapped)
  subst addr0
  have hdrSrcEq : hdrSrc = hdr0 := Except.ok.inj (readHdrSrc.symm.trans readHdr0)
  subst hdrSrc
  obtain ⟨sourceString, sourceStringCell⟩ :=
    objectRel_string_of_header_kind readHdr0 kind0 objectRelSrc
  have messageValue : SpecValueRel am (.word32 ptr) (.object (.heap loc)) :=
    .heap loc ptr mapped ptrHeap
  have sourceLive : Spec.live sourceHeap loc = .ok cellSrc :=
    spec_live_iff.mpr ⟨cellSrcAt, cellSrcLive⟩
  have sourceRead : readStringPayload runtime.heap ptr = .ok (stringUtf8Bytes sourceString) :=
    heap.heap.read_string messageValue sourceLive sourceStringCell
  have bytesEq : stringUtf8Bytes sourceString = stringUtf8Bytes message :=
    Except.ok.inj (sourceRead.symm.trans read)
  have sourceStringEq : sourceString = message :=
    Fir.Compiler.Primitives.stringUtf8Bytes_eq_iff.mp bytesEq
  have cellRetString : cellRet.object = .string message := by
    calc
      cellRet.object = cellSrc.object := objectKept.symm
      _ = .string sourceString := sourceStringCell
      _ = .string message := congrArg HeapObject.string sourceStringEq
  obtain ⟨mid, increment, cursor, heapMid, freeMid⟩ :=
    heap.heap.inc_value_with
      (I := fun h s => Free runtime.heap.released h s am)
      Free.stable heap.2 defaultObj retain
  have releasedEq : mid.released = runtime.heap.released :=
    Keeps.incrementReference mid increment
  have freeMidActual : Free mid.released retainedHeap mid am := by
    rw [releasedEq]
    exact freeMid
  have memMid : MemRel (Hosting.lists guard) tables retainedHeap mid am := by
    change MemRel true tables retainedHeap mid am
    exact ⟨heapMid, freeMidActual⟩
  refine ⟨defaultWord, mid, loc, cellRet, defaultWordEq, defaultObj, increment,
    cursor, releasedEq, memMid, msgEq, mapped, cellRetAt, cellRetLive, cellRetString, ?_⟩
  intro start g a b hostHeap view startBase
  obtain ⟨targetMem, residentMem, mirrors⟩ := view.memory
  have mirrorsMid : Mirrors start mid targetMem := by
    rw [← hostHeap]
    exact mirrors
  have strAt : StringAt b.mem ptr message :=
    stringAt_of_heapRel startBase residentMem mirrorsMid freeMidActual heapMid
      cellRetAt cellRetLive cellRetString mapped
  obtain ⟨hdrMid, readHdrMid, _, _, _⟩ :=
    heapMid.at_live cellRetAt cellRetLive mapped
  exact ⟨strAt, mirrorsMid.above readHdrMid⟩

end FirTalos.Binary.PanicReportMessage
