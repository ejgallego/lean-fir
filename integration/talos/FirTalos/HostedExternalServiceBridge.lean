module

public import FirTalos.HostedGeneralExternalCall
public import Fir.Wasm.Concrete.SpecHeapRC
public import Fir.Wasm.Concrete.Released

/-!
# Canonical hosted services

The same implementation handles both allocation modes. It replays an
ordinary external observation on the pre-call heap and world and carries
the original exhaustion evidence through the trap. A panic reporter
retains the default result, releases the message, and observes the
original string. The checker excludes a reached panic reporter at Tier 1.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

/-! ## Canonical Module- & Artifact-Independent `hostedServices : HostServices` -/

/-- Canonical, module- and artifact-independent `HostServices` working for
both bump (`reuse = .frontier`) and free-list reuse (`reuse = .lists _`) hosts:
- Routes `req.isPanicCore = true` to retain-default + list-updating string release
  (`releaseOnce (mid, mid.released) ptr true #[]`, putting the freed string block
  onto `mem.released` just like `decrementReuse`, while staying descriptor-independent
  on every `.string` payload) and recovers the UTF-8 report from `e.heapBefore`.
- Routes `req.isPanicCore = false` to `ExternalOracleReply tgt req runtime`
  with collision-free error encoding:
  - `.refuse reason` → `.source (.externalFailure req.name reason)`
  - `.panic message` → `.source (.malformed message)`
  - `.exhausted witness` → `.hostExhausted witness`
- Re-queries `tgt` on `e.heapBefore` and `e.worldBefore` in `observe` for
  ordinary calls, recovering exact optional observations even across same-address
  heap mutations and unchanged worlds. -/
def hostedServices : HostServices where
  externals tgt := {
    call := fun req runtime =>
      if req.isPanicCore then
        match req.args.toList with
        | [.word32 _, .word32 defaultWord, .word32 ptr] => do
            let mid ← incrementReference runtime.heap defaultWord 1 true
            let (finalMem, blocks) ← releaseOnce (mid, mid.released) ptr true #[]
            return {
              value := .word32 defaultWord
              heap := { finalMem with released := blocks }
              world := runtime.world }
        | _ => .error (.source (.malformed "invalid panicCore arguments"))
      else
        match ExternalOracleReply tgt req runtime with
        | .ok value heap world _ => .ok { value := value.toLaneValue, heap, world }
        | .refuse reason => .error (.source (.externalFailure req.name reason))
        | .panic message => .error (.source (.malformed message))
        | .exhausted witness => .error (.hostExhausted witness) }
  observe tgt e :=
    if e.isPanicCore then
      match e.args.toList with
      | [.word32 _, _, .word32 ptr] =>
          match readStringPayload e.heapBefore ptr with
          | .ok bytes => (String.fromUTF8? (ByteArray.mk bytes.toArray)).map Observed.report
          | .error _ => none
      | _ => none
    else
      match tgt e.name (e.args.map ConcreteValue.ofLaneValue) e.heapBefore e.worldBefore with
      | .ok _ _ _ obs => obs
      | _ => none
  trap _ _ store :=
    match store.host.failure? with
    | some (.runtime (.source (.runtime (.externalFailure name reason)))) =>
        .definedFail store.host.runtime.trace store.host.runtime.world (.externalRefusal name reason)
    | some (.runtime (.source (.runtime (.malformed message)))) =>
        .definedFail store.host.runtime.trace store.host.runtime.world (.panic message)
    | _ => .goesWrong store.host.runtime.trace
  failed _ _ store _ _ _ h := by
    split at h <;> cases h

/-! ## Unconditional Trap Laws (`OrdinaryTraps` & `TrapPreservesTrace`) -/

/-- `hostedServices.trap tgt` never classifies a non-exhaustion trap as `.exhausted`. -/
theorem hostedServices_ordinaryTraps (tgt : TargetOracle) :
    OrdinaryTraps (hostedServices.trap tgt) := by
  intro n store tr w ev hEq
  simp only [hostedServices] at hEq
  split at hEq <;> cases hEq

/-- `hostedServices.trap tgt` always preserves the already-recorded external event trace. -/
theorem hostedServices_trapPreservesTrace (tgt : TargetOracle) :
    TrapPreservesTrace (hostedServices.trap tgt) := by
  intro n store b hEq
  simp only [hostedServices] at hEq
  split at hEq <;>
    (subst b; simp [Behavior.finiteTrace?])

/-! ## Unconditional `OrdinaryExternalServiceLaw` -/

/-- `hostedServices` unconditionally satisfies `OrdinaryExternalServiceLaw` for
every module `mod` and every `TargetOracle` `tgt` (covering `.ok`, `.refuse`,
`.panic`, and collision-free `.exhausted`). -/
theorem hostedServices_ordinaryExternalServiceLaw (mod : Spec.Module) (tgt : TargetOracle) :
    OrdinaryExternalServiceLaw hostedServices mod tgt where
  ok := by
    intro decl attr req runtime value heap world obs _ _ _ hNotPanic hReply
    simp [hostedServices, ExternalOracleReply, ConcreteExternalRequest.event, hNotPanic, hReply]
  refuse := by
    intro decl attr req runtime reason _ _ _ hNotPanic hReply
    refine ⟨.source (.externalFailure req.name reason), ?_, ?_⟩
    · simp [hostedServices, ExternalOracleReply, hNotPanic, hReply]
    · intro stepIdx store hRt hFail
      simp [classifyHeapTrap, hostedServices, ConcreteError.toTrap, hFail, hRt]
  panic := by
    intro decl attr req runtime message _ _ _ hNotPanic hReply
    refine ⟨.source (.malformed message), ?_, ?_⟩
    · simp [hostedServices, ExternalOracleReply, hNotPanic, hReply]
    · intro stepIdx store hRt hFail
      simp [classifyHeapTrap, hostedServices, ConcreteError.toTrap, hFail, hRt]
  exhausted := by
    intro decl attr req runtime witness _ _ _ hNotPanic hReply
    refine ⟨.hostExhausted witness, ?_, ?_⟩
    · simp [hostedServices, ExternalOracleReply, hNotPanic, hReply]
    · intro stepIdx store hRt hFail
      rw [classify_host_exhaustion (viewEvents id) (hostedServices.trap tgt) stepIdx
        store witness hFail, hRt]
      rfl

/-! ## Unconditional `PanicCoreReporterLaw` (Polymorphic `{reuse : FirTalos.Concrete.Hosting}`, List-Updating Release) -/

private theorem fromUTF8?_stringUtf8Bytes (s : String) :
    String.fromUTF8? (ByteArray.mk (stringUtf8Bytes s).toArray) = some s := by
  have hBytes : ByteArray.mk (stringUtf8Bytes s).toArray = s.toByteArray := by
    cases s with
    | ofByteArray ba h =>
        cases ba with
        | mk data => rfl
  rw [hBytes]
  cases s with
  | ofByteArray ba h =>
      simp [String.fromUTF8?, h]

private theorem specObjectRel_of_retains {am : AddrMap} {sourceHeap retainedHeap : Spec.Heap .bits32}
    {c : ConcreteValue} {v : Spec.Value .bits32}
    (hRel : SpecValueRel am c v) (hRet : Spec.retains sourceHeap v = .ok retainedHeap) :
    ∃ w : Word32, c = .word32 w ∧ SpecObjectRel am w v := by
  cases hRel with
  | erased => exact ⟨Word32.zero, rfl, .erased⟩
  | tagged p b => exact ⟨Word32.encodeImmediate p b, rfl, .tagged p b⟩
  | heap l a hMap hClass => exact ⟨a, rfl, .heap l a hMap hClass⟩
  | _ => simp [Spec.retains, Spec.ensure, Bind.bind, Except.bind] at hRet

private theorem release_not_scalar {h h' : Spec.Heap .bits32} {v : Spec.Value .bits32}
    (hRel : Spec.release h v = .ok h') : ∀ s, v ≠ .scalar s := by
  intro s hEq; subst hEq
  simp [Spec.release, Spec.releaseAt] at hRel

private theorem specObjectRel_of_word32 {am : AddrMap} {w : Word32} {v : Spec.Value .bits32}
    (hRel : SpecValueRel am (.word32 w) v) (hNotScalar : ∀ s, v ≠ .scalar s) :
    SpecObjectRel am w v := by
  cases hRel with
  | erased => exact .erased
  | tagged p b => exact .tagged p b
  | heap l _ hMap hClass => exact .heap l w hMap hClass
  | _ => exact False.elim (hNotScalar _ rfl)

private theorem readStringPayload_header_kind {mem : MemoryState} {ptr : Word32}
    {bytes : List UInt8} (hRead : readStringPayload mem ptr = .ok bytes) :
    ptr.classify = .heap ∧ ∃ hdr, mem.readLiveHeader ptr = .ok hdr ∧ hdr.kind = .string := by
  unfold readStringPayload at hRead
  by_cases hCls : ptr.classify = .heap
  · simp only [hCls, ↓reduceIte, Bind.bind, Except.bind] at hRead
    cases hHdr : mem.readLiveHeader ptr with
    | error e => simp [liftMemory, hHdr] at hRead
    | ok hdr =>
        simp only [liftMemory, hHdr] at hRead
        cases hKind : hdr.kind with
        | string => exact ⟨hCls, hdr, rfl, hKind⟩
        | _ =>
            rw [hKind] at hRead
            have hF : (hdr.kind == .string) = false := by rw [hKind]; decide
            rw [← hKind, hF] at hRead
            simp at hRead
  · simp [hCls, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRead

private theorem objectRel_string_of_header_kind {tables : ClosureTables} {mem : MemoryState}
    {am : AddrMap} {addr : Word32} {hdr : Header} {cell : Spec.HeapCell .bits32}
    (hHdr : mem.readLiveHeader addr = .ok hdr) (hKind : hdr.kind = .string)
    (hObj : ObjectRel tables mem am addr hdr cell) :
    ∃ s, cell.object = .string s := by
  cases hC : cell.object with
  | string s => exact ⟨s, rfl⟩
  | ctor c =>
      simp only [ObjectRel, hC] at hObj
      obtain ⟨hdr', hRead', hK', _⟩ := hObj.header
      have hEq : hdr' = hdr := Except.ok.inj (hRead'.symm.trans hHdr)
      subst hEq; rw [hKind] at hK'; cases hK'
  | closure f arity xs =>
      simp only [ObjectRel, hC] at hObj
      rw [hKind] at hObj; cases hObj.1
  | boxed s =>
      simp only [ObjectRel, hC] at hObj
      rw [hKind] at hObj; cases hObj.1
  | natural n =>
      simp only [ObjectRel, hC] at hObj
      rw [hKind] at hObj; cases hObj.1
  | integer i =>
      simp only [ObjectRel, hC] at hObj
      rw [hKind] at hObj; cases hObj.1
  | byteArray b =>
      simp only [ObjectRel, hC] at hObj
      rw [hKind] at hObj; cases hObj.1
  | array xs =>
      simp only [ObjectRel, hC] at hObj
      rw [hKind] at hObj; cases hObj.1
  | «opaque» _ =>
      simp [ObjectRel, hC] at hObj

private theorem retains_preserves_object_and_live {h h' : Spec.Heap .bits32}
    {v : Spec.Value .bits32} {loc : Spec.Location} {c : Spec.HeapCell .bits32}
    (hRet : Spec.retains h v = .ok h')
    (hAt : h'[loc]? = some c) (hLive : c.live = true) :
    ∃ c0, h[loc]? = some c0 ∧ c0.live = true ∧ c0.object = c.object := by
  unfold Spec.retains at hRet
  simp only [Spec.ensure, gt_iff_lt, Nat.zero_lt_one, decide_true, ↓reduceIte,
    Bind.bind, Except.bind] at hRet
  cases v with
  | scalar _ => cases hRet
  | erased =>
      simp only [pure, Except.pure, Except.ok.injEq] at hRet
      subst h'; exact ⟨c, hAt, hLive, rfl⟩
  | object ref =>
      cases ref with
      | tagged _ _ =>
          simp only [pure, Except.pure, Except.ok.injEq] at hRet
          subst h'; exact ⟨c, hAt, hLive, rfl⟩
      | heap l =>
          dsimp only at hRet
          cases hL : Spec.live h l with
          | error e => rw [hL] at hRet; cases hRet
          | ok cellL =>
              rw [hL] at hRet
              simp only [pure, Except.pure, Except.ok.injEq] at hRet
              subst h'
              obtain ⟨hAtL, hLiveL⟩ := spec_live_iff.mp hL
              by_cases hEq : l = loc
              · subst hEq
                have hLt : l < h.size := (Array.getElem?_eq_some_iff.mp hAtL).1
                simp only [Array.getElem?_setIfInBounds, hLt, ↓reduceIte] at hAt
                have hCEq : cellL.retain 1 = c := Option.some.inj hAt
                subst hCEq
                refine ⟨cellL, hAtL, hLiveL, ?_⟩
                unfold Spec.HeapCell.retain
                split
                · rfl
                · split <;> rfl
              · rw [Array.getElem?_setIfInBounds_ne hEq] at hAt
                exact ⟨c, hAt, hLive, rfl⟩

private theorem release_heap_live {h h' : Spec.Heap .bits32} {loc : Spec.Location}
    (hRel : Spec.release h (.object (.heap loc)) = .ok h') :
    ∃ cell, h[loc]? = some cell ∧ cell.live = true := by
  unfold Spec.release at hRel
  cases hSz : h.size with
  | zero =>
      rw [hSz] at hRel
      simp [Spec.releaseAt] at hRel
  | succ k =>
      rw [hSz] at hRel
      simp only [Spec.releaseAt, Bind.bind, Except.bind] at hRel
      cases hL : Spec.live h loc with
      | error _ => rw [hL] at hRel; cases hRel
      | ok cell => exact ⟨cell, spec_live_iff.mp hL⟩

private theorem decrementReferenceOnceFuel_string_eq (fuel : Nat) (mem : MemoryState) (ptr : Word32)
    (check : Bool) (d1 d2 : ClosureDescriptorTable)
    (hCls : ptr.classify = .heap)
    (hdr : Header) (hRead : mem.readLiveHeader ptr = .ok hdr) (hKind : hdr.kind = .string) :
    decrementReferenceOnceFuel (fuel + 1) mem ptr check d1 =
      decrementReferenceOnceFuel (fuel + 1) mem ptr check d2 := by
  simp only [decrementReferenceOnceFuel, hCls, liftMemory, hRead, Bind.bind, Except.bind]
  by_cases hProm : hdr.isPromotedTag = true
  · simp [hProm]
  · simp only [hProm, Bool.false_eq_true, ↓reduceIte]
    by_cases hPF : (hdr.persistent || hdr.isFrozen) = true
    · simp [hPF]
    · simp only [hPF, Bool.false_eq_true, ↓reduceIte]
      by_cases hZero : (hdr.refCount == 0) = true
      · simp [hZero]
      · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
        by_cases hGt : 1 < hdr.refCount.toNat
        · simp [hGt]
        · simp [hGt, readOwnedReferences, hKind]

/-- Releasing a live `.string` heap object via `releaseOnce` (updating `released`
just like `decrementReuse`) is completely independent of the closure descriptor
table `descriptors`, because `readOwnedReferences` returns `.ok []` without
consulting `descriptors`. -/
private theorem releaseOnce_string_eq (mem : MemoryState) (bs : ReleasedBlockIndex) (ptr : Word32)
    (check : Bool) (d1 d2 : ClosureDescriptorTable)
    (hCls : ptr.classify = .heap)
    (hdr : Header) (hRead : mem.readLiveHeader ptr = .ok hdr) (hKind : hdr.kind = .string) :
    releaseOnce (mem, bs) ptr check d1 = releaseOnce (mem, bs) ptr check d2 := by
  unfold releaseOnce
  simp only [releaseFuel, hCls, hRead]
  split
  · exact congrArg (Except.map (·, bs))
      (decrementReferenceOnceFuel_string_eq _ mem ptr check d1 d2 hCls hdr hRead hKind)
  · simp [readOwnedReferences, hKind, Bind.bind, Except.bind, List.foldlM]

/-- `hostedServices` unconditionally satisfies `PanicCoreReporterLaw` for every
module `mod`, every `ClosureTables` `tables`, every `TargetOracle` `tgt`, and
both `reuse = .frontier` (bump) and `reuse = .lists _` (free-list reuse). -/
theorem hostedServices_panicCoreReporterLaw (mod : Spec.Module) (tables : ClosureTables)
    (tgt : TargetOracle) (reuse : FirTalos.Concrete.Hosting) :
    PanicCoreReporterLaw hostedServices mod tables tgt reuse where
  reportCall := by
    intro decl attr req runtime am sourceHeap retainedHeap nextHeap v msg defaultArg ptr message
      _ _ _ hIsPanic hArgs hRead hHeap hRelV hRelMsg hRet hRel
    obtain ⟨hPtrHeap, hdr0, hHdr0, hKind0⟩ := readStringPayload_header_kind hRead
    obtain ⟨defaultWord, rfl, hObjV⟩ := specObjectRel_of_retains hRelV hRet
    have hObjMsg : SpecObjectRel am ptr msg :=
      specObjectRel_of_word32 hRelMsg (release_not_scalar hRel)
    have hMsgLoc : ∃ loc, msg = .object (.heap loc) ∧ am loc = some ptr := by
      cases hObjMsg with
      | erased => simp [Word32.classify, Word32.zero] at hPtrHeap
      | tagged p b =>
          have hImm : (Word32.encodeImmediate p b).classify = .immediate :=
            Word32.classify_encodeImmediate p b
          rw [hImm] at hPtrHeap; cases hPtrHeap
      | heap loc _ hMap _ => exact ⟨loc, rfl, hMap⟩
    obtain ⟨loc, hMsgEq, hAmLoc⟩ := hMsgLoc
    obtain ⟨cellRet, hAtRet, hLiveRet⟩ := release_heap_live (hMsgEq ▸ hRel)
    obtain ⟨cellSrc, hAtSrc, hLiveSrc, hObjEq⟩ := retains_preserves_object_and_live hRet hAtRet hLiveRet
    obtain ⟨addr0, hMap0, _, hdrSrc, hReadSrc, _, _, hObjRelSrc⟩ :=
      hHeap.heap.live loc cellSrc hAtSrc hLiveSrc
    have hAddr0Eq : addr0 = ptr := Option.some.inj (hMap0.symm.trans hAmLoc)
    subst addr0
    have hHdrSrcEq : hdrSrc = hdr0 := Except.ok.inj (hReadSrc.symm.trans hHdr0)
    subst hdrSrc
    obtain ⟨s, hCellSrcStr⟩ := objectRel_string_of_header_kind hHdr0 hKind0 hObjRelSrc
    have hCellRetStr : cellRet.object = .string s := hObjEq.symm.trans hCellSrcStr
    cases reuse with
    | frontier =>
        obtain ⟨mid, hInc, hCurMid, hHeapMid⟩ := hHeap.inc_value hObjV hRet
        obtain ⟨finalMem, hDec, hCurFin, hHeapFin⟩ := hHeapMid.dec hObjMsg hRel
        obtain ⟨addr1, hMap1, _, hdrMid, hReadMid, _, _, hObjRelMid⟩ :=
          hHeapMid.live loc cellRet hAtRet hLiveRet
        have hAddr1Eq : addr1 = ptr := Option.some.inj (hMap1.symm.trans hAmLoc)
        subst addr1
        have hKindMid : hdrMid.kind = .string := by
          simp only [ObjectRel, hCellRetStr] at hObjRelMid
          exact hObjRelMid.1
        have hState := releaseOnce_state (mid, mid.released) ptr true tables.descriptors
        rw [hDec] at hState
        cases hRO : releaseOnce (mid, mid.released) ptr true tables.descriptors with
        | error e => rw [hRO] at hState; cases hState
        | ok pair =>
            rcases pair with ⟨fin', blocks⟩
            rw [hRO] at hState
            have hFinEq : fin' = finalMem := Except.ok.inj hState
            subst fin'
            have hROEmpty : releaseOnce (mid, mid.released) ptr true #[] = .ok (finalMem, blocks) := by
              rw [releaseOnce_string_eq mid mid.released ptr true #[] tables.descriptors
                hPtrHeap hdrMid hReadMid hKindMid]
              exact hRO
            constructor
            · refine ⟨{ finalMem with released := blocks }, am, ?_, AddrMap.Extends.refl _,
                hHeapFin.withReleased blocks, .inl (by dsimp only; omega)⟩
              simp [hostedServices, hIsPanic, hArgs, ConcreteValue.toLaneValue, hInc, hROEmpty,
                Bind.bind, Except.bind, pure, Except.pure]
            · simp [hostedServices, ConcreteExternalRequest.event, hIsPanic, hArgs, hRead,
                fromUTF8?_stringUtf8Bytes]
    | lists _ =>
        obtain ⟨mid, hInc, hCurMid, hHeapMid, hBlocksMid⟩ :=
          hHeap.1.inc_value_with (I := fun h s => Free runtime.heap.released h s am)
            Free.stable hHeap.2 hObjV hRet
        have hMidRel : mid.released = runtime.heap.released :=
          Keeps.incrementReference mid hInc
        obtain ⟨finalMem, blocks, hRO, hCurFin, hHeapFin, ⟨hHeadersFin, hNumbersFin⟩, hBlocksFin⟩ :=
          hHeapMid.dec_blocks (CountStable.and (CanonicalFrom.stable (low := 0)) Numbers.stable)
            ⟨hBlocksMid.headers, hBlocksMid.numbers⟩
            (hMidRel ▸ hBlocksMid.blocks) hObjMsg hRel
        obtain ⟨addr1, hMap1, _, hdrMid, hReadMid, _, _, hObjRelMid⟩ :=
          hHeapMid.live loc cellRet hAtRet hLiveRet
        have hAddr1Eq : addr1 = ptr := Option.some.inj (hMap1.symm.trans hAmLoc)
        subst addr1
        have hKindMid : hdrMid.kind = .string := by
          simp only [ObjectRel, hCellRetStr] at hObjRelMid
          exact hObjRelMid.1
        have hROEmpty : releaseOnce (mid, mid.released) ptr true #[] = .ok (finalMem, blocks) := by
          rw [releaseOnce_string_eq mid mid.released ptr true #[] tables.descriptors
            hPtrHeap hdrMid hReadMid hKindMid]
          exact hRO
        constructor
        · refine ⟨{ finalMem with released := blocks }, am, ?_, AddrMap.Extends.refl _,
            ⟨hHeapFin.withReleased blocks, ⟨hBlocksFin.withReleased blocks, hHeadersFin.withReleased blocks, hNumbersFin⟩⟩,
            .inl (by dsimp only; omega)⟩
          simp [hostedServices, hIsPanic, hArgs, ConcreteValue.toLaneValue, hInc, hROEmpty,
            Bind.bind, Except.bind, pure, Except.pure]
        · simp [hostedServices, ConcreteExternalRequest.event, hIsPanic, hArgs, hRead,
            fromUTF8?_stringUtf8Bytes]

/-! ## External calls in a compiled artifact -/

/-- Recover the external imports and initial service from compilation
and initialization. Entry ownership and live fields concern the source. -/
theorem hostedServices_externalCallContext {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (compiled : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {entryFn : Wasm.Function}
    (args : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (oracleRel : OracleRel mod (MemRel reuse tables) oracle tgt)
    (frugalOfGuard : budgetGuard → Frugal mod (MemRel reuse tables) oracle tgt) :
    HostedExternalCallContext mod entry compiled.artifact tables hosts hostedServices oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0
      (entryFrame (initializeInstance compiled.artifact init (hostedServices.externals tgt))
        entryFn init) reuse where
  externalImports := ExternalImportMap.of_compiled compiled
  initialExternals := initializeInstance_externals compiled.artifact init (hostedServices.externals tgt)
  entryArgs := args
  initialOwned := owned
  oracleRel := oracleRel.paid
  frugalOfGuard := fun g => (frugalOfGuard g).paid
  ordinaryService := hostedServices_ordinaryExternalServiceLaw mod tgt
  panicService := hostedServices_panicCoreReporterLaw mod _ tgt _

/-- Concrete consumer theorem discharging `OpenStepObligations.externalCall` on
`hostedServices` for any compiled hosted artifact and any `reuse : FirTalos.Concrete.Hosting`. -/
theorem hostedServices_externalCall_obligation {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (compiled : CompiledArtifact FirTalos.hostedBackend mod.program entries entry)
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {entryFn : Wasm.Function}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse compiled.artifact.symbolic = .ok hosts)
    (customFrameMono :
      ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (args : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (oracleRel : OracleRel mod (MemRel reuse tables) oracle tgt)
    (frugalOfGuard : budgetGuard → Frugal mod (MemRel reuse tables) oracle tgt) :
    ∀ (st : SimStateRel mod entry compiled.artifact tables hosts hostedServices oracle tgt
        caches closureCands CustomFrame budgetGuard input init am0
        (entryFrame (initializeInstance compiled.artifact init (hostedServices.externals tgt))
          entryFn init) reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (attr : ExternAttrData),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl → calleeDecl.value = .extern attr →
      Nonempty (GeneralStepOutcome st) :=
  externalCall_obligation accepted admissible resolved customFrameMono
    (hostedServices_externalCallContext compiled args owned oracleRel frugalOfGuard)

end FirTalos.HostedSteps
