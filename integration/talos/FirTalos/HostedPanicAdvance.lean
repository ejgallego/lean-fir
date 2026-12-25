import FirTalos.HostedPanicCall
import FirTalos.HostedExternalAdvance

/-!
# A returning hosted panicCore call

The reporter operates on the borrowed default and the consumed message.
Its law concerns a particular request and runtime. A raw event carries
addresses, so the same event in two heaps need not denote the same string.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace


open scoped Fir.LeanIR.Spec.RC

/-- At this invocation the concrete service returns argument 1, reports
the pre-release string at argument 2 and implements the source heap effect.
The returned heap is constrained by the source retain and release below. -/
structure PanicCoreServiceLaw (services : HostServices) (oracle : TargetOracle)
    (request : ConcreteExternalRequest) (rt : ConcreteRuntimeState)
    (tables : ClosureTables) (am : AddrMap) (defaultArg : ConcreteValue)
    (message : String) (sourceHeap : Spec.Heap .bits32) : Prop where
  args : ∃ ptr, request.args = #[.word32 Word32.zero,defaultArg.toLaneValue,.word32 ptr] ∧
    readStringPayload rt.heap ptr = .ok (stringUtf8Bytes message)
  reply : ∃ mem am',
    (services.externals oracle).call request rt =
      .ok {value := defaultArg.toLaneValue,heap := mem,world := rt.world} ∧
    am.Extends am' ∧ HeapRel tables sourceHeap mem am' ∧ WithinCharge mem sourceHeap
  report : services.observe oracle (request.event rt.heap rt.world defaultArg.toLaneValue rt.world) =
    some (.report message)

variable {mod : Spec.Module} {tables : ClosureTables} {seed : AddrMap}
  {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function} {labels : LabelContext}
  {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
  {outer : Wasm.Program} {frames : List StructuredWasmFrame}
  {before start : StructuredWasmState Host} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome} {time n : Nat} {entry : Name}
  {sc : Spec.Scope .bits32} {tail : Spec.Code} {d : LCNF.LetDecl .impure}
  {args : Array Spec.Arg} {st : Spec.State .bits32}
  {sourceImport : Fir.Wasm.Import} {types : ExternalTypes} {kind : AbiKind}
  {input : SourceInput} {src : Spec.ExternalOracle .bits32} {oracle : TargetOracle}
  {services : HostServices} {spell : Name → String}

  {decl : Spec.Decl} {attr : ExternAttrData} {env : Spec.Env .bits32}
  {v msg : Spec.Value .bits32} {ty : ImpureType} {message : String}
  {first inst text : Spec.Param} {loc : Spec.Location} {cell : Spec.HeapCell .bits32}
  {retained h : Spec.Heap .bits32} {c : ConcreteValue}
  {xs : Array (Spec.ObservableValue .bits32)} {r : Spec.ObservableValue .bits32}

set_option maxHeartbeats 1200000 in
theorem CodeImage.advance_panicCore
    (current : CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels
      [] outer frames (fun tr => tr.filterMap (services.observe oracle)) Eq st before)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) n = .inr st)
    (ctrl : st.control = .code sc (.let d tail))
    (resultType : ImpureType.ofExpr? d.type = some ty)
    (call : d.value = .fap `panicCore args)
    (operands : args.mapM sc.arg = .ok #[.erased,v,msg])
    (s : ExternalCallSite mod tables seed source target fn labels outer frames
      Observed (fun tr => tr.filterMap (services.observe oracle)) Eq
      sc d tail `panicCore args st before start cache trap hosts.env spell time src)
    (callee : s.calleeDecl = decl) (external : decl.value = .extern attr)
    (regular : (mod.metaOf `panicCore).initClass = .regular)
    (bound : Spec.bindParams [] decl.params #[.erased,v,msg] = .ok env)
    (typed : ImpureType.ofExpr? decl.type = some ty)
    (loaded : decl.params.mapM (fun p => Spec.need (List.lookup p.fvarId env)) =
      .ok #[.erased,v,msg])
    (params : decl.params = #[first,inst,text])
    (borrowed : inst.borrow = true) (owned : text.borrow = false)
    (location : msg.loc? = some loc)
    (live : Spec.live st.rt.heap loc = .ok cell)
    (str : cell.object = .string message)
    (retain : Spec.retains st.rt.heap v = .ok retained)
    (release : Spec.release retained msg = .ok h)
    (checked : Spec.checkedValue v ty = .ok v)
    (growth : st.rt.heap.size ≤ h.size)
    (inputs : #[.erased,v,msg].mapM (Spec.observe st.rt.heap) = .ok xs)
    (last : xs.back? = some (.string message))
    (output : Spec.observe h v = .ok r)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[s.callIndex]? = some sourceImport)
    (key : sourceImport.key = .external `panicCore)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[kind])
    (arity : (importDecl sourceImport).params.length = decl.params.size)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList
      (s.concreteArgs.map fun c => physicalOfLane c.toLaneValue) =
        .ok (s.concreteArgs.map ConcreteValue.toLaneValue))
    (defaultArg : SpecValueRel s.am c v)
    (lane : (c.toLaneValue.valueType == kind.valueType) = true)
    (configured : before.store.host.externals = services.externals oracle)
    (service : PanicCoreServiceLaw services oracle
      (concreteExternalRequest (externalOperationOfImport `panicCore types sourceImport)
        kind (s.concreteArgs.map ConcreteValue.toLaneValue).toArray)
      before.store.host.runtime tables s.am c message h) :
    let next : Spec.Runtime .bits32 :=
      ⟨h,st.rt.globals,st.rt.world,st.rt.trace.push ⟨`panicCore,xs,r,st.rt.world,none⟩⟩
    let out : Spec.State .bits32 := ⟨.code (Spec.boundScope sc d.fvarId v) tail,st.frames,next⟩
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) src
      (Spec.start mod entry input.args input.rt) (n + 3) = .inr out ∧
    ∃ after,
      atTime (returnMachine cache trap target.wasmModule hosts.env)
        start (time + decl.params.size + 2) = .inr after ∧
      after.store.host.externals = services.externals oracle ∧
      CodeImage mod tables seed (entryContext mod fn #[] none) source fn labels [] outer frames
        (fun tr => tr.filterMap (services.observe oracle)) Eq out after := by
  have located : mod.program.findDecl? `panicCore = some decl :=
    s.declarationFound.trans (congrArg some callee)
  have suspended := source_fap_suspends (policy := Spec.stickyRcPolicy .bits32)
    (oracle := src) (m := mod) ctrl resultType call operands
  have returned := step_panicCore_call_report mod (Spec.stickyRcPolicy .bits32) src
    `panicCore #[.erased,v,msg] (.bind sc d.fvarId ty tail :: st.frames) st.rt
    decl attr env ty #[.erased,v,msg] v msg h first inst text loc cell retained xs r
    located rfl external regular rfl bound typed loaded rfl params borrowed owned
    location live ⟨_,str⟩ retain release checked growth inputs output
  refine ⟨?_,?_⟩
  · rw [Spec.atTime,Spec.atTime,Spec.atTime,sourceAt]
    simp only [suspended,returned]
    simp [Spec.step,Spec.advance,Spec.continueLet,checked,Spec.boundScope,
      panicReportRuntime]
  let operation := externalOperationOfImport `panicCore types sourceImport
  let lanes := s.concreteArgs.map ConcreteValue.toLaneValue
  let req := concreteExternalRequest operation kind lanes.toArray
  let event : Spec.Event .bits32 := ⟨`panicCore,xs,r,st.rt.world,none⟩
  have pub : Spec.isPublic mod event = true := by
    simp [Spec.isPublic,event,located,external,Spec.isPanicCore]
  have obs : observed mod event = .report message := by
    simp [observed,event,located,external,Spec.isPanicCore,last]
  have trace := traceRel_pushObserved (sourceEvent := event)
    (targetEvent := req.event before.store.host.runtime.heap before.store.host.runtime.world
      c.toLaneValue before.store.host.runtime.world)
    current.trace (by rw [pub, ite_eq_left rfl, obs]; exact service.report)
  obtain ⟨mem,m,reply,ext,heap,charge⟩ := service.reply
  rw [← configured] at reply
  obtain ⟨imported,selected⟩ := resolvedExternalImportAt s.adapted resolved found key
    metadata result
  let final := replaceRuntime before.store
    (before.store.host.runtime.applyExternalResponse req
      {value := c.toLaneValue,heap := mem,world := before.store.host.runtime.world})
  have count : (importDecl sourceImport).params.length =
      (s.concreteArgs.map fun c => physicalOfLane c.toLaneValue).length := by
    rw [List.length_map,s.concreteArgsLength,callee,arity]
  have step := externalImport_targetStep_success (hostedAtomic := hostedAtomic)
    target.wasmModule hosts.env (readReturn cache) (classifyHeapTrap (viewEvents id) trap)
    s.callIndex (importDecl sourceImport) operation kind before.store final
    {s.ls with values := (s.concreteArgs.map fun c => physicalOfLane c.toLaneValue).reverse}
    _ [] lanes c mem before.store.host.runtime.world
    (.localSet s.destination :: (s.restProgram ++ outer)) frames (time + decl.params.size)
    imported selected count (List.append_nil _).symm decoded reply lane
    (by simp [importDecl,result]) rfl
  have setAt : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start (time + decl.params.size + 1) =
    .inr ⟨final,.running {s.ls with values := physicalOfLane c.toLaneValue :: s.ls.values}
      (.localSet s.destination :: (s.restProgram ++ outer)),frames⟩ := by
    have atCall := s.atCall
    rw [callee] at atCall
    rw [s.valuesEmpty,atTime_succ,atCall]
    exact step
  obtain ⟨after,atAfter,same,image⟩ := CodeImage.resumeEffect
    (rt := ⟨h,st.rt.globals,st.rt.world,st.rt.trace.push event⟩)
    (saved := st.frames) (view := fun tr => tr.filterMap (services.observe oracle))
    (outer := outer) (store := final)
    s.localImage s.valuesEmpty s.ext s.destinationResolved s.tailCompiled s.tailEmitted
    ext (defaultArg.mono ext) heap charge trace current.world setAt
  exact ⟨after,atAfter,by rw [same]; exact configured,image⟩

end FirTalos.HostedSteps
