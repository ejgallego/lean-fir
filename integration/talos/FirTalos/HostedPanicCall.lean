import FirTalos.HostedOracleTraps

/-!
# Hosted panicCore calls

`panicCore` is handled by the source machine's reporting protocol. It is not
an admissible external-oracle request. These lemmas expose that source
transition and the exact boundary left to the hosted target adapter.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete

/-! The first conjunct of `Request.wellFormed` excludes panicCore. -/

theorem panicCore_request_not_wellFormed
    (m : Spec.Module) (req : Spec.Request .bits32)
    (panic : Spec.isPanicCore req.name req.attr = true) :
    ¬ req.wellFormed m := by
  intro well
  simp [Spec.Request.wellFormed, panic] at well

def withPanicCoreReply (oracle : TargetOracle) (message : String) : TargetOracle :=
  fun name args mem world =>
    if name == `panicCore then .panic message else oracle name args mem world

/-- `OracleRel` does not constrain the target's panicCore reply: overriding
that name preserves every instance of the relation. -/
theorem oracleRel_withPanicCoreReply
    (m : Spec.Module) (heapRel : HeapRelation)
    (src : Spec.ExternalOracle .bits32) (oracle : TargetOracle)
    (rel : OracleRel m heapRel src oracle) (message : String) :
    OracleRel m heapRel src (withPanicCoreReply oracle message) := by
  intro req h mem addrMap tArgs world well typed live heap trace
  have nameBeq : (req.name == `panicCore) = false := by
    cases h : req.name == `panicCore with
    | false => rfl
    | true =>
      have nameEq : req.name = `panicCore := beq_iff_eq.mp h
      exact False.elim (panicCore_request_not_wellFormed m req
        (by simp [Spec.isPanicCore,nameEq]) well)
  have targetEq : withPanicCoreReply oracle message req.name tArgs mem world =
      oracle req.name tArgs mem world := by
    simp [withPanicCoreReply, nameBeq]
  rw [targetEq]
  exact rel req h mem addrMap tArgs world well typed live heap trace

/-! The source `external` reduction, with the operational conditions made
explicit. `reportPanic` itself checks the argument shape, loan modes, message
string, and the retain/release operations. -/

/-- The exact successful primitive case: the three logical arguments and
parameter positions match panicCore's ABI, its instance is borrowed and text
is owned, the message points to a live string, and the default's retain plus
message release succeed. -/
theorem reportPanic_success
    (req : Spec.Request .bits32) (rt : Spec.Runtime .bits32)
    (value message : Spec.Value .bits32) (first inst text : Spec.Param)
    (loc : Spec.Location) (cell : Spec.HeapCell .bits32)
    (retainedHeap heap : Spec.Heap .bits32)
    (argsShape : req.args = #[.erased, value, message])
    (paramsShape : req.params = #[first, inst, text])
    (instanceBorrowed : inst.borrow = true) (messageOwned : text.borrow = false)
    (messageLoc : message.loc? = some loc)
    (liveMessage : Spec.live rt.heap loc = .ok cell)
    (stringMessage : ∃ s, cell.object = .string s)
    (retained : Spec.retains rt.heap value = .ok retainedHeap)
    (released : Spec.release retainedHeap message = .ok heap) :
    Spec.reportPanic req rt = .ok (.ok value heap rt.world) := by
  obtain ⟨s, messageString⟩ := stringMessage
  unfold Spec.reportPanic
  simp [argsShape, paramsShape, instanceBorrowed, messageOwned, messageLoc,
    liveMessage, messageString, retained, released, Spec.need, Spec.ensure,
    Bind.bind, Except.bind, pure, Except.pure]

theorem external_panicCore_report
    (oracle : Spec.ExternalOracle .bits32)
    (req : Spec.Request .bits32) (rt : Spec.Runtime .bits32)
    (value : Spec.Value .bits32) (heap : Spec.Heap .bits32)
    (world : Nat) (report? : Option String)
    (argsObs : Array (Spec.ObservableValue .bits32))
    (resultObs : Spec.ObservableValue .bits32)
    (panic : Spec.isPanicCore req.name req.attr = true) (typed : req.typed rt.heap = true)
    (reported : Spec.reportPanic req rt = .ok (.ok value heap world report?))
    (checked : Spec.checkedValue value req.result = .ok value)
    (grows : rt.heap.size ≤ heap.size)
    (worldStable : req.publicIO = true ∨ world = rt.world)
    (observedArgs : req.args.mapM (Spec.observe rt.heap) = .ok argsObs)
    (observedResult : Spec.observe heap value = .ok resultObs) :
    Spec.external oracle req rt = .ok
      (⟨heap, rt.globals, world,
        rt.trace.push ⟨req.name, argsObs, resultObs, world, report?⟩⟩, value) := by
  rw [Spec.external_ask typed]
  unfold Spec.ask
  simp only [panic, ↓reduceIte]
  rw [reported]
  rcases worldStable with pubTrue | stable
  · dsimp [Bind.bind, Except.bind]
    simp [checked, grows, pubTrue, observedArgs, observedResult, Spec.ensure]
    rfl
  · dsimp [Bind.bind, Except.bind]
    simp [checked, grows, stable, observedArgs, observedResult, Spec.ensure]
    rfl

def panicReportRuntime (req : Spec.Request .bits32) (rt : Spec.Runtime .bits32)
    (heap : Spec.Heap .bits32) (world : Nat)
    (argsObs : Array (Spec.ObservableValue .bits32))
    (resultObs : Spec.ObservableValue .bits32) (report? : Option String) :
    Spec.Runtime .bits32 :=
  ⟨heap, rt.globals, world,
    rt.trace.push ⟨req.name, argsObs, resultObs, world, report?⟩⟩

/-- One actual source `.call` step for a panicCore external declaration. The
caller frame list is arbitrary and is preserved by the report-and-return
protocol. Supply `externalResult` with `external_panicCore_report` to expose
the exact report preconditions separately. -/
theorem step_panicCore_call
    (m : Spec.Module) (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (fn : Name) (args : Array (Spec.Value .bits32))
    (frames : List (Spec.Frame .bits32)) (rt finalRt : Spec.Runtime .bits32)
    (decl : LCNF.Decl .impure) (attr : ExternAttrData)
    (env : Spec.Env .bits32) (result : ImpureType)
    (externalArgs : Array (Spec.Value .bits32))
    (value : Spec.Value .bits32)
    (found : m.program.findDecl? fn = some decl)
    (isExtern : decl.value = .extern attr)
    (regular : (m.metaOf fn).initClass = .regular)
    (notNullary : args.isEmpty = false)
    (bound : Spec.bindParams [] decl.params args = .ok env)
    (typed : ImpureType.ofExpr? decl.type = some result)
    (loadedArgs : decl.params.mapM (fun p => Spec.need (List.lookup p.fvarId env)) =
      .ok externalArgs)
    (externalResult : Spec.external oracle
      ⟨fn, decl.params, result, externalArgs, (m.metaOf fn).publicIO, attr,
        (m.metaOf fn).resultMode⟩ rt = .ok (finalRt, value)) :
    Spec.step m policy oracle ⟨.call fn args, frames, rt⟩ =
      .inr ⟨.ret value (m.metaOf fn).resultMode, frames, finalRt⟩ := by
  have invoked : Spec.invoke m oracle ⟨.call fn args, frames, rt⟩ fn args =
      .ok ⟨.ret value (m.metaOf fn).resultMode, frames, finalRt⟩ := by
    unfold Spec.invoke
    rw [found]
    have needDecl : Spec.need (some decl) = .ok decl := rfl
    rw [needDecl]
    simp only [Bind.bind, Except.bind]
    rw [bound]
    rw [typed]
    have needResult : Spec.need (some result) = .ok result := rfl
    rw [needResult]
    simp [regular, notNullary, Spec.ensure, isExtern]
    rw [loadedArgs]
    dsimp
    rw [externalResult]
    rfl
  simp [Spec.step, Spec.advance, invoked]

/-- The positive source case end to end: a checked call of the panicCore
external reaches the real `reportPanic` protocol, emits its event, and returns
the requested default value to the caller. The reporting preconditions are
the exact guards and heap operations performed by `reportPanic`. -/
theorem step_panicCore_call_report
    (m : Spec.Module) (policy : Spec.ExclusivityPolicy .bits32)
    (oracle : Spec.ExternalOracle .bits32)
    (fn : Name) (args : Array (Spec.Value .bits32))
    (frames : List (Spec.Frame .bits32)) (rt : Spec.Runtime .bits32)
    (decl : LCNF.Decl .impure) (attr : ExternAttrData)
    (env : Spec.Env .bits32) (result : ImpureType)
    (externalArgs : Array (Spec.Value .bits32))
    (value message : Spec.Value .bits32) (heap : Spec.Heap .bits32)
    (first inst text : Spec.Param) (loc : Spec.Location)
    (cell : Spec.HeapCell .bits32) (retainedHeap : Spec.Heap .bits32)
    (argsObs : Array (Spec.ObservableValue .bits32))
    (resultObs : Spec.ObservableValue .bits32)
    (found : m.program.findDecl? fn = some decl)
    (panicName : fn = `panicCore)
    (isExtern : decl.value = .extern attr)
    (regular : (m.metaOf fn).initClass = .regular)
    (notNullary : args.isEmpty = false)
    (bound : Spec.bindParams [] decl.params args = .ok env)
    (typed : ImpureType.ofExpr? decl.type = some result)
    (loadedArgs : decl.params.mapM (fun p => Spec.need (List.lookup p.fvarId env)) =
      .ok externalArgs)
    (argsShape : externalArgs = #[.erased, value, message])
    (paramsShape : decl.params = #[first, inst, text])
    (instanceBorrowed : inst.borrow = true) (messageOwned : text.borrow = false)
    (messageLoc : message.loc? = some loc)
    (liveMessage : Spec.live rt.heap loc = .ok cell)
    (stringMessage : ∃ s, cell.object = .string s)
    (retained : Spec.retains rt.heap value = .ok retainedHeap)
    (released : Spec.release retainedHeap message = .ok heap)
    (checked : Spec.checkedValue value result = .ok value)
    (grows : rt.heap.size ≤ heap.size)
    (observedArgs : externalArgs.mapM (Spec.observe rt.heap) = .ok argsObs)
    (observedResult : Spec.observe heap value = .ok resultObs) :
    Spec.step m policy oracle ⟨.call fn args, frames, rt⟩ =
      .inr ⟨.ret value (m.metaOf fn).resultMode, frames,
        panicReportRuntime
          ⟨fn, decl.params, result, externalArgs, (m.metaOf fn).publicIO, attr,
            (m.metaOf fn).resultMode⟩ rt heap rt.world argsObs resultObs none⟩ := by
  let req : Spec.Request .bits32 :=
    ⟨fn, decl.params, result, externalArgs, (m.metaOf fn).publicIO, attr,
      (m.metaOf fn).resultMode⟩
  have reqArgsShape : req.args = #[.erased, value, message] := by
    simpa [req] using argsShape
  have reqParamsShape : req.params = #[first, inst, text] := by
    simpa [req] using paramsShape
  have reported := reportPanic_success req rt value message first inst text loc cell
    retainedHeap heap reqArgsShape reqParamsShape instanceBorrowed messageOwned
    messageLoc liveMessage stringMessage retained released
  have panic : Spec.isPanicCore req.name req.attr = true := by
    simp [req, Spec.isPanicCore, panicName]
  have externalResult : Spec.external oracle req rt = .ok
      (panicReportRuntime req rt heap rt.world argsObs resultObs none, value) := by
    exact external_panicCore_report oracle req rt value heap rt.world none
      argsObs resultObs panic (Spec.Request.typed_of_panicCore panicName _) reported checked grows (Or.inr rfl) observedArgs observedResult
  have call := step_panicCore_call m policy oracle fn args frames rt
    (panicReportRuntime req rt heap rt.world argsObs resultObs none) decl attr env result
    externalArgs value found isExtern regular notNullary bound typed loadedArgs
    (by simpa [req] using externalResult)
  simpa [req] using call

end FirTalos.HostedSteps
