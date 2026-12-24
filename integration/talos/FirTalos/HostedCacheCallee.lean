import FirTalos.HostedContinuation
import FirTalos.HostedDirectCall

/-!
# Entering a closed cached evaluator

An internal nullary call keeps the caller's entire operand stack in the
structured call frame. Its body begins with an empty operand stack and the
same heap map, trace, world, and charge relation as the source evaluator.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation

variable {E R : Type} {view : Array ConcreteExternalEvent → Array E}
  {event : E → Observed → Prop} {tables : ClosureTables} {seed am : AddrMap}
  {mod : Spec.Module} {entry : Name} {input : SourceInput}
  {oracle : Spec.ExternalOracle .bits32} {n time : Nat}
  {source : Fir.Wasm.Module} {wasm : Wasm.Module}
  {calleeCtx : Fir.Wasm.Context}
  {fn : Fir.Wasm.Function} {fWasm : Wasm.Function}
  {name : Name} {body : Spec.Code} {resultTy : ImpureType}
  {sourceFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
  {env : Wasm.HostEnv Host} {initial : StructuredWasmState Host}
  {store : Wasm.Store Host} {caller : Wasm.Locals} {rest : Wasm.Program}
  {frames : List StructuredWasmFrame}

private def empty_scope_image
    {fn : Fir.Wasm.Function} {fWasm : Wasm.Function} {am : AddrMap}
    {resultTy : ImpureType}
    (params : fn.params = #[])
    (locals : fWasm.locals.length = fn.locals.size) :
    LocalImage am ({result := some resultTy} : Spec.Scope .bits32)
      (fun _ => True) fn (fWasm.toLocals []) := by
  refine ⟨fun _ => none, ?_, ?_, ?_⟩
  · simp [Wasm.Function.toLocals, locals, params]
  · intro x v _ get
    simp [Spec.Scope.get, Spec.need] at get
  · intro x c get
    contradiction

/-- Enter an adapted internal nullary evaluator from any reached caller
instruction. The source witness names the corresponding empty-environment
callee state; the remaining premises carry its trace, world, heap relation,
and charge into the target call. -/
theorem CodeImage.enter_nullary
    {idx callIdx : Nat} {program : Wasm.Program}
    (compiled : compileCode calleeCtx body = .ok fn.body)
    (emitted : instructions source fn [] fn.body = .ok program)
    (bodyEq : fWasm.body = program ++ functionTerminal source fn)
    (params : fn.params = #[])
    (arity : fWasm.numParams = 0)
    (resultArity : fWasm.results.length = 1)
    (localCount : fWasm.locals.length = fn.locals.size)
    (callLookup : callIndex? source (.declaration name) = some callIdx)
    (callIndex : callIdx = source.imports.size + idx)
    (importCount : wasm.imports.length = source.imports.size)
    (noImport : wasm.imports[source.imports.size + idx]? = none)
    (functionAt : wasm.funcs[idx]? = some fWasm)
    (sourceAt : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n =
        .inr ⟨.code ({result := some resultTy} : Spec.Scope .bits32) body,
          sourceFrames, rt⟩)
    (atCall : atTime (returnMachine cache trap wasm env) initial time =
      .inr ⟨store, .running caller (.call callIdx :: rest), frames⟩)
    (seedExt : seed.Extends am)
    (heap : HeapRel tables rt.heap store.host.runtime.heap am)
    (charge : WithinCharge store.host.runtime.heap rt.heap)
    (trace : TraceRel event (view store.host.runtime.trace) (publicObservedTrace mod rt.trace))
    (world : store.host.runtime.world = rt.world) :
    ∃ calleeLs,
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) n =
          .inr ⟨.code ({result := some resultTy} : Spec.Scope .bits32) body,
            sourceFrames, rt⟩ ∧
      atTime (returnMachine cache trap wasm env) initial (time + 1) =
        .inr ⟨store,
          .running calleeLs (program ++ functionTerminal source fn),
          StructuredWasmFrame.call 1 caller.values caller rest :: frames⟩ ∧
      CodeImage mod tables seed calleeCtx
        source fn [] [] (functionTerminal source fn)
        (StructuredWasmFrame.call 1 caller.values caller rest :: frames) view event
        ⟨.code ({result := some resultTy} : Spec.Scope .bits32) body,
          sourceFrames, rt⟩
        ⟨store, .running calleeLs (program ++ functionTerminal source fn),
          StructuredWasmFrame.call 1 caller.values caller rest :: frames⟩ := by
  subst callIdx
  have hAfterCall :
      atTime (returnMachine cache trap wasm env) initial (time + 1) =
        .inr ⟨store, .running (fWasm.toLocals [])
          (program ++ functionTerminal source fn),
          StructuredWasmFrame.call 1 caller.values caller rest :: frames⟩ := by
    rw [atTime_succ, atCall]
    simp only [returnMachine, targetStepWithTerminal, noImport, importCount,
      Nat.add_sub_cancel_left, functionAt, arity, resultArity, bodyEq]
    simp
  have calleeImage : LocalImage am ({result := some resultTy} : Spec.Scope .bits32)
      (fun _ => True) fn (fWasm.toLocals []) :=
    empty_scope_image params localCount
  refine ⟨fWasm.toLocals [], sourceAt, hAfterCall, ?_⟩
  refine ⟨trace, world, rfl, ?_⟩
  refine ⟨({result := some resultTy} : Spec.Scope .bits32), body,
    fn.body, program, fWasm.toLocals [], am,
    rfl, compiled, emitted, ?_, rfl, seedExt, heap, charge, ⟨calleeImage⟩⟩
  rfl

/-- Pop a completed one-result callee through any enclosing structured label
frames. The caller's operand prefix is restored and its continuation is left
untouched, so it can begin with cacheSet directly. `valueRel` is stated over
the post-callee child map because a cached initializer may allocate. -/
theorem nullary_return_to_caller
    {childMap : AddrMap} {c : ConcreteValue} {v : Spec.Value .bits32}
    {resultTy : ImpureType} {calleeLabels : List StructuredWasmFrame}
    {callerRemainder : List Wasm.Value} {callerLs : Wasm.Locals}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (allLabels : AllLabels calleeLabels)
    (childExt : am.Extends childMap)
    (valueRel : SpecValueRel childMap c v)
    (valid : Spec.checkedValue v resultTy = .ok v)
    (returned : atTime (returnMachine cache trap wasm env) initial time =
      .inr ⟨store, .returning [physicalOfLane c.toLaneValue],
        calleeLabels ++ StructuredWasmFrame.call 1 callerRemainder callerLs rest :: frames⟩) :
    atTime (returnMachine cache trap wasm env) initial (time + calleeLabels.length + 1) =
      .inr ⟨store,
        .running {callerLs with values := physicalOfLane c.toLaneValue :: callerRemainder}
          rest,
        frames⟩ ∧
      am.Extends childMap ∧ SpecValueRel childMap c v ∧
      Spec.checkedValue v resultTy = .ok v := by
  have unwound := directCall_unwind_labels allLabels returned
  have pop : atTime (returnMachine cache trap wasm env) initial
      (time + calleeLabels.length + 1) =
        .inr ⟨store,
          .running {callerLs with values := physicalOfLane c.toLaneValue :: callerRemainder}
            rest,
          frames⟩ := by
    rw [show time + calleeLabels.length + 1 =
      (time + calleeLabels.length) + 1 by omega]
    rw [atTime_succ, unwound]
    simp [returnMachine, targetStepWithTerminal]
  exact ⟨pop, childExt, valueRel, valid⟩

end FirTalos.HostedSteps
