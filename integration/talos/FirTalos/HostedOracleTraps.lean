module

public import FirTalos.HostedOracleBridge

/-!
# Refusing and panicking oracle replies at hosted Wasm imports

The host adapter preserves refusal and panic as distinct concrete source
faults. This file follows each through the real imported-call dispatcher and
the hosted target step, with the trap service's exact classification law
stated as an explicit premise.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.GenericTargetMachine FirTalos.HostedTrace

/-- The concrete store written by the external host failure path. It clears
any older host failure, records the newly raised runtime trap, and preserves
the runtime itself. -/
def externalTrapStore (store : Wasm.Store Host) (failure : ConcreteTrap) :
    Wasm.Store Host :=
  let cleared := clearFailure store
  { cleared with host := { cleared.host with failure? := some (.runtime failure) } }

@[simp] theorem externalTrapStore_runtime
    (store : Wasm.Store Host) (failure : ConcreteTrap) :
    (externalTrapStore store failure).host.runtime = store.host.runtime := rfl

@[simp] theorem externalTrapStore_failure
    (store : Wasm.Store Host) (failure : ConcreteTrap) :
    (externalTrapStore store failure).host.failure? = some (.runtime failure) := by
  simp [externalTrapStore, clearFailure]

/-- The hosted trap service must classify the exact source faults installed
by the oracle adapter. The law leaves every other trap and the heap-limit
classification to the existing service contract. -/
structure ExternalOracleTrapLaw (services : HostServices) (oracle : TargetOracle) : Prop where
  refusal : ∀ (stepIndex : Nat) (store : Wasm.Store Host) (name : Name) (reason : String),
    store.host.failure? =
      some (.runtime (.source (.runtime (.externalFailure name reason)))) →
    services.trap oracle stepIndex store =
      .definedFail store.host.runtime.trace store.host.runtime.world
        (.externalRefusal name reason)
  panic : ∀ (stepIndex : Nat) (store : Wasm.Store Host) (message : String),
    store.host.failure? =
      some (.runtime (.source (.runtime (.malformed message)))) →
    services.trap oracle stepIndex store =
      .definedFail store.host.runtime.trace store.host.runtime.world (.panic message)

/-- An actual host-function invocation converts a decoded external error to
the concrete trap store. -/
theorem externalFn_invoke_of_error
    (operation : ExternalOperation) (resultKind : AbiKind)
    (store : Wasm.Store Host) (physicalArgs : List Wasm.Value)
    (concreteArgs : List LaneValue) (failure : ConcreteError)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (called : store.host.externals.call
      (concreteExternalRequest operation resultKind concreteArgs.toArray)
      store.host.runtime = .error failure) :
    (externalFn operation resultKind).invoke store physicalArgs =
      trap (clearFailure store) (.runtime failure.toTrap) := by
  change externalStep operation resultKind store physicalArgs = _
  simp [externalStep, decoded, ConcreteExternalImpl.invoke, called]

/-- The production `Wasm.execOne` imported-call dispatcher returns the
concrete trap raised by a failed decoded external call. -/
theorem externalImport_execOne_error
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (failure : ConcreteError)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (called : store.host.externals.call
      (concreteExternalRequest operation resultKind concreteArgs.toArray)
      store.host.runtime = .error failure) :
    ∃ trapStore message,
      Wasm.execOne 1 module store locals (.call id) env = .Trap trapStore message ∧
      trapStore.host.failure? = some (.runtime failure.toTrap) ∧
      trapStore.host.runtime = store.host.runtime := by
  have invoked := externalFn_invoke_of_error operation resultKind store physicalArgs
    concreteArgs failure decoded called
  have takeArgs : (physicalArgs.reverse ++ below).take physicalArgs.length =
      physicalArgs.reverse := by simp
  refine ⟨externalTrapStore store failure.toTrap,
    s!"FIR concrete host failure: {repr (HostFailure.runtime failure.toTrap)}",
    ?_, by simp, rfl⟩
  simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imported, selected, arity, stack,
    takeArgs, List.reverse_reverse, invoked, trap, externalTrapStore,
    clearFailure]

/-- A refusal from the target oracle becomes the matching defined external
failure at the real imported-call step. The trace and world are those of the
pre-call runtime: a refusal appends no concrete event and changes no world. -/
theorem externalImport_targetStep_oracle_refusal
    (services : HostServices) (oracle : TargetOracle)
    (trapLaw : ExternalOracleTrapLaw services oracle)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (terminal : Wasm.Store Host → List Wasm.Value → HostedOutcome)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (reason : String)
    (rest : Wasm.Program) (frames : List FirTalos.Correctness.StructuredWasmFrame)
    (stepIndex : Nat)
    (hostUsesOracle : store.host.externals = externalImplOfOracle oracle)
    (reply : oracle operation.name (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .refuse reason)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs) :
    targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace) terminal
      (classifyHeapTrap (viewEvents (fun events => events)) (services.trap oracle))
      module env stepIndex
      ⟨store, .running locals (.call id :: rest), frames⟩ =
    .inl (.definedFail store.host.runtime.trace store.host.runtime.world
      (.externalRefusal operation.name reason)) := by
  let request := concreteExternalRequest operation resultKind concreteArgs.toArray
  have reply' : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .refuse reason := by
    simpa [request, concreteExternalRequest] using reply
  have called : store.host.externals.call request store.host.runtime =
      .error (.source (.externalFailure operation.name reason)) := by
    rw [hostUsesOracle]
    exact externalImplOfOracle_refuse oracle request store.host.runtime reason reply'
  obtain ⟨trapStore, _, failed, failureStored, runtimePreserved⟩ :=
    externalImport_execOne_error module env id imp operation resultKind store
    locals physicalArgs below concreteArgs (.source (.externalFailure operation.name reason))
    imported selected arity stack decoded called
  have failureStored' : trapStore.host.failure? =
      some (.runtime (.source (.runtime (.externalFailure operation.name reason)))) := by
    simpa [ConcreteError.toTrap] using failureStored
  have classified := trapLaw.refusal stepIndex trapStore operation.name reason failureStored'
  have classified' : classifyHeapTrap (viewEvents (fun events => events))
      (services.trap oracle)
      stepIndex trapStore =
      .definedFail store.host.runtime.trace store.host.runtime.world
        (.externalRefusal operation.name reason) := by
    simpa [classifyHeapTrap, viewEvents, failureStored', runtimePreserved] using classified
  simp [targetStepWithTerminal, imported, failed, classified']

/-- A panic from the target oracle becomes the matching defined panic at the
real imported-call step, preserving the pre-call trace and world. -/
theorem externalImport_targetStep_oracle_panic
    (services : HostServices) (oracle : TargetOracle)
    (trapLaw : ExternalOracleTrapLaw services oracle)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (terminal : Wasm.Store Host → List Wasm.Value → HostedOutcome)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (message : String)
    (rest : Wasm.Program) (frames : List FirTalos.Correctness.StructuredWasmFrame)
    (stepIndex : Nat)
    (hostUsesOracle : store.host.externals = externalImplOfOracle oracle)
    (reply : oracle operation.name (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .panic message)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs) :
    targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace) terminal
      (classifyHeapTrap (viewEvents (fun events => events)) (services.trap oracle))
      module env stepIndex
      ⟨store, .running locals (.call id :: rest), frames⟩ =
    .inl (.definedFail store.host.runtime.trace store.host.runtime.world (.panic message)) := by
  let request := concreteExternalRequest operation resultKind concreteArgs.toArray
  have reply' : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .panic message := by
    simpa [request, concreteExternalRequest] using reply
  have called : store.host.externals.call request store.host.runtime =
      .error (.source (.malformed message)) := by
    rw [hostUsesOracle]
    exact externalImplOfOracle_panic oracle request store.host.runtime message reply'
  obtain ⟨trapStore, _, failed, failureStored, runtimePreserved⟩ :=
    externalImport_execOne_error module env id imp operation resultKind store
    locals physicalArgs below concreteArgs (.source (.malformed message))
    imported selected arity stack decoded called
  have failureStored' : trapStore.host.failure? =
      some (.runtime (.source (.runtime (.malformed message)))) := by
    simpa [ConcreteError.toTrap] using failureStored
  have classified := trapLaw.panic stepIndex trapStore message failureStored'
  have classified' : classifyHeapTrap (viewEvents (fun events => events))
      (services.trap oracle)
      stepIndex trapStore =
      .definedFail store.host.runtime.trace store.host.runtime.world (.panic message) := by
    simpa [classifyHeapTrap, viewEvents, failureStored', runtimePreserved] using classified
  simp [targetStepWithTerminal, imported, failed, classified']

/-- A source refusal and `OracleRel` supply the target oracle reply needed by
the concrete imported-call theorem. No target-side reply equation is assumed
by the caller. -/
theorem externalImport_targetStep_of_oracleRel_refusal
    {m : Fir.LeanIR.Spec.Module} {H : HeapRelation}
    {src : Fir.LeanIR.Spec.ExternalOracle .bits32} {oracle : TargetOracle}
    {rt : Fir.LeanIR.Spec.Runtime .bits32} {q : Fir.LeanIR.Spec.Request .bits32}
    {am : AddrMap}
    (services : HostServices) (trapLaw : ExternalOracleTrapLaw services oracle)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (terminal : Wasm.Store Host → List Wasm.Value → HostedOutcome)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (reason : String)
    (rest : Wasm.Program) (frames : List FirTalos.Correctness.StructuredWasmFrame)
    (stepIndex : Nat)
    (related : OracleRel m H src oracle)
    (well : q.wellFormed m) (typed : q.typed rt.heap = true) (live : LiveArgs rt.heap q.args)
    (heap : H rt.heap store.host.runtime.heap am)
    (world : store.host.runtime.world = rt.world)
    (args : TraceRel (SpecValueRel am)
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue) q.args)
    (sourceReply : src q rt.heap rt.world = .refuse reason)
    (name : operation.name = q.name)
    (hostUsesOracle : store.host.externals = externalImplOfOracle oracle)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs) :
    targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace) terminal
      (classifyHeapTrap (viewEvents (fun events => events)) (services.trap oracle))
      module env stepIndex ⟨store, .running locals (.call id :: rest), frames⟩ =
    .inl (.definedFail store.host.runtime.trace store.host.runtime.world
      (.externalRefusal operation.name reason)) := by
  have targetReply := related q rt.heap store.host.runtime.heap am
    (concreteArgs.toArray.map ConcreteValue.ofLaneValue) rt.world well typed live heap args
  rw [sourceReply] at targetReply
  have oracleReply : oracle operation.name
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .refuse reason := by
    simpa [name, world] using targetReply
  exact externalImport_targetStep_oracle_refusal services oracle trapLaw module env terminal
    id imp operation resultKind store locals physicalArgs below concreteArgs reason rest frames
    stepIndex hostUsesOracle oracleReply imported selected arity stack decoded

/-- A source panic and `OracleRel` supply the target oracle reply needed by
the concrete imported-call theorem. No target-side reply equation is assumed
by the caller. -/
theorem externalImport_targetStep_of_oracleRel_panic
    {m : Fir.LeanIR.Spec.Module} {H : HeapRelation}
    {src : Fir.LeanIR.Spec.ExternalOracle .bits32} {oracle : TargetOracle}
    {rt : Fir.LeanIR.Spec.Runtime .bits32} {q : Fir.LeanIR.Spec.Request .bits32}
    {am : AddrMap}
    (services : HostServices) (trapLaw : ExternalOracleTrapLaw services oracle)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (terminal : Wasm.Store Host → List Wasm.Value → HostedOutcome)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (message : String)
    (rest : Wasm.Program) (frames : List FirTalos.Correctness.StructuredWasmFrame)
    (stepIndex : Nat)
    (related : OracleRel m H src oracle)
    (well : q.wellFormed m) (typed : q.typed rt.heap = true) (live : LiveArgs rt.heap q.args)
    (heap : H rt.heap store.host.runtime.heap am)
    (world : store.host.runtime.world = rt.world)
    (args : TraceRel (SpecValueRel am)
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue) q.args)
    (sourceReply : src q rt.heap rt.world = .panic message)
    (name : operation.name = q.name)
    (hostUsesOracle : store.host.externals = externalImplOfOracle oracle)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs) :
    targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace) terminal
      (classifyHeapTrap (viewEvents (fun events => events)) (services.trap oracle))
      module env stepIndex ⟨store, .running locals (.call id :: rest), frames⟩ =
    .inl (.definedFail store.host.runtime.trace store.host.runtime.world (.panic message)) := by
  have targetReply := related q rt.heap store.host.runtime.heap am
    (concreteArgs.toArray.map ConcreteValue.ofLaneValue) rt.world well typed live heap args
  rw [sourceReply] at targetReply
  have oracleReply : oracle operation.name
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .panic message := by
    simpa [name, world] using targetReply
  exact externalImport_targetStep_oracle_panic services oracle trapLaw module env terminal
    id imp operation resultKind store locals physicalArgs below concreteArgs message rest frames
    stepIndex hostUsesOracle oracleReply imported selected arity stack decoded

end FirTalos.HostedSteps
