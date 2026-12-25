import FirTalos.HostedModel
import Fir.LeanIR.InterpreterExamples

/-!
# Oracle calls at the hosted Wasm import boundary

The external resolver builds one `externalFn` per validated imported source
declaration. This file records the bridge from that executable host function
to the contract oracle and checks a public scalar import against the actual
adapter, resolver, and Wasm call dispatcher.
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.LeanIR.InterpreterExamples Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.GenericTargetMachine

abbrev ExternalOracleReply (oracle : TargetOracle)
    (request : ConcreteExternalRequest) (runtime : ConcreteRuntimeState) : TargetReply :=
  oracle request.name (request.args.map ConcreteValue.ofLaneValue)
    runtime.heap runtime.world

/-- The concrete implementation which delegates each decoded request to the
contract oracle. Refusal and panic occupy distinct, lossless source-fault
encodings; oracle exhaustion retains its resource witness as a target failure. -/
def externalImplOfOracle (oracle : TargetOracle) : ConcreteExternalImpl where
  call request runtime :=
    match ExternalOracleReply oracle request runtime with
    | .ok value heap world _ => .ok {
        value := value.toLaneValue
        heap
        world }
    | .refuse reason => .error (.source (.externalFailure request.name reason))
    | .panic message => .error (.source (.malformed message))
    | .exhausted witness => .error (.hostExhausted witness)

@[simp] theorem externalImplOfOracle_ok
    (oracle : TargetOracle) (request : ConcreteExternalRequest)
    (runtime : ConcreteRuntimeState) (value : ConcreteValue)
    (heap : MemoryState) (world : Nat) (event? : Option Observed)
    (reply : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      runtime.heap runtime.world = .ok value heap world event?) :
    (externalImplOfOracle oracle).call request runtime = .ok {
      value := value.toLaneValue
      heap
      world } := by
  simp [externalImplOfOracle, ExternalOracleReply, reply]

@[simp] theorem externalImplOfOracle_refuse
    (oracle : TargetOracle) (request : ConcreteExternalRequest)
    (runtime : ConcreteRuntimeState) (reason : String)
    (reply : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      runtime.heap runtime.world = .refuse reason) :
    (externalImplOfOracle oracle).call request runtime =
      .error (.source (.externalFailure request.name reason)) := by
  simp [externalImplOfOracle, ExternalOracleReply, reply]

@[simp] theorem externalImplOfOracle_panic
    (oracle : TargetOracle) (request : ConcreteExternalRequest)
    (runtime : ConcreteRuntimeState) (message : String)
    (reply : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      runtime.heap runtime.world = .panic message) :
    (externalImplOfOracle oracle).call request runtime =
      .error (.source (.malformed message)) := by
  simp [externalImplOfOracle, ExternalOracleReply, reply]

@[simp] theorem externalImplOfOracle_exhausted
    (oracle : TargetOracle) (request : ConcreteExternalRequest)
    (runtime : ConcreteRuntimeState) (witness : ExhaustionWitness)
    (reply : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      runtime.heap runtime.world = .exhausted witness) :
    (externalImplOfOracle oracle).call request runtime = .error (.hostExhausted witness) := by
  simp [externalImplOfOracle, ExternalOracleReply, reply]

/-- At the reached request and runtime the service must return precisely
the reply's optional observation. No condition on other calls, including
the separately implemented panicCore protocol, is needed for this step. -/
def ExternalOracleObservationAt (services : HostServices) (oracle : TargetOracle)
    (request : ConcreteExternalRequest) (runtime : ConcreteRuntimeState) : Prop :=
  ∀ (value : ConcreteValue) (heap : MemoryState) (world : Nat)
    (observed : Option Observed),
    oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      runtime.heap runtime.world = .ok value heap world observed →
    services.observe oracle (request.event runtime.heap runtime.world value.toLaneValue world) = observed

/-- A uniform law for services that can recover all their observations
from the recorded events. Silent calls must project to `none`. -/
def ExternalOracleObservationLaw (services : HostServices) (oracle : TargetOracle) : Prop :=
  ∀ request runtime, ExternalOracleObservationAt services oracle request runtime

/-- Exact concrete success at one external import. The resolver-selected
`externalFn` converts the response back to a Wasm result lane and updates the
same runtime state that records the concrete event. -/
theorem externalFn_invoke_of_oracle_success
    (operation : ExternalOperation) (resultKind : AbiKind)
    (store : Wasm.Store Host) (physicalArgs : List Wasm.Value)
    (concreteArgs : List LaneValue)
    (value : ConcreteValue) (heap : MemoryState) (world : Nat)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (called : store.host.externals.call
      (concreteExternalRequest operation resultKind concreteArgs.toArray)
      store.host.runtime = .ok { value := value.toLaneValue, heap, world })
    (laneMatches : (value.toLaneValue.valueType == resultKind.valueType) = true) :
    (externalFn operation resultKind).invoke store physicalArgs =
      .Return [physicalOfLane value.toLaneValue]
        (replaceRuntime store
          (store.host.runtime.applyExternalResponse
            (concreteExternalRequest operation resultKind concreteArgs.toArray)
            { value := value.toLaneValue, heap, world })) := by
  change externalStep operation resultKind store physicalArgs = _
  simp [externalStep, ConcreteExternalImpl.invoke, decoded, called, laneMatches]

/-- The real imported-call dispatcher consumes the selected host's successful
result and advances the caller stack. This theorem is intentionally stated at
`Wasm.execOne`, the operation used by `targetStepWithTerminal`. -/
theorem externalImport_execOne_success
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store final : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (value : ConcreteValue)
    (heap : MemoryState) (world : Nat)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (called : store.host.externals.call
      (concreteExternalRequest operation resultKind concreteArgs.toArray)
      store.host.runtime = .ok { value := value.toLaneValue, heap, world })
    (laneMatches : (value.toLaneValue.valueType == resultKind.valueType) = true)
    (resultArity : imp.results.length = 1)
    (finalEq : final = replaceRuntime store
      (store.host.runtime.applyExternalResponse
        (concreteExternalRequest operation resultKind concreteArgs.toArray)
        { value := value.toLaneValue, heap, world })) :
    Wasm.execOne 1 module store locals (.call id) env =
      .Fallthrough final { locals with values := [physicalOfLane value.toLaneValue] ++ below } := by
  subst final
  have invoke := externalFn_invoke_of_oracle_success operation resultKind store physicalArgs
    concreteArgs value heap world decoded called laneMatches
  have takeArgs : (physicalArgs.reverse ++ below).take physicalArgs.length =
      physicalArgs.reverse := by simp
  have dropArgs : (physicalArgs.reverse ++ below).drop physicalArgs.length = below := by simp
  simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imported, selected, stack,
    arity, takeArgs, dropArgs, List.reverse_reverse, invoke, resultArity]
  rfl

/-- The dispatcher's successful external call is the corresponding concrete
trace step as well as a value-returning step. -/
theorem externalImport_targetStep_success
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness)
    (classify : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store final : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (value : ConcreteValue)
    (heap : MemoryState) (world : Nat) (rest : Wasm.Program)
    (frames : List FirTalos.Correctness.StructuredWasmFrame) (n : Nat)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (called : store.host.externals.call
      (concreteExternalRequest operation resultKind concreteArgs.toArray)
      store.host.runtime = .ok { value := value.toLaneValue, heap, world })
    (laneMatches : (value.toLaneValue.valueType == resultKind.valueType) = true)
    (resultArity : imp.results.length = 1)
    (finalEq : final = replaceRuntime store
      (store.host.runtime.applyExternalResponse
        (concreteExternalRequest operation resultKind concreteArgs.toArray)
        { value := value.toLaneValue, heap, world })) :
    targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      terminal classify module env n
      ⟨store, .running locals (.call id :: rest), frames⟩ =
      .inr ⟨final, .running { locals with values :=
        [physicalOfLane value.toLaneValue] ++ below } rest, frames⟩ := by
  have executed := externalImport_execOne_success module env id imp operation resultKind store final
    locals physicalArgs below concreteArgs value heap world imported selected arity stack
    decoded called laneMatches resultArity finalEq
  simp only [targetStepWithTerminal, imported, executed]

/-- A source-facing oracle reply for one public scalar import that neither
allocates nor changes the world. `sourceEvent` is the successful source
external event supplied by `OracleRel`; this record keeps the exact event
visible at the bridge boundary. -/
def PublicStableOracleReply (m : Fir.LeanIR.Spec.Module) (oracle : TargetOracle)
    (request : ConcreteExternalRequest) (runtime : ConcreteRuntimeState)
    (value : ConcreteValue) (sourceEvent : Fir.LeanIR.Spec.Event .bits32) : Prop :=
  (m.metaOf request.name).publicIO = true ∧
  sourceEvent.name = request.name ∧
  sourceEvent.worldAfter = runtime.world ∧
  oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      runtime.heap runtime.world =
    .ok value runtime.heap runtime.world (some (observed m sourceEvent))

/-- Observer agreement restricted to public replies which preserve the heap
and world. The source event is still an explicit input from the oracle
refinement proof, not reconstructed from the concrete event. -/
def PublicStableExternalObservationLaw (services : HostServices)
    (m : Fir.LeanIR.Spec.Module) (oracle : TargetOracle) : Prop :=
  ∀ (request : ConcreteExternalRequest) (runtime : ConcreteRuntimeState)
    (value : ConcreteValue) (sourceEvent : Fir.LeanIR.Spec.Event .bits32),
    PublicStableOracleReply m oracle request runtime value sourceEvent →
    services.observe oracle (request.event runtime.heap runtime.world value.toLaneValue runtime.world) =
      some (observed m sourceEvent)

/-- Consume the public, non-allocating, world-stable reply contract at the
real imported `Wasm.execOne` call. The resolver-selected host must be the
oracle adapter, and the observer law supplies the projected event. -/
theorem externalImport_targetStep_publicStable_success
    (services : HostServices) (sourceModule : Fir.LeanIR.Spec.Module)
    (oracle : TargetOracle)
    (observationLaw : PublicStableExternalObservationLaw services sourceModule oracle)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness)
    (classify : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store final : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (value : ConcreteValue)
    (sourceEvent : Fir.LeanIR.Spec.Event .bits32)
    (runtime : ConcreteRuntimeState) (rest : Wasm.Program)
    (frames : List FirTalos.Correctness.StructuredWasmFrame) (n : Nat)
    (reply : PublicStableOracleReply sourceModule oracle
      (concreteExternalRequest operation resultKind concreteArgs.toArray)
      runtime value sourceEvent)
    (runtimeMatches : store.host.runtime = runtime)
    (hostUsesOracle : store.host.externals = services.externals oracle)
    (serviceUsesAdapter : services.externals oracle = externalImplOfOracle oracle)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (laneMatches : (value.toLaneValue.valueType == resultKind.valueType) = true)
    (resultArity : imp.results.length = 1)
    (finalEq : final = replaceRuntime store
      (store.host.runtime.applyExternalResponse
        (concreteExternalRequest operation resultKind concreteArgs.toArray)
        { value := value.toLaneValue
          heap := runtime.heap
          world := runtime.world })) :
    targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
      terminal classify module env n
      ⟨store, .running locals (.call id :: rest), frames⟩ =
      .inr ⟨final, .running { locals with values :=
        [physicalOfLane value.toLaneValue] ++ below } rest, frames⟩ ∧
    services.observe oracle
      ((concreteExternalRequest operation resultKind concreteArgs.toArray).event
        runtime.heap runtime.world value.toLaneValue runtime.world) =
      some (observed sourceModule sourceEvent) := by
  have oracleAnswer := reply.2.2.2
  have called : store.host.externals.call
      (concreteExternalRequest operation resultKind concreteArgs.toArray)
      store.host.runtime = .ok {
        value := value.toLaneValue
        heap := runtime.heap
        world := runtime.world } := by
    rw [hostUsesOracle, serviceUsesAdapter, runtimeMatches]
    exact externalImplOfOracle_ok oracle _ runtime value runtime.heap runtime.world
      (some (observed sourceModule sourceEvent)) oracleAnswer
  have stepped := externalImport_targetStep_success (hostedAtomic := hostedAtomic)
    module env terminal classify id imp
    operation resultKind store final locals physicalArgs below concreteArgs value
    runtime.heap runtime.world rest frames n imported selected arity stack decoded
    called laneMatches resultArity finalEq
  exact ⟨stepped, observationLaw _ _ _ _ reply⟩

/-- World-indexed source observation used by the concrete imported-call
witness below. -/
def echoObservation (worldAfter : Nat) : Observed :=
  .io {
    name := `external
    args := #[.scalar (.uint64 90)]
    result := .scalar (.uint64 90)
    worldAfter }

def echoSpecModule : Fir.LeanIR.Spec.Module :=
  Fir.LeanIR.Spec.Module.ofProgram externalProgram

def echoSpecEvent (worldAfter : Nat) : Fir.LeanIR.Spec.Event .bits32 := {
  name := `external
  args := #[.scalar (.uint64 90)]
  result := .scalar (.uint64 90)
  worldAfter }

theorem echoObservation_is_source_observation (worldAfter : Nat) :
    echoObservation worldAfter = observed echoSpecModule (echoSpecEvent worldAfter) := by
  simp [echoObservation, echoSpecModule, echoSpecEvent, observed,
    Fir.LeanIR.Spec.Module.ofProgram, Fir.LeanIR.Spec.isPanicCore]

/-- One fixed oracle returns the same scalar and advances whichever world it
receives. Its observation faithfully records that post-world. -/
def worldEchoOracle : TargetOracle := fun name args mem world =>
  if name == `external && args == #[.word64 90] then
    .ok (.word64 90) mem (world + 1) (some (echoObservation (world + 1)))
  else .refuse "unexpected external request"

def echoConcreteEvent (heapBefore : MemoryState) (worldBefore worldAfter : Nat) :
    ConcreteExternalEvent := {
  name := `external
  paramKinds := #[.uint64]
  args := #[.word64 90]
  resultKind := .uint64
  result := .word64 90
  heapBefore
  worldBefore
  worldAfter }

def collisionExternalSource : Fir.Wasm.Module :=
  match Fir.Wasm.lowerSupported externalProgram with
  | .ok source => source
  | .error _ => default

def collisionExternalTarget : Wasm.Module :=
  match FirTalos.adapt collisionExternalSource with
  | .ok adapted => adapted.wasmModule
  | .error _ => default

def collisionExternalHosts : FirTalos.Concrete.ResolvedHosts :=
  match FirTalos.Concrete.resolveHosts collisionExternalSource with
  | .ok hosts => hosts
  | .error _ => { hosts := [] }

def collisionExternalStore (world : Nat) : Wasm.Store Host :=
  let store := FirTalos.Concrete.initialStore collisionExternalSource
    collisionExternalTarget (externalImplOfOracle worldEchoOracle)
  { store with host := { store.host with runtime := { store.host.runtime with world } } }

/-- Run the emitted supported import through the production adapter, resolver,
and Wasm call dispatcher at an arbitrary initial world. -/
def collisionExternalRun (world : Nat) : Wasm.Result Host :=
  Wasm.run 100 collisionExternalTarget
    ((collisionExternalTarget.findExport "main").getD 0)
    (collisionExternalStore world) [] collisionExternalHosts.env

def collisionExternalRunMatches (world : Nat) : Bool :=
  match collisionExternalRun world with
  | .Success [.i64 result] store =>
      result == 90 && store.host.runtime.world == world + 1 &&
        store.host.runtime.trace.size == 1 &&
        store.host.runtime.trace[0]?.any fun event =>
          event.worldAfter == world + 1 && event.name == `external &&
            event.paramKinds == #[.uint64] &&
            event.args.size == 1 && event.args[0]?.any (fun arg =>
              match arg with
              | .word64 argument => argument == 90
              | _ => false) &&
            event.resultKind == .uint64 &&
            (match event.result with
             | .word64 result => result == 90
             | _ => false)
  | _ => false

#guard Fir.Wasm.supportedProgram externalProgram
#guard collisionExternalSource.imports.size == 1
#guard collisionExternalHosts.hosts.length == 1
#guard collisionExternalRunMatches 0
#guard collisionExternalRunMatches 1

theorem collisionExternalSource_is_public :
    ((Fir.LeanIR.Spec.Module.ofProgram externalProgram).metaOf `external).publicIO = true := by
  rfl

/-- One observer works for every successful call of this oracle, including
the two previously indistinguishable executions above. -/
theorem worldEchoOracle_observer (services : HostServices) :
    ExternalOracleObservationLaw
      { services with observe := fun _ e => some (echoObservation e.worldAfter) } worldEchoOracle := by
  intro request runtime value heap world seen reply
  unfold worldEchoOracle at reply
  split at reply
  · cases reply
    rfl
  · contradiction

theorem echoConcreteEvent_records_world (mem : MemoryState) (w0 w : Nat) :
    echoObservation (echoConcreteEvent mem w0 w).worldAfter = observed echoSpecModule (echoSpecEvent w) :=
  echoObservation_is_source_observation w

end FirTalos.HostedSteps
