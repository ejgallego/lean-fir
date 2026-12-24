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

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.GenericTargetMachine

abbrev ExternalOracleReply (oracle : TargetOracle)
    (request : ConcreteExternalRequest) (runtime : ConcreteRuntimeState) : TargetReply :=
  oracle request.name (request.args.map ConcreteValue.ofLaneValue)
    runtime.heap runtime.world

/-- The concrete implementation which delegates each decoded request to the
contract oracle. Refusal and panic occupy distinct, lossless source-fault
encodings; the host trap callback can recover their tags from `HostFailure`.
Exhaustion is left as a target-side malformed marker because it has no direct
`ConcreteError` constructor; `Frugal` calls exclude that reply at the contract
boundary. -/
def externalImplOfOracle (oracle : TargetOracle) : ConcreteExternalImpl where
  call request runtime :=
    match ExternalOracleReply oracle request runtime with
    | .ok value heap world _ => .ok {
        value := value.toLaneValue
        heap
        world }
    | .refuse reason => .error (.source (.externalFailure request.name reason))
    | .panic message => .error (.source (.malformed message))
    | .exhausted _ => .error (.source (.malformed "target oracle exhausted"))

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

/-- A successful public call must project the concrete event to the exact
observation carried by the contract oracle reply. The observer receives no
pre-state or post-world argument, so this premise is per actual call. -/
def ExternalOracleObservationLaw (services : HostServices) (oracle : TargetOracle) : Prop :=
  ∀ (request : ConcreteExternalRequest) (runtime : ConcreteRuntimeState)
    (value : ConcreteValue) (heap : MemoryState) (world : Nat) (observed : Observed),
    oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      runtime.heap runtime.world = .ok value heap world (some observed) →
    services.observe oracle (request.event value.toLaneValue) = observed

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
  rfl

theorem echoSpecEvent_is_public (worldAfter : Nat) :
    Fir.LeanIR.Spec.isPublic echoSpecModule (echoSpecEvent worldAfter) = true := by
  rfl

/-- One fixed oracle returns the same scalar and advances whichever world it
receives. Its observation faithfully records that post-world. -/
def worldEchoOracle : TargetOracle := fun name args mem world =>
  if name == `external && args == #[.scalar (.uint64 90)] then
    .ok (.scalar (.uint64 90)) mem (world + 1) (some (echoObservation (world + 1)))
  else .refuse "unexpected external request"

def echoConcreteEvent : ConcreteExternalEvent := {
  name := `external
  paramKinds := #[.uint64]
  args := #[.word64 90]
  resultKind := .uint64
  result := .word64 90 }

def collisionExternalSource : Fir.Wasm.Module :=
  (Fir.Wasm.lowerSupported externalProgram).toOption.getD default

def collisionExternalTarget : Wasm.Module :=
  (FirTalos.adapt collisionExternalSource).toOption.getD default |>.wasmModule

def collisionExternalHosts : FirTalos.Concrete.ResolvedHosts :=
  (FirTalos.Concrete.resolveHosts collisionExternalSource).toOption.getD default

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
        store.host.runtime.trace == #[echoConcreteEvent]
  | _ => false

#guard Fir.Wasm.supportedProgram externalProgram
#guard collisionExternalSource.imports.size == 1
#guard collisionExternalHosts.hosts.size == 1
#guard collisionExternalRunMatches 0
#guard collisionExternalRunMatches 1

theorem collisionExternalSource_is_public :
    (Fir.LeanIR.Spec.Module.ofProgram externalProgram).metaOf `external |>.publicIO = true := by
  rfl

theorem observer_world_collision (observer : TargetOracle → ConcreteExternalEvent → Observed)
    (atZero : observer worldEchoOracle echoConcreteEvent = echoObservation 1)
    (atOne : observer worldEchoOracle echoConcreteEvent = echoObservation 2) : False := by
  have observationsEqual : echoObservation 1 = echoObservation 2 := atZero.symm.trans atOne
  cases observationsEqual
  simp [echoObservation] at *

theorem worldEchoOracle_has_no_fixed_observer_law :
    ¬ ∃ observer : TargetOracle → ConcreteExternalEvent → Observed,
      observer worldEchoOracle echoConcreteEvent = echoObservation 1 ∧
      observer worldEchoOracle echoConcreteEvent = echoObservation 2 := by
  intro existsObserver
  rcases existsObserver with ⟨observer, atZero, atOne⟩
  exact observer_world_collision observer atZero atOne

end FirTalos.HostedSteps
