import FirTalos.HostedOracleTraps

/-!
# Oracle replies at a resolved external import

These lemmas start from the source import row and the actual resolver result.
They retain arbitrary caller locals, stack tails, continuations, and structured
frames. A successful reply returns to the same caller; an oracle failure
records the exact concrete trap before the caller's trap policy classifies it.
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace

variable {spell : Lean.Name → String}

def externalOperationOfImport (declaration : Name) (types : ExternalTypes)
    (sourceImport : Fir.Wasm.Import) : ExternalOperation := {
  name := declaration
  paramTypes := types.params
  resultType := types.result
  signature := sourceImport.signature
  isPanicCore := types.isPanicCore }

/-- Adaptation preserves the source import slot, and successful resolution
selects the concrete external host built from that same declaration metadata. -/
theorem resolvedExternalImportAt
    {source : Fir.Wasm.Module} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {index : Nat} {sourceImport : Fir.Wasm.Import} {declaration : Name}
    {types : ExternalTypes} {resultKind : AbiKind}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind]) :
    target.wasmModule.imports[index]? = some (importDecl sourceImport) ∧
      hosts.env.funcs[index]? = some
        (externalFn (externalOperationOfImport declaration types sourceImport) resultKind) := by
  obtain ⟨types', resultKindOpt, host, metadata', result', params, hostAt, function⟩ :=
    FirTalos.Concrete.resolveHosts_external_at resolved found external
  have typesEq : types' = types := Option.some.inj (metadata'.symm.trans metadata)
  have resultKindEq : resultKindOpt = some resultKind := by
    have rows := result'.symm.trans result
    cases hopt : resultKindOpt with
    | none => simp [hopt] at rows
    | some k =>
        have kEq : k = resultKind := by simpa [hopt] using rows
        subst k
        rfl
  have importLayout : target.wasmModule.imports =
      source.imports.toList.map importDecl := by
    obtain ⟨functions, mapped, layout⟩ := adapt_preserves_module_layout adapted
    rw [layout]
  have imported : target.wasmModule.imports[index]? = some (importDecl sourceImport) := by
    rw [importLayout]
    simp [found]
  have functionEq : host.function =
      externalFn (externalOperationOfImport declaration types sourceImport) resultKind := by
    rw [resultKindEq] at function
    simpa [externalOperationOfImport, typesEq] using function
  have selected : hosts.env.funcs[index]? =
      some (externalFn (externalOperationOfImport declaration types sourceImport) resultKind) := by
    change (hosts.hosts.map (fun resolvedHost => resolvedHost.function))[index]? = _
    rw [List.getElem?_map, hostAt]
    exact congrArg some functionEq
  exact ⟨imported, selected⟩

variable {E R : Type} {oracle : TargetOracle} {cache : CacheProjection}
  {trap : Nat → Wasm.Store Host → HostedOutcome}
  {source : Fir.Wasm.Module} {target : AdaptedModule}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {index : Nat} {sourceImport : Fir.Wasm.Import} {declaration : Name}
  {types : ExternalTypes} {resultKind : AbiKind}
  {store : Wasm.Store Host} {locals : Wasm.Locals}
  {physicalArgs below : List Wasm.Value} {concreteArgs : List LaneValue}
  {rest : Wasm.Program} {frames : List StructuredWasmFrame}
  {start : StructuredWasmState Host} {time : Nat}

private theorem externalImport_execOne_error_exact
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
    Wasm.execOne 1 module store locals (.call id) env =
      .Trap (externalTrapStore store failure.toTrap)
        s!"FIR concrete host failure: {repr (HostFailure.runtime failure.toTrap)}" := by
  have invoked := externalFn_invoke_of_error operation resultKind store physicalArgs
    concreteArgs failure decoded called
  have takeArgs : (physicalArgs.reverse ++ below).take physicalArgs.length =
      physicalArgs.reverse := by simp
  simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, imported, selected, arity, stack,
    takeArgs, List.reverse_reverse, invoked, trap, externalTrapStore, clearFailure]

/-- One actual resolved external import call for an oracle `.ok` reply.
The call consumes only its physical arguments, returns one ABI-compatible lane,
and preserves the caller continuation, stack tail, and every structured frame.
The resulting heap, world, and appended event come from the exact oracle reply. -/
theorem externalImport_oracle_ok_atTime
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (laneMatches : (value.toLaneValue.valueType == resultKind.valueType) = true)
    (reply : oracle declaration (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world =
        .ok value heap world event?)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), frames⟩) :
    let operation := externalOperationOfImport declaration types sourceImport
    let request := concreteExternalRequest operation resultKind concreteArgs.toArray
    ∃ final,
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 1) =
        .inr ⟨final, .running {locals with values :=
          [physicalOfLane value.toLaneValue] ++ below} rest, frames⟩ ∧
      final.host.runtime.heap = heap ∧
      final.host.runtime.world = world ∧
      final.host.runtime.trace = store.host.runtime.trace.push
        (request.event store.host.runtime.heap store.host.runtime.world value.toLaneValue world) ∧
      final.host.externals = externalImplOfOracle oracle := by
  obtain ⟨imported, selected⟩ := resolvedExternalImportAt adapted resolved found
    external metadata result
  let operation := externalOperationOfImport declaration types sourceImport
  let request := concreteExternalRequest operation resultKind concreteArgs.toArray
  have reply' : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .ok value heap world event? := by
    simpa [request, operation, externalOperationOfImport, concreteExternalRequest] using reply
  have called : store.host.externals.call request store.host.runtime =
      .ok { value := value.toLaneValue, heap, world } := by
    rw [externals]
    exact externalImplOfOracle_ok oracle request store.host.runtime value heap world event? reply'
  have step := externalImport_targetStep_success (hostedAtomic := hostedAtomic)
    (module := target.wasmModule) (env := hosts.env)
    (terminal := readReturn cache) (classify := classifyHeapTrap (viewEvents id) trap)
    index (importDecl sourceImport) operation resultKind store
    (replaceRuntime store (store.host.runtime.applyExternalResponse request
      { value := value.toLaneValue, heap, world })) locals physicalArgs below concreteArgs
    value heap world rest frames time imported selected arity stack decoded called laneMatches
    (by simp [importDecl, result]) rfl
  refine ⟨replaceRuntime store (store.host.runtime.applyExternalResponse request
    { value := value.toLaneValue, heap, world }), ?_, ?_, ?_, ?_, ?_⟩
  · change atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (Nat.succ time) = _
    rw [atTime_succ, reached]
    exact step
  · simp [replaceRuntime, ConcreteRuntimeState.applyExternalResponse]
  · simp [replaceRuntime, ConcreteRuntimeState.applyExternalResponse]
  · rfl
  · simp [replaceRuntime, clearFailure, externals]

/-- A failed oracle reply reaches the concrete trap store at the very next
machine step. The classifier remains explicit so source faults and target
resource exhaustion follow their separate policies. -/
theorem externalImport_oracle_error_atTime
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (failure : ConcreteError)
    (called : store.host.externals.call
      (concreteExternalRequest (externalOperationOfImport declaration types sourceImport)
        resultKind concreteArgs.toArray) store.host.runtime = .error failure)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), frames⟩) :
    ∃ failedStore,
      failedStore = externalTrapStore store failure.toTrap ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 1) =
        .inl (classifyHeapTrap (viewEvents id) trap time failedStore) ∧
      failedStore.host.failure? = some (.runtime failure.toTrap) ∧
      failedStore.host.runtime = store.host.runtime := by
  obtain ⟨imported, selected⟩ := resolvedExternalImportAt adapted resolved found
    external metadata result
  let operation := externalOperationOfImport declaration types sourceImport
  let trapStore := externalTrapStore store failure.toTrap
  have failed := externalImport_execOne_error_exact target.wasmModule hosts.env index
      (importDecl sourceImport) operation resultKind store locals physicalArgs below
      concreteArgs failure imported selected arity stack decoded called
  have step : returnMachine cache trap target.wasmModule hosts.env time
      ⟨store, .running locals (.call index :: rest), frames⟩ =
        .inl (classifyHeapTrap (viewEvents id) trap time
          trapStore) := by
    simp [returnMachine, targetStepWithTerminal, imported, failed, trapStore]
  refine ⟨trapStore, rfl, ?_, ?_, ?_⟩
  · change atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (Nat.succ time) = _
    rw [atTime_succ, reached]
    simpa [trapStore] using step
  · simp [trapStore, externalTrapStore]
  · rfl

/-- Refusal passes through the real resolved host and keeps the exact
classifier result at the concrete failure store. -/
theorem externalImport_oracle_refuse_atTime
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (reason : String)
    (reply : oracle declaration
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .refuse reason)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), frames⟩) :
    ∃ failedStore,
      failedStore = externalTrapStore store
        (.source (.runtime (.externalFailure declaration reason))) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 1) =
        .inl (classifyHeapTrap (viewEvents id) trap time failedStore) ∧
      failedStore.host.failure? = some
        (.runtime (.source (.runtime (.externalFailure declaration reason)))) ∧
      failedStore.host.runtime = store.host.runtime := by
  let operation := externalOperationOfImport declaration types sourceImport
  let request := concreteExternalRequest operation resultKind concreteArgs.toArray
  have reply' : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .refuse reason := by
    simpa [request, operation, externalOperationOfImport, concreteExternalRequest] using reply
  have called : store.host.externals.call request store.host.runtime =
      .error (.source (.externalFailure declaration reason)) := by
    rw [externals]
    simpa [operation, request, externalOperationOfImport, concreteExternalRequest] using
      externalImplOfOracle_refuse oracle request store.host.runtime reason reply'
  exact externalImport_oracle_error_atTime adapted resolved found external metadata result
    arity stack decoded (.source (.externalFailure declaration reason)) called reached

/-- Panic uses its own source-malformed payload. The exact target terminal is
still selected by the caller's trap policy. -/
theorem externalImport_oracle_panic_atTime
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (message : String)
    (reply : oracle declaration
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .panic message)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), frames⟩) :
    ∃ failedStore,
      failedStore = externalTrapStore store (.source (.runtime (.malformed message))) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 1) =
        .inl (classifyHeapTrap (viewEvents id) trap time failedStore) ∧
      failedStore.host.failure? = some
        (.runtime (.source (.runtime (.malformed message)))) ∧
      failedStore.host.runtime = store.host.runtime := by
  let operation := externalOperationOfImport declaration types sourceImport
  let request := concreteExternalRequest operation resultKind concreteArgs.toArray
  have reply' : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .panic message := by
    simpa [request, operation, externalOperationOfImport, concreteExternalRequest] using reply
  have called : store.host.externals.call request store.host.runtime =
      .error (.source (.malformed message)) := by
    rw [externals]
    simpa [operation, request] using
      externalImplOfOracle_panic oracle request store.host.runtime message reply'
  exact externalImport_oracle_error_atTime adapted resolved found external metadata result
    arity stack decoded (.source (.malformed message)) called reached

/-- Under the declared trap law, refusal is the exact defined external
refusal outcome at the next target time. -/
theorem externalImport_oracle_refuse_classified_atTime
    (services : HostServices) (trapLaw : ExternalOracleTrapLaw services oracle)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (reason : String)
    (reply : oracle declaration
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .refuse reason)
    (reached : atTime (returnMachine cache (services.trap oracle)
      target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), frames⟩) :
    atTime (returnMachine cache (services.trap oracle) target.wasmModule hosts.env)
      start (time + 1) =
      .inl (.definedFail store.host.runtime.trace store.host.runtime.world
        (.externalRefusal declaration reason)) := by
  obtain ⟨failedStore, _, stepped, failureStored, runtimePreserved⟩ :=
    externalImport_oracle_refuse_atTime (trap := services.trap oracle)
      adapted resolved found external metadata result externals arity stack decoded
      reason reply reached
  have classified : classifyHeapTrap (viewEvents id) (services.trap oracle) time failedStore =
      .definedFail store.host.runtime.trace store.host.runtime.world
        (.externalRefusal declaration reason) := by
    calc
      _ = services.trap oracle time failedStore := by
        unfold classifyHeapTrap
        rw [failureStored]
      _ = .definedFail store.host.runtime.trace store.host.runtime.world
          (.externalRefusal declaration reason) := by
        rw [← runtimePreserved]
        exact trapLaw.refusal time failedStore declaration reason failureStored
  rw [stepped, classified]

/-- Under the declared trap law, a genuine oracle panic is the exact defined
panic outcome. Oracle exhaustion is handled by its separate marker theorem. -/
theorem externalImport_oracle_panic_classified_atTime
    (services : HostServices) (trapLaw : ExternalOracleTrapLaw services oracle)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (message : String)
    (reply : oracle declaration
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .panic message)
    (reached : atTime (returnMachine cache (services.trap oracle)
      target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), frames⟩) :
    atTime (returnMachine cache (services.trap oracle) target.wasmModule hosts.env)
      start (time + 1) =
      .inl (.definedFail store.host.runtime.trace store.host.runtime.world (.panic message)) := by
  obtain ⟨failedStore, _, stepped, failureStored, runtimePreserved⟩ :=
    externalImport_oracle_panic_atTime (trap := services.trap oracle)
      adapted resolved found external metadata result externals arity stack decoded
      message reply reached
  have classified : classifyHeapTrap (viewEvents id) (services.trap oracle) time failedStore =
      .definedFail store.host.runtime.trace store.host.runtime.world (.panic message) := by
    calc
      _ = services.trap oracle time failedStore := by
        unfold classifyHeapTrap
        rw [failureStored]
      _ = .definedFail store.host.runtime.trace store.host.runtime.world (.panic message) := by
        rw [← runtimePreserved]
        exact trapLaw.panic time failedStore message failureStored
  rw [stepped, classified]

/-- Oracle exhaustion carries its resource witness through the actual import.
The classifier replaces the host-supplied step index with the index of the
reached Wasm call, and reports the exact event view and world at that point. -/
theorem externalImport_oracle_exhausted_atTime
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (witness : ExhaustionWitness)
    (reply : oracle declaration
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .exhausted witness)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), frames⟩) :
    ∃ failedStore,
      failedStore = externalTrapStore store (.target (.hostExhausted witness)) ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 1) =
        .inl (.exhausted (viewEvents id store.host.runtime) store.host.runtime.world
          { witness with stepIndex := time }) ∧
      failedStore.host.failure? = some
        (.runtime (.target (.hostExhausted witness))) ∧
      failedStore.host.runtime = store.host.runtime := by
  let operation := externalOperationOfImport declaration types sourceImport
  let request := concreteExternalRequest operation resultKind concreteArgs.toArray
  have reply' : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .exhausted witness := by
    simpa [request, operation, externalOperationOfImport, concreteExternalRequest] using reply
  have called : store.host.externals.call
      request store.host.runtime = .error (.hostExhausted witness) := by
    rw [externals]
    exact externalImplOfOracle_exhausted oracle request store.host.runtime witness reply'
  have generic := externalImport_oracle_error_atTime adapted resolved found external
    metadata result arity stack decoded
    (.hostExhausted witness) called reached
  rcases generic with ⟨failedStore, failedEq, machineStep, failureStored, runtimePreserved⟩
  have failureStored' : failedStore.host.failure? =
      some (.runtime (.target (.hostExhausted witness))) := by
    simpa [ConcreteError.toTrap] using failureStored
  have classified := classify_host_exhaustion (viewEvents id) trap time failedStore
    witness failureStored'
  have classified' : classifyHeapTrap (viewEvents id) trap time failedStore =
      .exhausted (viewEvents id store.host.runtime) store.host.runtime.world
        { witness with stepIndex := time } := by
    rw [classified, runtimePreserved]
  refine ⟨failedStore, ?_, ?_, failureStored', runtimePreserved⟩
  · simpa [ConcreteError.toTrap] using failedEq
  · simpa [classified'] using machineStep

end FirTalos.HostedSteps
