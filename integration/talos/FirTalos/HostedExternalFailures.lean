import FirTalos.HostedExternalSource
import FirTalos.HostedExternalReplies

/-!
# External refusal and panic at a compiled call

The source call is reached by the compiler's actual `.fap` suspension. The
target call is an arbitrary reached import call selected by the real resolver.
`OracleRel` connects their replies; target trap classification remains under
the explicit service law.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open scoped Fir.LeanIR.Spec.RC

variable {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
  {sourceOracle : Spec.ExternalOracle .bits32} {oracle : TargetOracle}
  {HeapRel : HeapRelation} {state : Spec.State .bits32}
  {scope : Spec.Scope .bits32} {decl : LCNF.LetDecl .impure}
  {tail : Spec.Code} {ty : ImpureType} {function : Name}
  {rawArgs : Array (LCNF.Arg .impure)} {values : Array (Spec.Value .bits32)}
  {q : Spec.Request .bits32}
  {am : AddrMap} {store : Wasm.Store Host}
  {target : AdaptedModule} {source : Fir.Wasm.Module}
  {hosts : FirTalos.Concrete.ResolvedHosts}
  {sourceImport : Fir.Wasm.Import} {declaration : Name} {types : ExternalTypes}
  {resultKind : AbiKind} {index : Nat}
  {locals : Wasm.Locals} {physicalArgs below : List Wasm.Value}
  {concreteArgs : List LaneValue} {rest : Wasm.Program}
  {targetFrames : List StructuredWasmFrame}
  {start : StructuredWasmState Host} {time : Nat}
  {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}

/-- Refusal reached through a non-nullary source `.fap` is the same defined
failure at the source call and the actual resolved hosted import. The source
and target heaps, argument values, and worlds are related at the call boundary.
-/
theorem externalFap_refusal_simulation
    (control : state.control = .code scope (.let decl tail))
    (resultType : ImpureType.ofExpr? decl.type = some ty)
    (fap : decl.value = .fap function rawArgs)
    (operands : rawArgs.mapM scope.arg = .ok values)
    (requestName : q.name = function) (requestArgs : q.args = values)
    (rule : Spec.HostRule m q) (typed : q.typed state.rt.heap = true)
    (live : LiveArgs state.rt.heap q.args)
    (sourceReply : sourceOracle q state.rt.heap state.rt.world = .refuse reason)
    (heap : HeapRel state.rt.heap store.host.runtime.heap am)
    (world : store.host.runtime.world = state.rt.world)
    (services : HostServices)
    (trace : TraceRel Eq (store.host.runtime.trace.filterMap (services.observe oracle))
      (publicObservedTrace m state.rt.trace))
    (args : TraceRel (SpecValueRel am)
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue) q.args)
    (oracleRelated : OracleRel m HeapRel sourceOracle oracle)
    (trapLaw : ExternalOracleTrapLaw services oracle)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (sameDeclaration : declaration = q.name)
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (reached : atTime (returnMachine cache (services.trap oracle)
      target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), targetFrames⟩) :
    let sourceCall : Spec.State .bits32 :=
      ⟨.call q.name q.args, .bind scope decl.fvarId ty tail :: state.frames, state.rt⟩
    Spec.step m policy sourceOracle state = .inr sourceCall ∧
      Spec.step m policy sourceOracle sourceCall =
        .inl (.definedFail state.rt.trace state.rt.world
          (.externalRefusal q.name reason)) ∧
      atTime (returnMachine cache (services.trap oracle) target.wasmModule hosts.env)
        start (time + 1) =
        .inl (.definedFail store.host.runtime.trace store.host.runtime.world
          (.externalRefusal q.name reason)) ∧
      HeapRel state.rt.heap store.host.runtime.heap am ∧
      store.host.runtime.world = state.rt.world ∧
      TraceRel Eq (store.host.runtime.trace.filterMap (services.observe oracle))
        (publicObservedTrace m state.rt.trace) := by
  have suspended := source_fap_suspends (m := m) (policy := policy)
    (oracle := sourceOracle) control resultType fap operands
  let sourceCall : Spec.State .bits32 :=
    ⟨.call q.name q.args, .bind scope decl.fvarId ty tail :: state.frames, state.rt⟩
  have sourceFapStep : Spec.step m policy sourceOracle state = .inr sourceCall := by
    simpa [sourceCall, requestName, requestArgs] using suspended
  have sourceCallStep := externalCall_step_refusal (m := m) (policy := policy)
    (oracle := sourceOracle) (q := q) (rt := state.rt) (sc := scope)
    (binder := decl.fvarId) (ty := ty) (tail := tail) (frames := state.frames)
    rule typed reason sourceReply
  have relatedReply := oracleRelated q state.rt.heap store.host.runtime.heap am
    (concreteArgs.toArray.map ConcreteValue.ofLaneValue) state.rt.world
    rule.valid typed live heap args
  rw [sourceReply] at relatedReply
  have targetReply : oracle q.name
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .refuse reason := by
    rw [world]
    exact relatedReply
  have importedReply : oracle declaration
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .refuse reason := by
    simpa [sameDeclaration] using targetReply
  have targetCallStep := externalImport_oracle_refuse_classified_atTime
    (services := services) (trapLaw := trapLaw) (adapted := adapted) (resolved := resolved)
    (found := found) (external := external) (metadata := metadata) (result := result)
    (externals := externals) (arity := arity) (stack := stack) (decoded := decoded)
    (reason := reason) importedReply reached
  exact ⟨sourceFapStep, by simpa [sourceCall] using sourceCallStep,
    by simpa [sameDeclaration] using targetCallStep, heap, world, trace⟩

/-- Fatal panic follows the same fap-to-import path as refusal while retaining
the panic message as its defined source and target failure. -/
theorem externalFap_panic_simulation
    (control : state.control = .code scope (.let decl tail))
    (resultType : ImpureType.ofExpr? decl.type = some ty)
    (fap : decl.value = .fap function rawArgs)
    (operands : rawArgs.mapM scope.arg = .ok values)
    (requestName : q.name = function) (requestArgs : q.args = values)
    (rule : Spec.HostRule m q) (typed : q.typed state.rt.heap = true)
    (live : LiveArgs state.rt.heap q.args)
    (sourceReply : sourceOracle q state.rt.heap state.rt.world = .panic message)
    (heap : HeapRel state.rt.heap store.host.runtime.heap am)
    (world : store.host.runtime.world = state.rt.world)
    (services : HostServices)
    (trace : TraceRel Eq (store.host.runtime.trace.filterMap (services.observe oracle))
      (publicObservedTrace m state.rt.trace))
    (args : TraceRel (SpecValueRel am)
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue) q.args)
    (oracleRelated : OracleRel m HeapRel sourceOracle oracle)
    (trapLaw : ExternalOracleTrapLaw services oracle)
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (sameDeclaration : declaration = q.name)
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (reached : atTime (returnMachine cache (services.trap oracle)
      target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), targetFrames⟩) :
    let sourceCall : Spec.State .bits32 :=
      ⟨.call q.name q.args, .bind scope decl.fvarId ty tail :: state.frames, state.rt⟩
    Spec.step m policy sourceOracle state = .inr sourceCall ∧
      Spec.step m policy sourceOracle sourceCall =
        .inl (.definedFail state.rt.trace state.rt.world (.panic message)) ∧
      atTime (returnMachine cache (services.trap oracle) target.wasmModule hosts.env)
        start (time + 1) =
        .inl (.definedFail store.host.runtime.trace store.host.runtime.world (.panic message)) ∧
      HeapRel state.rt.heap store.host.runtime.heap am ∧
      store.host.runtime.world = state.rt.world ∧
      TraceRel Eq (store.host.runtime.trace.filterMap (services.observe oracle))
        (publicObservedTrace m state.rt.trace) := by
  have suspended := source_fap_suspends (m := m) (policy := policy)
    (oracle := sourceOracle) control resultType fap operands
  let sourceCall : Spec.State .bits32 :=
    ⟨.call q.name q.args, .bind scope decl.fvarId ty tail :: state.frames, state.rt⟩
  have sourceFapStep : Spec.step m policy sourceOracle state = .inr sourceCall := by
    simpa [sourceCall, requestName, requestArgs] using suspended
  have sourceCallStep := externalCall_step_panic (m := m) (policy := policy)
    (oracle := sourceOracle) (q := q) (rt := state.rt) (sc := scope)
    (binder := decl.fvarId) (ty := ty) (tail := tail) (frames := state.frames)
    rule typed message sourceReply
  have relatedReply := oracleRelated q state.rt.heap store.host.runtime.heap am
    (concreteArgs.toArray.map ConcreteValue.ofLaneValue) state.rt.world
    rule.valid typed live heap args
  rw [sourceReply] at relatedReply
  have targetReply : oracle q.name
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .panic message := by
    rw [world]
    exact relatedReply
  have importedReply : oracle declaration
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .panic message := by
    simpa [sameDeclaration] using targetReply
  have targetCallStep := externalImport_oracle_panic_classified_atTime
    (services := services) (trapLaw := trapLaw) (adapted := adapted) (resolved := resolved)
    (found := found) (external := external) (metadata := metadata) (result := result)
    (externals := externals) (arity := arity) (stack := stack) (decoded := decoded)
    (message := message) importedReply reached
  exact ⟨sourceFapStep, by simpa [sourceCall] using sourceCallStep,
    by simpa [sameDeclaration] using targetCallStep, heap, world, trace⟩

/-- Under `Frugal`, an oracle reply for a successful source external call
cannot be exhausted when the source growth and requested capacity fit the concrete address space. -/
theorem frugal_excludes_external_exhaustion
    (frugal : Frugal m HeapRel sourceOracle oracle)
    (rule : Spec.HostRule m q) (typed : q.typed sourceHeap = true)
    (live : LiveArgs sourceHeap q.args)
    (heap : HeapRel sourceHeap concreteHeap am)
    (args : TraceRel (SpecValueRel am)
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue) q.args)
    (reply : sourceOracle q sourceHeap sourceWorld = .ok value nextHeap nextWorld report)
    (headroom : concreteHeap.heapCursor + heapBytes nextHeap + requestBytes sourceHeap q ≤
      wordModulus + heapBytes sourceHeap) :
    ∀ witness, oracle q.name (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      concreteHeap sourceWorld ≠ .exhausted witness := by
  intro witness
  exact (frugal q sourceHeap concreteHeap am
    (concreteArgs.toArray.map ConcreteValue.ofLaneValue) sourceWorld
    rule.valid typed live heap args).1
    value nextHeap nextWorld report reply headroom witness

/-- Without the `Frugal` headroom premise, an exhausted oracle reply reaches
the real import and produces an evidenced target exhaustion at that call's
step, preserving the concrete trace and world. -/
theorem externalCall_oracle_exhaustion_atTime
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (sameDeclaration : declaration = q.name)
    (externals : store.host.externals = externalImplOfOracle oracle)
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (reply : oracle q.name (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .exhausted witness)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), targetFrames⟩) :
    atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 1) =
      .inl (.exhausted store.host.runtime.trace store.host.runtime.world
        { witness with stepIndex := time }) := by
  have importedReply : oracle declaration
      (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
      store.host.runtime.heap store.host.runtime.world = .exhausted witness := by
    simpa [sameDeclaration] using reply
  obtain ⟨_, _, stepped, _, _⟩ :=
    externalImport_oracle_exhausted_atTime (adapted := adapted) (resolved := resolved)
      (found := found) (external := external) (metadata := metadata) (result := result)
      (externals := externals) (arity := arity) (stack := stack) (decoded := decoded)
      (witness := witness) importedReply reached
  exact stepped

end FirTalos.HostedSteps
