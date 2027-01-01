module

public import FirTalos.HostedOracleBridge
public import Fir.Wasm.ValidateLaws

/-!
# A hosted call with related source and target oracles

The result and the heap can change. The observer only needs to recognize
the reply at the actual call site. The event carries the post-call world
returned by the target oracle.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract
open Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.GenericTargetMachine FirTalos.HostedTrace

private theorem resultLane {am : AddrMap} {v : Spec.Value .bits32}
    {c : ConcreteValue} {ty : ImpureType} {k : AbiKind}
    (typed : v.matchesType ty = true) (abi : impureTypeToAbiKind? ty = some k)
    (rel : SpecValueRel am c v) :
    (c.toLaneValue.valueType == k.valueType) = true := by
  cases ty with
  | void => contradiction
  | scalar t => cases t <;> cases abi <;> cases rel <;> first | rfl | contradiction
  | _ => cases abi; cases rel <;> first | rfl | contradiction

/-- One successful public call or reported primitive in the hosted machine.
An admissible source reply supplies the result type. Related, frugal oracles
supply the concrete reply and the growth bound, even if the source allocates
or advances its world. The observation hypothesis concerns this invocation
only, including its actual pre-state. -/
theorem externalImport_targetStep_of_related
    {m : Spec.Module} {H : HeapRelation} {src : Spec.ExternalOracle .bits32}
    {oracle : TargetOracle} {rt : Spec.Runtime .bits32} {caller : Spec.Roots}
    {q : Spec.Request .bits32} {o : Spec.OpenSlots} {am : AddrMap}
    {v : Spec.Value .bits32} {h' : Spec.Heap .bits32} {w' : Nat} {report : Option String}
    {xs : Array (Spec.ObservableValue .bits32)} {r : Spec.ObservableValue .bits32}
    (services : HostServices) (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (terminal : Wasm.Store Host → List Wasm.Value →
      Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness)
    (classify : Nat → Wasm.Store Host →
      Behavior ConcreteExternalEvent RawTargetResult ExhaustionWitness)
    (id : Nat) (imp : Wasm.ImportDecl) (operation : ExternalOperation)
    (resultKind : AbiKind) (store : Wasm.Store Host)
    (locals : Wasm.Locals) (physicalArgs below : List Wasm.Value)
    (concreteArgs : List LaneValue) (rest : Wasm.Program)
    (frames : List FirTalos.Correctness.StructuredWasmFrame) (n : Nat)
    (admissible : Spec.ExternalOracle.Admissible m src)
    (related : OracleRel m H src oracle) (frugal : Frugal m H src oracle)
    (room : store.host.runtime.heap.heapCursor + heapBytes h' + requestBytes rt.heap q ≤
      wordModulus + heapBytes rt.heap)
    (well : q.wellFormed m) (typed : q.typed rt.heap = true)
    (callState : Spec.CallState m rt caller q o)
    (reply : src q rt.heap rt.world = .ok v h' w' report)
    (visible : (q.publicIO || report.isSome) = true)
    (inputs : q.args.mapM (Spec.observe rt.heap) = .ok xs)
    (output : Spec.observe h' v = .ok r)
    (name : operation.name = q.name)
    (abi : impureTypeToAbiKind? q.result = some resultKind)
    (heap : H rt.heap store.host.runtime.heap am)
    (world : store.host.runtime.world = rt.world)
    (args : TraceRel (SpecValueRel am) (concreteArgs.toArray.map ConcreteValue.ofLaneValue) q.args)
    (adapter : store.host.externals = externalImplOfOracle oracle)
    (observer : ∀ c mem (seen : Option Observed),
      oracle q.name (concreteArgs.toArray.map ConcreteValue.ofLaneValue)
        store.host.runtime.heap rt.world = .ok c mem w' seen →
      services.observe oracle ((concreteExternalRequest operation resultKind
        concreteArgs.toArray).event store.host.runtime.heap store.host.runtime.world
        c.toLaneValue w') = seen)
    (imported : module.imports[id]? = some imp)
    (selected : env.funcs[id]? = some (externalFn operation resultKind))
    (arity : imp.params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 operation.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (resultArity : imp.results.length = 1) :
    ∃ (final : Wasm.Store Host) (c : ConcreteValue) (am' : AddrMap),
      targetStepWithTerminal hostedAtomic (fun s => s.host.runtime.trace)
        terminal classify module env n
        ⟨store, .running locals (.call id :: rest), frames⟩ =
        .inr ⟨final, .running { locals with values :=
          [physicalOfLane c.toLaneValue] ++ below } rest, frames⟩ ∧
      am.Extends am' ∧ H h' final.host.runtime.heap am' ∧ SpecValueRel am' c v ∧
      final.host.runtime.heap.heapCursor + heapBytes rt.heap ≤
        store.host.runtime.heap.heapCursor + heapBytes h' + requestBytes rt.heap q ∧
      final.host.externals = externalImplOfOracle oracle ∧
      final.host.runtime.world = w' ∧
      final.host.runtime.trace = store.host.runtime.trace.push
        ((concreteExternalRequest operation resultKind concreteArgs.toArray).event
          store.host.runtime.heap store.host.runtime.world c.toLaneValue w') ∧
      (final.host.runtime.trace.filterMap (services.observe oracle)) =
        (store.host.runtime.trace.filterMap (services.observe oracle)).push
          (observed m ⟨q.name,xs,r,w',report⟩) := by
  have post := admissible.preserves rt caller q o well callState v h' w' report reply
  have pair := related q rt.heap _ _ _ rt.world well typed (callState.owned.liveArgs well callState.closed) heap args
  have resources := frugal q rt.heap _ _ _ rt.world well typed (callState.owned.liveArgs well callState.closed) heap args
  rw [reply] at pair
  rcases pair with ⟨w, exhausted⟩ | ⟨c, mem, am', event, ok, _, ext, preserved, rel, obs⟩
  · exact False.elim (resources.1 v h' w' report reply room w exhausted)
  rw [ite_eq_left visible] at obs
  have observedEvent := obs xs r inputs output
  subst event
  have bound := resources.2 _ _ _ _ _ _ _ _ reply ok
  have seen := observer c mem _ ok
  let request := concreteExternalRequest operation resultKind concreteArgs.toArray
  let final := replaceRuntime store (store.host.runtime.applyExternalResponse request
    { value := c.toLaneValue, heap := mem, world := w' })
  have called : store.host.externals.call request store.host.runtime =
      .ok { value := c.toLaneValue, heap := mem, world := w' } := by
    rw [adapter]
    apply externalImplOfOracle_ok oracle request store.host.runtime c mem w'
      (some (observed m ⟨q.name,xs,r,w',report⟩))
    change oracle operation.name _ _ _ = _
    rw [name, world]
    exact ok
  have step := externalImport_targetStep_success (hostedAtomic := hostedAtomic)
    module env terminal classify id imp operation resultKind store final locals physicalArgs
    below concreteArgs c mem w' rest frames n imported selected arity stack decoded called
    (resultLane post.typed abi rel) resultArity rfl
  refine ⟨final, c, am', step, ext, preserved, rel, bound, adapter, rfl, rfl, ?_⟩
  change (store.host.runtime.trace.push
    (request.event store.host.runtime.heap store.host.runtime.world c.toLaneValue w')).filterMap _ = _
  rw [Array.filterMap_push (by simp), seen]

end FirTalos.HostedSteps
