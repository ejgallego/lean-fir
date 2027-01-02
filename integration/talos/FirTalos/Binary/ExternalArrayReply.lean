module

public import Fir.Compiler.ArrayHost
public import FirTalos.Binary.ExternalLiveGuard
public import FirTalos.Binary.ExternalOperations
public import FirTalos.Binary.LinkerPartialApply
public import FirTalos.Binary.LinkerSameMemory
import all FirTalos.Binary.LinkerPartialApply

/-!
# Outcomes of a hosted array read

A normal return carries the live arguments for the corresponding source
read. A refused read cannot be classified as resource exhaustion.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.Binary.ExternalOracleBridge

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps

private theorem arrayAnswer_not_exhausted {s : MemoryState} {w : Nat} {r : Found ConcreteValue}
    {wit : ExhaustionWitness} : arrayAnswer s w r ≠ .exhausted wit := by
  cases r with
  | count n word =>
    cases word
    · by_cases fits : n ≤ maxImmediatePayload <;> simp [arrayAnswer, fits]
    · simp [arrayAnswer]
  | item loan value report =>
    cases loan
    · cases value with
      | word32 a =>
        cases inc : incrementReference s a 1 true <;> simp [arrayAnswer, inc]
      | _ => simp [arrayAnswer]
    · simp [arrayAnswer]

theorem arrayHost_not_exhausted (m : Spec.Module) (name : Name)
    (args : Array ConcreteValue) (s : MemoryState) (w : Nat) (wit : ExhaustionWitness) :
    arrayHost m name args s w ≠ .exhausted wit := by
  unfold arrayHost
  split <;> simp
  split <;> try simp
  split <;> try simp
  split <;> try simp
  exact arrayAnswer_not_exhausted

theorem arraySize_liveCall_response_of_return
    {m : Spec.Module} {tables : ClosureTables}
    {a a' : Wasm.Store Host} {op : ExternalOperation} {kind : AbiKind}
    {args vs : List Wasm.Value}
    (pinned : a.host.externals = hostedServices.externals (liveTarget m tables (arrayHost m)))
    (name : op.name = `Array.size) (ordinary : op.isPanicCore = false)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    ∃ (lanes : List LaneValue) (x : ConcreteValue) (heap : MemoryState)
      (world : Nat) (obs : Option Observed) (ev : ConcreteExternalEvent),
      decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes ∧
      arrayHost m `Array.size (lanes.map ConcreteValue.ofLaneValue).toArray
        a.host.runtime.heap a.host.runtime.world = .ok x heap world obs ∧
      LiveCall m tables `Array.size (lanes.map ConcreteValue.ofLaneValue).toArray
        a.host.runtime.heap ∧
      ev = (concreteExternalRequest op kind lanes.toArray).event
        a.host.runtime.heap a.host.runtime.world x.toLaneValue world ∧
      a' = replaceRuntime a (a.host.runtime.applyExternalResponse
        (concreteExternalRequest op kind lanes.toArray)
        { value := x.toLaneValue, heap, world }) ∧
      vs = [physicalOfLane x.toLaneValue] := by
  have ret := ran
  change externalStep op kind a args = .Return vs a' at ret
  unfold externalStep at ret
  cases decoded : decodePhysicalLanes 0 op.signature.params.toList args with
  | error failure =>
    simp only [decoded] at ret
    cases ret
  | ok lanes =>
    rw [decoded] at ret
    let req := concreteExternalRequest op kind lanes.toArray
    cases called : a.host.externals.call req a.host.runtime with
    | error failure =>
      simp [ConcreteExternalImpl.invoke, req, called] at ret
      cases ret
    | ok response =>
      have callGuarded :
          (hostedServices.externals (liveTarget m tables (arrayHost m))).call req a.host.runtime =
            .ok response := by
        rw [← pinned]
        exact called
      have callPlain := call_of_live (tgt := arrayHost m) callGuarded
      have hPlain := callPlain
      simp [hostedServices, ExternalOracleReply, req, concreteExternalRequest, ordinary] at hPlain
      have targetAnswer :
          ∃ x : ConcreteValue, ∃ heap : MemoryState, ∃ world : Nat, ∃ obs : Option Observed,
            arrayHost m op.name (lanes.map ConcreteValue.ofLaneValue).toArray
              a.host.runtime.heap a.host.runtime.world = .ok x heap world obs ∧
            response = { value := x.toLaneValue, heap, world } := by
        cases answer : arrayHost m op.name (lanes.map ConcreteValue.ofLaneValue).toArray
            a.host.runtime.heap a.host.runtime.world with
        | ok x heap world obs =>
          rw [answer] at hPlain
          simp only [Except.ok.injEq] at hPlain
          refine ⟨x, heap, world, obs, rfl, ?_⟩
          exact hPlain.symm
        | refuse reason => simp [answer] at hPlain
        | panic message => simp [answer] at hPlain
        | exhausted witness => simp [answer] at hPlain
      obtain ⟨x, heap, world, obs, answer, responseEq⟩ := targetAnswer
      subst response
      have laneMatches : (x.toLaneValue.valueType == kind.valueType) = true := by
        cases condition : (x.toLaneValue.valueType == kind.valueType) with
        | false =>
          simp [ConcreteExternalImpl.invoke, req, called, condition] at ret
          cases ret
        | true => rfl
      have expected := externalFn_invoke_of_oracle_success op kind a args lanes
        x heap world decoded called laneMatches
      have same := ran.symm.trans expected
      injection same with values store
      have liveOp : LiveCall m tables op.name
          (lanes.map ConcreteValue.ofLaneValue).toArray a.host.runtime.heap :=
        by simpa using live_of_return (tgt := arrayHost m) pinned ordinary decoded ran
      have live : LiveCall m tables `Array.size
          (lanes.map ConcreteValue.ofLaneValue).toArray a.host.runtime.heap := by
        simpa [name] using liveOp
      refine ⟨lanes, x, heap, world, obs,
        (concreteExternalRequest op kind lanes.toArray).event
          a.host.runtime.heap a.host.runtime.world x.toLaneValue world,
        rfl, (by simpa [name] using answer), live, rfl, ?_, ?_⟩
      · simpa [req] using store
      · simpa using values

end FirTalos.Binary.ExternalOracleBridge

namespace FirTalos.Linking
open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Primitives
open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.HostedTrace
open FirTalos.Binary.ExternalOracleBridge
open private decodePhysicalLanes_error_not_oom from FirTalos.Binary.LinkerPartialApply

/-- A physical trap cannot report exhaustion when the ordinary oracle
cannot exhaust on the selected external. This includes decoder failures. -/
theorem ScalarStore.readFault {tgt : TargetOracle}
    {start g : Nat} {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop} {op : ExternalOperation} {kind : AbiKind}
    (store : ScalarStore tgt start g R ends) (hNotPanic : op.isPanicCore = false)
    (safe : ∀ xs s w witness, tgt op.name xs s w ≠ .exhausted witness) :
    ReadFault R ends (externalFn op kind) := by
  intro a b args a' msg rel hTrap endAt
  have hExt := store.pinned rel
  have hEx := store.exhausted _ endAt
  simp only [externalFn, externalStep] at hTrap
  cases hLanes : decodePhysicalLanes 0 op.signature.params.toList args with
  | error e =>
    rw [hLanes] at hTrap
    cases hTrap
    obtain ⟨one, two⟩ := decodePhysicalLanes_error_not_oom _ _ _ _ hLanes
    rcases hEx with ⟨n, eq⟩ | ⟨w, eq⟩
    · exact one n (Option.some.inj eq)
    · exact two w (Option.some.inj eq)
  | ok lanes =>
    rw [hLanes] at hTrap
    dsimp only at hTrap
    unfold ConcreteExternalImpl.invoke at hTrap
    cases hCall : a.host.externals.call (concreteExternalRequest op kind lanes.toArray) a.host.runtime with
    | error e =>
      rw [hCall] at hTrap
      cases hTrap
      rw [hExt] at hCall
      have hPC : (concreteExternalRequest op kind lanes.toArray).isPanicCore = false := hNotPanic
      simp only [hostedServices, hPC, Bool.false_eq_true, ↓reduceIte] at hCall
      cases hRep : ExternalOracleReply tgt
          (concreteExternalRequest op kind lanes.toArray) a.host.runtime with
      | ok _ _ _ _ => rw [hRep] at hCall; cases hCall
      | refuse r =>
        rw [hRep] at hCall; cases hCall
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq
      | panic m =>
        rw [hRep] at hCall; cases hCall
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp [ConcreteError.toTrap] at hEq
      | exhausted wit =>
        exact safe _ _ _ _ hRep
    | ok resp =>
      rw [hCall] at hTrap
      simp only [bind, Except.bind, pure, Except.pure] at hTrap
      split at hTrap
      · cases hTrap
      · cases hTrap
        rcases hEx with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> simp at hEq

theorem array_readFault {mod : Spec.Module} {tables : ClosureTables}
    {start g : Nat} {R : Store Host → Store Unit → Prop}
    {ends : Store Host → Prop} {op : ExternalOperation} {kind : AbiKind}
    (store : ScalarStore (liveTarget mod tables (arrayHost mod)) start g R ends)
    (ordinary : op.isPanicCore = false) :
    ReadFault R ends (externalFn op kind) := by
  apply store.readFault ordinary
  intro xs s w witness
  unfold liveTarget
  split
  · exact arrayHost_not_exhausted mod _ _ _ _ _
  · exact fun bad => by cases bad

end FirTalos.Linking
