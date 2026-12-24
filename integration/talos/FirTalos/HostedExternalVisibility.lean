import FirTalos.HostedOracleBridge
import Fir.Compiler.Simulation.Paths

/-!
# Visibility of external-call trace extensions

The hosted external function records every successful concrete call. The
source contract projects away private events without reports, so exact trace
relations cannot survive those calls even when their results and stores
otherwise match. Public calls and reported events extend both projections.
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm.Concrete FirTalos.Concrete

variable {services : HostServices} {oracle : TargetOracle}

private theorem traceRel_push
    {A B : Type} {rel : A → B → Prop}
    {left : Array A} {right : Array B} {a : A} {b : B}
    (related : TraceRel rel left right) (last : rel a b) :
    TraceRel rel (left.push a) (right.push b) := by
  refine ⟨by simp [related.1], ?_⟩
  intro i leftBound rightBound
  by_cases old : i < left.size
  · have rightOld : i < right.size := by rw [← related.1]; exact old
    simpa only [Array.getElem_push, dite_eq_left old, dite_eq_left rightOld] using
      related.2 i old rightOld
  · have atEnd : i = left.size := by
      rw [Array.size_push] at leftBound
      omega
    subst i
    have leftLast : (left.push a)[left.size] = a := Array.getElem_push_eq
    have sameLength := related.1
    have notRight : ¬ left.size < right.size := by omega
    have rightLast : (right.push b)[left.size] = b := by
      rw [Array.getElem_push]
      simp [notRight]
    rw [leftLast, rightLast]
    exact last

/-- Appending a public source event and its observed concrete event preserves
an exact trace relation. -/
theorem traceRel_pushVisible
    {m : Spec.Module} {sourceTrace : Array (Spec.Event .bits32)}
    {targetTrace : Array ConcreteExternalEvent}
    {sourceEvent : Spec.Event .bits32} {targetEvent : ConcreteExternalEvent}
    (related : TraceRel (fun e o => services.observe oracle e = o)
      targetTrace (publicObservedTrace m sourceTrace))
    (visible : Spec.isPublic m sourceEvent = true)
    (observation : services.observe oracle targetEvent = observed m sourceEvent) :
    TraceRel (fun e o => services.observe oracle e = o)
      (targetTrace.push targetEvent)
      (publicObservedTrace m (sourceTrace.push sourceEvent)) := by
  have projected : publicObservedTrace m (sourceTrace.push sourceEvent) =
      (publicObservedTrace m sourceTrace).push (observed m sourceEvent) := by
    simp [publicObservedTrace, Spec.publicTrace, visible, Array.map_push]
  rw [projected]
  exact traceRel_push related observation

/-- The external oracle law supplies the last-event observation needed by
`traceRel_pushVisible`, for the concrete request and successful reply used by
the actual imported function. -/
theorem traceRel_pushPublicExternalReply
    {m : Spec.Module} {sourceTrace : Array (Spec.Event .bits32)}
    {targetTrace : Array ConcreteExternalEvent}
    {sourceEvent : Spec.Event .bits32} {request : ConcreteExternalRequest}
    {runtime : ConcreteRuntimeState} {value : ConcreteValue}
    {heap : MemoryState} {world : Nat} {observation : Observed}
    (related : TraceRel (fun e o => services.observe oracle e = o)
      targetTrace (publicObservedTrace m sourceTrace))
    (visible : Spec.isPublic m sourceEvent = true)
    (observer : ExternalOracleObservationLaw services oracle)
    (reply : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
        runtime.heap runtime.world = .ok value heap world (some observation))
    (sameObservation : observation = observed m sourceEvent) :
    TraceRel (fun e o => services.observe oracle e = o)
      (targetTrace.push (request.event value.toLaneValue world))
      (publicObservedTrace m (sourceTrace.push sourceEvent)) := by
  apply traceRel_pushVisible related visible
  exact (observer request runtime value heap world observation reply).trans sameObservation

/-- A well-formed successful private request without a report produces a
source event removed by `publicObservedTrace`. -/
theorem privateNoReportEvent_isPrivate
    {m : Spec.Module} {q : Spec.Request .bits32}
    {sourceEvent : Spec.Event .bits32}
    (well : q.wellFormed m) (privateIO : q.publicIO = false)
    (name : sourceEvent.name = q.name) (noReport : sourceEvent.report? = none) :
    Spec.isPublic m sourceEvent = false := by
  rcases well with ⟨notPanic, decl, found, external, _, _, publicIO, _, _⟩
  simp [Spec.isPublic, name, found, external, notPanic, publicIO, privateIO, noReport]

/-- Exact length obstruction for a concrete successful external call on the
private, no-report source path. The starting trace relation is arbitrary; the
concrete import's appended event makes its target side one element longer
while the source projection is unchanged. -/
theorem traceRel_privateNoReport_externalObstruction
    {m : Spec.Module} {q : Spec.Request .bits32}
    {sourceTrace : Array (Spec.Event .bits32)}
    {targetTrace : Array ConcreteExternalEvent}
    {sourceEvent : Spec.Event .bits32} {request : ConcreteExternalRequest}
    {value : ConcreteValue} {world : Nat}
    (related : TraceRel (fun e o => services.observe oracle e = o)
      targetTrace (publicObservedTrace m sourceTrace))
    (well : q.wellFormed m) (privateIO : q.publicIO = false)
    (name : sourceEvent.name = q.name) (noReport : sourceEvent.report? = none) :
    ¬ TraceRel (fun e o => services.observe oracle e = o)
      (targetTrace.push (request.event value.toLaneValue world))
      (publicObservedTrace m (sourceTrace.push sourceEvent)) := by
  have hidden := privateNoReportEvent_isPrivate well privateIO name noReport
  have projected : publicObservedTrace m (sourceTrace.push sourceEvent) =
      publicObservedTrace m sourceTrace := by
    simp [publicObservedTrace, Spec.publicTrace, hidden]
  intro after
  have length := after.1
  rw [projected] at length
  rw [Array.size_push] at length
  have sameLength := related.1
  omega

end FirTalos.HostedSteps
