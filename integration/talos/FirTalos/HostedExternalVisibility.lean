import FirTalos.HostedOracleBridge
import Fir.Compiler.Simulation.Paths

/-!
# Visibility of external-call trace extensions

The hosted external function records every successful concrete call. The
public projection skips private calls without reports. Public calls and
reported events each append one observation, preserving its order.
-/

namespace FirTalos.HostedSteps

open Lean Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm.Concrete FirTalos.Concrete

variable {services : HostServices} {oracle : TargetOracle}

/-- The same projection used by `rawAt` preserves the public prefix when the
concrete service identifies the optional observation of the new event. -/
theorem traceRel_pushObserved
    {m : Spec.Module} {sourceTrace : Array (Spec.Event .bits32)}
    {targetTrace : Array ConcreteExternalEvent}
    {sourceEvent : Spec.Event .bits32} {targetEvent : ConcreteExternalEvent}
    (related : TraceRel Eq (targetTrace.filterMap (services.observe oracle))
      (publicObservedTrace m sourceTrace))
    (observation : services.observe oracle targetEvent =
      if Spec.isPublic m sourceEvent then some (observed m sourceEvent) else none) :
    TraceRel Eq ((targetTrace.push targetEvent).filterMap (services.observe oracle))
      (publicObservedTrace m (sourceTrace.push sourceEvent)) := by
  have aligned := Array.ext related.1 related.2
  rw [Array.filterMap_push (by simp), observation, aligned]
  cases visible : Spec.isPublic m sourceEvent <;>
    simp [publicObservedTrace, Spec.publicTrace, visible, Array.map_push, TraceRel.refl]

/-- The oracle reply determines whether the import extends the public trace.
This covers both a hidden successful call and a public call or report. -/
theorem traceRel_pushExternalReply
    {m : Spec.Module} {sourceTrace : Array (Spec.Event .bits32)}
    {targetTrace : Array ConcreteExternalEvent}
    {sourceEvent : Spec.Event .bits32} {request : ConcreteExternalRequest}
    {runtime : ConcreteRuntimeState} {value : ConcreteValue}
    {heap : MemoryState} {world : Nat} {observation : Option Observed}
    (related : TraceRel Eq (targetTrace.filterMap (services.observe oracle))
      (publicObservedTrace m sourceTrace))
    (observer : ExternalOracleObservationAt services oracle request runtime)
    (reply : oracle request.name (request.args.map ConcreteValue.ofLaneValue)
        runtime.heap runtime.world = .ok value heap world observation)
    (sameObservation : observation =
      if Spec.isPublic m sourceEvent then some (observed m sourceEvent) else none) :
    TraceRel Eq ((targetTrace.push (request.event value.toLaneValue world)).filterMap
      (services.observe oracle)) (publicObservedTrace m (sourceTrace.push sourceEvent)) := by
  exact traceRel_pushObserved related
    ((observer value heap world observation reply).trans sameObservation)

/- Regression for FIR-BUG-wasm-none-silent-private-event. The source
entry is a nullary lazy declaration. Both executions record the actual
import once and return 90, even when the public trace is empty. -/
private def checkImportProjection (io : Bool) (report : Option String) : Bool :=
  let m := Spec.Module.ofProgram InterpreterExamples.externalProgram
    (fun n => if n == `main then { initClass := .closedLazy } else { publicIO := io })
  let source : Spec.ExternalOracle .bits32 := fun _ h w => .ok (.scalar (.uint64 90)) h w report
  let project := fun e : ConcreteExternalEvent =>
    if io then some (Observed.io {echoSpecEvent e.worldAfter with report? := report})
    else report.map Observed.report
  let target : TargetOracle := fun _ _ mem w =>
    .ok (.word64 90) mem w (project (echoConcreteEvent w))
  let start := collisionExternalStore 17
  let store := { start with host := { start.host with externals := externalImplOfOracle target } }
  let outcome := Wasm.run 100 collisionExternalTarget
    ((collisionExternalTarget.findExport "main").getD 0) store [] collisionExternalHosts.env
  match Spec.atTime m (Spec.stickyRcPolicy .bits32) source
      (Spec.start m `main #[] {world := 17}) 12, outcome with
  | .inl (.terminates raw 17 (.scalar (.uint64 90))), .Success [.i64 result] final =>
    let rt := final.host.runtime
    result == 90 && rt.world == 17 && raw.size == 1 && rt.trace.size == 1 &&
      raw[0]?.any (fun e => e.name == `external && e.worldAfter == 17) &&
      rt.trace[0]?.any (fun e => e.name == `external && e.worldAfter == 17) &&
      match (publicObservedTrace m raw).toList, (rt.trace.filterMap project).toList with
      | [], [] => !io && report.isNone
      | [.io a], [.io b] => io && a.name == `external && b.name == `external &&
          a.worldAfter == 17 && b.worldAfter == 17 && a.report? == report && b.report? == report
      | [.report a], [.report b] => !io && some a == report && some b == report
      | _, _ => false
  | _, _ => false

#guard checkImportProjection false none
#guard checkImportProjection false (some "notice")
#guard checkImportProjection true none
#guard checkImportProjection true (some "notice")

end FirTalos.HostedSteps
