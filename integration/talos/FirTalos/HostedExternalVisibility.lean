module

public import FirTalos.HostedOracleBridge
public import Fir.Compiler.Simulation.Paths
meta import FirTalos.HostedOracleBridge
meta import Fir.Compiler.Simulation.Paths

/-!
# Visibility of external-call trace extensions

The hosted external function records every successful concrete call. The
public projection skips private calls without reports. Public calls and
reported events each append one observation, preserving its order.
-/

@[expose] public section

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
    TraceRel Eq ((targetTrace.push (request.event runtime.heap runtime.world value.toLaneValue world)).filterMap
      (services.observe oracle)) (publicObservedTrace m (sourceTrace.push sourceEvent)) := by
  exact traceRel_pushObserved related
    ((observer value heap world observation reply).trans sameObservation)

/- Regression for FIR-BUG-wasm-none-silent-private-event. The source
entry is a nullary lazy declaration. Both executions record the actual
import once and return 90, even when the public trace is empty. -/
private def checkImportProjection (io : Bool) (report : Option String) : Bool := Id.run do
  let m := Spec.Module.ofProgram InterpreterExamples.externalProgram
    (fun n => if n == `main then { initClass := .closedLazy } else { publicIO := io })
  let source : Spec.ExternalOracle .bits32 := fun _ h w => .ok (.scalar (.uint64 90)) h w report
  let project := fun e : ConcreteExternalEvent =>
    if io then some (Observed.io {echoSpecEvent e.worldAfter with report? := report})
    else report.map Observed.report
  let target : TargetOracle := fun _ _ mem w =>
    .ok (.word64 90) mem w (project (echoConcreteEvent mem w w))
  let .ok () := Spec.checkTier1Ownership .bits32 m `main | return false
  let .ok art := FirTalos.hostedBackend.compile m.program #[`main] | return false
  let some (exp, _) := FirTalos.hostedLookupExport art `main | return false
  let .ok hosts := FirTalos.Concrete.resolveHosts art.symbolic | return false
  let some fn := art.adapted.wasmModule.funcs[exp.sourceIndex]? | return false
  let init : TargetInit := ⟨#[], [], ⟨MemoryState.initial, []⟩, 17⟩
  let store := initializeInstance art init (externalImplOfOracle target)
  if store.host.failure?.isSome then return false
  let machine := returnMachine (readInstance art init) (fun _ _ => .goesWrong #[])
    art.adapted.wasmModule hosts.env
  let .inl (.terminates raw 17 (.scalar (.uint64 90))) := Spec.atTime m
    (Spec.stickyRcPolicy .bits32) source (Spec.start m `main #[] {world := 17}) 12 | return false
  let .inl (.terminates rawT 17 ⟨_, .word64 result⟩) :=
    FirTalos.GenericTargetMachine.atTime machine (entryFrame store fn init) 128 | return false
  let [e] := raw.toList | return false
  let [t] := rawT.toList | return false
  let [.scalar (.uint64 90)] := e.args.toList | return false
  let .scalar (.uint64 90) := e.result | return false
  let [.word64 input] := t.args.toList | return false
  let .word64 output := t.result | return false
  return input == 90 && output == 90 && result == 90 &&
    e.name == `external && e.worldAfter == 17 && e.report? == report &&
    t.name == `external && t.worldAfter == 17 &&
    match (publicObservedTrace m raw).toList, (rawT.filterMap project).toList with
    | [], [] => !io && report.isNone
    | [.io a], [.io b] => io && a.name == `external && b.name == `external &&
        a.worldAfter == 17 && b.worldAfter == 17 && a.report? == report && b.report? == report
    | [.report a], [.report b] => !io && some a == report && some b == report
    | _, _ => false

#guard checkImportProjection false none
#guard checkImportProjection false (some "notice")
#guard checkImportProjection true none
#guard checkImportProjection true (some "notice")

end FirTalos.HostedSteps
