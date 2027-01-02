module

public import FirTalos.Binary.ExternalArgumentBounds
public import FirTalos.Binary.ExternalGrowth

/-!
# Guarded external calls

A guard can reject an ordinary call before invoking the external oracle.
Every successful call therefore has the same concrete response as the
unguarded one. Panic handling is independent of the oracle.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.ExternalOracleBridge

open Lean Fir.Compiler Fir.Compiler.Contract Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.HostedSteps FirTalos.Linking.Headroom

variable {check : ArgumentGuard} {tgt : TargetOracle}

theorem call_of_guarded {req : ConcreteExternalRequest} {rt : ConcreteRuntimeState}
    {resp : ConcreteExternalResponse}
    (ok : (hostedServices.externals (guardedTarget check tgt)).call req rt = .ok resp) :
    (hostedServices.externals tgt).call req rt = .ok resp := by
  cases panic : req.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using ok
  | false =>
    cases pass : check req.name (req.args.map ConcreteValue.ofLaneValue) with
    | false => simp [hostedServices, panic, ExternalOracleReply, guardedTarget, pass] at ok
    | true => simpa only [hostedServices, panic, ExternalOracleReply, guardedTarget, pass, ↓reduceIte] using ok

theorem guarded_cursorGrow {Ext : Name → Prop} (check : ArgumentGuard)
    (grows : ExternalCallCursorGrow Ext (hostedServices.externals tgt)) :
    ExternalCallCursorGrow Ext (hostedServices.externals (guardedTarget check tgt)) := by
  intro req rt resp member ok
  exact grows member (call_of_guarded ok)

theorem guarded_observe_none {e : ConcreteExternalEvent} (check : ArgumentGuard)
    (silent : hostedServices.observe tgt e = none) :
    hostedServices.observe (guardedTarget check tgt) e = none := by
  cases panic : e.isPanicCore with
  | true => simpa only [hostedServices, panic, ↓reduceIte] using silent
  | false =>
    cases pass : check e.name (e.args.map ConcreteValue.ofLaneValue) with
    | false => simp [hostedServices, panic, guardedTarget, pass]
    | true => simpa only [hostedServices, panic, guardedTarget, pass, ↓reduceIte] using silent

/-- A returning ordinary call has passed the guard on exactly the decoded
arguments, before the leaf host can truncate a word. -/
theorem guard_of_return {a a' : Wasm.Store Host} {op : ExternalOperation}
    {kind : Fir.Wasm.AbiKind} {args vs : List Wasm.Value} {lanes : List LaneValue}
    (pinned : a.host.externals = hostedServices.externals (guardedTarget check tgt))
    (ordinary : op.isPanicCore = false)
    (decoded : decodePhysicalLanes 0 op.signature.params.toList args = .ok lanes)
    (ran : (externalFn op kind).invoke a args = .Return vs a') :
    check op.name (lanes.toArray.map ConcreteValue.ofLaneValue) = true := by
  cases pass : check op.name (lanes.toArray.map ConcreteValue.ofLaneValue) with
  | true => rfl
  | false =>
    have refused : a.host.externals.call (concreteExternalRequest op kind lanes.toArray)
        a.host.runtime = .error (.source (.externalFailure op.name "noncanonical scalar argument")) := by
      rw [pinned]
      simp only [hostedServices, concreteExternalRequest, ordinary, Bool.false_eq_true,
        ↓reduceIte, ExternalOracleReply, guardedTarget, pass]
    simp [externalFn, externalStep, decoded, ConcreteExternalImpl.invoke, refused, trap] at ran

end FirTalos.Binary.ExternalOracleBridge
