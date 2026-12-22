import FirBlueprint.Targets.Relay
import FirBlueprint.Targets.NameSpelling
import Fir.Compiler.LCNF.Reify

/-! Capture a genuine saved call. The proof uses its reified LCNF. The
runner controls separately test the budgets, trace and returned bits. -/

open Lean Lean.Compiler Lean.Elab Command Fir.LeanIR Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete
open FirBlueprint.Targets.UnifiedFragment Fir.FirstRequest

namespace RelayCaller

@[extern "fir_request_word"] opaque tick (x : UInt64) : UInt64
@[noinline] def helper (x : UInt64) : UInt64 := tick x
@[noinline] def ask (x : UInt64) : UInt64 := helper x

run_cmd do
  let a ← liftCoreM <| withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``ask
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact `RelayCaller.prog a

private noncomputable def mainD := (prog.findDecl? ``ask).get (by rfl)
private noncomputable def helperD := (prog.findDecl? ``helper).get (by rfl)
private noncomputable def tickD := (prog.findDecl? ``tick).get (by rfl)

private def first? (d : LCNF.Decl .impure) : Option (LCNF.LetDecl .impure) :=
  match d.value with
  | .code (.let site _) => some site
  | _ => none

attribute [local cbv_eval] FirBlueprint.Targets.NameSpelling.toString_eval
set_option maxRecDepth 7800
set_option maxHeartbeats 3800000

private theorem calls : Chain prog ``tick tickD ``ask 1 := by
  let outer : Forwarder prog ``ask ``helper :=
    ⟨mainD, mainD.params[0]'(by decide), (first? mainD).get (by rfl), rfl, rfl,
      by cbv, by cbv; simp, rfl, rfl⟩
  let inner : Forwarder prog ``helper ``tick :=
    ⟨helperD, helperD.params[0]'(by decide), (first? helperD).get (by rfl), rfl, rfl,
      by cbv, by cbv; simp, rfl, rfl⟩
  let metadata := (match tickD.value with
    | .extern m => some m
    | _ => none).get (by rfl)
  exact .via outer (.leaf inner rfl ⟨⟨metadata, rfl⟩, by cbv⟩)

theorem compiled :
    ∃ c, checkUnifiedCompilation prog = .ok c ∧ Relays prog c ``ask ``tick tickD 1 := by
  have good : (checkUnifiedCompilation prog).toOption.isSome = true := by cbv
  cases ok : checkUnifiedCompilation prog with
  | error err => rw [ok] at good; contradiction
  | ok c => exact ⟨c, rfl, calls.checked (by cbv) ok⟩

-- Refuse a second request, a call using the wrong name or a stale argument.
private def source (x y : UInt64) : ExternalImpl where
  call q rt :=
    if q.name == ``tick && q.args == words x && rt.trace.isEmpty then .ok (reply y 7 rt)
    else .error (.externalFailure q.name "unexpected request")

private def sent (args : Array LaneValue) (x : UInt64) : Bool :=
  match args.toList with
  | [.word64 z] => x == z
  | _ => false

private def host (x y : UInt64) : ConcreteExternalImpl where
  call q rt :=
    if q.name == ``tick && sent q.args x && rt.trace.isEmpty then
      .ok (concreteReply y 7 rt)
    else .error (.source (.externalFailure q.name "unexpected request"))

run_cmd do
  let p ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition `RelayCaller.prog
  let .ok c := checkUnifiedCompilation p | throwError "forwarding program rejected"
  let m := c.target.wasmModule
  let some i := m.findExport (toString ``ask) | throwError "missing forwarding export"
  for (x, y) in [(90, 91), (90, 92), (0, 0xffffffffffffffff), (0x8000000000000000, 0)] do
    let runSource := fun fuel => runProgram fuel (source x y) p ``ask (words x)
    let st := initialStore c.symbolic m (host x y)
    let runTarget := fun gas => _root_.Wasm.run gas m i st [.i64 x] c.hosts.env
    let .outOfFuel _ := runSource 9 | throwError "missing a source continuation"
    let .OutOfFuel := runTarget 1 | throwError "missing the internal call"
    for extra in [0, 5] do
      let .done obs := runSource (10+extra) | throwError "source did not return"
      unless obs.outcome == .returned (.scalar (.uint64 y)) && obs.world == 7 &&
          obs.trace == #[⟨``tick, words x, .scalar (.uint64 y)⟩] do
        throwError "wrong source reply, world or trace"
      let .Success [.i64 actual] after := runTarget (2+extra) | throwError "target did not return"
      let [⟨name, ks, args, kind, .word64 replyBits⟩] := after.host.runtime.trace.toList
        | throwError "expected exactly one word reply"
      unless actual == y && after.host.runtime.world == 7 && name == ``tick &&
          ks == #[.uint64] && kind == .uint64 && sent args x && replyBits == y do
        throwError "wrong target reply, world or trace"

  -- Same call, same event, wrong return. A theorem that allowed arbitrary
  -- tails would be false even when there is only one host interaction.
  let some d := p.findDecl? ``ask | throwError "missing caller"
  let some site := first? d | throwError "missing call"
  let some arg := d.params[0]? | throwError "missing argument"
  let stale := {d with value := .code (.let site (.return arg.fvarId))}
  let other : ImpureProgram := ⟨p.decls.map fun dec => if dec.name == d.name then stale else dec⟩
  let .ok alt := checkUnifiedCompilation other | throwError "stale return did not compile"
  let .done obs := runProgram 10 (source 90 91) other ``ask (words 90)
    | throwError "stale source did not return"
  unless obs.outcome == .returned (.scalar (.uint64 90)) &&
      obs.trace == #[⟨``tick, words 90, .scalar (.uint64 91)⟩] do
    throwError "stale source should return the input after the request"
  let m' := alt.target.wasmModule
  let some i' := m'.findExport (toString ``ask) | throwError "missing stale export"
  let .Success [.i64 90] after := _root_.Wasm.run 2 m' i'
      (initialStore alt.symbolic m' (host 90 91)) [.i64 90] alt.hosts.env
    | throwError "stale target should return the input"
  let [⟨name, _, args, _, .word64 91⟩] := after.host.runtime.trace.toList
    | throwError "missing stale program event"
  unless name == ``tick && sent args 90 && after.host.runtime.world == 7 do
    throwError "wrong host observation in stale program"

end RelayCaller
