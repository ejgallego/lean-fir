import FirBlueprint.Targets.Relay
import FirBlueprint.Targets.ScalarRouting.Visible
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

private theorem built : ∃ c, checkUnifiedCompilation prog = .ok c := by
  have good : (checkUnifiedCompilation prog).toOption.isSome = true := by cbv
  cases ok : checkUnifiedCompilation prog with
  | error err => rw [ok] at good; contradiction
  | ok c => exact ⟨c, rfl⟩

theorem compiled :
    ∃ c, checkUnifiedCompilation prog = .ok c ∧ Relays prog c ``ask ``tick tickD 1 := by
  obtain ⟨c, ok⟩ := built
  exact ⟨c, ok, calls.checked (by cbv) ok⟩

open FirTalos.Correctness Fir.Scalar
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry

-- These are clients of the general simulation. Only the reified program
-- and the compiler result are shared with the forwarding test above.
private noncomputable def body : LCNF.Code .impure :=
  (match mainD.value with | .code code => some code | _ => none).get (by rfl)

private theorem admits : Visible.Supported prog := .ofChecked (by cbv)
private theorem abi : effectiveDeclarationResultKind? mainD = some .uint64 := by cbv
private theorem fresh (x : UInt64) : freshInputs? prog mainD (words x) = some [.i64 x] := by
  have kinds : declarationParameterKinds? prog mainD = some #[.uint64] := by cbv
  rw [freshInputs?, kinds]; rfl

private def give (y : UInt64) (world : Nat) : ExternalImpl where
  call _ rt := .ok (reply y world rt)

private def serve (y : UInt64) (world : Nat) : ConcreteExternalImpl where
  call _ rt := .ok (concreteReply y world rt)

/-- A refusing provider still reaches the actual import under two binds.
No premise about the target provider is needed. -/
theorem refusal :
    ∃ c idx fn, checkUnifiedCompilation prog = .ok c ∧ Export c ``ask idx fn ∧ ∀ x provider,
      ∃ u n v, ExecSteps rejectExternals 4 (initialState prog ``ask (words x)) u ∧
        FinitePath (StructuredWasmStep c.target.wasmModule c.hosts.env) n
          (StructuredWasmState.functionEntry fn
            (initialStore c.symbolic c.target.wasmModule provider) [.i64 x]) v ∧
        u.runtime = {} ∧ u.frames.length = 2 ∧
        (∃ q : PendingImport prog c.symbolic c.target c.hosts rejectExternals
          .uint64 (witness c) u v, q.callee = tickD ∧ q.x = x) ∧
        ∃ fault, executeStep rejectExternals u = .done (observe u (.fault fault)) := by
  obtain ⟨c, ok⟩ := built
  obtain ⟨_, idx, fn, _, _, result, row, _, enter⟩ :=
    Visible.start (e := ``ask) (d := mainD) (body := body) admits ok
      rfl rfl (by decide) (by rw [abi]; simp)
  cases Option.some.inj (abi.symm.trans result)
  refine ⟨c, idx, fn, ok, row, ?_⟩
  intro x provider
  obtain ⟨_, s, first, _, _, initial⟩ := enter _ _ (fresh x) provider rejectExternals
  let a := initialState prog ``ask (words x)
  let b := match coreStep a with | .next b => b | _ => a
  let u := match run 3 rejectExternals b with | .outOfFuel b => b | _ => a
  have entry : coreStep a = .next b := by simp only [a, b]; cbv
  have stateEq := CoreResult.next.inj (entry.symm.trans first)
  subst s
  have steps : ExecSteps rejectExternals 3 b u :=
    FirBlueprint.Targets.SourceFuel.exhausted_iff.mp (by simp only [u, b, a]; cbv)
  have law : Visible.Answers prog ``ask (words x) rejectExternals provider (witness c) := by
    intro _ _ _ _ _ _ _ _ _ _ called; cases called
  obtain ⟨n, v, path, linked, _⟩ := initial.cut admits law steps
  have ctrl : u.control = .invokeName ``tick (words x) := by simp only [u, b, a]; cbv
  have service : WordExternal tickD := by
    let metadata := (match tickD.value with | .extern m => some m | _ => none).get (by rfl)
    exact ⟨⟨metadata, rfl⟩, by cbv⟩
  obtain ⟨q, d, arg⟩ := linked.offered ctrl rfl service
  refine ⟨u, n, v, .step (executeStep_of_coreStep_next rejectExternals entry) steps,
    path, ?_, ?_, ⟨q, d, arg⟩, _, q.refused (source := rejectExternals) rfl⟩ <;>
      simp only [u, b, a] <;> cbv

private theorem matchesAll {x y world w} :
    Visible.Answers prog ``ask (words x) (give y world) (serve y world) w := by
  intro _ _ _ _ _ _ _ _ _ _ called _
  exact ⟨y, world, (Except.ok.inj called).symm, rfl⟩

/-- The shared simulation and readback return the supplied reply through
both bind frames, for any payload, response and new world. -/
theorem throughCallers :
    ∃ c idx fn, checkUnifiedCompilation prog = .ok c ∧ Export c ``ask idx fn ∧ ∀ x y world,
      let st := initialStore c.symbolic c.target.wasmModule (serve y world)
      ∃ (final : Wasm.Store Host), ∃ limit, final.host.runtime.world = world ∧
        (∃ w, ConcreteTraceRel w final.host.runtime.trace
          #[⟨``tick, words x, .scalar (.uint64 y)⟩]) ∧
        ∀ gas ≥ limit, _root_.Wasm.run gas c.target.wasmModule idx st [.i64 x] c.hosts.env =
          .Success [.i64 y] final := by
  obtain ⟨c, compiled⟩ := built
  obtain ⟨_, idx, fn, _, _, result, row, single, enter⟩ :=
    Visible.start (e := ``ask) (d := mainD) (body := body) admits compiled
      rfl rfl (by decide) (by rw [abi]; simp)
  cases Option.some.inj (abi.symm.trans result)
  refine ⟨c, idx, fn, compiled, row, ?_⟩
  intro x y world st
  obtain ⟨arity, s, first, _, _, initial⟩ := enter _ _ (fresh x) (serve y world) (give y world)
  let obs : Observation := ⟨.returned (.scalar (.uint64 y)), [], world,
    #[⟨``tick, words x, .scalar (.uint64 y)⟩]⟩
  have src : runProgram 10 (give y world) prog ``ask (words x) = .done obs := by
    simp only [obs]; cbv
  have step := executeStep_of_coreStep_next (give y world) first
  rw [runProgram, Fir.LeanIR.Impure.run, step] at src
  obtain ⟨last, target, _, seen, raw, _, post, limit, high⟩ :=
    Visible.returned compiled row single arity admits matchesAll initial
      (run_done_sound _ _ 9 _ src) (value := .scalar (.uint64 y)) rfl
  obtain ⟨w, phys, related, _, value, equal⟩ := post
  have actual := physicalWord value
  have returned : raw = .i64 y := (List.cons.inj equal).1.trans actual
  refine ⟨target.store, limit, related.world.trans ?_, ?_, ?_⟩
  · exact congrArg Observation.world seen.symm
  · have trace := related.trace
    rw [show last.runtime.trace = _ from congrArg Observation.trace seen.symm] at trace
    exact ⟨_, trace⟩
  · subst raw
    exact high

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
