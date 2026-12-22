import FirBlueprint.Targets.FirstReturn
import FirBlueprint.Targets.EffectfulNamedReturn
import FirBlueprint.Targets.NameSpelling

/-! Real compiler controls for the first observable request. -/

open Lean Lean.Compiler Lean.Elab Command
open Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples (x r s u64Type decl letDecl param)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
open FirBlueprint.Targets.EffectfulNamedReturn (tickDecl effectProgram mainDecl)

namespace Fir.FirstRequest.Tests

private def ask := letDecl r u64Type (.fap `tick #[.fvar x])
private def caller := decl `main #[param x u64Type] u64Type (.code (.let ask (.return r)))
private def once : ImpureProgram := ⟨#[tickDecl, caller]⟩

private theorem word : WordExternal tickDecl := by
  exact ⟨⟨{entries := []}, rfl⟩, by cbv⟩

attribute [local cbv_eval] FirBlueprint.Targets.NameSpelling.toString_eval in
set_option maxRecDepth 7800 in
set_option maxHeartbeats 2500000 in
theorem returnsReply : ∃ c, checkUnifiedCompilation once = .ok c ∧ Returns once c `main tickDecl := by
  have h : (checkUnifiedCompilation once).toOption.isSome = true := by cbv
  obtain ⟨c, ok⟩ : ∃ c, checkUnifiedCompilation once = .ok c := by
    cases eq : checkUnifiedCompilation once with
    | ok c => exact ⟨c, rfl⟩
    | error e => rw [eq] at h; contradiction
  refine ⟨c, ok, ?_⟩
  exact (checked (entry := `main) (d := caller) (param := param x u64Type)
    (decl := ask) (tail := .return r) (name := `tick)
    (by cbv) ok rfl rfl (by cbv) (by cbv; simp) rfl rfl rfl word).returns

-- The same prefix proof also works on a program where the continuation
-- calls tick again. Reaching one site does not establish a one-call bound.
attribute [local cbv_eval] FirBlueprint.Targets.NameSpelling.toString_eval in
set_option maxRecDepth 7800 in
set_option maxHeartbeats 2500000 in
theorem twoCalls : ∃ c, checkUnifiedCompilation effectProgram = .ok c ∧
    Exported effectProgram c `main ask
      (.let (letDecl s u64Type (.fap `tick #[.fvar r])) (.return s)) `tick tickDecl := by
  obtain ⟨sym, target, hosts, lower, _, adapt, resolve, _⟩ :=
    FirBlueprint.Targets.EffectfulNamedReturn.compiled
  have ok : checkUnifiedCompilation effectProgram = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, lower, adapt, resolve, Except.mapError, Bind.bind, Except.bind]
    rfl
  exact ⟨_, ok, checked (d := mainDecl) (param := param x u64Type)
    (by cbv) ok rfl rfl (by cbv) (by cbv; simp) rfl rfl rfl word⟩


-- Make the two providers sensitive to the name and the actual operand.
private def source (y : UInt64) : ExternalImpl where
  call q rt :=
    if q.name == `tick && q.args == words 90 then .ok (reply y 7 rt)
    else .error (.externalFailure q.name "unexpected request")

private def provider (v : LaneValue) (world := 7) : ConcreteExternalImpl where
  call q rt :=
    match q.args.toList with
    | [.word64 90] =>
      if q.name == `tick && q.paramKinds == #[.uint64] && q.resultKind == .uint64 then
        .ok {value := v, heap := rt.heap, world}
      else .error (.source (.externalFailure q.name "unexpected signature"))
    | _ => .error (.source (.externalFailure q.name "unexpected argument"))

private def expected (y : UInt64) (run : _root_.Wasm.Result Host) : Bool :=
  match run with
  | .Success [.i64 v] st =>
    match st.host.runtime.trace.toList with
    | [⟨name, ks, args, kind, .word64 z⟩] =>
      v == y && st.host.runtime.world == 7 && name == `tick &&
        ks == #[.uint64] && kind == .uint64 && z == y &&
        (match args.toList with | [.word64 90] => true | _ => false)
    | _ => false
  | _ => false

run_cmd do
  let .ok compiled := checkUnifiedCompilation once | throwError "word caller did not compile"
  let m := compiled.target.wasmModule
  let some entry := m.findExport "main" | throwError "missing main"
  let exec := fun impl =>
    _root_.Wasm.run 1 m entry (initialStore compiled.symbolic m impl) [.i64 90] compiled.hosts.env
  if checkUnifiedProgram once `main then throwError "tick entered the narrow primitive list"
  unless (freshInputs? once caller #[]).isNone &&
      (freshInputs? once caller #[.scalar (.uint32 90)]).isNone &&
      (freshInputs? once caller (words 90 ++ words 91)).isNone do
    throwError "encoder accepted the wrong arity or kind"
  for y in [91, 92, 0xffffffffffffffff] do
    let .done obs := runProgram 6 (source y) once `main (words 90)
      | throwError "source did not return"
    unless obs.outcome == .returned (.scalar (.uint64 y)) && obs.world == 7 &&
        obs.trace == #[⟨`tick, words 90, .scalar (.uint64 y)⟩] do
      throwError "wrong source reply or event"
    unless expected y (exec (provider (.word64 y))) do throwError "wrong target reply or event"
  if expected 91 (exec (provider (.word64 92))) ||
      expected 91 (exec (provider (.word64 91) 8)) then
    throwError "comparison missed a wrong result or world"
  let .done {outcome := .fault (.externalFailure `tick _), trace, ..} :=
    runProgram 6 rejectExternals once `main (words 90) | throwError "source did not refuse"
  unless trace.isEmpty do throwError "source recorded a reply on refusal"
  let .Trap denied _ := exec rejectExternalImpl | throwError "expected target refusal"
  let some (.runtime (.source (.runtime (.externalFailure `tick _)))) := denied.host.failure?
    | throwError "wrong target refusal"
  let .Trap malformed _ := exec (provider (.float64Bits 91))
    | throwError "accepted f64 in the i64 result lane"
  unless malformed.host.failure? == some (.resultLaneMismatch .i64 .f64) &&
      malformed.host.runtime.trace.isEmpty && denied.host.runtime.trace.isEmpty do
    throwError "wrong result diagnostic or spurious event"

end Fir.FirstRequest.Tests
