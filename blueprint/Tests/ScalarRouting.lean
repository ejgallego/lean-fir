import FirBlueprint.Targets.ScalarRouting.Route
import FirBlueprint.Targets.ScalarRouting.Remember
import FirBlueprint.Targets.ScalarRouting.Physical
import FirBlueprint.Targets.ScalarRouting.Observations
import Fir.LeanIR.InterpreterExamples
import FirTalos.TrustAuditCore

/-!
# Scalar routing regressions

Exercise the production compiler, the executable runner and the distinction
between an infinite execution and a sequence of empty target prefixes.
-/

open Lean Lean.Compiler Lean.Elab Command
open Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples (param decl c u8Type u64Type)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment
open Fir.Scalar Fir.Scalar.Examples

namespace Fir.Scalar.Tests

private def selectVoid : LCNF.Cases .impure := .mk `Empty LCNF.ImpureType.void c #[]

private def mixed : ImpureProgram :=
  { decls := #[
      decl `unused #[param c u8Type] LCNF.ImpureType.void (.code (.cases selectVoid)),
      decl `bits #[param c LCNF.ImpureType.float] LCNF.ImpureType.float (.code (.return c))] }

private def bad : ImpureProgram :=
  { decls := #[decl `bad #[param c u8Type] u64Type (.code (.return c))] }

-- Static coverage, ABI eligibility and ordinary compiler validation are separate.
run_cmd do
  unless eligible mixed `bits && !admitSource mixed `bits do
    throwError "Float should exercise the wider compiler domain"
  let .error .ineligible := compile mixed `unused | throwError "expected rejection of a void entry"
  let .error (.compiler _) := compile bad `bad | throwError "lost the compiler error"
  let .ok a := compile mixed `bits | throwError "expected a usable Float export"
  let run := fun xs => a.run? rejectExternalImpl xs 64
  unless (run #[]).isNone && (run #[word 0]).isNone do
    throwError "wrong arity or ABI type accepted"
  for x in [0x8000000000000000, 0xfff8000000001234, 0x7ff0000000000001] do
    let some (.Success [.f64 v] _) := run #[.scalar (.float64Bits x)]
      | throwError "expected a Float result"
    unless v == x do throwError "lost Float bits"

-- The same helper is called twice with the same arguments. The first
-- call is over by the time the second one starts.
private def siblings : ImpureProgram :=
  let call := LCNF.LetValue.fap `echo #[.fvar c]
  let body : LCNF.Code .impure :=
    .let (InterpreterExamples.letDecl (slotId 1) u64Type call) <|
    .let (InterpreterExamples.letDecl (slotId 2) u64Type call) (.return (slotId 2))
  { decls := #[
      decl `pair #[param c u64Type] u64Type (.code body),
      decl `echo #[param c u64Type] u64Type (.code (.return c))] }

run_cmd do
  let .ok a := compile siblings `pair | throwError "sibling program rejected"
  let xs := #[word 17]
  let atStep := requestAt siblings `pair xs
  unless atStep 2 == some (`echo, xs) && atStep 6 == atStep 2 do
    throwError "expected the same request twice"
  if cycleAt siblings `pair xs 2 3 then throwError "two siblings do not imply divergence"
  let some (.Success [.i64 17] _) := a.run? rejectExternalImpl xs 128
    | throwError "sibling calls failed to return"

-- At the second invocation even the call depth is the same. Its distinct
-- saved continuation forces the first call to have returned already.
attribute [local cbv_eval] FirBlueprint.Targets.NameSpelling.toString_eval in
set_option maxRecDepth 7800 in
set_option maxHeartbeats 2500000 in
theorem siblingReturn :
    ∃ a, compile siblings `pair = .ok a ∧
      ∃ fn, Export a.compiled `pair a.index fn ∧
      ∀ host x, ∃ inputs s child u k t y,
        a.encode #[word x] = some inputs ∧
        runProgram 2 rejectExternals siblings `pair #[word x] = .outOfFuel s ∧
        run 3 rejectExternals child = .outOfFuel u ∧
        u.control = .invokeName `echo #[word x] ∧ u.frames.length = child.frames.length ∧
        (¬ child.frames <:+ u.frames) ∧
        FinitePath (StructuredWasmStep a.compiled.target.wasmModule a.compiled.hosts.env) k
          (StructuredWasmState.functionEntry fn (a.initial host) inputs) t ∧
        ExecSteps rejectExternals 2 y u ∧
        RoundTrip siblings a.compiled.symbolic a.compiled.target a.compiled.hosts
          rejectExternals a.result (witness a.compiled) {} (a.initial host)
          `echo #[word x] s child t 1 y (word x) := by
  obtain ⟨a, ok⟩ := compile_of_admitSource (p := siblings) (e := `pair) (by cbv)
  obtain ⟨_, _, fn, row, use⟩ := a.correct
  refine ⟨a, ok, fn, row, ?_⟩
  intro host x
  have sig : a.params = #[.uint64] := Option.some.inj (a.signature.symm.trans (by cbv))
  obtain ⟨inputs, wire⟩ := (a.encodes_iff (xs := #[word x])).mpr (by
    rw [sig]
    exact .cons .uint64 .nil)
  have proof := use _ _ wire host
  obtain ⟨s, child, u, seen, site, enter, later, again, same, gone, reply⟩ :
      ∃ s child u, runProgram 2 rejectExternals siblings `pair #[word x] = .outOfFuel s ∧
      s.control = .invokeName `echo #[word x] ∧ executeStep rejectExternals s = .next child ∧
      run 3 rejectExternals child = .outOfFuel u ∧
      u.control = .invokeName `echo #[word x] ∧ u.frames.length = child.frames.length ∧
      (¬ child.frames <:+ u.frames) ∧
      ∀ i ≤ 3, ∀ y v, run i rejectExternals child = .outOfFuel y → y.control = .yielded v →
        i = 1 ∧ v = word x := by
    let state (n : Nat) := match runProgram n rejectExternals siblings `pair #[word x] with
      | .outOfFuel t => some t
      | _ => none
    refine ⟨(state 2).get (by unfold state; cbv), (state 3).get (by unfold state; cbv),
      (state 6).get (by unfold state; cbv), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals unfold state
    all_goals cbv
    · rintro ⟨_ | ⟨_, _⟩, eq⟩ <;> simp at eq
    · intro i le mid v path hit
      interval_cases i <;> cbv at path <;> cases path <;> cases hit
      exact ⟨rfl, rfl⟩
  obtain ⟨k, t, path, link, _⟩ := proof.cut (n := 1) seen
  obtain ⟨i, le, y, v, tail, trip⟩ := link.returnsWithin proof.fragment site enter
    (FirBlueprint.Targets.SourceFuel.exhausted_iff.mp later) (.inl gone)
  obtain ⟨rfl, rfl⟩ := reply i le y v (FirBlueprint.Targets.SourceFuel.exhausted_iff.mpr
    trip.2.2.2.2.1) trip.2.2.1
  exact ⟨inputs, s, child, u, k, t, y, wire, seen, later, again, same, gone, path, tail, trip⟩

-- Pass the checked captures as data. See FIR-BUG-wasm-none-retained-projection-codegen.
run_cmd do
  let route ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``Route.prog
  let keep ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``Remember.prog
  let .ok a := compile route ``Route.routeOrSpin | throwError "route rejected"
  let .ok b := compile keep ``Remember.remember | throwError "remember rejected"
  let run := fun (img : Image) g t => img.run? rejectExternalImpl (bytes g t 42 99) 128
  let some (.Success [.i64 99] _) := run a.toImage 1 0 | throwError "wrong swapped word"
  let some (.Success [.i64 42] _) := run b.toImage 0 1 | throwError "wrong restored word"
  let some .OutOfFuel := run a.toImage 1 1 | throwError "unexpected answer"
  unless cycleAt route ``Route.routeOrSpin (bytes 1 1 42 99) 0 5 &&
      cycleAt keep ``Remember.remember (bytes 1 255 42 99) 2 2 do
    throwError "expected nested requests"
  -- A real source cycle with a wrong-kind word. The ABI guard still matters.
  let wrong := #[bit true, bit true, word 42, bit false]
  unless cycleAt route ``Route.routeOrSpin wrong 0 5 &&
      (a.run? rejectExternalImpl wrong 128).isNone do
    throwError "cycle evidence and ABI validity must be distinguished"
  -- Raw byte probes exercise traps at entry, in the child and after resumption.
  let some (.Success [.i64 42] _) := run a.toImage 0 2 | throwError "unused byte should pass"
  for answer in [run a.toImage 2 0, run a.toImage 1 2, run b.toImage 0 2] do
    let some (.Trap _ "unreachable") := answer | throwError "expected missing-case trap"

-- The former per-program recursion arguments also admitted direct
-- entry into the helper, in any runtime. The same certificates now
-- work with any saved frames beneath the call as well.
private def KeepsCalling (p : ImpureProgram) (e : Name) (xs : Array Value) : Prop :=
  ∀ rt fs, Safety.Safe NamedSafety.closed (fun _ => False)
    {(initialState p e xs rt) with frames := fs}

set_option maxRecDepth 7800 in
set_option maxHeartbeats 3400000 in
theorem sourceCycles (b : UInt8) (x y : UInt64) :
    KeepsCalling Route.prog ``Route.routeOrSpin (bytes 1 1 x y) ∧
    KeepsCalling Remember.prog ``Remember.remember (bytes 1 b x y) ∧
    KeepsCalling Remember.prog ``Remember.testFlag #[bit true, .scalar (.uint8 b)] := by
  refine ⟨?_, ?_, ?_⟩
  · apply Active.safeOfCycle (checkedFragment Route.admitted.2) (i := 0) (j := 5)
    · exact ⟨rfl, ⟨Route.sourceDecl, Route.sourceBody, rfl, rfl, rfl, by decide⟩, by simp [initialState]⟩
    · cbv
  · apply Active.safeOfCycle (checkedFragment Remember.admitted.2) (i := 2) (j := 2)
    · exact ⟨rfl, ⟨Remember.remDecl, _, rfl, rfl, rfl, by decide⟩, by simp [initialState]⟩
    · cbv
  · apply Active.safeOfCycle (checkedFragment Remember.admitted.2) (i := 0) (j := 2)
    · exact ⟨rfl, ⟨Remember.flagDecl, Remember.flagBody, rfl, rfl, rfl, by decide⟩, by simp [initialState]⟩
    · cbv

-- A byte outside {0,1} can be harmless, or it may reach the caller's
-- case analysis after a normal child return. The ABI accepts it in both cases.
set_option maxRecDepth 7800 in
set_option maxHeartbeats 1900000 in
theorem afterReturn :
    ∃ a, compile Remember.prog ``Remember.remember = .ok a ∧
      ∀ host x y, ∃ gas,
        a.run? host (bytes 0 2 x y) gas = some (.Trap (a.initial host) "unreachable") := by
  obtain ⟨a, ok⟩ := compile_of_admitSource Remember.admitted.1
  refine ⟨a, ok, ?_⟩
  intro host x y
  have sig : a.params = #[.uint8, .uint8, .uint64, .uint64] :=
    Option.some.inj (a.signature.symm.trans (by cbv))
  have typed : SemanticValuesAtAbi a.params.toList (bytes 0 2 x y).toList := by
    rw [sig]
    exact .cons .uint8 (.cons .uint8 (.cons .uint64 (.cons .uint64 .nil)))
  exact (a.trap_iff host typed).mp ⟨9, by cbv⟩

/-- A foreign caller with a byte selector and one Float argument. Even
with no hypothesis on the program's branch coverage, a successful call
must return that Float, with the same sign and NaN bits. -/
theorem singleFloat {p : ImpureProgram} {e : Name} (a : Artifact p e)
    (params : a.params = #[.uint8, .float]) (result : a.result = .float)
    (host : ConcreteExternalImpl) (tag : UInt32) (narrow : tag.toNat < 256) (bits : UInt64)
    {gas words st}
    (hit : _root_.Wasm.run gas a.compiled.target.wasmModule a.index (a.initial host)
      [.f64 bits, .i32 tag] a.compiled.hosts.env = .Success words st) :
    words = [.f64 bits] ∧ st = a.initial host := by
  obtain ⟨xs, unique, use⟩ := a.raw_agreement (stack := [.f64 bits, .i32 tag])
    (by rw [params]; exact .cons narrow (.cons trivial .nil))
  obtain ⟨agreement, same⟩ := use host
  obtain ⟨_, _, _, pair⟩ := agreement.reflects
    ((same gas).trans (congrArg some hit)) (by nofun)
  rcases pair with ⟨_, raw, stack, i, _, r, _, kind, _, wire, value⟩ | ⟨_, trap⟩
  · cases r
    cases Option.some.inj (wire.symm.trans ((unique xs).mpr rfl))
    rw [params, result] at kind
    match i with
    | 0 => simp at kind
    | 1 => exact ⟨by cases value; rfl, rfl⟩
    | i + 2 => simp at kind
  · contradiction

-- An unranked simulation can match the loop by taking no target steps.
private def spin : ObservableTransitionSystem.{0, 0} where
  State := Unit
  Observation := Unit
  step := fun _ _ => True
  observe := fun _ => ()

private def stuck : ObservableTransitionSystem.{0, 0} :=
  { spin with step := fun _ _ => False }

theorem unranked : ObservedFinitePrefixCorrect spin stuck () () :=
  ⟨{ relation := fun _ _ => True
     observationRel := Eq
     observes := fun _ => rfl
     advance := fun _ _ => ⟨0, (), .refl (), trivial⟩ }, trivial⟩

theorem unrankable :
    ¬ ∃ sim : RankedObservedWeakSimulation spin stuck, sim.relation () () := by
  rintro ⟨sim, related⟩
  let path : InfiniteTrajectory spin.step := ⟨fun _ => (), fun _ => trivial⟩
  obtain ⟨dst, _⟩ := sim.matchInfinite path related
  exact dst.step_next 0

-- A separate successful example with imports would leave routing untested.
-- Follow proof bodies from the certificate used by the real compiler.
run_cmd do
  let env ← getEnv
  let mut todo := [``certified]
  let mut seen : NameSet := {}
  repeat
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some decl := env.find? name | throwError "missing declaration {name}"
    if let some body := decl.value? (allowOpaque := true) then
      for dep in body.getUsedConstants do
        if (`Fir.Scalar).isPrefixOf (privateToUserName dep) then todo := dep :: todo
  for target in [``Visible.start, ``Visible.Linked.cut, ``Visible.returned, ``Visible.Linked.forever] do
    unless seen.contains target do throwError "routing certificate bypasses {target}"

run_cmd do
  for endpoint in #[``compile_correct, ``Artifact.agreement, ``Agreement.preserves, ``Agreement.reflects,
      ``Entry.evaluates_iff, ``Entry.diverges_iff, ``agreement_iff_forward,
      ``observations_iff_forward, ``compile_observations,
      ``Artifact.trap_iff, ``afterReturn,
      ``sourceCycles, ``Active.safeOfCycle, ``Active.diverges, ``Entry.cycle, ``Preserves.ofCycle, ``Artifact.exhaustion_iff,
      ``siblingReturn, ``singleFloat, ``Artifact.raw_agreement,
      ``LinkedAt.returnsWithin, ``Preserves.firstResume, ``Tracks.call,
      ``Tracks.writtenByResume, ``Tracks.beforeStage,
      ``Route.verified, ``Remember.verified] do
    FirTalos.TrustAudit.check endpoint FirTalos.TrustAudit.standardAxioms

end Fir.Scalar.Tests
