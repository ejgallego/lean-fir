import FirBlueprint.Targets.ScalarRouting.Route
import FirBlueprint.Targets.ScalarRouting.Remember
import FirBlueprint.Targets.ScalarRouting.Physical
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

private def raw (g b : UInt8) (x y : UInt64) : Array Value :=
  #[.scalar (.uint8 g), .scalar (.uint8 b), word x, word y]

-- Pass the checked captures as data. See FIR-BUG-wasm-none-retained-projection-codegen.
run_cmd do
  let route ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``Route.prog
  let keep ← liftCoreM <| Fir.Compiler.Lcnf.Reify.readDefinition ``Remember.prog
  let .ok a := compile route ``Route.routeOrSpin | throwError "route rejected"
  let .ok b := compile keep ``Remember.remember | throwError "remember rejected"
  let run := fun (img : Image) g t => img.run? rejectExternalImpl (raw g t 42 99) 128
  let some (.Success [.i64 99] _) := run a.toImage 1 0 | throwError "wrong swapped word"
  let some (.Success [.i64 42] _) := run b.toImage 0 1 | throwError "wrong restored word"
  let some .OutOfFuel := run a.toImage 1 1 | throwError "unexpected answer"
  -- Raw byte probes exercise traps at entry, in the child and after resumption.
  let some (.Success [.i64 42] _) := run a.toImage 0 2 | throwError "unused byte should pass"
  for answer in [run a.toImage 2 0, run a.toImage 1 2, run b.toImage 0 2] do
    let some (.Trap _ "unreachable") := answer | throwError "expected missing-case trap"

-- A byte outside {0,1} can be harmless, or it may reach the caller's
-- case analysis after a normal child return. The ABI accepts it in both cases.
set_option maxRecDepth 7800 in
set_option maxHeartbeats 1900000 in
theorem afterReturn :
    ∃ a, compile Remember.prog ``Remember.remember = .ok a ∧
      ∀ host x y, ∃ gas,
        a.run? host (raw 0 2 x y) gas = some (.Trap (a.initial host) "unreachable") := by
  obtain ⟨a, ok⟩ := compile_of_admitSource Remember.admitted.1
  refine ⟨a, ok, ?_⟩
  intro host x y
  have sig : a.params = #[.uint8, .uint8, .uint64, .uint64] :=
    Option.some.inj (a.signature.symm.trans (by cbv))
  have typed : SemanticValuesAtAbi a.params.toList (raw 0 2 x y).toList := by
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

run_cmd do
  for endpoint in #[``compile_correct, ``Artifact.agreement, ``Artifact.trap_iff, ``afterReturn,
      ``singleFloat, ``Artifact.raw_agreement,
      ``LinkedAt.returnsWithin, ``Preserves.firstResume, ``Tracks.call, ``Tracks.beforeNext,
      ``Route.verified, ``Remember.verified] do
    FirTalos.TrustAudit.check endpoint FirTalos.TrustAudit.standardAxioms

end Fir.Scalar.Tests
