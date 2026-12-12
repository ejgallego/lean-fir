import FirBlueprint.Targets.CapturedAffineExecutable
import FirBlueprint.Targets.CapturedListCursor
import FirBlueprint.Targets.CapturedListCost

/-! Compile a list function, marshal ordinary inputs and decode the
physical output. A completed call identifies all smaller gas failures. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.UnifiedFragment
open FirBlueprint.Targets.UnifiedFragment FirBlueprint.Targets.UnifiedFragment.ArrayExtension
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension
open private validationExternals from Fir.Validation.LCNF
open private fixtureRuntime fixtureInput from FirBlueprint.Targets.CapturedRealAlgorithms

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

/-- All failures before the Wasm call return none, including exhaustion
during input construction. Keep the actual run result for diagnostics. -/
def invoke? (program : ImpureProgram) (entry : Name) (gas : Nat) (xs : List Nat) :
    Option (Wasm.Result Host) := do
  let c ← (checkUnifiedCompilation program).toOption
  let (st, word) ← encode? (initialStore c.symbolic c.target.wasmModule unifiedProvider) xs
  let i ← c.target.wasmModule.findExport entry.toString
  return Wasm.run gas c.target.wasmModule i st [physicalOfLane (.word32 word)] c.hosts.env

def evaluate? (program : ImpureProgram) (entry : Name) (gas : Nat) (xs : List Nat) :
    Option Nat := do
  let .Success values last ← invoke? program entry gas xs | none
  decodeResult? last values

/-- A successful Talos call has a first successful fuel. Every smaller
limit runs out of fuel, since any other outcome would persist. -/
theorem firstSuccess {m : Wasm.Module} {i args} {st : Wasm.Store Host}
    {env gas values last} (done : Wasm.run gas m i st args env = .Success values last) :
    ∃ limit ≤ gas, ∀ fuel, Wasm.run fuel m i st args env =
      if limit ≤ fuel then .Success values last else .OutOfFuel := by
  induction gas with
  | zero =>
    refine ⟨0, le_rfl, fun fuel => ?_⟩
    rw [ite_eq_left (Nat.zero_le _), Wasm.run_fuel_mono (Nat.zero_le fuel)
      (by rw [done]; intro h; contradiction), done]
  | succ gas ih =>
    by_cases earlier : Wasm.run gas m i st args env = .OutOfFuel
    · refine ⟨gas+1, le_rfl, fun fuel => ?_⟩
      split
      · rename_i le
        rw [Wasm.run_fuel_mono le (by rw [done]; intro h; contradiction), done]
      · by_contra notEmpty
        exact notEmpty ((Wasm.run_fuel_mono (show fuel ≤ gas by omega) notEmpty).symm.trans earlier)
    · obtain ⟨limit, le, spec⟩ :=
        ih ((Wasm.run_fuel_mono (Nat.le_succ gas) earlier).symm.trans done)
      exact ⟨limit, Nat.le_succ_of_le le, spec⟩

/-- Both machines compute the specified natural. The two thresholds
govern source transitions and target nesting respectively. The postcondition
relates the very same final runtime and value to the returned Wasm store. -/
def Agreement (program : ImpureProgram) (entry : Name) (xs : List Nat)
    (answer cost : Nat) : Prop :=
  let args := #[fixtureInput xs]
  let start := fixtureRuntime xs
  let steps := 11 * xs.length + 5
  ∃ final value limit values last,
    NatArgument final value answer ∧
    (∀ fuel obs, runProgram fuel validationExternals program entry args start = .done obs ↔
      steps ≤ fuel ∧ obs = ReturnedObservation final value) ∧
    (∀ fuel ≥ steps, ∀ reserve, SafeInvocation fuel reserve program entry args start ↔
      cost ≤ reserve) ∧
    (∀ gas, invoke? program entry gas xs = some
      (if limit ≤ gas then .Success values last else .OutOfFuel)) ∧
    RefinedReturnPost final value .tobject [] last values ∧
    decodeResult? last values = some answer

variable {program : ImpureProgram} {entry : Name} {xs : List Nat} {answer cost : Nat}

theorem Agreement.result (agrees : Agreement program entry xs answer cost) :
    ∃ limit, ∀ gas, evaluate? program entry gas xs = if limit ≤ gas then some answer else none := by
  obtain ⟨_, _, limit, _, _, _, _, _, raw, _, decoded⟩ := agrees
  refine ⟨limit, fun gas => ?_⟩
  by_cases le : limit ≤ gas <;> simp [evaluate?, raw, le, decoded]

theorem Agreement.iff (agrees : Agreement program entry xs answer cost) (n : Nat) :
    (∃ gas, evaluate? program entry gas xs = some n) ↔ n = answer := by
  obtain ⟨limit, result⟩ := agrees.result
  constructor
  · rintro ⟨gas, hit⟩
    rw [result] at hit
    split at hit
    · exact (Option.some.inj hit).symm
    · contradiction
  · rintro rfl
    exact ⟨limit, by rw [result, ite_eq_left le_rfl]⟩

theorem agreement {sym target hosts st word}
    (source : UnifiedProgram program entry) (checked : Static.check program = true)
    (compiled : Compiles program sym target hosts)
    (encoded : encode? (initialStore sym target.wasmModule unifiedProvider) xs = some (st, word))
    (execution : Captures.NaturalExport program entry #[fixtureInput xs] (fixtureRuntime xs)
      st [physicalOfLane (.word32 word)] target hosts answer (11 * xs.length + 5) cost) :
    Agreement program entry xs answer cost := by
  obtain ⟨final, value, natural, measured, idx, found, threshold, successes⟩ := execution
  obtain ⟨values, last, success, post⟩ := successes threshold le_rfl
  obtain ⟨limit, _, exactRun⟩ := firstSuccess success
  have check : checkUnifiedCompilation program = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, compiled.1, compiled.2.2.1, compiled.2.2.2,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨final, value, limit, values, last, natural,
    fun _ _ => measured.raw_iff source checked, fun _ enough _ => measured.reserve_iff enough,
    ?_, post, decodedResult natural post⟩
  intro gas
  simp only [invoke?, check, Except.toOption, Bind.bind, Option.bind_some, encoded, found, exactRun]
  rfl


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
