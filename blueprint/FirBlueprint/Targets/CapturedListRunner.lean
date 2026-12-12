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

private theorem exactRun {m : Wasm.Module} {i args} {st : Wasm.Store Host}
    {env gas values last limit}
    (done : Wasm.run gas m i st args env = .Success values last)
    (depth : ∀ fuel, Wasm.run fuel m i st args env = .OutOfFuel ↔ fuel < limit)
    (fuel : Nat) :
    Wasm.run fuel m i st args env =
      if limit ≤ fuel then .Success values last else .OutOfFuel := by
  split
  · have finished := mt (depth fuel).mp (Nat.not_lt.mpr ‹limit ≤ fuel›)
    have earlier := Wasm.run_fuel_mono (Nat.le_max_left fuel gas) finished
    have later := Wasm.run_fuel_mono (Nat.le_max_right fuel gas)
      (by rw [done]; intro h; contradiction)
    exact earlier.symm.trans (later.trans done)
  · exact (depth fuel).mpr (by omega)

/-- Both machines compute the specified natural. The two thresholds
govern source transitions and target nesting respectively. The postcondition
relates the very same final runtime and value to the returned Wasm store. -/
def Agreement (program : ImpureProgram) (entry : Name) (xs : List Nat)
    (answer cost : Nat) : Prop :=
  let args := #[fixtureInput xs]
  let start := fixtureRuntime xs
  let steps := 11 * xs.length + 5
  let limit := 3 * xs.length + 2
  ∃ final value values last,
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

theorem Agreement.result (agrees : Agreement program entry xs answer cost) (gas : Nat) :
    evaluate? program entry gas xs = if 3 * xs.length + 2 ≤ gas then some answer else none := by
  obtain ⟨_, _, _, _, _, _, _, raw, _, decoded⟩ := agrees
  by_cases le : 3 * xs.length + 2 ≤ gas <;> simp [evaluate?, raw, le, decoded]

theorem agreement {sym target hosts st word}
    (source : UnifiedProgram program entry) (checked : Static.check program = true)
    (compiled : Compiles program sym target hosts)
    (encoded : encode? (initialStore sym target.wasmModule unifiedProvider) xs = some (st, word))
    (index : target.wasmModule.findExport entry.toString = some 6)
    (depth : ∀ gas, Wasm.run gas target.wasmModule 6 st [physicalOfLane (.word32 word)]
      hosts.env = .OutOfFuel ↔ gas < 3 * xs.length + 2)
    (execution : Captures.NaturalExport program entry #[fixtureInput xs] (fixtureRuntime xs)
      st [physicalOfLane (.word32 word)] target hosts answer (11 * xs.length + 5) cost) :
    Agreement program entry xs answer cost := by
  obtain ⟨final, value, natural, measured, idx, found, threshold, successes⟩ := execution
  obtain ⟨values, last, success, post⟩ := successes threshold le_rfl
  cases Option.some.inj (found.symm.trans index)
  have exact := exactRun success depth
  have check : checkUnifiedCompilation program = .ok ⟨sym, target, hosts⟩ := by
    simp [checkUnifiedCompilation, compiled.1, compiled.2.2.1, compiled.2.2.2,
      Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
  refine ⟨final, value, values, last, natural,
    fun _ _ => measured.raw_iff source checked, fun _ enough _ => measured.reserve_iff enough,
    ?_, post, decodedResult natural post⟩
  intro gas
  simp only [invoke?, check, Except.toOption, Bind.bind, Option.bind_some, encoded, found, exact]
  rfl

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
