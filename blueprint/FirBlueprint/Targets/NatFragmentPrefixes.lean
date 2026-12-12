import FirBlueprint.Targets.NatFragmentProgress

/-! At any fuel bound up to the last transition the interpreter exposes
an invariant state. Spent plus residual charge is exactly the original
plan, including at the two intermediate controls of an addition. -/

open FirBlueprint.Targets.UnifiedFragment

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.NatFragment
open private validationExternals from Fir.Validation.LCNF

namespace FirBlueprint.Targets.NatFragment

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
  {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
  {code : LCNF.Code .impure} {ctx : Fir.Wasm.Context} {sym : Fir.Wasm.Module}
  {fn : Fir.Wasm.Function} {target : FirTalos.AdaptedModule}
  {rt : RuntimeState} {env : Env} {obs : Observation} {answer : Value}


namespace Source

variable {base : RuntimeState} {a b : Nat} {q : Shape program entryName}
  {steps cost fuel : Nat} {s t : MachineState} {impl : ExternalImpl}

theorem Invariant.preserve (h : Invariant q base a b steps cost s) (provider : ProvidesAdd impl)
    (step : executeStep impl s = .next t) :
    ∃ k price rest, steps = k + 1 ∧ cost = price + rest ∧ localCharge? s = some price ∧
      Invariant q base a b k rest t := by
  rcases h.progress provider with ⟨k, price, rest, next, count, sum, localCost, eq, after⟩ |
    ⟨_, _, _, _, _, terminal, _⟩
  · cases ExecResult.next.inj (step.symm.trans eq)
    exact ⟨_, _, _, count, sum, localCost, after⟩
  · rw [step] at terminal
    contradiction

theorem Invariant.prefix (h : Invariant q base a b steps cost s) (provider : ProvidesAdd impl)
    (path : ExecSteps impl fuel s t) :
    ∃ k paid rest, steps = fuel + k ∧ cost = paid + rest ∧
      SourceMeter.measure impl localCharge? fuel s = some (.outOfFuel t, paid) ∧
      Invariant q base a b k rest t := by
  induction path generalizing steps cost with
  | refl => exact ⟨_, 0, _, (Nat.zero_add _).symm, (Nat.zero_add _).symm, rfl, h⟩
  | step step _ ih =>
    obtain ⟨_, price, _, count, sum, charged, after⟩ := h.preserve provider step
    obtain ⟨k, paid, rest, count', sum', measured, reached⟩ := ih after
    exact ⟨k, price + paid, rest, by omega, by omega,
      by simp [SourceMeter.measure, step, charged, measured], reached⟩

theorem Invariant.runToEnd (h : Invariant q base a b steps cost s) (provider : ProvidesAdd impl) :
    ∃ last value, ExecSteps impl steps s last ∧
      executeStep impl last = .done (ReturnedObservation last.runtime value) ∧
      Growth base last.runtime ∧ NatArgument last.runtime value (result program entryName a b) ∧
      Local base value ∧
      ∀ n > steps, SourceMeter.measure impl localCharge? n s =
        some (.done (ReturnedObservation last.runtime value), cost) := by
  induction steps generalizing cost s with
  | zero =>
    rcases h.progress provider with ⟨_, _, _, _, impossible, _⟩ | ⟨_, rfl, _, frame, v, done, typed, own⟩
    · contradiction
    refine ⟨s, v, .refl _, done, frame, typed, own, ?_⟩
    rintro (_ | fuel) enough
    · contradiction
    · rw [SourceMeter.measure, done]
  | succ k ih =>
    rcases h.progress provider with ⟨_, price, _, next, count, sum, charged, step, after⟩ |
      ⟨impossible, _⟩
    · cases Nat.succ.inj count
      obtain ⟨last, value, steps, done, frame, typed, own, measured⟩ := ih after
      refine ⟨last, value, .step step steps, done, frame, typed, own, ?_⟩
      rintro (_ | fuel) enough
      · contradiction
      · simp [SourceMeter.measure, step, charged, measured fuel (by omega), sum]
    · contradiction

end Source

end FirBlueprint.Targets.NatFragment
