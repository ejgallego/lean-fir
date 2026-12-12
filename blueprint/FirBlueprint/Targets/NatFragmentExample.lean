import FirBlueprint.Targets.NatFragmentLimit

/-! The same generated and resolved export handles the whole diagonal.
The all-ones 64-bit example crosses into two-limb heap naturals. -/

open private multiStepSource multiStepCanonical from FirBlueprint.Targets.NatFragmentMultiStep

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

namespace Multi

theorem invocation :
    ∃ sym target hosts,
      lowerSupported multiStepProgram = .ok sym ∧ validateModule sym = .ok () ∧
      FirTalos.adapt sym = .ok target ∧ resolveHosts sym = .ok hosts ∧
      (∀ gas a b n, answer? sym target hosts `natFragmentMultiStep gas a b = some n ↔
        0 < gas ∧ plan.required a b ≤ wordModulus ∧ n = 2 * a + b + 1) ∧
      (∀ gas a n, answer? sym target hosts `natFragmentMultiStep gas a a = some n ↔
        0 < gas ∧ (naturalLimbs a).length ≤ 107374152 ∧ n = 3 * a + 1) ∧
      (∀ gas a, (naturalLimbs a).length = 107374153 →
        ∃ last msg, execute? sym target hosts `natFragmentMultiStep (gas + 1) a a =
          some (.Trap last msg) ∧ unpaidPost (beforeLast a a) ((a + a) + (a + 1)) last msg) ∧
      answer? sym target hosts `natFragmentMultiStep 1 10 15 = some 36 ∧
      answer? sym target hosts `natFragmentMultiStep 1 (2^31 - 1) (2^31 - 1) = some 6442450942 ∧
      answer? sym target hosts `natFragmentMultiStep 1 (2^64 - 1) (2^64 - 1) =
        some 55340232221128654846 := by
  obtain ⟨_, _, sym, target, hosts, lower, valid, adapt, resolve, raw, runs⟩ :=
    natFragmentExecutable multiStepSource multiStepCanonical
  rw [exactPlan.1] at raw runs
  have math (a b : Nat) : plan.answer.atPair a b = 2 * a + b + 1 := by simp [plan, Form.atPair]
  have equal (gas a n : Nat) :
      answer? sym target hosts `natFragmentMultiStep gas a a = some n ↔
      0 < gas ∧ (naturalLimbs a).length ≤ 107374152 ∧ n = 3 * a + 1 := by
    rw [runs, diagonal, math, show 2 * a + a + 1 = 3 * a + 1 by omega]
  refine ⟨_, _, _, lower, valid, adapt, resolve, ?_, equal, ?_, ?_, ?_, ?_⟩
  · intro gas a b n
    rw [runs, math]
  · intro gas a wide
    obtain ⟨prior, _, failed⟩ := firstOver wide
    have fits : inputEnd a a ≤ wordModulus := by unfold beforeLast at prior; omega
    have actual := raw gas a a
    rw [OutcomeAt, ite_eq_left fits, failed] at actual
    exact actual
  · rw [runs, math, required]
    decide
  · apply (equal ..).mpr
    exact ⟨by decide, le_trans ((width_bound (width := 1) (by decide)).mpr (by decide)) (by decide),
      by decide⟩
  · apply (equal ..).mpr
    exact ⟨by decide, le_trans ((width_bound (width := 1) (by decide)).mpr (by decide)) (by decide),
      by decide⟩

end Multi

end FirBlueprint.Targets.NatFragment
