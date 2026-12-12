import FirBlueprint.Targets.NatFragmentExact

/-! A successful numeric call implies success everywhere in the input
rectangle below it, since every analyzed intermediate is monotone. -/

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

theorem width_bound {a width : Nat} (positive : 0 < width) :
    (naturalLimbs a).length ≤ width ↔ a < UInt64.size ^ width := by
  constructor
  · intro le
    have bound := naturalLimbsValue_lt_pow_length (naturalLimbs a)
    rw [naturalLimbs_value] at bound
    exact bound.trans_le (Nat.pow_le_pow_right (by decide) le)
  · intro upper
    by_cases zero : a = 0
    · rw [zero, naturalLimbs]
      simpa using (show 1 ≤ width from positive)
    by_contra large
    have exponent : width ≤ (naturalLimbs a).length - 1 := by omega
    exact Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide) exponent).trans
      (naturalLimbs_pow_bounds a (by omega)).1) upper

theorem width_pos (a : Nat) : 0 < (naturalLimbs a).length :=
  List.length_pos_iff.mpr (naturalLimbs_ne_nil _)

theorem width_mono {a b : Nat} (le : a ≤ b) :
    (naturalLimbs a).length ≤ (naturalLimbs b).length := by
  apply (width_bound (width_pos b)).mpr
  exact le.trans_lt ((width_bound (width_pos b)).mp (Nat.le_refl _))

theorem price_eq (n : Nat) :
    naturalAllocationBytes n =
      if n ≤ maxImmediatePayload then 0 else 32 + 8 * (naturalLimbs n).length := by
  by_cases small : n ≤ maxTaggedPayload
  · have one : (naturalLimbs n).length = 1 := by
      have le := (width_bound (a := n) (width := 1) (by decide)).mpr
        (small.trans_lt (by decide))
      have pos := width_pos n
      omega
    rw [naturalAllocationBytes, ite_eq_left small, one]
    rfl
  · have large : ¬ n ≤ maxImmediatePayload :=
      fun h => small (h.trans (by decide))
    rw [naturalAllocationBytes, ite_eq_right small, ite_eq_right large]
    change align8 (32 + 8 * _) = _
    apply align8_eq_of_mod_eq_zero
    omega

theorem price_mono {a b : Nat} (le : a ≤ b) :
    naturalAllocationBytes a ≤ naturalAllocationBytes b := by
  have widths := width_mono le
  rw [price_eq, price_eq]
  split_ifs <;> omega

theorem Form.monotone (f : Form) {a b x y : Nat} (l : a ≤ x) (r : b ≤ y) :
    f.atPair a b ≤ f.atPair x y :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ l) (Nat.mul_le_mul_left _ r)) _

theorem Formula.monotone (f : Formula) {a b x y : Nat} (l : a ≤ x) (r : b ≤ y) :
    f.required a b ≤ f.required x y := by
  apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (price_mono l) _) (price_mono r))
  unfold bytes
  induction f.allocations with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (price_mono (row.monotone l r)) ih


theorem EntryProfile.rectangle (p : EntryProfile program entryName)
    {hosts : ResolvedHosts} {a b x y gas n : Nat}
    (lower : lowerSupported program = .ok sym)
    (adapt : FirTalos.adapt sym = .ok target)
    (resolve : resolveHosts sym = .ok hosts)
    (preservation : PreservesNamedExecution program entryName target hosts)
    (corner : answer? sym target hosts entryName gas x y = some n)
    (l : a ≤ x) (r : b ≤ y) :
    ∃ m ≤ n, answer? sym target hosts entryName 1 a b = some m := by
  have runs := p.answer_iff lower adapt resolve preservation
  obtain ⟨_, fits, rfl⟩ := (runs ..).mp corner
  exact ⟨_, (formula program entryName).answer.monotone l r, (runs ..).mpr
    ⟨by decide, ((formula program entryName).monotone l r).trans fits, rfl⟩⟩

end FirBlueprint.Targets.NatFragment
