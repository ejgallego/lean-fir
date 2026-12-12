import FirBlueprint.Targets.NatFragmentMonotone
import FirBlueprint.Targets.NatFragmentMultiStep

/-! The exact diagonal domain of the multi-step program. The argument
uses limb counts without constructing an address-space-sized value. -/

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

def plan : Formula :=
  ⟨⟨2, 1, 1⟩, [⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 0, 1⟩, ⟨2, 1, 1⟩]⟩

theorem exactPlan : formula multiStepProgram `natFragmentMultiStep = plan ∧
    neededFuel multiStepProgram `natFragmentMultiStep = 13 := by
  exact ⟨rfl, rfl⟩

theorem demands (a b : Nat) :
    plan.demands a b = [1, a + b, a + 1, (a + b) + (a + 1)] := by
  simp [Formula.demands, plan, Form.atPair]
  omega

def beforeLast (a b : Nat) : Nat :=
  inputEnd a b + naturalAllocationBytes (a + b) + naturalAllocationBytes (a + 1)

theorem required (a b : Nat) :
    plan.required a b = beforeLast a b + naturalAllocationBytes ((a + b) + (a + 1)) := by
  have costs : plan.bytes a b = ((plan.demands a b).map naturalAllocationBytes).sum := by
    simp [Formula.bytes, Formula.demands, List.map_map, Function.comp_def]
  rw [Formula.required, costs, demands]
  simp only [beforeLast, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    show naturalAllocationBytes 1 = 0 by rfl]
  omega

private theorem upper (n : Nat) : naturalAllocationBytes n ≤ 32 + 8 * (naturalLimbs n).length := by
  rw [price_eq]
  split <;> omega

private theorem large {n : Nat} (wide : 1 < (naturalLimbs n).length) :
    naturalAllocationBytes n = 32 + 8 * (naturalLimbs n).length := by
  rw [price_eq]
  exact ite_eq_right (fun small => Nat.not_le.mpr wide
    ((width_bound (by decide : 0 < 1)).mpr (small.trans_lt (by decide))))

private theorem widths (a : Nat) :
    (naturalLimbs (a + a)).length ≤ (naturalLimbs a).length + 1 ∧
    (naturalLimbs (a + 1)).length ≤ (naturalLimbs a).length + 1 ∧
    (naturalLimbs ((a + a) + (a + 1))).length ≤ (naturalLimbs a).length + 2 := by
  have first := NatAddRun.sumWidth a a
  have second := NatAddRun.sumWidth a 1
  have last := NatAddRun.sumWidth (a + a) (a + 1)
  have one : (naturalLimbs 1).length = 1 := by rw [naturalLimbs]; rfl
  have pos := width_pos a
  omega

theorem diagonal (a : Nat) :
    plan.required a a ≤ wordModulus ↔ (naturalLimbs a).length ≤ 107374152 := by
  rw [required, beforeLast, inputEnd, show heapBase = 1024 by rfl, show wordModulus = 4294967296 by rfl]
  constructor
  · intro fits
    by_contra wide
    have eq := large (n := a) (by omega)
    have h₁ := price_mono (Nat.le_add_right a a)
    have h₂ := price_mono (Nat.le_add_right a 1)
    have h₃ := price_mono (Nat.le_add_right (a + a) (a + 1))
    omega
  · intro narrow
    obtain ⟨_, _, _⟩ := widths a
    have := upper a
    have x := upper (a + a)
    have y := upper (a + 1)
    have z := upper ((a + a) + (a + 1))
    omega

theorem firstOver {a : Nat} (wide : (naturalLimbs a).length = 107374153) :
    beforeLast a a ≤ wordModulus ∧ wordModulus + 8 ≤ plan.required a a ∧
    firstUnpaid (inputEnd a a) (plan.demands a a) =
      some (beforeLast a a, (a + a) + (a + 1)) := by
  have x := upper (a + a)
  have y := upper (a + 1)
  obtain ⟨_, _, _⟩ := widths a
  have enough : beforeLast a a ≤ wordModulus := by
    have := upper a
    rw [beforeLast, inputEnd, show heapBase = 1024 by rfl, show wordModulus = 4294967296 by rfl]
    omega
  have overflow : wordModulus + 8 ≤ plan.required a a := by
    have eq := large (n := a) (by omega)
    have h₁ := price_mono (Nat.le_add_right a a)
    have h₂ := price_mono (Nat.le_add_right a 1)
    have h₃ := price_mono (Nat.le_add_right (a + a) (a + 1))
    rw [required, beforeLast, inputEnd, show heapBase = 1024 by rfl, show wordModulus = 4294967296 by rfl]
    omega
  refine ⟨enough, overflow, ?_⟩
  rw [required] at overflow
  unfold beforeLast at *
  rw [demands]
  simp only [firstUnpaid, show naturalAllocationBytes 1 = 0 by rfl, Nat.add_zero]
  split_ifs <;> first | rfl | omega

end Multi

end FirBlueprint.Targets.NatFragment
