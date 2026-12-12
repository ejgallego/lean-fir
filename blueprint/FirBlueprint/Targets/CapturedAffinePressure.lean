import FirBlueprint.Targets.CapturedAffineBatch

/-! Hit each of the three affine additions using only small inputs.
A sequence of calls consuming forty bytes each positions the module
cursor. The final pair then requests three forty-byte promotions. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.NatFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch

/-- Only the final addition is promoted. -/
def filler : Args := (1073741824, 0)

/-- Each addition is promoted and neither argument requires space. -/
def crossing : Args := (2147483647, 1)

theorem fillerCost (n : Nat) :
    cost (List.replicate n filler) = 40 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, filler] at *
    rw [cost, ih, show totalBytes 1073741824 0 = 40 by decide, Nat.mul_succ, Nat.add_comm]

private theorem cross (cursor events k : Nat) (phase : k ≤ 2)
    (position : cursor + 40 * k = 4294967264) :
    predict 1 cursor events [crossing] =
      ([], .trap 4294967264 4294967304 (events + k)) := by
  have atPhase : (k = 0 ∧ cursor = 4294967264) ∨ (k = 1 ∧ cursor = 4294967224) ∨
      (k = 2 ∧ cursor = 4294967184) := by omega
  rcases atPhase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private theorem fillerPrefix (n : Nat) (room : n ≤ 107374156) (rest : List Args) :
    predict 1 heapBase 0 (List.replicate n filler ++ rest) =
      let tail := predict 1 (heapBase + 40 * n) (3 * n) rest
      (List.replicate n 2147483649 ++ tail.1, tail.2) := by
  have fits : heapBase + cost (List.replicate n filler) ≤ wordModulus := by
    rw [fillerCost, heapBase, wordModulus]
    omega
  rw [paid_prefix (by decide) fits, fillerCost, List.length_replicate, Nat.zero_add]
  simp only [answers, List.map_replicate]
  rfl

theorem crossing_prediction (n k : Nat) (phase : k ≤ 2) (count : n + k = 107374156) :
    predict 1 heapBase 0 (List.replicate n filler ++ [crossing]) =
      (List.replicate n 2147483649, .trap 4294967264 4294967304 (3 * n + k)) := by
  rw [fillerPrefix n (by omega)]
  have position : heapBase + 40 * n + 40 * k = 4294967264 := by unfold heapBase; omega
  rw [cross _ _ _ phase position]
  simp

/-- An equally sized request can fail at input preparation instead,
when the very next pair starts with a non-immediate operand. -/
theorem marshal_prediction (n : Nat) (count : n = 107374156) :
    predict 1 heapBase 0 (List.replicate n filler ++ [(2147483648, 0)]) =
      (List.replicate n 2147483649, .input (.target (.addressSpaceExhausted 4294967304))) := by
  rw [fillerPrefix n (by omega)]
  have pos : heapBase + 40 * n = 4294967264 := by unfold heapBase; omega
  rw [pos]
  have atLimit : predict 1 4294967264 (3 * n) [(2147483648, 0)] =
      ([], .input (.target (.addressSpaceExhausted 4294967304))) := rfl
  rw [atLimit]
  simp


end FirBlueprint.Targets.CapturedRealAlgorithms.Affine.Batch
