import FirBlueprint.Targets.CapturedCharges
import FirBlueprint.Targets.CapturedListEntry

/-! Address bounds for constructing and summing lists of unsigned 32-bit inputs. -/

open Lean Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete
open private consInfo from FirBlueprint.Targets.CoreFragmentPreservation

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

/-- All heads are unsigned word payloads. -/
def Words (xs : List Nat) : Prop := ∀ n ∈ xs, n ≤ 4294967295

theorem Words.tail {x xs} (small : Words (x :: xs)) : Words xs :=
  fun n mem => small n (List.mem_cons_of_mem _ mem)

theorem Words.tagged {xs} (small : Words xs) : ∀ n ∈ xs, n ≤ maxTaggedPayload :=
  fun n mem => Nat.le_trans (small n mem) (by decide)

theorem Words.sum_le {xs} (small : Words xs) : xs.sum ≤ xs.length * 4294967295 := by
  induction xs with
  | nil => simp
  | cons n xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := small n (by simp)
    have := ih small.tail
    omega

theorem cellCost : constructorAllocationBytes consInfo = 48 := by decide +kernel

/-- The input budget pays for every constructor and promoted head. -/
theorem input_eq {xs} (small : Words xs) :
    bytes xs = 48 * xs.length + 40 * xs.countP (maxImmediatePayload < ·) := by
  induction xs with
  | nil => simp [bytes]
  | cons n xs ih =>
    simp only [bytes, cellCost, ih small.tail, naturalBytes_of_tagged (small.tagged n (by simp)),
      List.length_cons, List.countP_cons, decide_eq_true_eq]
    split <;> omega

theorem input_bounds {xs} (small : Words xs) :
    48 * xs.length ≤ bytes xs ∧ bytes xs ≤ 88 * xs.length := by
  rw [input_eq small]
  have count : xs.countP (maxImmediatePayload < ·) ≤ xs.length := List.countP_le_length
  omega

/-- Whenever the input alone could fit, every suffix sum fits a source tag. -/
theorem sum_tagged {xs} (small : Words xs) (room : heapBase + bytes xs ≤ wordModulus) :
    xs.sum ≤ maxTaggedPayload := by
  have := (input_bounds small).1
  have := small.sum_le
  unfold heapBase wordModulus at room
  unfold maxTaggedPayload
  omega

/-- The additions run from the last element back to the first. Each
nonempty suffix contributes one potentially promoted partial sum. -/
def promotedSums : List Nat → Nat
  | [] => 0
  | n :: ns => promotedSums ns + if maxImmediatePayload < n + ns.sum then 1 else 0

theorem promotedSums_le (xs : List Nat) : promotedSums xs ≤ xs.length := by
  induction xs with
  | nil => simp [promotedSums]
  | cons n xs ih =>
    rw [promotedSums, List.length_cons]
    split <;> omega

theorem sum_eq {xs} (small : Words xs) (room : heapBase + bytes xs ≤ wordModulus) :
    sumBytes xs = 40 * promotedSums xs := by
  induction xs with
  | nil => decide
  | cons n xs ih =>
    have tag := sum_tagged small room
    rw [List.sum_cons] at tag
    have tail : heapBase + bytes xs ≤ wordModulus := by
      rw [bytes] at room
      omega
    rw [sumBytes, ih small.tail tail, naturalBytes_of_tagged tag, promotedSums]
    split <;> omega

/-- At most 48 bytes for each constructor plus two 40-byte promotions,
one for its head and one for the partial sum. -/
theorem sum_fits {xs} (small : Words xs) (length : xs.length ≤ 33554424) :
    heapBase + (bytes xs + sumBytes xs) ≤ wordModulus := by
  have input := (input_bounds small).2
  have room : heapBase + bytes xs ≤ wordModulus := by
    unfold heapBase wordModulus
    omega
  rw [sum_eq small room]
  have := promotedSums_le xs
  unfold heapBase wordModulus
  omega

private theorem worst (n : Nat) :
    let xs := List.replicate n 4294967295
    Words xs ∧ bytes xs = 88 * n ∧ promotedSums xs = n := by
  induction n with
  | zero => simp [Words, bytes, promotedSums]
  | succ n ih =>
    obtain ⟨small, cost, count⟩ := ih
    rw [List.replicate_succ]
    refine ⟨?_, ?_, ?_⟩
    · intro m mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact le_rfl
      · exact small m rest
    · rw [bytes, cellCost, cost, show naturalAllocationBytes 4294967295 = 40 by decide]
      omega
    · rw [promotedSums, count, ite_eq_left (by unfold maxImmediatePayload; omega)]

/-- A sharp uniform cutoff for the combined address-space premise.
Individual inputs can fit beyond this length. -/
theorem uniform_iff (n : Nat) :
    (∀ xs : List Nat, Words xs → xs.length = n →
      heapBase + (bytes xs + sumBytes xs) ≤ wordModulus) ↔ n ≤ 33554424 := by
  refine ⟨fun all => ?_, fun bound xs small len => sum_fits small (len ▸ bound)⟩
  obtain ⟨small, input, count⟩ := worst n
  have room := all _ small (List.length_replicate ..)
  rw [sum_eq small (by omega), count, input] at room
  unfold heapBase wordModulus at room
  omega

/-- Length needs room only for the input. The worst case promotes
every element, costing a further 40 bytes per cons. -/
theorem input_uniform_iff (n : Nat) :
    (∀ xs : List Nat, Words xs → xs.length = n →
      heapBase + bytes xs ≤ wordModulus) ↔ n ≤ 48806434 := by
  constructor
  · intro all
    obtain ⟨small, cost, _⟩ := worst n
    have room := all _ small (List.length_replicate ..)
    rw [cost] at room
    unfold heapBase wordModulus at room
    omega
  · intro le xs small len
    have := (input_bounds small).2
    unfold heapBase wordModulus
    omega

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
