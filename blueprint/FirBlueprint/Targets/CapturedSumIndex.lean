import FirBlueprint.Targets.CapturedListWidth

/-! Locate the first failed addition even when suffixes have different
limb counts. Index zero denotes the first element in source order. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms
open private sumBytes_suffix from FirBlueprint.Targets.CapturedSumState

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

open SumMachine

/-- Cursor required to finish the suffix at position `i`. All heads and
constructors were marshalled before the recursive calls began. -/
def suffixEnd (xs : List Nat) (i : Nat) : Nat :=
  heapBase + bytes xs + sumBytes (xs.drop i)

theorem suffixEnd_anti (xs : List Nat) {i j : Nat} (le : i ≤ j) :
    suffixEnd xs j ≤ suffixEnd xs i := by
  apply Nat.add_le_add_left
  have h := sumBytes_suffix ((xs.drop i).take (j - i)) ((xs.drop i).drop (j - i))
  rw [List.take_append_drop, List.drop_drop, Nat.add_sub_of_le le] at h
  exact h

theorem crossing_unique (xs : List Nat) {i j : Nat}
    (hi : suffixEnd xs (i+1) ≤ wordModulus) (lo : wordModulus < suffixEnd xs i)
    (hi' : suffixEnd xs (j+1) ≤ wordModulus) (lo' : wordModulus < suffixEnd xs j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with ij | eq | ji
  · exact False.elim (Nat.not_lt.mpr ((suffixEnd_anti xs ij).trans hi) lo')
  · exact eq
  · exact False.elim (Nat.not_lt.mpr ((suffixEnd_anti xs ji).trans hi') lo)

private theorem faultLocation {xs : List Nat} {last : Wasm.Store Host}
    (failed : FailedAt (heapBase + bytes xs) xs last) :
    ∃ i, suffixEnd xs (i+1) ≤ wordModulus ∧ wordModulus < suffixEnd xs i ∧
      last.host.runtime.trace.size + i + 1 = xs.length ∧
      last.host.runtime.heap.heapCursor = suffixEnd xs (i+1) ∧
      last.host.failure? = some (.runtime (.target (.memory (.addressSpaceExhausted (suffixEnd xs i))))) := by
  obtain ⟨pre, x, tail, rfl, events, cursor, valid, exceeded, trap⟩ := failed
  refine ⟨pre.length, ?_⟩
  have drop : (pre ++ x :: tail).drop (pre.length + 1) = tail := by
    rw [← List.drop_drop, List.drop_left]; rfl
  simp only [suffixEnd, drop, List.drop_left, sumBytes, ← Nat.add_assoc, ← cursor]
  refine ⟨valid, exceeded, ?_, trivial, trap⟩
  rw [List.length_append, List.length_cons]
  omega

private theorem trapCause {xs : List Nat} {last msg gas}
    (ran : invoke? capturedListSum ``sourceListSum gas xs = some (.Trap last msg)) :
    3 * xs.length + 2 ≤ gas ∧ FailedAt (heapBase + bytes xs) xs last := by
  by_cases room : heapBase + bytes xs ≤ wordModulus
  · by_cases paid : heapBase + (bytes xs + sumBytes xs) ≤ wordModulus
    · obtain ⟨_, _, _, _, _, _, _, raw, _⟩ := sum paid
      rw [raw] at ran
      split at ran <;> cases ran
    · obtain ⟨_, _, failed, raw⟩ := sumTrap room (Nat.lt_of_not_ge paid)
      rw [raw] at ran
      split at ran
      · cases ran
        exact ⟨by assumption, failed⟩
      · cases ran
  · rw [noRoom (Nat.lt_of_not_ge room)] at ran
    contradiction

/-- A trap at `i` is observed through its exact store cursor and failed
request. The inequalities select a unique source position even when
other additions are free or use more than one limb. -/
theorem sum_trap_iff (xs : List Nat) (gas i : Nat) :
    (∃ last msg, invoke? capturedListSum ``sourceListSum gas xs = some (.Trap last msg) ∧
      last.host.runtime.trace.size + i + 1 = xs.length ∧
      last.host.runtime.heap.heapCursor = suffixEnd xs (i+1) ∧
      last.host.failure? = some (.runtime (.target (.memory (.addressSpaceExhausted (suffixEnd xs i)))))) ↔
    3 * xs.length + 2 ≤ gas ∧ suffixEnd xs (i+1) ≤ wordModulus ∧ wordModulus < suffixEnd xs i := by
  constructor
  · rintro ⟨last, msg, ran, _, cursor, fault⟩
    obtain ⟨depth, failed⟩ := trapCause ran
    obtain ⟨j, fits, short, _, current, other⟩ := faultLocation failed
    rw [current] at cursor
    rw [other] at fault
    simp at fault
    refine ⟨depth, cursor ▸ fits, ?_⟩
    exact fault ▸ short
  · rintro ⟨depth, fits, short⟩
    have room : heapBase + bytes xs ≤ wordModulus :=
      Nat.le_trans (Nat.le_add_right ..) fits
    have unpaid := Nat.lt_of_lt_of_le short (suffixEnd_anti xs (Nat.zero_le i))
    rw [suffixEnd, List.drop_zero, Nat.add_assoc] at unpaid
    obtain ⟨last, msg, failed, raw⟩ := sumTrap room unpaid
    obtain ⟨j, paid, exceeded, count, cursor, fault⟩ := faultLocation failed
    cases crossing_unique xs fits short paid exceeded
    exact ⟨last, msg, by rw [raw, ite_eq_left depth], count, cursor, fault⟩

open private replicate_bytes max_sum same_width from FirBlueprint.Targets.CapturedListWidth

/-- At the first failing length for maximal UInt64 heads, the right-to-left
sum reaches source position one with sixteen bytes left. Its two-limb sum
needs forty-eight bytes. -/
theorem firstOverflow64 (xs : List Nat)
    (shape : xs = List.replicate 31580635 18446744073709551615) :
    ∃ last msg, invoke? capturedListSum ``sourceListSum 94741907 xs = some (.Trap last msg) ∧
      last.host.runtime.trace.size = 31580633 ∧
      last.host.runtime.heap.heapCursor = 4294967280 ∧
      last.host.failure? = some (.runtime (.target (.memory (.addressSpaceExhausted 4294967328)))) := by
  have ends : suffixEnd xs 2 = 4294967280 ∧ suffixEnd xs 1 = 4294967328 := by
    have cost (n : Nat) (le : n ≤ UInt64.size) :
        sumBytes (List.replicate n 18446744073709551615) = 48 * n - 8 :=
      max_sum (k := 1) (by decide) le
    unfold suffixEnd
    rw [shape, replicate_bytes, List.drop_replicate, List.drop_replicate,
      cost _ (by decide), cost _ (by decide),
      show naturalAllocationBytes 18446744073709551615 = 40 from same_width (k := 1) (by decide)]
    decide
  have len : xs.length = 31580635 := by rw [shape, List.length_replicate]
  have result := (sum_trap_iff xs 94741907 1).mpr
    ⟨by rw [len], by rw [ends.1]; decide, by rw [ends.2]; decide⟩
  obtain ⟨last, msg, ran, count, cursor, fault⟩ := result
  exact ⟨last, msg, ran, by omega, cursor.trans ends.1, by rwa [ends.2] at fault⟩


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
