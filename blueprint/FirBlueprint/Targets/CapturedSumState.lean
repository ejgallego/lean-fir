import FirBlueprint.Targets.CapturedListCost

/-! The recursive sum releases intermediate results. Both tagged and
allocated source naturals are supported. Releasing a value preserves the
target allocation cursor. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine

def exhausted (cursor : Nat) : HostFailure :=
  .runtime (.target (.memory (.addressSpaceExhausted (cursor + 40))))

/-- The arithmetic that first fails asks for one 40-byte promotion.
At most 39 bytes of the address space remain. -/
def Exhausted (st : Wasm.Store Host) : Prop :=
  let cursor := st.host.runtime.heap.heapCursor
  cursor ≤ wordModulus ∧ wordModulus < cursor + 40 ∧
    st.host.failure? = some (exhausted cursor)

/-- The suffix already returned when the very next addition exhausted
the address space. The failed host call leaves its cursor unchanged. -/
def PromotionFailure (base : Nat) (xs : List Nat) (last : Wasm.Store Host) : Prop :=
  Exhausted last ∧ ∃ pre x tail, xs = pre ++ x :: tail ∧
    last.host.runtime.heap.heapCursor = base + sumBytes tail ∧
    maxImmediatePayload < x + tail.sum

private theorem sumBytes_suffix (pre xs : List Nat) : sumBytes xs ≤ sumBytes (pre ++ xs) := by
  induction pre with
  | nil => exact le_rfl
  | cons n pre ih =>
    rw [List.cons_append, sumBytes]
    exact Nat.le_trans ih (Nat.le_add_right ..)

/-- The exact suffix charge may require several limbs. The failing
allocation leaves the cursor just after the successfully summed tail.
Only the additions in that tail appear in the external trace. -/
def FailedAt (base : Nat) (xs : List Nat) (last : Wasm.Store Host) (events : Nat := 0) : Prop :=
  ∃ pre x tail, xs = pre ++ x :: tail ∧
    last.host.runtime.trace.size = events + tail.length ∧
    last.host.runtime.heap.heapCursor = base + sumBytes tail ∧
    last.host.runtime.heap.heapCursor ≤ wordModulus ∧
    let requested := last.host.runtime.heap.heapCursor + naturalAllocationBytes (x + tail.sum)
    wordModulus < requested ∧
    last.host.failure? = some (.runtime (.target (.memory (.addressSpaceExhausted requested))))

theorem FailedAt.cons {base xs last events} (err : FailedAt base xs last events) (x : Nat) :
    FailedAt base (x :: xs) last events := by
  obtain ⟨pre, y, ys, rfl, facts⟩ := err
  exact ⟨x :: pre, y, ys, rfl, facts⟩

theorem FailedAt.short {base xs last events} (err : FailedAt base xs last events) :
    wordModulus < base + sumBytes xs := by
  obtain ⟨pre, y, ys, rfl, _, cursor, _, short, _⟩ := err
  have bound := sumBytes_suffix pre (y :: ys)
  rw [sumBytes] at bound
  omega

theorem FailedAt.promotion {base xs last events} (err : FailedAt base xs last events)
    (tag : xs.sum ≤ maxTaggedPayload) : PromotionFailure base xs last := by
  obtain ⟨pre, y, ys, rfl, _, cursor, paid, short, failure⟩ := err
  rw [List.sum_append, List.sum_cons] at tag
  have price := naturalBytes_of_tagged (show y + ys.sum ≤ maxTaggedPayload by omega)
  rw [price] at short failure
  split at short
  · rename_i big
    rw [ite_eq_left big] at failure
    exact ⟨⟨paid, short, failure⟩, pre, y, ys, rfl, cursor, big⟩
  · omega

private theorem multiple {xs : List Nat} (tag : xs.sum ≤ maxTaggedPayload) :
    40 ∣ sumBytes xs := by
  induction xs with
  | nil => decide
  | cons n xs ih =>
    rw [List.sum_cons] at tag
    rw [sumBytes, naturalBytes_of_tagged tag]
    apply Nat.dvd_add (ih (by omega))
    split <;> simp

/-- Each paid promotion consumes a full 40-byte block. -/
theorem PromotionFailure.cursor {base xs last} (err : PromotionFailure base xs last)
    (tag : xs.sum ≤ maxTaggedPayload) :
    last.host.runtime.heap.heapCursor = base + 40 * ((wordModulus - base) / 40) := by
  obtain ⟨⟨paid, short, _⟩, pre, y, ys, rfl, cursor, _⟩ := err
  rw [List.sum_append, List.sum_cons] at tag
  have blocks := multiple (xs := ys) (by omega)
  omega

private theorem prefixCharge (pre : List Nat) {y : Nat} {ys : List Nat}
    (big : maxImmediatePayload < y + ys.sum)
    (tag : (pre ++ y :: ys).sum ≤ maxTaggedPayload) :
    sumBytes (pre ++ y :: ys) = sumBytes ys + 40 * (pre.length + 1) := by
  induction pre with
  | nil =>
    rw [List.nil_append, List.sum_cons] at tag
    rw [List.nil_append, sumBytes, naturalBytes_of_tagged tag, ite_eq_left big]
    simp
  | cons n pre ih =>
    rw [List.cons_append, List.sum_cons] at tag
    have large : maxImmediatePayload < n + (pre ++ y :: ys).sum := by
      rw [List.sum_append, List.sum_cons]
      omega
    rw [List.cons_append, sumBytes, naturalBytes_of_tagged tag, ite_eq_left large,
      ih (by omega), List.length_cons]
    omega

/-- Zero-based position in source order of the first addition to fail
during the right-to-left traversal. -/
def failedIndex (base : Nat) (xs : List Nat) : Nat :=
  sumBytes xs / 40 - ((wordModulus - base) / 40 + 1)

theorem PromotionFailure.index {base xs last} (err : PromotionFailure base xs last)
    (tag : xs.sum ≤ maxTaggedPayload) :
    ∃ x tail, xs.drop (failedIndex base xs) = x :: tail ∧
      base + sumBytes tail = last.host.runtime.heap.heapCursor ∧
      maxImmediatePayload < x + tail.sum := by
  have cur := err.cursor tag
  obtain ⟨_, pre, y, ys, rfl, cursor, promoted⟩ := err
  have cost := prefixCharge pre promoted tag
  have index : failedIndex base (pre ++ y :: ys) = pre.length := by
    unfold failedIndex
    omega
  exact ⟨y, ys, by rw [index, List.drop_left], cursor.symm, promoted⟩

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine
