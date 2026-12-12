import FirBlueprint.Targets.CapturedSumBoundary

/-! Predict the observable behavior of a compiled sum without constructing
its source heap, invoking the compiler, or storing all intermediate sums. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

/-- The event count comes from the concrete runtime's external trace. -/
inductive Receipt where
  | noCall
  | exhaustedFuel
  | returned (answer cursor events : Nat)
  | trapped (cursor requested events : Nat)
  deriving BEq, Repr

/-- Read the physical result. Retain unexpected outcomes as `none`,
distinct from a call that could not start. -/
def inspect? : Option (Wasm.Result Host) → Option Receipt
  | none => some .noCall
  | some .OutOfFuel => some .exhaustedFuel
  | some (.Success values last) => do
    let answer ← decodeResult? last values
    return .returned answer last.host.runtime.heap.heapCursor last.host.runtime.trace.size
  | some (.Trap last _) => do
    let some (.runtime (.target (.memory (.addressSpaceExhausted endAt)))) :=
      last.host.failure? | none
    return .trapped last.host.runtime.heap.heapCursor endAt last.host.runtime.trace.size
  | _ => none

private def advance (head : Nat) : Receipt → Receipt
  | .returned tail cursor events =>
    let next := cursor + naturalAllocationBytes (head + tail)
    if next ≤ wordModulus then .returned (head + tail) next (events + 1)
    else .trapped cursor next events
  | stopped => stopped

private def inputCharge (cursor n : Nat) : Nat := cursor + (naturalAllocationBytes n + 48)

/-- One pass prices the inputs and one folds over the additions, from
the last list element towards the first. -/
def predictSum (gas : Nat) (xs : List Nat) : Receipt :=
  let base := xs.foldl inputCharge heapBase
  if wordModulus < base then .noCall
  else if gas < 3 * xs.length + 2 then .exhaustedFuel
  else xs.foldr advance (.returned 0 base 0)

private theorem inputPrice (xs : List Nat) (cursor : Nat) :
    xs.foldl inputCharge cursor = cursor + bytes xs := by
  induction xs generalizing cursor with
  | nil => rfl
  | cons n xs ih =>
    rw [List.foldl_cons, ih, inputCharge, bytes, cellCost]
    omega

private theorem folded {base : Nat} {xs : List Nat}
    (room : base + sumBytes xs ≤ wordModulus) :
    xs.foldr advance (.returned 0 base 0) = .returned xs.sum (base + sumBytes xs) xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [sumBytes, ← Nat.add_assoc] at room
    rw [List.foldr_cons, ih (by omega), advance]
    simp only [ite_eq_left room, List.length_cons, List.sum_cons, sumBytes, ← Nat.add_assoc]

private theorem stopped (xs : List Nat) (cursor requested events : Nat) :
    xs.foldr advance (.trapped cursor requested events) = .trapped cursor requested events := by
  induction xs with
  | nil => rfl
  | cons n xs ih => rw [List.foldr_cons, ih]; rfl

private theorem fold_failed {base xs last} (msg : String)
    (failed : SumMachine.FailedAt base xs last) :
    inspect? (some (.Trap last msg)) = some (xs.foldr advance (.returned 0 base 0)) := by
  obtain ⟨pre, n, tail, rfl, events, cursor, valid, exceeded, trap⟩ := failed
  rw [cursor] at valid exceeded trap
  rw [List.foldr_append, List.foldr_cons, folded valid, advance]
  simp only [ite_eq_right (Nat.not_le.mpr exceeded), stopped, inspect?, trap, cursor, events,
    Nat.zero_add]
  rfl

/-- This covers arbitrary natural lists, both sides of the gas boundary,
all successful values and cursors, and the precise failing request after
the concrete trace's prefix of completed additions. -/
theorem inspect_sum (gas : Nat) (xs : List Nat) :
    inspect? (invoke? capturedListSum ``sourceListSum gas xs) = some (predictSum gas xs) := by
  unfold predictSum
  rw [inputPrice]
  by_cases room : heapBase + bytes xs ≤ wordModulus
  · simp only [ite_eq_right (Nat.not_lt.mpr room)]
    rcases sumOutcome room with
      ⟨last, values, cursor, valid, events, decoded, raw⟩ | ⟨last, msg, failed, raw⟩
    · rw [raw]
      split
      · rename_i enough
        rw [ite_eq_right (Nat.not_lt.mpr enough), folded (cursor ▸ valid)]
        simp [inspect?, decoded, cursor, events]
      · rw [ite_eq_left (by omega)]
        rfl
    · rw [raw]
      split
      · rename_i enough
        rw [ite_eq_right (Nat.not_lt.mpr enough)]
        exact fold_failed msg failed
      · rw [ite_eq_left (by omega)]
        rfl
  · rw [noRoom (Nat.lt_of_not_ge room)]
    simp [inspect?, Nat.lt_of_not_ge room]


end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
