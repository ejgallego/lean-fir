import Fir.Wasm.ABI

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Count a sequence of ownership changes on one ordinary live closure.
True increments the count and false decrements it. Stop at the first
overflow or release, even if a later operation would restore the count. -/
def rcBalance (n : Nat) : List (Bool × Nat) → Option Nat
  | [] => some n
  | (true, amount) :: rest =>
    if n + amount < UInt32.size then rcBalance (n + amount) rest else none
  | (false, amount) :: rest =>
    if amount < n then rcBalance (n - amount) rest else none

/-- Successful prefixes expose the exact count needed by the suffix. -/
theorem rcBalance_append (n : Nat) (left right : List (Bool × Nat)) :
    rcBalance n (left ++ right) = (rcBalance n left).bind (fun m => rcBalance m right) := by
  induction left generalizing n with
  | nil => rfl
  | cons step rest ih =>
    obtain ⟨b, a⟩ := step
    cases b <;> simp only [List.cons_append, rcBalance] <;> split
    all_goals first | exact ih _ | rfl

/-- Every checked prefix ends with a positive count that fits a header.
The count, plus all decrements, equals the starting count plus all increments. -/
theorem rcBalance_accounting
    {n final : Nat} {steps : List (Bool × Nat)}
    (positive : 0 < n) (fits : n < UInt32.size)
    (ok : rcBalance n steps = some final) :
    0 < final ∧ final < UInt32.size ∧
      final + (steps.map fun s => if s.1 then 0 else s.2).sum =
        n + (steps.map fun s => if s.1 then s.2 else 0).sum := by
  induction steps generalizing n with
  | nil =>
    cases ok
    exact ⟨positive, fits, rfl⟩
  | cons step rest ih =>
    obtain ⟨b, a⟩ := step
    cases b with
    | false =>
      rw [rcBalance] at ok
      split at ok
      · obtain ⟨pos, bound, account⟩ := ih (n := n - a) (by omega) (by omega) ok
        refine ⟨pos, bound, ?_⟩
        simp only [List.map_cons, List.sum_cons, Bool.false_eq_true, ↓reduceIte]
        omega
      · contradiction
    | true =>
      rw [rcBalance] at ok
      split at ok
      · obtain ⟨pos, bound, account⟩ := ih (n := n + a) (by omega) (by assumption) ok
        refine ⟨pos, bound, ?_⟩
        simp only [List.map_cons, List.sum_cons, ↓reduceIte]
        omega
      · contradiction

/-- The scan accepts exactly when every prefix, including the empty
one, keeps the mathematical count positive and representable. Using
two sums avoids truncating subtraction at zero. -/
theorem rcBalance_iff {n : Nat} {steps : List (Bool × Nat)}
    (positive : 0 < n) (fits : n < UInt32.size) :
    (∃ final, rcBalance n steps = some final) ↔
      ∀ left right, steps = left ++ right →
        let added := (left.map fun s => if s.1 then s.2 else 0).sum
        let removed := (left.map fun s => if s.1 then 0 else s.2).sum
        removed < n + added ∧ n + added < UInt32.size + removed := by
  constructor
  · rintro ⟨final, ok⟩ left right rfl
    rw [rcBalance_append] at ok
    cases checked : rcBalance n left with
    | none => simp [checked] at ok
    | some m =>
      obtain ⟨_, _, _⟩ := rcBalance_accounting positive fits checked
      dsimp only
      omega
  · intro valid
    induction steps generalizing n with
    | nil => exact ⟨n, rfl⟩
    | cons step steps ih =>
      have first := valid [step] steps rfl
      have later := fun left right (h : steps = left ++ right) =>
        valid (step :: left) right (by simp only [List.cons_append, h])
      obtain ⟨inc, amount⟩ := step
      cases inc <;>
        simp only [List.map_cons, List.map_nil, List.sum_nil, List.sum_cons,
          Bool.false_eq_true, ↓reduceIte] at first later
      · rw [rcBalance, ite_eq_left (show amount < n by omega)]
        apply ih (by omega) (by omega)
        intro left right h
        have := later left right h
        dsimp only
        omega
      · rw [rcBalance, ite_eq_left (show n + amount < UInt32.size by omega)]
        apply ih (by omega) (by omega)
        intro left right h
        have := later left right h
        dsimp only
        omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
