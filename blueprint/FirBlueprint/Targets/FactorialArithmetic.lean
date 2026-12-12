module

public import Mathlib.Data.Nat.Factorial.Basic

/-! Arithmetic shared by the source and concrete representation bounds. -/

namespace FirBlueprint.Targets

/-- Two consecutive factorials bracketing the payload limit determine
exactly which inputs keep the product in range. -/
public theorem factorialFits_iff {k bound : Nat} (last : k.factorial ≤ bound)
    (first : bound < (k + 1).factorial) (n : Nat) :
    n.factorial ≤ bound ↔ n ≤ k := by
  constructor
  · intro small
    exact Nat.le_of_not_gt fun large =>
      Nat.not_le_of_lt first (Nat.le_trans (Nat.factorial_le large) small)
  · exact fun within => Nat.le_trans (Nat.factorial_le within) last

end FirBlueprint.Targets
