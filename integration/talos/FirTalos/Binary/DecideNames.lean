module

public import Lean

/-!
# Comparing names by evaluation

Lean hides the body of `Name.beq`, so a module cannot evaluate `a == b` for
names. `nameEq` is the same test with a visible body. `name_beq_eq` rewrites
one into the other, and then `decide` can evaluate the test.
-/

@[expose] public section

set_option autoImplicit false
namespace FirTalos.Binary.DecideNames
open Lean (Name)

/-- Equality of names, with a body that `decide` can evaluate. -/
def nameEq : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p s, .str q t => decide (s = t) && nameEq p q
  | .num p m, .num q n => decide (m = n) && nameEq p q
  | _, _ => false

theorem nameEq_iff : ∀ {a b : Name}, nameEq a b = true ↔ a = b
  | .anonymous, b => by cases b <;> simp [nameEq]
  | .str p s, b => by cases b <;> simp [nameEq, nameEq_iff (a := p), and_comm]
  | .num p s, b => by cases b <;> simp [nameEq, nameEq_iff (a := p), and_comm]

@[simp] theorem nameEq_self (a : Name) : nameEq a a = true := nameEq_iff.mpr rfl

theorem name_beq_eq (a b : Name) : (a == b) = nameEq a b := by
  rw [Bool.eq_iff_iff, beq_iff_eq, nameEq_iff]

end FirTalos.Binary.DecideNames
