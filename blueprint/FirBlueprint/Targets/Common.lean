import FirTalos.ConcreteRuntimeAlignment

/-! Shared algebraic instances reused across Blueprint target proof modules. -/

namespace FirBlueprint.Targets

open Fir.Wasm

instance instReflBEqCallTarget : ReflBEq CallTarget where
  rfl := by
    intro a
    cases a with
    | declaration name => exact beq_self_eq_true name
    | runtime op => exact beq_self_eq_true op

instance instLawfulBEqCallTarget : LawfulBEq CallTarget where
  eq_of_beq := by
    intro a b eq
    cases a <;> cases b
    · exact congrArg CallTarget.declaration (eq_of_beq eq)
    · contradiction
    · contradiction
    · exact congrArg CallTarget.runtime (eq_of_beq eq)

end FirBlueprint.Targets
