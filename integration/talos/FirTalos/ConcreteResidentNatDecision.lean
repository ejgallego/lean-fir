module

public import FirTalos.ConcreteResidentNat

@[expose] public section

namespace FirTalos.Concrete

open Fir.Wasm.Concrete

/-!
# Resident natural decision refinement

This module proves the shared two-immediate branch of the generated
`Nat.decEq`, `Nat.decLt`, and `Nat.decLe` helpers once.  The checked
arbitrary-precision fallback remains an opaque adapted program and is reused
unchanged for every non-immediate pair.
-/

namespace ResidentNatDecision

abbrev DecisionKind := Fir.Wasm.Emit.ResidentBigNumeric.DecisionKind

/-- Select one of the three public generated Nat decision helpers. -/
def decisionFunction : DecisionKind → Fir.Wasm.Function
  | .eq => Fir.Wasm.Emit.ResidentBigNumeric.natDecEqFunction
  | .lt => Fir.Wasm.Emit.ResidentBigNumeric.natDecLtFunction
  | .le => Fir.Wasm.Emit.ResidentBigNumeric.natDecLeFunction

/-- Exact Talos immediate arm, including the branch-local result write. -/
def immediateDecisionProgram (kind : DecisionKind)
    (left right raw : Nat) : Wasm.Program :=
  ResidentPrimitives.immediateNaturalDecision kind left right ++
    [.localSet raw]

/-- Exact Talos suffix returning the decision through the scalar ABI without
borrowing linear-memory scratch. -/
def decisionResultProgram (raw : Nat) : Wasm.Program := [
  .localGet raw,
  .extendUI32,
  .wrapI64,
  .ret]

end ResidentNatDecision

end FirTalos.Concrete
