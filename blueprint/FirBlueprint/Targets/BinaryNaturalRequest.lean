import FirTalos.ConcreteRuntime

/-! Request formation uses only operation metadata and the two represented
operands. It is independent of any particular compiled caller. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure FirTalos
open FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets

/-- The source types and semantic signature selected by the actual retained
Nat-add external. This is metadata for the production resolver, independent
of any implementation of the external operation. -/
def natAddExternalOperation : FirTalos.ExternalOperation := {
  name := ``Nat.add
  paramTypes := #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
  resultType := LCNF.ImpureType.tobject
  signature := { params := #[.tobject, .tobject], results := #[.tobject] } }

/-- Two related arguments give a related request for any binary operation
with two tagged-object parameters. -/
theorem binaryNaturalRequestRelated
    (operation : ExternalOperation) (witness : RefinementWitness)
    (leftWord rightWord : Word32) (leftValue rightValue : Value)
    (parameterCount : operation.paramTypes.size = 2)
    (parameterKinds : operation.signature.params = #[.tobject, .tobject])
    (leftRelated : ValueRel witness .tobject (.word32 leftWord) leftValue)
    (rightRelated : ValueRel witness .tobject (.word32 rightWord) rightValue) :
    ConcreteExternalRequestRel witness
      (concreteExternalRequest operation .tobject #[.word32 leftWord, .word32 rightWord])
      (operation.request #[leftValue, rightValue]) := by
  refine {
    name := rfl
    paramTypes := rfl
    resultType := rfl
    paramTypesSize := by simpa [concreteExternalRequest, parameterKinds] using parameterCount
    paramKindsSize := by simp [concreteExternalRequest, parameterKinds, ExternalOperation.request]
    argsSize := rfl
    arguments := ?_ }
  intro index kind lane value kindFound laneFound valueFound
  cases index with
  | zero =>
      simp [concreteExternalRequest, parameterKinds, ExternalOperation.request] at kindFound laneFound valueFound
      subst kind lane value
      exact leftRelated
  | succ index =>
      cases index with
      | zero =>
          simp [concreteExternalRequest, parameterKinds, ExternalOperation.request] at kindFound laneFound valueFound
          subst kind lane value
          exact rightRelated
      | succ index =>
          simp [concreteExternalRequest, parameterKinds] at kindFound

end FirBlueprint.Targets
