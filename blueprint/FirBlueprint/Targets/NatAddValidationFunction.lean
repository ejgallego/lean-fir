import FirBlueprint.Targets.NatAddValidationStack

/-!
# Whole-function validation around the Nat-add body traversals

Actual lowering discharges local-identifier uniqueness. Whole-function
validation then needs only the label and instruction traversal equations on
the known six-instruction body in its exact production validator context.
-/

open Lean Lean.Compiler Fir.Wasm
open private firstDuplicateIndexed? validateFunctionWithIndex from Fir.Wasm.Validate

namespace FirBlueprint.Targets

private theorem firstDuplicateIndexed_triple (first second third : FVarId)
    (firstSecond : first ≠ second) (firstThird : first ≠ third)
    (secondThird : second ≠ third) :
    firstDuplicateIndexed? #[first, second, third] = none := by
  simp [firstDuplicateIndexed?, ← Array.forIn_toList, List.forIn_cons,
    firstSecond, firstThird, secondThird]

/-- The exact duplicate-local checker used by production validation accepts
the actual generated rows, independently of their selected kinds. -/
theorem natAddValidatorLocalsUniqueOfLowerSupported
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (function : Fir.Wasm.Function) (selected : source.functions = #[function]) :
    firstDuplicateIndexed? ((function.params ++ function.locals).map (·.fst)) = none := by
  obtain ⟨actual, leftKind, rightKind, resultKind, functions, params, locals, _⟩ :=
    natAddGeneratedLocalRowsOfLowerSupported lowered
  have same := Array.singleton_inj.mp (functions.symm.trans selected)
  subst actual
  have ids : ((function.params ++ function.locals).map (·.fst)) =
      #[natAddLeftParameter.fvarId, natAddRightParameter.fvarId, natAddCall.fvarId] := by
    simp [params, locals]
  rw [ids]
  apply firstDuplicateIndexed_triple
  · intro equal
    exact natAddCaptureDistinct.1 (congrArg FVarId.name equal.symm)
  · intro equal
    exact natAddCaptureDistinct.2.1 (congrArg FVarId.name equal.symm)
  · intro equal
    exact natAddCaptureDistinct.2.2 (congrArg FVarId.name equal.symm)

/-- The actual generated function passes production validation once the two
body traversals yield no labels and a terminal flow with no escaping branch.
The local duplicate check and all validator pre/post checks are discharged. -/
theorem natAddValidateFunctionOfBodyTraversal
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (function : Fir.Wasm.Function) (selected : source.functions = #[function])
    (labels : collectLabels natAddSymbolicBody = [])
    (checked : checkInstructions (natAddValidatorContext source function) (some [])
      natAddSymbolicBody = .ok { fallthrough := none, branches := [] }) :
    validateFunction source function = .ok () := by
  obtain ⟨actual, imp, functions, _, body, _⟩ :=
    natAddGeneratedModuleOfLowerSupported lowered
  have same := Array.singleton_inj.mp (functions.symm.trans selected)
  subst actual
  have unique := natAddValidatorLocalsUniqueOfLowerSupported lowered function selected
  simp only [validateFunction, validateFunctionWithIndex, unique, body, labels]
  change ((do
    let flow ← checkInstructions (natAddValidatorContext source function) (some []) natAddSymbolicBody
    if let some label := flow.branches.head? then
      throw (SymbolicError.escapingBranch function.name label)
    if let some actual := flow.fallthrough then
      unless stackMatches actual function.results.toList do
        throw (SymbolicError.stackMismatch function.name function.results.toList actual)) :
      Except SymbolicError Unit) = .ok ()
  rw [checked]
  rfl

end FirBlueprint.Targets
