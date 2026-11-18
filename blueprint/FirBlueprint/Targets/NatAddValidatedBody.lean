import FirBlueprint.Targets.NatAddValidationFunction
import FirBlueprint.Targets.SymbolicValidatorEquations
import Fir.Wasm.Validate

/-!
# Production validation of the retained Nat-add body

The sourced production instruction rules and total label collector discharge
the checking equations on the existing six-instruction body. The actual generated
function therefore passes whole-function validation from lowering and canonical ABI.
-/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets

/-- The actual symbolic body introduces no structured-control labels. -/
theorem natAddSymbolicBodyLabelFree : collectLabels natAddSymbolicBody = [] := by
  rw [collectLabels_eq_flatMap]
  simp [natAddSymbolicBody, collectLabelsInstruction]

/-- In the generated function’s indexed context, the checker reaches the return
with no fallthrough and no escaping branch. -/
theorem natAddSymbolicBodyCheckedOfLowerSupported
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (function : Fir.Wasm.Function) (selected : source.functions = #[function]) :
    checkInstructions (natAddValidatorContext source function) (some [])
      natAddSymbolicBody = .ok { fallthrough := none, branches := [] } := by
  obtain ⟨actual, returnKind, functions, body, params, locals, returns,
    left, right, result, called, argumentsPopped, resultPopped, returnMatched⟩ :=
      natAddGeneratedValidationStackOfCanonicalAbi lowered canonical
  have same := Array.singleton_inj.mp (functions.symm.trans selected)
  subst actual
  simp [natAddSymbolicBody, checkInstructions_cons, checkInstructions_nil,
    symbolicValidatorLocalGet, symbolicValidatorLocalSet, symbolicValidatorCall,
    symbolicValidatorReturn, left, right, result, called, argumentsPopped, resultPopped,
    returnMatched, Bind.bind, Except.bind, pure, Except.pure]

/-- Actual successful lowering and canonical ABI suffice for production
whole-function validation of the selected singleton function row. -/
theorem natAddValidateFunctionOfCanonicalAbi
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    (function : Fir.Wasm.Function) (selected : source.functions = #[function]) :
    validateFunction source function = .ok () :=
  natAddValidateFunctionOfBodyTraversal lowered function selected
    natAddSymbolicBodyLabelFree
    (natAddSymbolicBodyCheckedOfLowerSupported lowered canonical function selected)

end FirBlueprint.Targets
