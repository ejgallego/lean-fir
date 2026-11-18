import FirBlueprint.Targets.NatAddValidationShape
import FirBlueprint.Targets.NatAddValidatedBody

/-!
# The remaining module-validation condition for captured Nat-add

The actual generated function validates under canonical ABI recognition.
Whole-module validation therefore reduces exactly to the production cache-name
calculation, whose partial collector remains a separate obligation.
-/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets

/-- Successful actual lowering and canonical ABI recognition leave only the
cache-name empty-output equation for whole-module validation. -/
theorem natAddValidateModuleIffCacheEmptyOfCanonicalAbi
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    validateModule source = .ok () ↔ cachedDeclarationNames natAddProgram = #[] := by
  obtain ⟨function, selected, moduleIff⟩ :=
    natAddModuleValidationIffCacheEmptyAndFunction lowered
  have checked := natAddValidateFunctionOfCanonicalAbi lowered canonical function selected
  exact moduleIff.trans ⟨And.left, fun empty => ⟨empty, checked⟩⟩

end FirBlueprint.Targets
