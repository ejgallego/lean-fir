import FirBlueprint.Targets.OriginFixedArithmetic
import FirBlueprint.Targets.OriginFixedConversion
import FirBlueprint.Targets.OriginNamedHandlers

open private NamedExternalHandler NamedExternalHandler.call SignedFixedWidthContract
  fixedWidthBinaryHandler fixedWidthUnaryHandler fixedWidthDecisionHandler
  fixedWidthConversionHandler natToFixedWidthHandler intToFixedWidthHandler
  fixedWidthToNatHandler fixedWidthToIntHandler signedFixedWidthExternalHandlers
  signedFixedWidthConversionHandlers uint8ExternalHandlers uint16ExternalHandlers
  uint32ExternalHandlers uint64ExternalHandlers usizeExternalHandlers
  fixedWidthExternalHandlers from Fir.Validation.LCNF

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private def SafeHandlers (hs : List NamedExternalHandler) : Prop :=
  ∀ h ∈ hs, PreservesClosures (NamedExternalHandler.call h)

private theorem handlers_cons {h : NamedExternalHandler} {hs : List NamedExternalHandler} :
    SafeHandlers (h :: hs) ↔ PreservesClosures (NamedExternalHandler.call h) ∧ SafeHandlers hs := by
  simp [SafeHandlers]

private theorem handlers_nil : SafeHandlers [] := by simp [SafeHandlers]

private theorem signed_safe {α : Type} (contract : SignedFixedWidthContract α) :
    SafeHandlers (signedFixedWidthExternalHandlers contract) := by
  simp only [signedFixedWidthExternalHandlers, handlers_cons, handlers_nil,
    fixedWidthBinaryHandler, fixedWidthUnaryHandler, fixedWidthDecisionHandler,
    intToFixedWidthHandler, natToFixedWidthHandler, fixedWidthToIntHandler,
    fixedWidthBinaryExternal_preserves, fixedWidthUnaryExternal_preserves,
    fixedWidthDecisionExternal_preserves, intToFixedWidthExternal_preserves,
    natToFixedWidthExternal_preserves, fixedWidthToIntExternal_preserves, and_self]

private theorem conversions_safe : SafeHandlers signedFixedWidthConversionHandlers := by
  simp only [signedFixedWidthConversionHandlers, handlers_cons, handlers_nil,
    fixedWidthConversionHandler, fixedWidthConversionExternal_preserves, and_self]

private theorem unsigned_safe :
    SafeHandlers uint8ExternalHandlers ∧
    SafeHandlers uint16ExternalHandlers ∧
    SafeHandlers uint32ExternalHandlers ∧
    SafeHandlers uint64ExternalHandlers ∧
    SafeHandlers usizeExternalHandlers := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [uint8ExternalHandlers, uint16ExternalHandlers, uint32ExternalHandlers,
      uint64ExternalHandlers, usizeExternalHandlers, handlers_cons, handlers_nil,
      fixedWidthBinaryHandler, fixedWidthUnaryHandler, fixedWidthDecisionHandler,
      fixedWidthConversionHandler, natToFixedWidthHandler, fixedWidthToNatHandler,
      fixedWidthBinaryExternal_preserves, fixedWidthUnaryExternal_preserves,
      fixedWidthDecisionExternal_preserves, fixedWidthConversionExternal_preserves,
      natToFixedWidthExternal_preserves, fixedWidthToNatExternal_preserves, and_self]

/-- Every entry in the validation host's fixed-width table preserves
the rule, regardless of which name is looked up. -/
theorem fixedWidthTable_preserves :
    ∀ h ∈ fixedWidthExternalHandlers, PreservesClosures (NamedExternalHandler.call h) := by
  obtain ⟨u8, u16, u32, u64, usize⟩ := unsigned_safe
  unfold fixedWidthExternalHandlers
  repeat' first
    | apply handlers_append_preserves
    | exact signed_safe _
    | exact conversions_safe
    | assumption

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
