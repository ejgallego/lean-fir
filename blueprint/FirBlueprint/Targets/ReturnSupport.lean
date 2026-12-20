import FirTalos.ConcreteSourceValidation
import FirTalos.ConcreteFinalLcnfTyping

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Successful lowering has already checked each declaration in the program.
Recover its check without assuming a global closure-flow analysis. -/
theorem supportedDecl_of_lowerSupported
    {p : Fir.LeanIR.ImpureProgram} {sm : Fir.Wasm.Module}
    {fn : Name} {d : LCNF.Decl .impure}
    (lowered : lowerSupported p = .ok sm)
    (found : p.findDecl? fn = some d) :
    supportedDecl p d = true := by
  have checked := (validateSupported_facts (validateSupported_of_lowerSupported lowered)).1
  obtain ⟨_, i, hi, hGet, _⟩ := Array.find?_eq_some_iff_getElem.mp found
  rw [← hGet]
  exact Array.all_eq_true.mp checked i hi

theorem supported_parameter_ids
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    (checked : supportedDecl p d = true) : declarationParameterIdsUnique d = true := by
  simp only [supportedDecl, Bool.and_eq_true] at checked
  exact checked.2.1.1

/-- Recover the validator's local table and its remaining code check
directly from a supported declaration, before any lowering or adaptation. -/
theorem supported_validation_focus
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {body : LCNF.Code .impure}
    (hDecl : supportedDecl p d = true)
    (hCode : d.value = .code body) :
    ∃ locals, addSupportedDeclarationParams? p d = some locals ∧
      ConcreteStructuredValidationFocus p [] locals (effectiveDeclarationResultKind? d) [] [] body := by
  simp only [supportedDecl, Bool.and_eq_true] at hDecl
  have hMatch := hDecl.2.2
  rw [hCode] at hMatch
  cases hParams : addSupportedDeclarationParams? p d with
  | none => simp [hParams] at hMatch
  | some locals =>
      rw [hParams] at hMatch
      exact ⟨locals, rfl, ⟨hMatch⟩⟩

/-- A checked declaration whose body is a direct `.return id` and whose
effective result kind is `result` validates its complete declaration-parameter
row (including erased lanes) and resolves `id` in that row at a kind
Lean-compatible with `result`. No parameter membership or result-local
assumption is required. -/
theorem supported_return_parameter
    {p : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {id : FVarId} {result : AbiKind}
    (hDecl : supportedDecl p d = true)
    (hCode : d.value = .code (.return id))
    (hRes : effectiveDeclarationResultKind? d = some result) :
    ∃ locals kind,
      addSupportedDeclarationParams? p d = some locals ∧
      findLocalKind? locals id = some kind ∧
      kind.leanCompatible result = true := by
  obtain ⟨locals, added, focus⟩ := supported_validation_focus hDecl hCode
  rw [hRes] at focus
  obtain ⟨kind, found, compatible⟩ := focus.return_eq
  exact ⟨locals, kind, added, found, compatible⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
