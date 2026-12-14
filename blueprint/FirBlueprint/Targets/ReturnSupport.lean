import FirTalos.ConcreteFinalLcnfTyping

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm FirTalos FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem supportedDecl_of_findDecl?
    {p : Fir.LeanIR.ImpureProgram} {fn : Name} {d : LCNF.Decl .impure}
    (hSup : WasmSupported p) (hFind : p.findDecl? fn = some d) :
    supportedDecl p d = true := by
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at hSup
  obtain ⟨_, i, hi, hGet, _⟩ := Array.find?_eq_some_iff_getElem.mp hFind
  rw [← hGet]
  exact Array.all_eq_true.mp hSup.1.1 i hi

/-- A `WasmSupported` declaration whose body is a direct `.return id` and whose
effective result kind is `result` validates its complete declaration-parameter
row (including erased lanes) and resolves `id` in that row at a kind
Lean-compatible with `result`. No parameter membership or result-local
assumption is required. -/
theorem supported_return_parameter
    {p : Fir.LeanIR.ImpureProgram} {fn : Name} {d : LCNF.Decl .impure}
    {id : FVarId} {result : AbiKind}
    (hSup : WasmSupported p)
    (hFind : p.findDecl? fn = some d)
    (hCode : d.value = .code (.return id))
    (hRes : effectiveDeclarationResultKind? d = some result) :
    ∃ locals kind,
      addSupportedDeclarationParams? p d = some locals ∧
      findLocalKind? locals id = some kind ∧
      kind.leanCompatible result = true := by
  have hDecl := supportedDecl_of_findDecl? hSup hFind
  simp only [supportedDecl, Bool.and_eq_true] at hDecl
  have hMatch := hDecl.2.2
  rw [hCode] at hMatch
  cases hParams : addSupportedDeclarationParams? p d with
  | none => simp [hParams] at hMatch
  | some locals =>
      rw [hParams] at hMatch
      dsimp only at hMatch
      rw [hRes] at hMatch
      have hFocus :
          ConcreteStructuredValidationFocus p [] locals (some result) [] [] (.return id) :=
        ⟨hMatch⟩
      obtain ⟨kind, hLocal, hCompat⟩ := hFocus.return_eq
      exact ⟨locals, kind, rfl, hLocal, hCompat⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
