import FirBlueprint.Targets.UnifiedFragmentAcceptance
import FirBlueprint.Targets.ReturnSupport
import FirBlueprint.Targets.CallSupportedParams
import FirBlueprint.Targets.CallEffectiveResult

/-! Static parameter-kind and result-classification facts for declarations in a
program accepted by the unified compiler. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry


/-- Every declaration found in a program accepted by the unified compiler
admits a total `declarationParameterKinds?` classification whose size matches
`d.params.size`. -/
theorem declarationParameterKinds_of_checked
    {p : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {name : Name} {d : LCNF.Decl .impure}
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d) :
    ∃ kinds, declarationParameterKinds? p d = some kinds ∧
      kinds.size = d.params.size :=
  supported_parameterKinds_of_decl
    (supportedDecl_of_lowerSupported (compilationEquations checked).1 found)

/-- A non-`none` effective declaration result determines a classified declared
ABI kind that the effective kind refines. -/
theorem abiKind?_of_effectiveResult_some
    {d : LCNF.Decl .impure} {eff : AbiKind}
    (effective : effectiveDeclarationResultKind? d = some eff) :
    ∃ declared, abiKind? d.type = .ok (some declared) ∧
      eff.refines declared = true := by
  cases hAbi : abiKind? d.type with
  | error _ =>
      simp [effectiveDeclarationResultKind?, hAbi] at effective
  | ok kind? =>
      cases kind? with
      | none =>
          simp [effectiveDeclarationResultKind?, hAbi] at effective
      | some declared =>
          obtain ⟨actual, hActual, hRef⟩ :=
            effectiveDeclarationResultKind?_of_abiKind? d hAbi
          have hEq : eff = actual := Option.some.inj (effective.symm.trans hActual)
          exact ⟨declared, rfl, hEq ▸ hRef⟩

/-- A declaration has a non-`none` effective result kind if and only if its
declared type classifies to a single ABI kind. -/
theorem effectiveResult_ne_none_iff_abiKind?_some
    (d : LCNF.Decl .impure) :
    effectiveDeclarationResultKind? d ≠ none ↔
      ∃ declared, abiKind? d.type = .ok (some declared) := by
  constructor
  · intro hNe
    cases hEff : effectiveDeclarationResultKind? d with
    | none => exact (hNe hEff).elim
    | some eff =>
        obtain ⟨declared, hAbi, _⟩ := abiKind?_of_effectiveResult_some hEff
        exact ⟨declared, hAbi⟩
  · rintro ⟨declared, hAbi⟩ hNone
    obtain ⟨actual, hActual, _⟩ :=
      effectiveDeclarationResultKind?_of_abiKind? d hAbi
    rw [hNone] at hActual
    cases hActual

/-- For any declaration found in a program accepted by the unified compiler,
`effectiveDeclarationResultKind? d = none` holds if and only if the declaration
has the `void` ABI result (`abiKind? d.type = .ok none`). -/
theorem effectiveResult_eq_none_iff_void_of_checked
    {p : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {name : Name} {d : LCNF.Decl .impure}
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d) :
    effectiveDeclarationResultKind? d = none ↔ abiKind? d.type = .ok none := by
  have hDecl := supportedDecl_of_lowerSupported (compilationEquations checked).1 found
  simp only [supportedDecl, Bool.and_eq_true] at hDecl
  have hKnown : abiTypeKnown d.type = true := hDecl.2.1.2
  rw [effectiveDeclarationResultKind?_eq_none_iff d]
  cases hAbi : abiKind? d.type with
  | error _ =>
      simp [abiTypeKnown, hAbi] at hKnown
  | ok kind? =>
      cases kind? <;> simp [directAbiKind?, hAbi]

/-- Every declaration found in a program accepted by the unified compiler
either has a classified single ABI result refined by its effective result kind,
or has the `void` ABI result with `effectiveDeclarationResultKind? d = none`. -/
theorem declarationResult_dichotomy_of_checked
    {p : Fir.LeanIR.ImpureProgram} {compiled : UnifiedCompilation}
    {name : Name} {d : LCNF.Decl .impure}
    (checked : checkUnifiedCompilation p = .ok compiled)
    (found : p.findDecl? name = some d) :
    (∃ eff declared,
      effectiveDeclarationResultKind? d = some eff ∧
      abiKind? d.type = .ok (some declared) ∧
      eff.refines declared = true) ∨
    (effectiveDeclarationResultKind? d = none ∧
      abiKind? d.type = .ok none) := by
  cases hEff : effectiveDeclarationResultKind? d with
  | some eff =>
      obtain ⟨declared, hAbi, hRef⟩ := abiKind?_of_effectiveResult_some hEff
      exact .inl ⟨eff, declared, rfl, hAbi, hRef⟩
  | none =>
      exact .inr ⟨rfl, (effectiveResult_eq_none_iff_void_of_checked checked found).mp hEff⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.NamedEntry
