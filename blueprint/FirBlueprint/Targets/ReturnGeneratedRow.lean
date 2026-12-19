import FirBlueprint.Targets.CallEffectiveResult
import FirTalos.ConcreteReuseCapacityCacheCorrectness

open Lean Lean.Compiler Fir.LeanIR.Impure Fir.Wasm
open FirTalos FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem abiKind?_eq_ok_some_of_directAbiKind?
    {type : Expr} {kind : AbiKind}
    (classified : directAbiKind? type = some kind) :
    abiKind? type = .ok (some kind) := by
  unfold directAbiKind? at classified
  cases result : abiKind? type with
  | error _ => simp [result] at classified
  | ok optional =>
      cases optional with
      | none => simp [result] at classified
      | some actual =>
          simp only [result, Option.some.injEq] at classified
          subst actual
          rfl

private theorem declared_abiKind?_of_effectiveDeclarationResultKind?
    {d : LCNF.Decl .impure} {actual : AbiKind}
    (selected : effectiveDeclarationResultKind? d = some actual) :
    ∃ declared, abiKind? d.type = .ok (some declared) := by
  cases hDirect : directAbiKind? d.type with
  | none =>
      have hNone := (effectiveDeclarationResultKind?_eq_none_iff d).mpr hDirect
      rw [selected] at hNone
      cases hNone
  | some declared =>
      exact ⟨declared, abiKind?_eq_ok_some_of_directAbiKind? hDirect⟩

/-- Recover the generated row from the target declaration and the
ordinary pipeline. The selector uses the module's own cache table.
The resolving caller need not have that table. -/
theorem saturated_generated_row
    {ctx : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {env : Env}
    {rt : RuntimeState}
    {sm : Fir.Wasm.Module}
    {target : AdaptedModule}
    {site : SaturatedClosureCallSite ctx decl env}
    (r : SaturatedClosureCallResolution ctx rt site)
    (unique : ctx.program.NamesUnique)
    (lowered : lowerSupported ctx.program = .ok sm)
    (adapted : FirTalos.adapt sm = .ok target) :
    ∃ callee sf,
      Nonempty (ConcreteGeneratedInternalDeclaration ctx.program r.target
        callee r.calleeCode sm sf target) := by
  obtain ⟨declared, resultClassified⟩ :=
    declared_abiKind?_of_effectiveDeclarationResultKind? r.targetResult
  obtain ⟨callee, sf, _, row⟩ :=
    ConcreteGeneratedInternalDeclaration.exists_ofSupportedPipeline
      (caller := {ctx with cachedDeclarations := cachedDeclarationNames ctx.program})
      rfl rfl unique lowered adapted r.targetFound r.bodyEq resultClassified
  exact ⟨callee, sf, row⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
