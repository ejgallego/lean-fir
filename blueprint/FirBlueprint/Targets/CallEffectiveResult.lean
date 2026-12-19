import Fir.Wasm.ABI
import Fir.Wasm.Lower

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean.Compiler
open Fir.Wasm

/-- Every `AbiKind` refines itself directly under `AbiKind.refines`. -/
theorem abiKind_refines_refl (kind : AbiKind) : kind.refines kind = true := by
  cases kind <;> rfl

private theorem abiKind?_eq_ok_some_of_checkedAbiKind
    {type : Lean.Expr} {k : AbiKind}
    (hChecked : checkedAbiKind type = .ok k) :
    abiKind? type = .ok (some k) := by
  unfold checkedAbiKind abiKind at hChecked
  cases hKind : abiKind? type with
  | error err =>
      simp [hKind, Bind.bind, Except.bind] at hChecked
  | ok kind? =>
      cases kind? with
      | none =>
          simp [hKind, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hChecked
      | some k' =>
          simp [hKind, Bind.bind, Except.bind, pure, Except.pure] at hChecked
          cases hChecked
          rfl

/-- The compiler can keep the declared result kind or select a more
precise one. Both cases satisfy the declared ABI. -/
theorem effectiveDeclarationResultKind?_of_abiKind?
    (d : LCNF.Decl .impure) {k : AbiKind}
    (hKind : abiKind? d.type = .ok (some k)) :
    ∃ actual, effectiveDeclarationResultKind? d = some actual ∧ actual.refines k = true := by
  unfold effectiveDeclarationResultKind?
  simp only [hKind, Bind.bind, Option.bind, pure]
  split
  · exact ⟨k, rfl, abiKind_refines_refl k⟩
  · split
    · split
      · split
        · split
          · next hRef => exact ⟨_, rfl, hRef⟩
          · exact ⟨k, rfl, abiKind_refines_refl k⟩
        · exact ⟨k, rfl, abiKind_refines_refl k⟩
      · exact ⟨k, rfl, abiKind_refines_refl k⟩
    · exact ⟨k, rfl, abiKind_refines_refl k⟩

/--
Every declaration whose declared result type succeeds under `checkedAbiKind`
produces an `effectiveDeclarationResultKind?` that refines that checked kind.
-/
theorem effective_result_of_checked
    (d : LCNF.Decl .impure) {k : AbiKind}
    (hChecked : checkedAbiKind d.type = .ok k) :
    ∃ actual, effectiveDeclarationResultKind? d = some actual ∧ actual.refines k = true :=
  effectiveDeclarationResultKind?_of_abiKind? d (abiKind?_eq_ok_some_of_checkedAbiKind hChecked)

/--
`effectiveDeclarationResultKind?` returns `none` if and only if the
declaration's direct ABI result kind is `none` (i.e., `void` or unsupported).
-/
theorem effectiveDeclarationResultKind?_eq_none_iff
    (d : LCNF.Decl .impure) :
    effectiveDeclarationResultKind? d = none ↔ directAbiKind? d.type = none := by
  cases hKind : abiKind? d.type with
  | error _ =>
      simp [effectiveDeclarationResultKind?, directAbiKind?, hKind]
  | ok kind? =>
      cases kind? with
      | none =>
          simp [effectiveDeclarationResultKind?, directAbiKind?, hKind]
      | some k =>
          obtain ⟨actual, hEff, _⟩ := effectiveDeclarationResultKind?_of_abiKind? d hKind
          simp [directAbiKind?, hKind, hEff]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
