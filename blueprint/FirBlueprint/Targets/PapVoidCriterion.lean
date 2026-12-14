import Fir.Wasm.Lower

/-! Characterize void-parameter canonicalization in partial applications:
a `void` parameter always lowers to `[.i32Const .erased 0]` at kind `.erased`,
while direct `compileArg` produces that pair if and only if the source argument
is syntactically `.erased`. -/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private theorem compileArg_eq_erased_iff
    {context : Fir.Wasm.Context} {arg : LCNF.Arg .impure} :
    compileArg context arg = .ok ([.i32Const .erased 0], .erased) ↔
      arg = .erased := by
  constructor
  · intro compiled
    cases arg with
    | erased => rfl
    | fvar fvarId =>
      dsimp only [compileArg] at compiled
      cases found : findLocalKind? context.localKinds fvarId with
      | none =>
        rw [found] at compiled
        cases compiled
      | some _ =>
        rw [found] at compiled
        cases compiled
    | type _ impossible => nomatch impossible
  · rintro rfl
    rfl

/-- A partial-application argument for a `void` parameter always canonicalizes
to `[.i32Const .erased 0]` with kind `.erased`; direct `compileArg` produces
that pair if and only if the argument is syntactically `.erased`, since `.fvar`
arguments always compile to `[.localGet _]`. -/
theorem papVoid_iff
    {context : Fir.Wasm.Context} {param : LCNF.Param .impure}
    {expected : AbiKind} {arg : LCNF.Arg .impure}
    {code : List Instruction} {kind : AbiKind}
    (compiled : compilePartialArgument context param expected arg = .ok (code, kind))
    (voidParam : checkedAbiKind? param.type = .ok none) :
    code = [.i32Const .erased 0] ∧
      kind = .erased ∧
      (compileArg context arg = .ok (code, kind) ↔ arg = .erased) := by
  have hCodeKind : code = [.i32Const .erased 0] ∧ kind = .erased := by
    unfold compilePartialArgument compileDeclarationArgument at compiled
    cases argCompiled : compileArg context arg with
    | error _ =>
      rw [argCompiled] at compiled
      cases compiled
    | ok _ =>
      rw [argCompiled, voidParam] at compiled
      dsimp only [Bind.bind, Except.bind, pure, Except.pure] at compiled
      cases compat : AbiKind.erased.leanCompatible expected with
      | false =>
        rw [compat] at compiled
        cases compiled
      | true =>
        rw [compat] at compiled
        cases compiled
        exact ⟨rfl, rfl⟩
  rcases hCodeKind with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, compileArg_eq_erased_iff⟩

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
