import FirBlueprint.Targets.ClosureCompiledSite

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open FirTalos.Concrete

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- Any two `SaturatedClosureCallSite` witnesses for the same context,
declaration, and source environment are equal, by determinism of `.fvar`
decomposition, `checkedAbiKind`, `getLocal`, `compileArgs`, `evalArgs`, and
`lookup`. -/
theorem closure_site_unique
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    (x y : SaturatedClosureCallSite ctx decl env) :
    x = y := by
  cases x with
  | mk closureId₁ closureKind₁ sourceClosure₁ args₁ argumentCode₁ argumentKinds₁
      semanticArgs₁ resultKind₁ valueEq₁ kindEq₁ closureCompiled₁
      argumentsCompiled₁ argumentsEvaluated₁ _ sourceLookup₁ _ _ =>
    cases y with
    | mk closureId₂ closureKind₂ sourceClosure₂ args₂ argumentCode₂ argumentKinds₂
        semanticArgs₂ resultKind₂ valueEq₂ kindEq₂ closureCompiled₂
        argumentsCompiled₂ argumentsEvaluated₂ _ sourceLookup₂ _ _ =>
      have hValue := valueEq₁.symm.trans valueEq₂
      injection hValue with hClosureId hArgsEq
      cases hClosureId
      cases hArgsEq
      have hKind := Except.ok.inj (kindEq₁.symm.trans kindEq₂)
      cases hKind
      have hClosure :=
        Prod.mk.inj (Except.ok.inj (closureCompiled₁.symm.trans closureCompiled₂))
      cases hClosure.2
      have hArgs :=
        Prod.mk.inj (Except.ok.inj (argumentsCompiled₁.symm.trans argumentsCompiled₂))
      rcases hArgs with ⟨hArgCode, hArgKinds⟩
      cases hArgCode
      cases hArgKinds
      have hSem := Except.ok.inj (argumentsEvaluated₁.symm.trans argumentsEvaluated₂)
      cases hSem
      have hLookup := Option.some.inj (sourceLookup₁.symm.trans sourceLookup₂)
      cases hLookup
      rfl

/-- If `compileLetValue ctx decl` succeeds with `code` for an existing
`SaturatedClosureCallSite`, then `code` is the exact `compileClosureDispatch`
instruction sequence determined by `site`. -/
theorem closure_site_compiledCode
    {ctx : Fir.Wasm.Context} {decl : LCNF.LetDecl .impure} {env : Env}
    {code : List Fir.Wasm.Instruction}
    (site : SaturatedClosureCallSite ctx decl env)
    (compiled : compileLetValue ctx decl = .ok code) :
    code =
      compileClosureDispatch ctx decl.fvarId site.closureId site.resultKind
        site.argumentCode site.argumentKinds := by
  obtain ⟨resultKind, _closureKind, argumentCode, argumentKinds,
      kindEq, _, argumentsCompiled, codeEq⟩ :=
    compileLetValue_fvar_invert site.valueEq site.nonempty compiled
  have hKind : site.resultKind = resultKind :=
    Except.ok.inj (site.kindEq.symm.trans kindEq)
  have hArgs : (site.argumentCode, site.argumentKinds) = (argumentCode, argumentKinds) :=
    Except.ok.inj (site.argumentsCompiled.symm.trans argumentsCompiled)
  rcases Prod.mk.inj hArgs with ⟨hArgCode, hArgKinds⟩
  rw [hKind, hArgCode, hArgKinds]
  exact codeEq

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
