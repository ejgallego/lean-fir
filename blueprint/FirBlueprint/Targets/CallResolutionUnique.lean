import FirTalos.ConcreteReuseCapacityCacheCorrectness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open Lean.Compiler
open Fir.Wasm
open Fir.LeanIR.Impure
open FirTalos.Concrete

/--
Any two saturated closure call resolutions for the same context, runtime state,
and call site are equal.

Every data field of `SaturatedClosureCallResolution` is functionally determined
by deterministic heap, declaration, parameter, result, body, and parameter
binding lookups; the remaining proof fields then match by proof irrelevance.
-/
theorem closure_resolution_unique
    {ctx : Fir.Wasm.Context}
    {decl : LCNF.LetDecl .impure}
    {env : Env}
    {runtime : RuntimeState}
    {site : SaturatedClosureCallSite ctx decl env}
    (x y : SaturatedClosureCallResolution ctx runtime site) :
    x = y := by
  cases x with
  | mk loc₁ cell₁ fn₁ arity₁ caps₁ tgt₁ pKinds₁ resKind₁ cEnv₁ cCode₁
      hClos₁ hCell₁ hLive₁ hObj₁ hTgt₁ hParams₁ hArity₁ hSat₁ hArgRef₁
      hRes₁ hResRef₁ hBody₁ hBind₁ hIngress₁ =>
  cases y with
  | mk loc₂ cell₂ fn₂ arity₂ caps₂ tgt₂ pKinds₂ resKind₂ cEnv₂ cCode₂
      hClos₂ hCell₂ hLive₂ hObj₂ hTgt₂ hParams₂ hArity₂ hSat₂ hArgRef₂
      hRes₂ hResRef₂ hBody₂ hBind₂ hIngress₂ =>
  have hLoc : loc₁ = loc₂ := by
    have h := hClos₁.symm.trans hClos₂
    injection h with hObj
    injection hObj
  subst hLoc
  have hCell : cell₁ = cell₂ :=
    Option.some.inj (hCell₁.symm.trans hCell₂)
  subst hCell
  have hClosureFields : fn₁ = fn₂ ∧ arity₁ = arity₂ ∧ caps₁ = caps₂ := by
    have h := hObj₁.symm.trans hObj₂
    injection h with hFn hArity hCaps
    exact ⟨hFn, hArity, hCaps⟩
  rcases hClosureFields with ⟨rfl, rfl, rfl⟩
  have hTgt : tgt₁ = tgt₂ :=
    Option.some.inj (hTgt₁.symm.trans hTgt₂)
  subst hTgt
  have hPKinds : pKinds₁ = pKinds₂ :=
    Option.some.inj (hParams₁.symm.trans hParams₂)
  subst hPKinds
  have hResKind : resKind₁ = resKind₂ :=
    Option.some.inj (hRes₁.symm.trans hRes₂)
  subst hResKind
  have hCEnv : cEnv₁ = cEnv₂ :=
    Except.ok.inj (hBind₁.symm.trans hBind₂)
  subst hCEnv
  have hCCode : cCode₁ = cCode₂ := by
    have h := hBody₁.symm.trans hBody₂
    injection h
  subst hCCode
  rfl

/--
Transfer a saturated closure call resolution between two call sites sharing the
same compiler context and runtime state whenever the sites agree on the four
fields observed by `SaturatedClosureCallResolution`: `sourceClosure`,
`semanticArgs`, `argumentKinds`, and `resultKind`.

No extra preconditions on the declarations or environments are required, and
`closedIngressTarget` transfers unchanged because `ctx` (hence
`ctx.closureCandidates?` and `ctx.program`) is shared.
-/
def closure_resolution_transfer
    {ctx : Fir.Wasm.Context}
    {decl₁ decl₂ : LCNF.LetDecl .impure}
    {env₁ env₂ : Env}
    {runtime : RuntimeState}
    {site₁ : SaturatedClosureCallSite ctx decl₁ env₁}
    {site₂ : SaturatedClosureCallSite ctx decl₂ env₂}
    (hSourceClosure : site₁.sourceClosure = site₂.sourceClosure)
    (hSemanticArgs : site₁.semanticArgs = site₂.semanticArgs)
    (hArgumentKinds : site₁.argumentKinds = site₂.argumentKinds)
    (hResultKind : site₁.resultKind = site₂.resultKind)
    (res : SaturatedClosureCallResolution ctx runtime site₁) :
    SaturatedClosureCallResolution ctx runtime site₂ where
  location := res.location
  cell := res.cell
  function := res.function
  arity := res.arity
  captures := res.captures
  target := res.target
  parameterKinds := res.parameterKinds
  targetResultKind := res.targetResultKind
  calleeEnv := res.calleeEnv
  calleeCode := res.calleeCode
  sourceClosureEq := hSourceClosure ▸ res.sourceClosureEq
  cellFound := res.cellFound
  cellLive := res.cellLive
  cellObjectEq := res.cellObjectEq
  targetFound := res.targetFound
  parametersKnown := res.parametersKnown
  arityEq := res.arityEq
  saturated := hArgumentKinds ▸ res.saturated
  argumentsRefine := hArgumentKinds ▸ res.argumentsRefine
  targetResult := res.targetResult
  targetResultRefines := hResultKind ▸ res.targetResultRefines
  bodyEq := res.bodyEq
  parametersBound := hSemanticArgs ▸ res.parametersBound
  closedIngressTarget := res.closedIngressTarget

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
