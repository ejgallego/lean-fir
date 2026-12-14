import FirBlueprint.Targets.PairInvariant
import FirTalos.ConcreteStructuredValidation

/-! Static identification of the compiler context at the closure-application
focus `.let applyPair (.return r)` of `PairProgram`. -/

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure
open Fir.Wasm Fir.Wasm.Concrete FirTalos.Concrete FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation

private theorem collectCachedCallsCode_rcPrefix
    (names : Array Name) (v : FVarId) (steps : List (Bool × Nat)) (k : LCNF.Code .impure) :
    collectCachedCallsCode names (rcPrefix v steps k) = collectCachedCallsCode names k := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, amount⟩
      cases isInc with
      | true => simpa [rcPrefix, collectCachedCallsCode] using ih
      | false => simpa [rcPrefix, collectCachedCallsCode] using ih

/-- `PairProgram` contains no nullary named calls, so its cached-declaration table
is empty for every invocation. -/
theorem cachedDeclarationNames_source (q : Invocation) :
    cachedDeclarationNames q.source = #[] := by
  simp [cachedDeclarationNames, source, program, project, entry, body, capture, applyPair,
    decl, letDecl, collectCachedCallsCode, collectCachedCallsCode_rcPrefix]

/-- At the validated closure-application focus, residual local alignment requires
the destination local `r`, ruling out `projectRow q.first`'s local layout. -/
theorem localKinds_ne_projectRow
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (aligned : ConcreteStructuredAlignedValidationState q.source ctx .tobject
      (.let applyPair (.return r))) :
    ctx.localKinds ≠ functionBindings (projectRow q.first) := by
  have hEff : effectiveLetValueKind q.source applyPair = .ok .tobject := by
    simp [effectiveLetValueKind, letValueKind, applyPair, letDecl, ty,
      checkedAbiKind, Fir.Wasm.abiKind, abiKind?_tobject,
      Pure.pure, Except.pure, Bind.bind, Except.bind]
  have hGet : getLocal ctx r = .ok (.localGet r, .tobject) :=
    aligned.residualLocalAlignment.letHead hEff
  intro hEq
  simp [getLocal, hEq, functionBindings, projectRow, findLocalKind?, x, y, r] at hGet

/-- The four static field equations identify every field of `ctx` other than
`joins` with `q.callerContext`. -/
theorem context_eq_callerContext_with_joins
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (programEq : ctx.program = q.source)
    (localKindsEq : ctx.localKinds = functionBindings (entryRow q.steps))
    (cachedEq : ctx.cachedDeclarations = cachedDeclarationNames q.source)
    (candidatesEq : ctx.closureCandidates? = none) :
    ctx = { q.callerContext with joins := ctx.joins } := by
  cases ctx
  simp only [callerContext, functionBindings, cachedDeclarationNames_source]
    at programEq localKindsEq cachedEq candidatesEq ⊢
  subst programEq localKindsEq cachedEq candidatesEq
  rfl

/-- Adding `ctx.joins = []` identifies `ctx` with `q.callerContext` itself. -/
theorem context_eq_callerContext
    (q : Invocation) {ctx : Fir.Wasm.Context}
    (programEq : ctx.program = q.source)
    (localKindsEq : ctx.localKinds = functionBindings (entryRow q.steps))
    (joinsEq : ctx.joins = [])
    (cachedEq : ctx.cachedDeclarations = cachedDeclarationNames q.source)
    (candidatesEq : ctx.closureCandidates? = none) :
    ctx = q.callerContext := by
  rw [context_eq_callerContext_with_joins q programEq localKindsEq cachedEq candidatesEq,
    joinsEq]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram.Invocation
