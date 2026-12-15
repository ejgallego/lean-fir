import FirBlueprint.Targets.PairResults
import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.PairDispatch
import FirBlueprint.Targets.PairKinds
import Batteries.Tactic.OpenPrivate

/-! Scanned closure-dispatch lowering for `PairProgram`.
Under the singleton candidate list `#[project q.first]`, closure dispatch for
`applyPair` lowers to the two-branch `pairDispatch` chain, and `compileLetValue`
lifts that equation for any context carrying `q.source`, the caller `localKinds`,
and the scanned candidate list. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.InterpreterExamples

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation
open private compileClosureCandidatesForTarget_pair from FirBlueprint.Targets.PairDispatch

/-- For any `PairProgram` invocation and any compiler context targeting `q.source`
with the scanned singleton candidate list `#[project q.first]`, closure dispatch
lowering produces the exact two-branch `pairDispatch` chain. -/
theorem compileClosureDispatch_eq_pairDispatch
    (q : PairProgram.Invocation) (ctx : Fir.Wasm.Context)
    (hProgram : ctx.program = q.source)
    (hCandidates : ctx.closureCandidates? = some #[project q.first]) :
    compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject] = pairDispatch := by
  unfold compileClosureDispatch
  rw [hCandidates, hProgram]
  dsimp only
  have hProjectParams :
      declarationParameterKinds? q.source (project q.first) = some #[.tobject, .tobject] :=
    project_declarationParameterKinds? q.first q.steps
  have hProjectResult :
      effectiveDeclarationResultKind? (project q.first) = some .tobject :=
    project_effective_result q.first
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    compileClosureCandidatesForTarget_pair q.source (project q.first)
      hProjectParams hProjectResult]
  rfl

/-- Lifting `compileClosureDispatch_eq_pairDispatch` through `compileLetValue`
for `applyPair` in any context carrying `q.source`, the caller `localKinds`,
and the scanned singleton candidate list `#[project q.first]`. -/
theorem compileLetValue_applyPair_eq_pairDispatch
    (q : PairProgram.Invocation) (ctx : Fir.Wasm.Context)
    (hProgram : ctx.program = q.source)
    (hLocalKinds : ctx.localKinds = q.callerContext.localKinds)
    (hCandidates : ctx.closureCandidates? = some #[project q.first]) :
    compileLetValue ctx applyPair = .ok pairDispatch := by
  have hClosure : getLocal ctx c = .ok (.localGet c, .tobject) := by
    unfold getLocal
    rw [hLocalKinds]
    rfl
  have hArgs : compileArgs ctx #[.fvar p] = .ok ([.localGet p], #[.tobject]) := by
    unfold compileArgs compileArg
    rw [hLocalKinds]
    rfl
  have hDispatch := compileClosureDispatch_eq_pairDispatch q ctx hProgram hCandidates
  have hKind : letValueKind applyPair = .ok .tobject := rfl
  unfold compileLetValue
  simp only [hKind, show applyPair.value = .fvar c #[.fvar p] from rfl,
    hClosure, hArgs, Bind.bind, Except.bind, pure, Except.pure]
  change Except.ok (compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject]) =
    .ok pairDispatch
  rw [hDispatch]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
