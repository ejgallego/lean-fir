import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.PairScheduleDispatchFlow
import Batteries.Tactic.OpenPrivate

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.InterpreterExamples Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation
open private checkInstructions_append checkInstructions_cons_ok checkInstruction_localGet
  checkInstructions_branches from FirBlueprint.Targets.PairScheduleDispatchFlow

/-- Symbolic operand-stack flow check for `PapTargets.pairDispatch` under any
`CheckContext` providing `.tobject` locals `c, p, r` and the expected call
signatures for the projection closure operations and declaration `` `project ``. -/
theorem checkInstructions_pairDispatch
    {ctx : CheckContext}
    (hc : ctx.localKind? c = some .tobject)
    (hp : ctx.localKind? p = some .tobject)
    (hr : ctx.localKind? r = some .tobject)
    (hMatchProj0 : ctx.callSignature? (.runtime (.closureMatches `project 2 0)) =
      some (RuntimeOp.closureMatches `project 2 0).signature)
    (hMatchProj1 : ctx.callSignature? (.runtime (.closureMatches `project 2 1)) =
      some (RuntimeOp.closureMatches `project 2 1).signature)
    (hPartialProj : ctx.callSignature? (.runtime (partialOp `project)) =
      some (partialOp `project).signature)
    (hFieldProj : ctx.callSignature? (.runtime (fieldOp `project)) =
      some (fieldOp `project).signature)
    (hProj : ctx.callSignature? (.declaration `project) =
      some { params := #[.tobject, .tobject], results := #[.tobject] }) :
    checkInstructions ctx (some []) pairDispatch = .ok { fallthrough := some [.tobject] } := by
  have hUnreach :
      checkInstructions ctx (some []) [.unreachable] = .ok { fallthrough := none } :=
    checkInstructions_cons_ok (by simp [checkInstruction, Pure.pure, Except.pure])
      (checkInstructions_nil ctx none)
  have hProjBranches :
      checkInstructions ctx (some []) (branches `project [.unreachable]) =
        .ok { fallthrough := some [] } :=
    checkInstructions_branches hc hp hr
      hMatchProj0 hMatchProj1 hPartialProj hFieldProj hProj
      hUnreach (Or.inl rfl)
  rw [pairDispatch, checkInstructions_append, hProjBranches]
  simp only [Bind.bind, Except.bind]
  rw [checkInstructions_cons_ok (checkInstruction_localGet hr)
    (checkInstructions_nil ctx (some [.tobject]))]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
