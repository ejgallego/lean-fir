import FirBlueprint.Targets.PairProgram
import Fir.Wasm.Lower

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

private theorem kindsLeanCompatible_tobject_singleton :
    kindsLeanCompatible #[AbiKind.tobject] #[AbiKind.tobject] = true := by
  simp [kindsLeanCompatible, AbiKind.leanCompatible, AbiKind.isObjectLike]

private theorem compileClosureCandidateAt_zero
    (target : LCNF.Decl .impure) :
    compileClosureCandidateAt r c .tobject [.localGet p] #[.tobject]
      target #[.tobject, .tobject] 0 =
      some
        ([.localGet c, .call (.runtime (.closureMatches target.name 2 0))],
         [.localGet p, .call (.runtime (partialOp target.name)), .localSet r]) := by
  simp [compileClosureCandidateAt, kindsLeanCompatible_tobject_singleton,
    compileFixedClosureFields, AbiKind.isObjectLike, partialOp]

private theorem compileClosureCandidateAt_one
    (target : LCNF.Decl .impure)
    (hResult : effectiveDeclarationResultKind? target = some .tobject) :
    compileClosureCandidateAt r c .tobject [.localGet p] #[.tobject]
      target #[.tobject, .tobject] 1 =
      some
        ([.localGet c, .call (.runtime (.closureMatches target.name 2 1))],
         [.localGet c, .call (.runtime (fieldOp target.name)), .localGet p,
          .call (.declaration target.name), .localSet r]) := by
  simp [compileClosureCandidateAt, kindsLeanCompatible_tobject_singleton,
    compileFixedClosureFields, compileFixedClosureField, closureProjectionKind,
    AbiKind.isObjectLike, AbiKind.leanCompatible, fieldOp, hResult]

private theorem compileClosureCandidatesForTarget_pair
    (prog : Fir.LeanIR.ImpureProgram) (target : LCNF.Decl .impure)
    (hParams : declarationParameterKinds? prog target = some #[.tobject, .tobject])
    (hResult : effectiveDeclarationResultKind? target = some .tobject) :
    compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject] target =
      [([.localGet c, .call (.runtime (.closureMatches target.name 2 0))],
        [.localGet p, .call (.runtime (partialOp target.name)), .localSet r]),
       ([.localGet c, .call (.runtime (.closureMatches target.name 2 1))],
        [.localGet c, .call (.runtime (fieldOp target.name)), .localGet p,
         .call (.declaration target.name), .localSet r])] := by
  unfold compileClosureCandidatesForTarget
  rw [hParams]
  simp [List.range_succ, compileClosureCandidateAt_zero,
    compileClosureCandidateAt_one target hResult]

/-- Closure dispatch lowering for `PairProgram` produces the exact four-branch
`dispatch` chain whenever both declarations carry two `.tobject` parameters and
an effective `.tobject` result kind. -/
theorem compileClosureDispatch_eq_dispatch
    (ctx : Context) (first : Bool) (steps : List (Bool × Nat))
    (hProgram : ctx.program = program first steps)
    (hCandidates : ctx.closureCandidates? = none)
    (hProjectParams :
      declarationParameterKinds? (program first steps) (project first) =
        some #[.tobject, .tobject])
    (hEntryParams :
      declarationParameterKinds? (program first steps) (entry steps) =
        some #[.tobject, .tobject])
    (hProjectResult :
      effectiveDeclarationResultKind? (project first) = some .tobject)
    (hEntryResult :
      effectiveDeclarationResultKind? (entry steps) = some .tobject) :
    compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject] = dispatch := by
  unfold compileClosureDispatch
  rw [hCandidates, hProgram]
  dsimp only
  have hdecls : (program first steps).decls.toList = [project first, entry steps] := rfl
  rw [hdecls]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    compileClosureCandidatesForTarget_pair (program first steps) (project first)
      hProjectParams hProjectResult,
    compileClosureCandidatesForTarget_pair (program first steps) (entry steps)
      hEntryParams hEntryResult]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
