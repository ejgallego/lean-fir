import FirBlueprint.Targets.ObjectBoundaryKinds

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR.InterpreterExamples FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
open PairProgram

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape

/-- Each declaration contributes an underapplication branch with result kind
`kind s.taggedBinder`, followed by a saturated branch matching
`PairProgram.branches` on every other field. -/
def branchesFor (s : Shape) (name : Name) (rest : List Instruction) : List Instruction :=
  [.localGet c, .call (.runtime (.closureMatches name 2 0)),
   .ifElse
     [.localGet p,
      .call (.runtime (.partialApply name 2 1 #[.tobject] (kind s.taggedBinder))),
      .localSet r]
     [.localGet c, .call (.runtime (.closureMatches name 2 1)),
      .ifElse
        [.localGet c, .call (.runtime (fieldOp name)), .localGet p,
         .call (.declaration name), .localSet r]
        rest]]

private theorem kind_isObjectLike (b : Bool) : (kind b).isObjectLike = true := by
  cases b <;> rfl

private theorem kind_leanCompatible (a b : Bool) :
    (kind a).leanCompatible (kind b) = true := by
  cases a <;> cases b <;> rfl

private theorem kindsLeanCompatible_tobject_tobject :
    kindsLeanCompatible #[AbiKind.tobject] #[AbiKind.tobject] = true := by
  simp [kindsLeanCompatible, AbiKind.leanCompatible, AbiKind.isObjectLike]

private theorem kindsLeanCompatible_tobject_kind (b : Bool) :
    kindsLeanCompatible #[AbiKind.tobject] #[kind b] = true := by
  cases b <;> simp [kindsLeanCompatible, kind, AbiKind.leanCompatible, AbiKind.isObjectLike]

private theorem compileClosureCandidateAt_zero
    (s : Shape) (target : LCNF.Decl .impure) (second : AbiKind) :
    compileClosureCandidateAt r c (kind s.taggedBinder) [.localGet p] #[.tobject]
      target #[.tobject, second] 0 =
      some
        ([.localGet c, .call (.runtime (.closureMatches target.name 2 0))],
         [.localGet p,
          .call (.runtime (.partialApply target.name 2 1 #[.tobject] (kind s.taggedBinder))),
          .localSet r]) := by
  simp [compileClosureCandidateAt, kindsLeanCompatible_tobject_tobject,
    compileFixedClosureFields, kind_isObjectLike]

private theorem compileClosureCandidateAt_one
    (s : Shape) (target : LCNF.Decl .impure) (second targetResult : Bool)
    (hResult : effectiveDeclarationResultKind? target = some (kind targetResult)) :
    compileClosureCandidateAt r c (kind s.taggedBinder) [.localGet p] #[.tobject]
      target #[.tobject, kind second] 1 =
      some
        ([.localGet c, .call (.runtime (.closureMatches target.name 2 1))],
         [.localGet c, .call (.runtime (fieldOp target.name)), .localGet p,
          .call (.declaration target.name), .localSet r]) := by
  simp [compileClosureCandidateAt, kindsLeanCompatible_tobject_kind,
    compileFixedClosureFields, compileFixedClosureField, closureProjectionKind,
    AbiKind.isObjectLike, fieldOp, hResult, kind_leanCompatible]

private theorem compileClosureCandidatesForTarget_shape
    (s : Shape) (target : LCNF.Decl .impure) (second targetResult : Bool)
    (hParams : declarationParameterKinds? s.source target = some #[.tobject, kind second])
    (hResult : effectiveDeclarationResultKind? target = some (kind targetResult)) :
    compileClosureCandidatesForTarget s.source r c (kind s.taggedBinder)
      [.localGet p] #[.tobject] target =
      [([.localGet c, .call (.runtime (.closureMatches target.name 2 0))],
        [.localGet p,
         .call (.runtime (.partialApply target.name 2 1 #[.tobject] (kind s.taggedBinder))),
         .localSet r]),
       ([.localGet c, .call (.runtime (.closureMatches target.name 2 1))],
        [.localGet c, .call (.runtime (fieldOp target.name)), .localGet p,
         .call (.declaration target.name), .localSet r])] := by
  unfold compileClosureCandidatesForTarget
  rw [hParams]
  simp [List.range_succ, compileClosureCandidateAt_zero,
    compileClosureCandidateAt_one s target second targetResult hResult]

/-- For every shape `s`, closure-dispatch lowering produces the explicit
four-branch nested dispatcher over `` `project `` and `` `main ``, with no
additional assumptions. -/
theorem callCode_eq_dispatch (s : Shape) :
    s.callCode = s.branchesFor `project (s.branchesFor `main [.unreachable]) ++ [.localGet r] := by
  unfold callCode compileClosureDispatch
  have hCandidates : s.ctx.closureCandidates? = none := rfl
  have hProgram : s.ctx.program = s.source := rfl
  have hDecls : s.source.decls.toList = [s.target, s.caller] := rfl
  rw [hCandidates, hProgram]
  dsimp only
  rw [hDecls]
  have hTarget := compileClosureCandidatesForTarget_shape s s.target s.taggedParam s.taggedParam
    (target_declarationParameterKinds? s) (target_effectiveDeclarationResultKind? s)
  have hCaller := compileClosureCandidatesForTarget_shape s s.caller false s.taggedBinder
    (caller_declarationParameterKinds? s) (caller_effectiveDeclarationResultKind? s)
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hTarget, hCaller]
  rfl

/-- `s.callCode` depends only on `s.taggedBinder`. -/
theorem callCode_eq_of_taggedBinder_eq {s₁ s₂ : Shape}
    (h : s₁.taggedBinder = s₂.taggedBinder) :
    s₁.callCode = s₂.callCode := by
  rw [callCode_eq_dispatch s₁, callCode_eq_dispatch s₂]
  simp only [branchesFor, h]


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.ObjectBoundary.Shape
