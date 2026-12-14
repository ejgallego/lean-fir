import FirBlueprint.Targets.PairKinds
import Batteries.Tactic.OpenPrivate
open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

open private entry_erasedOnlyParameter_false from FirBlueprint.Targets.PairKinds

/-- `supportedCodeWithJoins` is invariant under prepending an `rcPrefix` on
any local `x` bound with kind `.tobject`. No step-count bounds or non-zero
count premises are needed because `supportedCodeWithJoins` ignores the count
argument on `.inc` and `.dec` and checks only
`(findLocalKind? locals x).any AbiKind.isObjectLike`. -/
theorem supportedCodeWithJoins_rcPrefix_eq
    (program : Fir.LeanIR.ImpureProgram) (joins : JoinPoints)
    (locals : LocalKinds) (expectedResult : Option AbiKind)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts)
    (x : FVarId) (steps : List (Bool × Nat)) (k : LCNF.Code .impure)
    (hx : findLocalKind? locals x = some .tobject) :
    supportedCodeWithJoins program joins locals expectedResult facts sharing
        (rcPrefix x steps k) =
      supportedCodeWithJoins program joins locals expectedResult facts sharing k := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
      rcases step with ⟨isInc, count⟩
      cases isInc with
      | true =>
          change supportedCodeWithJoins program joins locals expectedResult facts sharing
              (.inc x count true false (rcPrefix x rest k)) =
            supportedCodeWithJoins program joins locals expectedResult facts sharing k
          rw [supportedCodeWithJoins]
          simp [hx, AbiKind.isObjectLike, ih]
      | false =>
          change supportedCodeWithJoins program joins locals expectedResult facts sharing
              (.dec x count true false none (rcPrefix x rest k)) =
            supportedCodeWithJoins program joins locals expectedResult facts sharing k
          rw [supportedCodeWithJoins]
          simp [hx, AbiKind.isObjectLike, ih]

/-- Exact input locals produced by `addSupportedDeclarationParams?` for
`entry steps` in `program first steps`, for arbitrary `first` and `steps`. -/
theorem addSupportedDeclarationParams?_entry (first : Bool) (steps : List (Bool × Nat)) :
    addSupportedDeclarationParams? (program first steps) (entry steps) =
      some [(p, .tobject), (u, .tobject)] := by
  have hParam (id : FVarId) :
      declarationParamKind? (program first steps) (entry steps) (param id ty) =
        some .tobject := by
    simp [declarationParamKind?, param, ty, abiKind?_tobject, entry_erasedOnlyParameter_false]
  unfold addSupportedDeclarationParams?
  have hParams : (entry steps).params = #[param u ty, param p ty] := rfl
  rw [hParams, ← Array.foldlM_toList]
  have hType : ∀ id, abiTypeKnown (param id ty).type = true := fun _ => rfl
  simp only [List.foldlM_cons, List.foldlM_nil,
    Bind.bind, Option.bind, hType, hParam, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem supportedLetDeclKind?_capture (first : Bool) (steps : List (Bool × Nat)) :
    supportedLetDeclKind? (program first steps) [(p, .tobject), (u, .tobject)] capture =
      some .tobject := by
  have hArgs :
      (#[LCNF.Arg.fvar u].mapM
        (supportedArgKind? [(p, .tobject), (u, .tobject)])) = some #[.tobject] := by
    simp [supportedArgKind?, findLocalKind?, u, p]
  simp only [supportedLetDeclKind?, capture, letDecl, ty, abiValueKind?, abiKind?_tobject,
    supportedPartialApply, hArgs,
    show (program first steps).findDecl? `project = some (project first) from rfl]
  rw [project_declarationParameterKinds?]
  simp [project, decl, param, ty, AbiKind.isObjectLike, supportedPartialArgumentKinds?,
    supportedArgKind?, findLocalKind?, u, p, abiValueKind?, abiKind?_tobject,
    AbiKind.leanCompatible, AbiKind.refines]

private theorem supportedLetDeclKind?_applyPair (first : Bool) (steps : List (Bool × Nat)) :
    supportedLetDeclKind? (program first steps)
        [(c, .tobject), (p, .tobject), (u, .tobject)] applyPair =
      some .tobject := by
  have hCand :
      (compileClosureCandidateAt c c .tobject [] #[.tobject]
        (project first) #[.tobject, .tobject] 0).isSome = true := by
    simp [compileClosureCandidateAt, kindsLeanCompatible, AbiKind.leanCompatible,
      AbiKind.refines, AbiKind.isObjectLike]
  have hProj :
      (match declarationParameterKinds? (program first steps) (project first) with
      | some paramKinds =>
          #[AbiKind.tobject].size <= paramKinds.size &&
            (List.range (paramKinds.size - #[AbiKind.tobject].size + 1)).any fun fixed =>
              (compileClosureCandidateAt c c .tobject [] #[.tobject]
                (project first) paramKinds fixed).isSome
      | none => false) = true := by
    rw [project_declarationParameterKinds?]
    simp [List.range_succ, hCand]
  have hAny :
      ((program first steps).decls.any fun target =>
        match declarationParameterKinds? (program first steps) target with
        | some paramKinds =>
            #[AbiKind.tobject].size <= paramKinds.size &&
              (List.range (paramKinds.size - #[AbiKind.tobject].size + 1)).any fun fixed =>
                (compileClosureCandidateAt c c .tobject [] #[.tobject]
                  target paramKinds fixed).isSome
        | none => false) = true := by
    refine Array.any_eq_true'.mpr ⟨project first, ?_, hProj⟩
    simp [program]
  have hFindC :
      findLocalKind? [(c, .tobject), (p, .tobject), (u, .tobject)] c = some .tobject := rfl
  have hArgs :
      (#[LCNF.Arg.fvar p].mapM
        (supportedArgKind? [(c, .tobject), (p, .tobject), (u, .tobject)])) =
        some #[.tobject] := by
    simp [supportedArgKind?, findLocalKind?, c, p]
  have hNonEmpty : (#[(.fvar p : LCNF.Arg .impure)]).isEmpty = false := rfl
  simp only [supportedLetDeclKind?, applyPair, letDecl, ty, abiValueKind?, abiKind?_tobject,
    Bind.bind, Option.bind, supportedClosureCall, hFindC, hArgs, hNonEmpty,
    Bool.false_eq_true, ↓reduceIte, AbiKind.isObjectLike, Bool.true_and]
  exact ite_eq_left hAny

/-- `supportedCodeWithJoins` validates `body steps` for arbitrary `first` and
arbitrary count schedule `steps` under the exact input locals
`[(p, .tobject), (u, .tobject)]` produced by `addSupportedDeclarationParams?`. -/
theorem supportedCodeWithJoins_body (first : Bool) (steps : List (Bool × Nat))
    (joins : JoinPoints) (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    supportedCodeWithJoins (program first steps) joins
        [(p, .tobject), (u, .tobject)] (some .tobject) facts sharing (body steps) = true := by
  unfold body
  rw [supportedCodeWithJoins, supportedLetDeclKind?_capture]
  dsimp only [capture, letDecl]
  have hInsertC :
      insertLocal [(p, .tobject), (u, .tobject)] c .tobject =
        [(c, .tobject), (p, .tobject), (u, .tobject)] := rfl
  rw [hInsertC]
  rw [supportedCodeWithJoins_rcPrefix_eq (x := c) (hx := rfl)]
  rw [supportedCodeWithJoins, supportedLetDeclKind?_applyPair]
  dsimp only [applyPair, letDecl]
  have hInsertR :
      insertLocal [(c, .tobject), (p, .tobject), (u, .tobject)] r .tobject =
        [(r, .tobject), (c, .tobject), (p, .tobject), (u, .tobject)] := rfl
  rw [hInsertR]
  unfold supportedCodeWithJoins
  rfl

/-- Direct `supportedCode` specialization of `supportedCodeWithJoins_body`. -/
theorem supportedCode_body (first : Bool) (steps : List (Bool × Nat)) :
    supportedCode (program first steps)
        [(p, .tobject), (u, .tobject)] (some .tobject) (body steps) = true :=
  supportedCodeWithJoins_body first steps [] [] []

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
