import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.PipelineForwarding
import FirBlueprint.Targets.PipelineDirect

set_option autoImplicit false

open Lean Lean.Compiler Fir.LeanIR.InterpreterExamples Fir.Wasm

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram

private theorem findDecl?_project (first : Bool) (steps : List (Bool × Nat)) :
    (program first steps).findDecl? (project first).name = some (project first) := by
  simp [program, Fir.LeanIR.Program.findDecl?, project, decl]

private theorem checkedDeclarationParamKind_tobject_of_declarationParamKind?
    {prog : Fir.LeanIR.ImpureProgram} {d : LCNF.Decl .impure}
    {q : LCNF.Param .impure}
    (direct : abiKind? q.type = .ok (some .tobject))
    (kindEq : declarationParamKind? prog d q = some .tobject) :
    checkedDeclarationParamKind prog d q = .ok .tobject := by
  have hNotErased : erasedOnlyParameter prog d q = false := by
    cases h : erasedOnlyParameter prog d q
    · rfl
    · have hErased := (declarationParamKind?_eq_erased_iff prog d q direct).mpr h
      rw [kindEq] at hErased
      cases hErased
  simp [checkedDeclarationParamKind, checkedAbiKind?, direct, hNotErased,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem project_checkedDeclarationParamKind
    (first : Bool) (steps : List (Bool × Nat)) {q : LCNF.Param .impure}
    (hType : q.type = LCNF.ImpureType.tobject) :
    checkedDeclarationParamKind (program first steps) (project first) q = .ok .tobject := by
  have hDirect : abiKind? q.type = .ok (some .tobject) := by
    rw [hType]
    exact abiKind?_tobject
  exact checkedDeclarationParamKind_tobject_of_declarationParamKind? hDirect
    (declarationParamKind?_of_return (d := project first) (id := if first then x else y)
      rfl hDirect)

private theorem entry_erasedOnlyParameter_false
    (first : Bool) (steps : List (Bool × Nat)) (q : LCNF.Param .impure) :
    erasedOnlyParameter (program first steps) (entry steps) q = false :=
  erasedOnlyParameter_pap_rc_apply_return_of_tobject
    (program := program first steps)
    (entry := entry steps)
    (target := project first)
    (pap := capture)
    (decl := applyPair)
    (fixed := #[.fvar u])
    (args := #[.fvar p])
    (steps := steps)
    (id := if first then x else y)
    rfl rfl (findDecl?_project first steps) rfl rfl
    (by simp [project, decl, param, ty])
    q

private theorem entry_checkedDeclarationParamKind
    (first : Bool) (steps : List (Bool × Nat)) {q : LCNF.Param .impure}
    (hType : q.type = LCNF.ImpureType.tobject) :
    checkedDeclarationParamKind (program first steps) (entry steps) q = .ok .tobject := by
  have hDirect : abiKind? q.type = .ok (some .tobject) := by
    rw [hType]
    exact abiKind?_tobject
  simp [checkedDeclarationParamKind, checkedAbiKind?, hDirect,
    entry_erasedOnlyParameter_false first steps q,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Both parameters of `project first` keep ABI kind `.tobject` in
`program first steps` for every selection bit and RC schedule. -/
theorem project_declarationParameterKinds? (first : Bool) (steps : List (Bool × Nat)) :
    declarationParameterKinds? (program first steps) (project first) =
      some #[.tobject, .tobject] := by
  have hParams : ∀ q ∈ (project first).params, abiKind? q.type = .ok (some .tobject) := by
    intro q hq
    simp [project, decl] at hq
    rcases hq with rfl | rfl <;> exact abiKind?_tobject
  exact direct_projection_parameters (program := program first steps) (d := project first)
    (id := if first then x else y) rfl hParams

/-- Both parameters of `entry steps` keep ABI kind `.tobject` in
`program first steps` for every selection bit and RC schedule. -/
theorem entry_declarationParameterKinds? (first : Bool) (steps : List (Bool × Nat)) :
    declarationParameterKinds? (program first steps) (entry steps) =
      some #[.tobject, .tobject] := by
  have hu : declarationParamKind? (program first steps) (entry steps) (param u ty) =
      some .tobject := by
    simp [declarationParamKind?, param, ty, abiKind?_tobject,
      entry_erasedOnlyParameter_false first steps]
  have hp : declarationParamKind? (program first steps) (entry steps) (param p ty) =
      some .tobject := by
    simp [declarationParamKind?, param, ty, abiKind?_tobject,
      entry_erasedOnlyParameter_false first steps]
  have hParams : (entry steps).params = #[param u ty, param p ty] := rfl
  unfold declarationParameterKinds?
  rw [hParams, Array.mapM_eq_mapM_toList]
  simp [hu, hp]

/-- Adding the declaration parameters of `project first` in `program first steps`
yields the exact reversed local-kind list `[(y, .tobject), (x, .tobject)]`. -/
theorem project_addDeclarationParams (first : Bool) (steps : List (Bool × Nat)) :
    addDeclarationParams (program first steps) (project first) =
      .ok [(y, .tobject), (x, .tobject)] := by
  have hx := project_checkedDeclarationParamKind first steps (q := param x ty) rfl
  have hy := project_checkedDeclarationParamKind first steps (q := param y ty) rfl
  have hParams : (project first).params = #[param x ty, param y ty] := rfl
  unfold addDeclarationParams
  rw [hParams, ← Array.foldlM_toList]
  simp only [List.foldlM_cons, List.foldlM_nil, hx, hy,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- Adding the declaration parameters of `entry steps` in `program first steps`
yields the exact reversed local-kind list `[(p, .tobject), (u, .tobject)]`. -/
theorem entry_addDeclarationParams (first : Bool) (steps : List (Bool × Nat)) :
    addDeclarationParams (program first steps) (entry steps) =
      .ok [(p, .tobject), (u, .tobject)] := by
  have hu := entry_checkedDeclarationParamKind first steps (q := param u ty) rfl
  have hp := entry_checkedDeclarationParamKind first steps (q := param p ty) rfl
  have hParams : (entry steps).params = #[param u ty, param p ty] := rfl
  unfold addDeclarationParams
  rw [hParams, ← Array.foldlM_toList]
  simp only [List.foldlM_cons, List.foldlM_nil, hu, hp,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PairProgram
