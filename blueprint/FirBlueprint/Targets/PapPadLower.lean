import FirBlueprint.Targets.PapFuelCost

/-! Whole-declaration-array filtered lowering for `resumeFilteredProgram`,
together with ambient-program lowering of renamed `PairProgram.project`
selectors for arbitrary closure-candidate filters. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.InterpreterExamples PairProgram PairProgram.Invocation

private theorem checkedDeclarationParamKind_tobject_of_declarationParamKind?
    {prog : ImpureProgram} {d : LCNF.Decl .impure} {p_ : LCNF.Param .impure}
    (direct : abiKind? p_.type = .ok (some .tobject))
    (kindEq : declarationParamKind? prog d p_ = some .tobject) :
    checkedDeclarationParamKind prog d p_ = .ok .tobject := by
  have hNotErased : erasedOnlyParameter prog d p_ = false := by
    cases h : erasedOnlyParameter prog d p_
    · rfl
    · have hErased := (declarationParamKind?_eq_erased_iff prog d p_ direct).mpr h
      rw [kindEq] at hErased
      cases hErased
  simp [checkedDeclarationParamKind, checkedAbiKind?, direct, hNotErased,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem addDeclarationParams_renamedProject
    (prog : ImpureProgram) (nm : Name) (b : Bool) :
    addDeclarationParams prog { PairProgram.project b with name := nm } =
      .ok [(y, .tobject), (x, .tobject)] := by
  have hParam (id : FVarId) :
      checkedDeclarationParamKind prog { PairProgram.project b with name := nm } (param id ty) =
        .ok .tobject :=
    checkedDeclarationParamKind_tobject_of_declarationParamKind? abiKind?_tobject
      (declarationParamKind?_of_return
        (d := { PairProgram.project b with name := nm })
        (id := if b then x else y) rfl abiKind?_tobject)
  have hParams : ({ PairProgram.project b with name := nm }).params = #[param x ty, param y ty] :=
    rfl
  unfold addDeclarationParams
  rw [hParams, ← Array.foldlM_toList]
  simp only [List.foldlM_cons, List.foldlM_nil, hParam,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

private theorem effectiveResult_renamedProject (nm : Name) (b : Bool) :
    effectiveDeclarationResultKind? { PairProgram.project b with name := nm } = some .tobject := by
  apply direct_projection_effective_result
    (d := { PairProgram.project b with name := nm })
    (id := if b then x else y) rfl abiKind?_tobject
  intro p_ hp
  have hp' : p_ = param x ty ∨ p_ = param y ty := by
    simpa [PairProgram.project, decl] using hp
  rcases hp' with rfl | rfl <;> exact abiKind?_tobject

/-- Lowering a renamed copy `{ PairProgram.project b with name := nm }` in any
ambient program, cached declaration set, and closure-candidate filter produces
`{ projectRow b with name := nm }`. -/
theorem renamedProject_lowered_with_candidates
    (prog : ImpureProgram) (nm : Name) (b : Bool)
    (cached : Array Name)
    (closureCandidates? : Option (Array (LCNF.Decl .impure))) :
    lowerDeclWithClosureCandidates prog cached closureCandidates?
        { PairProgram.project b with name := nm } =
      .ok (some { projectRow b with name := nm }) := by
  have hcode :
      compileCode
        { program := prog
          localKinds := [(x, .tobject), (y, .tobject)]
          cachedDeclarations := cached
          closureCandidates? := closureCandidates? }
        (.return (if b then x else y)) =
      .ok [.localGet (if b then x else y), .ret] := by
    apply compileCode_return (kind := .tobject)
    cases b <;> rfl
  have hval :
      ({ PairProgram.project b with name := nm }).value =
        .code (.return (if b then x else y)) := rfl
  unfold lowerDeclWithClosureCandidates
  rw [hval]
  simp only [addDeclarationParams_renamedProject, collectLocals, collectLocalKindInsertions,
    applyLocalKindInsertions, refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
    applyEffectiveLocalKindUpdates, List.foldl_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.append_nil, Bind.bind, Except.bind,
    pure, Except.pure]
  rw [hcode, effectiveResult_renamedProject]
  rfl

/-- Lowering `PairProgram.project first` in any ambient program, cached
declaration set, and closure-candidate filter produces `projectRow first`. -/
theorem project_lowered_with_candidates
    (prog : ImpureProgram) (first : Bool)
    (cached : Array Name)
    (closureCandidates? : Option (Array (LCNF.Decl .impure))) :
    lowerDeclWithClosureCandidates prog cached closureCandidates?
        (PairProgram.project first) =
      .ok (some (projectRow first)) :=
  renamedProject_lowered_with_candidates prog `project first cached closureCandidates?

/-- Filtered lowering of `PairProgram.entry q.steps` inside
`resumeFilteredProgram q.first q.steps extras` produces `pairRow q.steps`,
derived directly from `resume_lowered_depths`. -/
theorem resumeFilteredProgram_entry_lowered_filtered
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (fresh : `project ∉ extras.map Prod.fst) (cached : Array Name) :
    let prog := resumeFilteredProgram q.first q.steps extras
    lowerDeclWithClosureCandidates prog cached (some (candidates prog))
        (PairProgram.entry q.steps) =
      .ok (some (pairRow q.steps)) := by
  have hSmall := (resume_lowered_depths q.first q.steps extras fresh cached).2.1
  have hDispatch :
      compileClosureCandidateChain (projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]) ++
          [.localGet r] =
        pairDispatch := rfl
  simpa only [pairRow, hDispatch] using hSmall

private theorem filterMapM_extras_append_project
    (prog : ImpureProgram) (first : Bool) (cached : Array Name)
    (closureCandidates? : Option (Array (LCNF.Decl .impure)))
    (extras : List (Name × Bool)) :
    (extras.map (fun e : Name × Bool => { PairProgram.project e.2 with name := e.1 }) ++
        [PairProgram.project first]).filterMapM
        (lowerDeclWithClosureCandidates prog cached closureCandidates?) =
      .ok (extras.map (fun e : Name × Bool => { projectRow e.2 with name := e.1 }) ++
        [projectRow first]) := by
  induction extras with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.filterMapM_cons, List.filterMapM_nil,
      project_lowered_with_candidates, Bind.bind, Except.bind, pure, Except.pure]
  | cons e rest ih =>
    rcases e with ⟨nm, b⟩
    simp only [List.map_cons, List.cons_append, List.filterMapM_cons,
      renamedProject_lowered_with_candidates, ih, Bind.bind, Except.bind, pure, Except.pure]

/-- Filtered lowering of every declaration in `resumeFilteredProgram q.first q.steps extras`
under the single non-shadowing hypothesis `` `project ∉ extras.map Prod.fst``. -/
theorem resumeFilteredProgram_decls_lowered
    (q : PairProgram.Invocation) (extras : List (Name × Bool))
    (fresh : `project ∉ extras.map Prod.fst) :
    let prog := resumeFilteredProgram q.first q.steps extras
    let fs := (pairRow q.steps ::
      (extras.map (fun e => { projectRow e.2 with name := e.1 }) ++ [projectRow q.first])).toArray
    prog.decls.filterMapM
        (lowerDeclWithClosureCandidates prog #[] (some (candidates prog))) =
      .ok fs := by
  dsimp only
  set prog := resumeFilteredProgram q.first q.steps extras
  have hEntry :
      lowerDeclWithClosureCandidates prog #[] (some (candidates prog))
          (PairProgram.entry q.steps) =
        .ok (some (pairRow q.steps)) :=
    resumeFilteredProgram_entry_lowered_filtered q extras fresh #[]
  have hTail :
      (extras.map (fun e : Name × Bool => { PairProgram.project e.2 with name := e.1 }) ++
          [PairProgram.project q.first]).filterMapM
          (lowerDeclWithClosureCandidates prog #[] (some (candidates prog))) =
        .ok (extras.map (fun e : Name × Bool => { projectRow e.2 with name := e.1 }) ++
          [projectRow q.first]) :=
    filterMapM_extras_append_project prog q.first #[] (some (candidates prog)) extras
  have hDecls :
      prog.decls =
        (PairProgram.entry q.steps ::
          (extras.map (fun e : Name × Bool => { PairProgram.project e.2 with name := e.1 }) ++
            [PairProgram.project q.first])).toArray := rfl
  rw [hDecls, List.filterMapM_toArray]
  simp only [List.filterMapM_cons, hEntry, hTail, Bind.bind, Except.bind, pure, Except.pure]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
