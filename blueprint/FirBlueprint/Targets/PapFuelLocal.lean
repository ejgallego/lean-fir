import FirBlueprint.Targets.PapFuelCompile
import Batteries.Tactic.OpenPrivate
import FirBlueprint.Targets.PapResumeFiltered
import FirBlueprint.Targets.PairLocalKinds
import FirBlueprint.Targets.PairScheduleCode
import FirBlueprint.Targets.PairResults

/-! Exact compiler-context `localKinds`, `compileCode`/`compileCodeCore`, and
`lowerDeclWithClosureCandidates`/`lowerDecl` equations for `PairProgram.entry`
inside `resumeFilteredProgram first steps extras` (with no `` `project`` shadow),
parametric in both `cachedDeclarations` and `closureCandidates?` (`some ...` and
`none`) with the closure application left in symbolic `compileClosureDispatch` form. -/

set_option autoImplicit false

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.InterpreterExamples

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram
open private collectEffectiveLocalKindUpdates_rcPrefix from FirBlueprint.Targets.PairLocalKinds

/-- Exact compiler context constructed by `lowerDeclWithClosureCandidates` for
`PairProgram.entry steps` inside `resumeFilteredProgram first steps extras`. -/
def resumeEntryContext (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool))
    (cachedDeclarations : Array Name := #[])
    (closureCandidates? : Option (Array (LCNF.Decl .impure)) := none) :
    Fir.Wasm.Context :=
  { program := resumeFilteredProgram first steps extras
    localKinds := [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]
    cachedDeclarations := cachedDeclarations
    closureCandidates? := closureCandidates? }

/-- Lowered function row for `PairProgram.entry steps` inside
`resumeFilteredProgram first steps extras`, keeping closure application in
symbolic `compileClosureDispatch` form for arbitrary `closureCandidates?`. -/
def resumeEntryRow (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool))
    (cachedDeclarations : Array Name := #[])
    (closureCandidates? : Option (Array (LCNF.Decl .impure)) := none) :
    Fir.Wasm.Function :=
  { entryRow steps with
    body := [.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
      countCode steps ++
      compileClosureDispatch
        (resumeEntryContext first steps extras cachedDeclarations closureCandidates?)
        r c .tobject [.localGet p] #[.tobject] ++
      [.localSet r, .localGet r, .ret] }

private theorem checkedDeclarationParamKind_tobject_of_declarationParamKind?
    {prog : ImpureProgram} {d : LCNF.Decl .impure} {q : LCNF.Param .impure}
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

private theorem checkedDeclarationParameterKinds_project
    (prog : ImpureProgram) (first : Bool) :
    checkedDeclarationParameterKinds prog (PairProgram.project first) =
      .ok #[.tobject, .tobject] := by
  have hParam (id : FVarId) :
      checkedDeclarationParamKind prog (PairProgram.project first) (param id ty) =
        .ok .tobject :=
    checkedDeclarationParamKind_tobject_of_declarationParamKind? abiKind?_tobject
      (declarationParamKind?_of_return (d := PairProgram.project first)
        (id := if first then x else y) rfl abiKind?_tobject)
  have hParams : (PairProgram.project first).params = #[param x ty, param y ty] := rfl
  unfold checkedDeclarationParameterKinds
  rw [hParams, Array.mapM_eq_mapM_toList]
  simp [hParam, Bind.bind, Except.bind, pure, Except.pure]

private theorem entry_erasedOnlyParameter_resume
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (q : LCNF.Param .impure) :
    erasedOnlyParameter (resumeFilteredProgram first steps extras)
      (PairProgram.entry steps) q = false :=
  erasedOnlyParameter_pap_rc_apply_return_of_tobject
    (program := resumeFilteredProgram first steps extras)
    (entry := PairProgram.entry steps)
    (target := PairProgram.project first)
    (pap := capture) (decl := applyPair)
    (fixed := #[.fvar u]) (args := #[.fvar p]) (steps := steps)
    (id := if first then x else y)
    rfl rfl (findDecl?_project_resumeFilteredProgram first steps extras hNotProject)
    rfl rfl (by simp [PairProgram.project, decl, param, ty]) q

/-- Adding the declaration parameters of `PairProgram.entry steps` in
`resumeFilteredProgram first steps extras` yields the exact reversed parameter
row `[(p, .tobject), (u, .tobject)]` whenever `` `project`` is not shadowed. -/
theorem addDeclarationParams_entry_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    addDeclarationParams (resumeFilteredProgram first steps extras) (PairProgram.entry steps) =
      .ok [(p, .tobject), (u, .tobject)] := by
  have hParam (id : FVarId) :
      checkedDeclarationParamKind (resumeFilteredProgram first steps extras)
          (PairProgram.entry steps) (param id ty) = .ok .tobject := by
    simp [checkedDeclarationParamKind, checkedAbiKind?, param, ty, abiKind?_tobject,
      entry_erasedOnlyParameter_resume first steps extras hNotProject,
      Bind.bind, Except.bind, pure, Except.pure]
  have hParams : (PairProgram.entry steps).params = #[param u ty, param p ty] := rfl
  unfold addDeclarationParams
  rw [hParams, ← Array.foldlM_toList]
  simp only [List.foldlM_cons, List.foldlM_nil, hParam,
    Bind.bind, Except.bind, pure, Except.pure]
  rfl

/-- Named-call local-kind refinement preserves the collected body locals of
`PairProgram.body steps` in `resumeFilteredProgram first steps extras`. -/
theorem refineNamedCallLocalKinds_body_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool)) :
    refineNamedCallLocalKinds (resumeFilteredProgram first steps extras)
        [(r, .tobject), (c, .tobject)] (PairProgram.body steps) =
      .ok [(r, .tobject), (c, .tobject)] := by
  unfold refineNamedCallLocalKinds PairProgram.body
  rw [collectEffectiveLocalKindUpdates]
  rw [collectEffectiveLocalKindUpdates_rcPrefix]
  rw [collectEffectiveLocalKindUpdates, collectEffectiveLocalKindUpdates]
  rfl

/-- Exact compiler context `localKinds` at `c` and `p` (together with `getLocal`
and `compileArgs`) for `PairProgram.entry` inside `resumeFilteredProgram`. -/
theorem resumeEntryContext_localKinds_c_p
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (cachedDeclarations : Array Name)
    (closureCandidates? : Option (Array (LCNF.Decl .impure))) :
    let ctx := resumeEntryContext first steps extras cachedDeclarations closureCandidates?
    ctx.localKinds = [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)] ∧
      findLocalKind? ctx.localKinds c = some .tobject ∧
      findLocalKind? ctx.localKinds p = some .tobject ∧
      getLocal ctx c = .ok (.localGet c, .tobject) ∧
      compileArgs ctx #[.fvar p] = .ok ([.localGet p], #[.tobject]) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem compileLetValue_capture_resume
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (ctx : Fir.Wasm.Context)
    (hProgram : ctx.program = resumeFilteredProgram first steps extras)
    (hLocalKinds : ctx.localKinds = [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]) :
    compileLetValue ctx capture =
      .ok [.localGet u, .call (.runtime (partialOp `project))] := by
  have hArgU : compileArg ctx (.fvar u) = .ok ([.localGet u], .tobject) := by
    unfold compileArg
    rw [hLocalKinds]
    rfl
  have hPartArg : compilePartialArgument ctx (param x ty) .tobject (.fvar u) =
      .ok ([.localGet u], .tobject) := by
    unfold compilePartialArgument compileDeclarationArgument
    rw [hArgU]
    simp [checkedAbiKind?, param, ty, abiKind?_tobject,
      AbiKind.leanCompatible, AbiKind.refines,
      Bind.bind, Except.bind, pure, Except.pure]
  have hOperands : compilePartialArguments ctx (PairProgram.project first) #[.fvar u] =
      .ok ([.localGet u], #[.tobject]) := by
    have hProjParams : (PairProgram.project first).params = #[param x ty, param y ty] := rfl
    unfold compilePartialArguments
    rw [checkedDeclarationParameterKinds_project ctx.program first, hProjParams]
    have hSize : ¬ ((#[(.fvar u : LCNF.Arg .impure)]).size > (#[param x ty, param y ty]).size) := by
      decide
    have hZipped :
        ((((#[param x ty, param y ty]).extract 0 (#[(.fvar u : LCNF.Arg .impure)]).size).zip
          #[(.fvar u : LCNF.Arg .impure)]).zip
          ((#[AbiKind.tobject, .tobject]).extract 0 (#[(.fvar u : LCNF.Arg .impure)]).size)) =
        #[((param x ty, .fvar u), .tobject)] := by
      apply Array.ext'
      simp
    simp only [hSize, ↓reduceIte, hZipped, ← Array.foldlM_toList,
      List.foldlM_cons, List.foldlM_nil, hPartArg,
      Bind.bind, Except.bind, pure, Except.pure]
    rfl
  have hFound : ctx.program.findDecl? `project = some (PairProgram.project first) := by
    rw [hProgram]
    exact findDecl?_project_resumeFilteredProgram first steps extras hNotProject
  have hKind : letValueKind capture = .ok .tobject := rfl
  have hProd : capture.value = .pap `project #[.fvar u] := rfl
  unfold compileLetValue
  simp only [hKind, hProd, hFound, hOperands, Bind.bind, Except.bind]
  rfl

/-- Successful `compileCode` equation for `PairProgram.body steps` in any
context targeting `resumeFilteredProgram first steps extras` with the entry
`localKinds` (covering both arbitrary `closureCandidates? = some ...` and
`none`), leaving the closure call in symbolic `compileClosureDispatch` form. -/
theorem compileCode_entry_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (ctx : Fir.Wasm.Context)
    (hProgram : ctx.program = resumeFilteredProgram first steps extras)
    (hLocalKinds : ctx.localKinds = [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]) :
    compileCode ctx (PairProgram.body steps) =
      .ok ([.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
        countCode steps ++
        compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject] ++
        [.localSet r, .localGet r, .ret]) := by
  have hGetC : getLocal ctx c = .ok (.localGet c, .tobject) := by
    unfold getLocal
    rw [hLocalKinds]
    rfl
  have hGetR : getLocal ctx r = .ok (.localGet r, .tobject) := by
    unfold getLocal
    rw [hLocalKinds]
    rfl
  have hApplied := compileCode_let
    (compileLetValue_applyPair_eq_compileClosureDispatch ctx (closureKind := .tobject)
      (by rw [hLocalKinds]; rfl) (by rw [hLocalKinds]; rfl))
    (compileCode_return hGetR)
  have hTail := compileCode_rcPrefix ctx steps _ _ hGetC hApplied
  have hWhole := compileCode_let
    (compileLetValue_capture_resume first steps extras hNotProject ctx hProgram hLocalKinds)
    hTail
  have hCapId : capture.fvarId = c := rfl
  have hApplyId : applyPair.fvarId = r := rfl
  simpa only [PairProgram.body, hCapId, hApplyId, List.append_assoc, List.cons_append,
    List.nil_append] using hWhole

/-- Corresponding `compileCodeCore` equation for `PairProgram.body steps` in
`resumeFilteredProgram first steps extras`. -/
theorem compileCodeCore_entry_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (ctx : Fir.Wasm.Context)
    (hProgram : ctx.program = resumeFilteredProgram first steps extras)
    (hLocalKinds : ctx.localKinds = [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]) :
    compileCodeCore ctx (PairProgram.body steps) =
      some (.ok ([.localGet u, .call (.runtime (partialOp `project)), .localSet c] ++
        countCode steps ++
        compileClosureDispatch ctx r c .tobject [.localGet p] #[.tobject] ++
        [.localSet r, .localGet r, .ret])) :=
  finishCompileResult_eq_ok_iff.mp
    (compileCode_entry_resumeFilteredProgram first steps extras hNotProject ctx hProgram hLocalKinds)

/-- Exact `lowerDeclWithClosureCandidates` equation for `PairProgram.entry steps`
inside `resumeFilteredProgram first steps extras` for arbitrary `cachedDeclarations`
and arbitrary `closureCandidates?` (`some ...` or `none`), keeping the closure call
in symbolic `compileClosureDispatch` form. -/
theorem lowerDeclWithClosureCandidates_entry_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (cachedDeclarations : Array Name)
    (closureCandidates? : Option (Array (LCNF.Decl .impure))) :
    lowerDeclWithClosureCandidates (resumeFilteredProgram first steps extras)
        cachedDeclarations closureCandidates? (PairProgram.entry steps) =
      .ok (some (resumeEntryRow first steps extras cachedDeclarations closureCandidates?)) := by
  have hParams := addDeclarationParams_entry_resumeFilteredProgram first steps extras hNotProject
  have hCollect : collectLocals [] (PairProgram.body steps) =
      .ok [(r, .tobject), (c, .tobject)] := collectLocals_body steps
  have hRefine := refineNamedCallLocalKinds_body_resumeFilteredProgram first steps extras
  have hCompiled := compileCode_entry_resumeFilteredProgram first steps extras hNotProject
    (resumeEntryContext first steps extras cachedDeclarations closureCandidates?) rfl rfl
  have hCode : (PairProgram.entry steps).value = .code (PairProgram.body steps) := rfl
  unfold lowerDeclWithClosureCandidates
  rw [hCode]
  simp only [hParams, hCollect, hRefine, Bind.bind, Except.bind,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  have hCtx : ({
      program := resumeFilteredProgram first steps extras
      localKinds := [(u, .tobject), (p, .tobject), (c, .tobject), (r, .tobject)]
      cachedDeclarations := cachedDeclarations
      closureCandidates? := closureCandidates? } : Fir.Wasm.Context) =
      resumeEntryContext first steps extras cachedDeclarations closureCandidates? := rfl
  rw [hCtx, hCompiled, entry_effective_result]
  rfl

/-- Specialization of `lowerDeclWithClosureCandidates_entry_resumeFilteredProgram`
to unfiltered `lowerDecl` (`closureCandidates? = none`). -/
theorem lowerDecl_entry_resumeFilteredProgram
    (first : Bool) (steps : List (Bool × Nat)) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst)
    (cachedDeclarations : Array Name) :
    lowerDecl (resumeFilteredProgram first steps extras)
        cachedDeclarations (PairProgram.entry steps) =
      .ok (some (resumeEntryRow first steps extras cachedDeclarations none)) :=
  lowerDeclWithClosureCandidates_entry_resumeFilteredProgram
    first steps extras hNotProject cachedDeclarations none

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
