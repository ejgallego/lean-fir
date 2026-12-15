import FirBlueprint.Targets.PapScanPair
import FirBlueprint.Targets.PapTargets
import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.PairValidation

/-! Exact PAP target scans, uniqueness, declaration lookup, and Wasm support
for a parametric pair program family placing `PairProgram.entry steps` first,
an arbitrary list `extras` of renamed `PairProgram.project` selectors in the
middle, and `PairProgram.project first` last. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure Fir.LeanIR.ImpureHygiene
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.InterpreterExamples

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram

/-- Parametric pair program family consisting of (in exact declaration order):
1. `PairProgram.entry steps`,
2. an arbitrary list `extras : List (Name × Bool)` of renamed
   `PairProgram.project` selectors,
3. `PairProgram.project first`. -/
def resumeFilteredProgram (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool)) : ImpureProgram :=
  ⟨(PairProgram.entry steps ::
      (extras.map (fun (nm, b) => { PairProgram.project b with name := nm }) ++
        [PairProgram.project first])).toArray⟩

private theorem collectDecl_renamedProject (acc : Array Name) (nm : Name) (b : Bool) :
    collectDecl acc { PairProgram.project b with name := nm } = acc := by
  change collectCode acc (.return (if b then x else y)) = acc
  rw [collectCode]

private theorem collectDecl_project (acc : Array Name) (first : Bool) :
    collectDecl acc (PairProgram.project first) = acc := by
  change collectCode acc (.return (if first then x else y)) = acc
  rw [collectCode]

private theorem collectDecl_entry (steps : List (Bool × Nat)) :
    collectDecl #[] (PairProgram.entry steps) = #[`project] := by
  change collectCode #[] (.let capture (rcPrefix c steps (.let applyPair (.return r)))) =
    #[`project]
  rw [collectCode]
  change collectCode (addUniqueName #[] `project) (rcPrefix c steps (.let applyPair (.return r))) =
    #[`project]
  rw [collectCode_rcPrefix]
  rw [collectCode]
  change collectCode (addUniqueName #[] `project) (.return r) = #[`project]
  rw [collectCode]
  simp [addUniqueName]

private theorem foldl_collectDecl_extras (acc : Array Name) (extras : List (Name × Bool)) :
    (extras.map (fun (nm, b) => { PairProgram.project b with name := nm })).foldl
      collectDecl acc = acc := by
  induction extras with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨nm, b⟩
    simp only [List.map_cons, List.foldl_cons, collectDecl_renamedProject]
    exact ih

/-- Exact semantic PAP targets for `resumeFilteredProgram`, scanning `entry`,
every renamed extra selector, and `project first`. -/
theorem targets_resumeFilteredProgram (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool)) :
    targets (resumeFilteredProgram first steps extras) = #[`project] := by
  unfold targets resumeFilteredProgram
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_append, List.foldl_nil,
    collectDecl_entry, foldl_collectDecl_extras]
  exact collectDecl_project #[`project] first

private theorem filter_extras_project_eq_nil (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    (extras.map (fun (nm, b) => { PairProgram.project b with name := nm })).filter
      (fun d => #[`project].contains d.name) = [] := by
  induction extras with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨nm, b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hNotProject
    have hNe : nm ≠ `project := fun h => hNotProject.1 h.symm
    have hFalse : #[`project].contains nm = false := by
      simp [hNe]
    simp only [List.map_cons, List.filter_cons, hFalse, Bool.false_eq_true, ↓reduceIte]
    exact ih hNotProject.2

/-- Exact candidate declarations selected for `resumeFilteredProgram` whenever
none of the extra selectors is named `` `project``. -/
theorem candidates_resumeFilteredProgram (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    candidates (resumeFilteredProgram first steps extras) = #[PairProgram.project first] := by
  unfold candidates
  rw [targets_resumeFilteredProgram]
  apply Array.ext'
  unfold resumeFilteredProgram
  rw [Array.toList_filter]
  have hMain : #[`project].contains (PairProgram.entry steps).name = false := by
    change #[`project].contains `main = false
    simp
  have hProj : #[`project].contains (PairProgram.project first).name = true := by
    change #[`project].contains `project = true
    simp
  simp only [List.filter_cons, List.filter_append, List.filter_nil,
    hMain, hProj, filter_extras_project_eq_nil extras hNotProject,
    Bool.false_eq_true, ↓reduceIte, List.nil_append]

private theorem map_name_extras (extras : List (Name × Bool)) :
    (extras.map (fun (nm, b) => { PairProgram.project b with name := nm })).map (·.name) =
      extras.map Prod.fst := by
  induction extras with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨nm, b⟩
    simp only [List.map_cons, ih]

/-- `resumeFilteredProgram` has unique declaration names whenever the extra
selector names are pairwise distinct and disjoint from `` {`main, `project}``. -/
theorem namesUnique_resumeFilteredProgram (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool))
    (hNodup : (extras.map Prod.fst).Nodup)
    (hNotMain : `main ∉ extras.map Prod.fst)
    (hNotProject : `project ∉ extras.map Prod.fst) :
    (resumeFilteredProgram first steps extras).NamesUnique := by
  unfold Fir.LeanIR.Program.NamesUnique resumeFilteredProgram
  rw [List.toList_toArray]
  rw [← List.pairwise_map (f := fun d : LCNF.Decl .impure => d.name)]
  have hEntryName : (PairProgram.entry steps).name = `main := rfl
  have hProjName : (PairProgram.project first).name = `project := rfl
  simp only [List.map_cons, List.map_append, List.map_nil, hEntryName, hProjName, map_name_extras]
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro nm hMem
    simp only [List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hIn | rfl
    · exact fun hEq => hNotMain (hEq ▸ hIn)
    · decide
  · rw [List.pairwise_append]
    refine ⟨hNodup, List.pairwise_singleton _ _, ?_⟩
    intro nm hIn nm' hProj
    simp only [List.mem_singleton] at hProj
    subst hProj
    exact fun hEq => hNotProject (hEq ▸ hIn)

/-- Exact lookup of `` `main`` in `resumeFilteredProgram`. -/
theorem findDecl?_main_resumeFilteredProgram (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool)) :
    (resumeFilteredProgram first steps extras).findDecl? `main =
      some (PairProgram.entry steps) := by
  unfold Fir.LeanIR.Program.findDecl? resumeFilteredProgram
  rw [← Array.find?_toList, List.toList_toArray]
  have hEq : ((PairProgram.entry steps).name == `main) = true := rfl
  simp only [List.find?_cons, hEq]

private theorem find?_project_extras_append (first : Bool) (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    (extras.map (fun (nm, b) => { PairProgram.project b with name := nm }) ++
        [PairProgram.project first]).find? (fun d => d.name == `project) =
      some (PairProgram.project first) := by
  induction extras with
  | nil =>
    have hEq : ((PairProgram.project first).name == `project) = true := rfl
    simp only [List.map_nil, List.nil_append, List.find?_cons, hEq]
  | cons e rest ih =>
    rcases e with ⟨nm, b⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hNotProject
    have hNe : (nm == `project) = false := beq_false_of_ne (fun h => hNotProject.1 h.symm)
    simp only [List.map_cons, List.cons_append, List.find?_cons, hNe]
    exact ih hNotProject.2

/-- Exact lookup of `` `project`` in `resumeFilteredProgram` whenever none of
the extra selectors is named `` `project``. -/
theorem findDecl?_project_resumeFilteredProgram (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    (resumeFilteredProgram first steps extras).findDecl? `project =
      some (PairProgram.project first) := by
  unfold Fir.LeanIR.Program.findDecl? resumeFilteredProgram
  rw [← Array.find?_toList, List.toList_toArray]
  have hMainNe : ((PairProgram.entry steps).name == `project) = false := by
    change (`main == `project) = false
    decide
  simp only [List.find?_cons, hMainNe]
  exact find?_project_extras_append first extras hNotProject

open private entry_safe entry_hygiene from FirBlueprint.Targets.PairValidation

private theorem closureFlowSafeCode_rcPrefix_local (prog : ImpureProgram)
    (shapes : ClosureShapes) (v : FVarId) (steps : List (Bool × Nat))
    (k : LCNF.Code .impure) :
    closureFlowSafeCode prog shapes (rcPrefix v steps k) = closureFlowSafeCode prog shapes k := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨isInc, count⟩
    cases isInc with
    | true =>
      change closureFlowSafeCode prog shapes (.inc v count true false (rcPrefix v rest k)) =
        closureFlowSafeCode prog shapes k
      rw [closureFlowSafeCode]
      exact ih
    | false =>
      change closureFlowSafeCode prog shapes (.dec v count true false none (rcPrefix v rest k)) =
        closureFlowSafeCode prog shapes k
      rw [closureFlowSafeCode]
      exact ih

private theorem supportedDecl_projectLike (prog : ImpureProgram) (d : LCNF.Decl .impure)
    (b : Bool)
    (hParams : d.params = #[param x ty, param y ty])
    (hType : d.type = ty)
    (hVal : d.value = .code (.return (if b then x else y))) :
    supportedDecl prog d = true := by
  have hHyg : declHygienic d = true := by
    unfold declHygienic
    simp only [hParams, hType, hVal]
    cases b <;> cbv
  have hParamIds : declarationParameterIdsUnique d = true := by
    unfold declarationParameterIdsUnique
    simp only [hParams]
    cbv
  have hTypeKnown : abiTypeKnown d.type = true := by
    rw [hType]
    rfl
  have hKind (id : FVarId) :
      declarationParamKind? prog d (param id ty) = some .tobject :=
    declarationParamKind?_of_return hVal abiKind?_tobject
  have hLocals : addSupportedDeclarationParams? prog d =
      some [(y, .tobject), (x, .tobject)] := by
    unfold addSupportedDeclarationParams?
    rw [hParams, ← Array.foldlM_toList]
    simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Option.bind,
      show ∀ id, abiTypeKnown (param id ty).type = true from fun _ => rfl,
      hKind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hEff : effectiveDeclarationResultKind? d = some .tobject := by
    apply direct_projection_effective_result hVal (by rw [hType]; exact abiKind?_tobject)
    intro q hq
    rw [hParams] at hq
    have hq' : q = param x ty ∨ q = param y ty := by simpa using hq
    rcases hq' with rfl | rfl <;> exact abiKind?_tobject
  have hBody : supportedCode prog [(y, .tobject), (x, .tobject)] (some .tobject)
      (.return (if b then x else y)) = true := by
    unfold supportedCode supportedCodeWithJoins
    cases b <;> cbv
  simp only [supportedDecl, hHyg, hParamIds, hTypeKnown, hLocals, hVal, hEff, hBody, Bool.and_self]

private theorem project_declarationParameterKinds?_resume (first : Bool)
    (steps : List (Bool × Nat)) (extras : List (Name × Bool)) :
    declarationParameterKinds? (resumeFilteredProgram first steps extras)
        (PairProgram.project first) = some #[.tobject, .tobject] := by
  have hParams : ∀ q ∈ (PairProgram.project first).params,
      abiKind? q.type = .ok (some .tobject) := by
    intro q hq
    simp [PairProgram.project, decl] at hq
    rcases hq with rfl | rfl <;> exact abiKind?_tobject
  exact direct_projection_parameters
    (program := resumeFilteredProgram first steps extras)
    (d := PairProgram.project first) (id := if first then x else y) rfl hParams

private theorem supportedDecl_entry_resume (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    supportedDecl (resumeFilteredProgram first steps extras) (PairProgram.entry steps) = true := by
  let prog := resumeFilteredProgram first steps extras
  have hFindProj : prog.findDecl? (PairProgram.project first).name =
      some (PairProgram.project first) :=
    findDecl?_project_resumeFilteredProgram first steps extras hNotProject
  have hErased : ∀ q : LCNF.Param .impure,
      erasedOnlyParameter prog (PairProgram.entry steps) q = false :=
    erasedOnlyParameter_pap_rc_apply_return_of_tobject
      (program := prog) (entry := PairProgram.entry steps)
      (target := PairProgram.project first) (pap := capture) (decl := applyPair)
      (fixed := #[.fvar u]) (args := #[.fvar p]) (steps := steps)
      (id := if first then x else y)
      rfl rfl hFindProj rfl rfl (by simp [PairProgram.project, decl, param, ty])
  have hLocals : addSupportedDeclarationParams? prog (PairProgram.entry steps) =
      some [(p, .tobject), (u, .tobject)] := by
    have hParam (id : FVarId) :
        declarationParamKind? prog (PairProgram.entry steps) (param id ty) = some .tobject := by
      simp [declarationParamKind?, param, ty, abiKind?_tobject, hErased]
    unfold addSupportedDeclarationParams?
    have hParams : (PairProgram.entry steps).params = #[param u ty, param p ty] := rfl
    rw [hParams, ← Array.foldlM_toList]
    have hType : ∀ id, abiTypeKnown (param id ty).type = true := fun _ => rfl
    simp only [List.foldlM_cons, List.foldlM_nil, Bind.bind, Option.bind,
      hType, hParam, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hCapture :
      supportedLetDeclKind? prog [(p, .tobject), (u, .tobject)] capture = some .tobject := by
    have hArgs :
        (#[LCNF.Arg.fvar u].mapM
          (supportedArgKind? [(p, .tobject), (u, .tobject)])) = some #[.tobject] := by
      simp [supportedArgKind?, findLocalKind?, u, p]
    simp only [supportedLetDeclKind?, capture, letDecl, ty, abiValueKind?, abiKind?_tobject,
      supportedPartialApply, hArgs,
      show prog.findDecl? `project = some (PairProgram.project first) from hFindProj]
    rw [project_declarationParameterKinds?_resume]
    simp [PairProgram.project, decl, param, ty, AbiKind.isObjectLike,
      supportedPartialArgumentKinds?, supportedArgKind?, findLocalKind?, u, p,
      abiValueKind?, abiKind?_tobject, AbiKind.leanCompatible, AbiKind.refines]
  have hApply :
      supportedLetDeclKind? prog [(c, .tobject), (p, .tobject), (u, .tobject)] applyPair =
        some .tobject := by
    have hCand :
        (compileClosureCandidateAt c c .tobject [] #[.tobject]
          (PairProgram.project first) #[.tobject, .tobject] 0).isSome = true := by
      simp [compileClosureCandidateAt, kindsLeanCompatible, AbiKind.leanCompatible,
        AbiKind.refines, AbiKind.isObjectLike]
    have hProj :
        (match declarationParameterKinds? prog (PairProgram.project first) with
        | some paramKinds =>
            #[AbiKind.tobject].size <= paramKinds.size &&
              (List.range (paramKinds.size - #[AbiKind.tobject].size + 1)).any fun fixed =>
                (compileClosureCandidateAt c c .tobject [] #[.tobject]
                  (PairProgram.project first) paramKinds fixed).isSome
        | none => false) = true := by
      rw [project_declarationParameterKinds?_resume]
      simp [List.range_succ, hCand]
    have hMemProj : PairProgram.project first ∈ prog.decls := by
      rw [← Array.mem_toList_iff]
      simp [prog, resumeFilteredProgram]
    have hAny :
        (prog.decls.any fun target =>
          match declarationParameterKinds? prog target with
          | some paramKinds =>
              #[AbiKind.tobject].size <= paramKinds.size &&
                (List.range (paramKinds.size - #[AbiKind.tobject].size + 1)).any fun fixed =>
                  (compileClosureCandidateAt c c .tobject [] #[.tobject]
                    target paramKinds fixed).isSome
          | none => false) = true :=
      Array.any_eq_true'.mpr ⟨PairProgram.project first, hMemProj, hProj⟩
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
  have hBody :
      supportedCode prog [(p, .tobject), (u, .tobject)] (some .tobject) (body steps) = true := by
    unfold supportedCode body
    rw [supportedCodeWithJoins, hCapture]
    dsimp only [capture, letDecl]
    have hInsertC :
        insertLocal [(p, .tobject), (u, .tobject)] c .tobject =
          [(c, .tobject), (p, .tobject), (u, .tobject)] := rfl
    rw [hInsertC, supportedCodeWithJoins_rcPrefix_eq (x := c) (hx := rfl),
      supportedCodeWithJoins, hApply]
    dsimp only [applyPair, letDecl]
    have hInsertR :
        insertLocal [(c, .tobject), (p, .tobject), (u, .tobject)] r .tobject =
          [(r, .tobject), (c, .tobject), (p, .tobject), (u, .tobject)] := rfl
    rw [hInsertR]
    unfold supportedCodeWithJoins
    rfl
  have hEntryVal : (PairProgram.entry steps).value = .code (body steps) := rfl
  change supportedDecl prog (PairProgram.entry steps) = true
  simp only [supportedDecl, entry_hygiene, hLocals, hEntryVal, entry_effective_result, hBody]
  cbv

private theorem closureFlowSafe_entry_resume (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    closureFlowSafeCode (resumeFilteredProgram first steps extras) [] (body steps) = true := by
  let prog := resumeFilteredProgram first steps extras
  have hFindProj : prog.findDecl? `project = some (PairProgram.project first) :=
    findDecl?_project_resumeFilteredProgram first steps extras hNotProject
  unfold body
  rw [closureFlowSafeCode_let]
  have hAppCap : closureApplicationSafe [] capture.value = true := rfl
  have hResCap :
      closureResultShape? prog [] capture.value =
        some { function := `project, arity := 2, fixed := 1 } := by
    simp only [closureResultShape?, capture, letDecl, Bind.bind, Option.bind, hFindProj]
    rfl
  rw [hAppCap, hResCap, Bool.true_and, closureFlowSafeCode_rcPrefix_local, closureFlowSafeCode_let]
  have hAppPair :
      closureApplicationSafe
          (insertClosureShape [] capture.fvarId
            (some { function := `project, arity := 2, fixed := 1 }))
          applyPair.value = true := by
    cbv
  rw [hAppPair, Bool.true_and, closureFlowSafeCode_return]

/-- `resumeFilteredProgram` satisfies `WasmSupported` for every selection bit
`first`, arbitrary RC schedule `steps`, and arbitrary list `extras` of renamed
projection selectors not using the name `` `project``. -/
theorem wasmSupported_resumeFilteredProgram (first : Bool) (steps : List (Bool × Nat))
    (extras : List (Name × Bool))
    (hNotProject : `project ∉ extras.map Prod.fst) :
    WasmSupported (resumeFilteredProgram first steps extras) := by
  unfold WasmSupported supportedProgram
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Array.all_eq_true']
    intro d hMem
    rw [← Array.mem_toList_iff] at hMem
    simp only [resumeFilteredProgram, List.toList_toArray, List.mem_cons,
      List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | ⟨⟨nm, b⟩, _, rfl⟩ | rfl
    · exact supportedDecl_entry_resume first steps extras hNotProject
    · exact supportedDecl_projectLike _ _ b rfl rfl rfl
    · exact supportedDecl_projectLike _ _ first rfl rfl rfl
  · rw [closureFlowSafeProgram_iff]
    intro d hMem
    rw [← Array.mem_toList_iff] at hMem
    simp only [resumeFilteredProgram, List.toList_toArray, List.mem_cons,
      List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | ⟨⟨nm, b⟩, _, rfl⟩ | rfl
    · exact closureFlowSafe_entry_resume first steps extras hNotProject
    · exact closureFlowSafeCode_return _ _ _
    · exact closureFlowSafeCode_return _ _ _
  · unfold reuseCapacitySafeProgram
    rw [Array.all_eq_true']
    intro d hMem
    rw [← Array.mem_toList_iff] at hMem
    simp only [resumeFilteredProgram, List.toList_toArray, List.mem_cons,
      List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | ⟨⟨nm, b⟩, _, rfl⟩ | rfl
    · exact entry_safe steps
    · change reuseCapacitySafeCode [] (.return (if b then x else y)) = true
      rw [reuseCapacitySafeCode]
    · change reuseCapacitySafeCode [] (.return (if first then x else y)) = true
      rw [reuseCapacitySafeCode]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
