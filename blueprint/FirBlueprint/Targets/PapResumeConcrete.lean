import FirBlueprint.Targets.PapTargetPair
import FirBlueprint.Targets.PapPathRows
import FirBlueprint.Targets.PairProgram
import FirBlueprint.Targets.PairKinds
import FirBlueprint.Targets.PairDispatch
import FirBlueprint.Targets.PapResumeFiltered

/-! Find the first matching row in a family of projections. Each
earlier binary declaration contributes a partial and a saturated
row. The selected projection has only its partial row before the hit. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open Fir.LeanIR.InterpreterExamples PairProgram

/-- Underapplied (`fixed = 0`) closure-dispatch candidate row emitted for a
2-argument `.tobject` declaration `nm` at the `PairProgram` call site. -/
def pairCandidateRowFixed0 (nm : Name) :
    List Fir.Wasm.Instruction × List Fir.Wasm.Instruction :=
  ([.localGet c, .call (.runtime (.closureMatches nm 2 0))],
   [.localGet p, .call (.runtime (partialOp nm)), .localSet r])

/-- Saturated (`fixed = 1`) closure-dispatch candidate row emitted for a
2-argument `.tobject` declaration `nm` at the `PairProgram` call site. -/
def pairCandidateRowFixed1 (nm : Name) :
    List Fir.Wasm.Instruction × List Fir.Wasm.Instruction :=
  ([.localGet c, .call (.runtime (.closureMatches nm 2 1))],
   [.localGet c, .call (.runtime (fieldOp nm)), .localGet p,
    .call (.declaration nm), .localSet r])

/-- The exact two ordered candidate rows emitted for a 2-argument `.tobject`
declaration `nm` at the `PairProgram` call site. -/
def pairCandidateRowsFor (nm : Name) :
    List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction) :=
  [pairCandidateRowFixed0 nm, pairCandidateRowFixed1 nm]

/-- Predicate selecting candidate rows whose `.closureMatches` guard targets
exactly `(fn, arity, fixed)`. -/
def matchesClosureRow (fn : Name) (arity fixed : Nat)
    (row : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction) : Bool :=
  match row.1 with
  | [_, .call (.runtime (.closureMatches target a f))] =>
      target == fn && a == arity && f == fixed
  | _ => false

/-- Copy of `PairProgram.project b` renamed to `nm`. -/
def renamedProjectDecl (nm : Name) (b : Bool) : LCNF.Decl .impure :=
  { PairProgram.project b with name := nm }

/-- Tests preceding the saturated project row in the ordinary expansion. -/
def entryFirstPrefix (extras : List (Name × Bool)) :
    List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction) :=
  pairCandidateRowsFor `main ++
    extras.flatMap (fun e => pairCandidateRowsFor e.1) ++ [pairCandidateRowFixed0 `project]

/-- Exact ordered prefix of candidate rows strictly preceding the saturated project matcher
after filtering declarations by the singleton project filter. -/
def projectFilteredPrefix :
    List (List Fir.Wasm.Instruction × List Fir.Wasm.Instruction) :=
  [pairCandidateRowFixed0 `project]

/-! ### Private ABI, compiler-row, and list helpers -/

private theorem kindsLeanCompatible_tobject_singleton :
    kindsLeanCompatible #[AbiKind.tobject] #[AbiKind.tobject] = true := by
  simp [kindsLeanCompatible, AbiKind.leanCompatible, AbiKind.isObjectLike]

private theorem compileClosureCandidateAt_pair_zero
    (target : LCNF.Decl .impure) :
    compileClosureCandidateAt r c .tobject [.localGet p] #[.tobject]
      target #[.tobject, .tobject] 0 = some (pairCandidateRowFixed0 target.name) := by
  simp [compileClosureCandidateAt, kindsLeanCompatible_tobject_singleton,
    compileFixedClosureFields, AbiKind.isObjectLike, partialOp, pairCandidateRowFixed0]

private theorem compileClosureCandidateAt_pair_one
    (target : LCNF.Decl .impure)
    (hResult : effectiveDeclarationResultKind? target = some .tobject) :
    compileClosureCandidateAt r c .tobject [.localGet p] #[.tobject]
      target #[.tobject, .tobject] 1 = some (pairCandidateRowFixed1 target.name) := by
  simp [compileClosureCandidateAt, kindsLeanCompatible_tobject_singleton,
    compileFixedClosureFields, compileFixedClosureField, closureProjectionKind,
    AbiKind.isObjectLike, AbiKind.leanCompatible, fieldOp, hResult, pairCandidateRowFixed1]

private theorem compileClosureCandidatesForTarget_two_tobject
    (prog : ImpureProgram) (target : LCNF.Decl .impure)
    (hParams : declarationParameterKinds? prog target = some #[.tobject, .tobject])
    (hResult : effectiveDeclarationResultKind? target = some .tobject) :
    compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject] target =
      pairCandidateRowsFor target.name := by
  unfold compileClosureCandidatesForTarget
  rw [hParams]
  simp [List.range_succ, compileClosureCandidateAt_pair_zero,
    compileClosureCandidateAt_pair_one target hResult, pairCandidateRowsFor]

private theorem entry_declarationParameterKinds?_of_findDecl?
    {prog : ImpureProgram} {first : Bool} (steps : List (Bool × Nat))
    (hFind : prog.findDecl? `project = some (PairProgram.project first)) :
    declarationParameterKinds? prog (PairProgram.entry steps) = some #[.tobject, .tobject] := by
  have hNotErased : ∀ q : LCNF.Param .impure,
      erasedOnlyParameter prog (PairProgram.entry steps) q = false :=
    erasedOnlyParameter_pap_rc_apply_return_of_tobject
      (program := prog)
      (entry := PairProgram.entry steps)
      (target := PairProgram.project first)
      (pap := capture)
      (decl := applyPair)
      (fixed := #[.fvar u])
      (args := #[.fvar p])
      (steps := steps)
      (id := if first then x else y)
      rfl rfl hFind rfl rfl
      (by simp [PairProgram.project, decl, param, ty])
  have hu : declarationParamKind? prog (PairProgram.entry steps) (param u ty) = some .tobject := by
    simp [declarationParamKind?, param, ty, abiKind?_tobject, hNotErased]
  have hp : declarationParamKind? prog (PairProgram.entry steps) (param p ty) = some .tobject := by
    simp [declarationParamKind?, param, ty, abiKind?_tobject, hNotErased]
  have hParams : (PairProgram.entry steps).params = #[param u ty, param p ty] := rfl
  unfold declarationParameterKinds?
  rw [hParams, Array.mapM_eq_mapM_toList]
  simp [hu, hp]

private theorem keepRow_project_pairCandidateRowFixed0_self :
    keepRow #[`project] (pairCandidateRowFixed0 `project) = true := by
  rw [pairCandidateRowFixed0, keepRow_matcher]
  exact Array.contains_iff_mem.mpr (by simp)

private theorem keepRow_project_pairCandidateRowFixed1_self :
    keepRow #[`project] (pairCandidateRowFixed1 `project) = true := by
  rw [pairCandidateRowFixed1, keepRow_matcher]
  exact Array.contains_iff_mem.mpr (by simp)

private theorem keepRow_project_pairCandidateRowFixed0 (nm : Name) (hNe : nm ≠ `project) :
    keepRow #[`project] (pairCandidateRowFixed0 nm) = false := by
  rw [pairCandidateRowFixed0, keepRow_matcher]
  have hNotMem : nm ∉ #[`project] := by
    intro hMem
    exact hNe (by simpa using hMem)
  exact Bool.eq_false_iff.mpr fun h => hNotMem (Array.contains_iff_mem.mp h)

private theorem keepRow_project_pairCandidateRowFixed1 (nm : Name) (hNe : nm ≠ `project) :
    keepRow #[`project] (pairCandidateRowFixed1 nm) = false := by
  rw [pairCandidateRowFixed1, keepRow_matcher]
  have hNotMem : nm ∉ #[`project] := by
    intro hMem
    exact hNe (by simpa using hMem)
  exact Bool.eq_false_iff.mpr fun h => hNotMem (Array.contains_iff_mem.mp h)

private theorem filter_keepRow_pairCandidateRowsFor_ne (nm : Name) (hNe : nm ≠ `project) :
    (pairCandidateRowsFor nm).filter (keepRow #[`project]) = [] := by
  simp [pairCandidateRowsFor,
    keepRow_project_pairCandidateRowFixed0 nm hNe,
    keepRow_project_pairCandidateRowFixed1 nm hNe]

private theorem filter_keepRow_extraRows
    (extras : List (Name × Bool)) (hNe : ∀ e ∈ extras, e.1 ≠ `project) :
    (extras.flatMap (fun e => pairCandidateRowsFor e.1)).filter (keepRow #[`project]) = [] := by
  induction extras with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.flatMap_cons, List.filter_append]
      rw [filter_keepRow_pairCandidateRowsFor_ne e.1 (hNe e List.mem_cons_self),
        ih (fun x hx => hNe x (List.mem_cons_of_mem e hx)), List.nil_append]

private theorem matchesClosureRow_project1_fixed0 (nm : Name) :
    matchesClosureRow `project 2 1 (pairCandidateRowFixed0 nm) = false := by
  simp [matchesClosureRow, pairCandidateRowFixed0]

private theorem matchesClosureRow_project1_fixed1_ne (nm : Name) (hNe : nm ≠ `project) :
    matchesClosureRow `project 2 1 (pairCandidateRowFixed1 nm) = false := by
  have hBeq : (nm == `project) = false := beq_false_of_ne hNe
  simp [matchesClosureRow, pairCandidateRowFixed1, hBeq]

private theorem matchesClosureRow_project1_self :
    matchesClosureRow `project 2 1 (pairCandidateRowFixed1 `project) = true := rfl

private theorem list_takeWhile_not_append_cons
    {α : Type _} (pred : α → Bool) (pref rest : List α) (hit : α)
    (hPref : ∀ a ∈ pref, pred a = false) (hHit : pred hit = true) :
    (pref ++ hit :: rest).takeWhile (fun a => !pred a) = pref := by
  induction pref with
  | nil =>
      simp [hHit]
  | cons a xs ih =>
      have ha : pred a = false := hPref a List.mem_cons_self
      simp only [List.cons_append, List.takeWhile_cons, ha, Bool.not_false, ↓reduceIte]
      rw [ih (fun x hx => hPref x (List.mem_cons_of_mem a hx))]

private theorem list_findIdx_append_cons
    {α : Type _} (pred : α → Bool) (pref rest : List α) (hit : α)
    (hPref : ∀ a ∈ pref, pred a = false) (hHit : pred hit = true) :
    (pref ++ hit :: rest).findIdx pred = pref.length := by
  induction pref with
  | nil =>
      simp [List.findIdx_cons, hHit]
  | cons a xs ih =>
      have ha : pred a = false := hPref a List.mem_cons_self
      simp only [List.cons_append, List.findIdx_cons, ha, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      rw [ih (fun x hx => hPref x (List.mem_cons_of_mem a hx))]

/-- For any ambient program, every renamed selector `{ PairProgram.project b with name := nm }`
emits the exact 2-row list `pairCandidateRowsFor nm`. -/
theorem compileClosureCandidatesForTarget_renamedProject
    (prog : ImpureProgram) (nm : Name) (b : Bool) :
    compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject]
        (renamedProjectDecl nm b) =
      pairCandidateRowsFor nm := by
  have hParamsAll : ∀ q ∈ (renamedProjectDecl nm b).params, abiKind? q.type = .ok (some .tobject) := by
    intro q hq
    simp [renamedProjectDecl, PairProgram.project, decl] at hq
    rcases hq with rfl | rfl <;> exact abiKind?_tobject
  have hParams : declarationParameterKinds? prog (renamedProjectDecl nm b) =
      some #[.tobject, .tobject] :=
    direct_projection_parameters (program := prog) (d := renamedProjectDecl nm b)
      (id := if b then x else y) rfl hParamsAll
  have hResult : effectiveDeclarationResultKind? (renamedProjectDecl nm b) = some .tobject :=
    direct_projection_effective_result (d := renamedProjectDecl nm b)
      (id := if b then x else y) rfl abiKind?_tobject hParamsAll
  exact compileClosureCandidatesForTarget_two_tobject prog (renamedProjectDecl nm b) hParams hResult

/-- For any ambient program, `PairProgram.project first` emits the exact 2-row
list `[pairCandidateRowFixed0 `project, pairCandidateRowFixed1 `project]`. -/
theorem compileClosureCandidatesForTarget_project
    (prog : ImpureProgram) (first : Bool) :
    compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject]
        (PairProgram.project first) =
      pairCandidateRowsFor `project :=
  compileClosureCandidatesForTarget_renamedProject prog `project first

/-- In any program where `` `project `` resolves to `PairProgram.project first`,
`PairProgram.entry steps` emits the exact 2-row list `pairCandidateRowsFor `main`. -/
theorem compileClosureCandidatesForTarget_entry
    (prog : ImpureProgram) (first : Bool) (steps : List (Bool × Nat))
    (hFind : prog.findDecl? `project = some (PairProgram.project first)) :
    compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject]
        (PairProgram.entry steps) =
      pairCandidateRowsFor `main :=
  compileClosureCandidatesForTarget_two_tobject prog (PairProgram.entry steps)
    (entry_declarationParameterKinds?_of_findDecl? steps hFind)
    (entry_effective_result steps)

/-! ### Exact prefix emitted by `extras` renamed selectors -/

/-- Any list `extras` of renamed `project` selectors (distinct or duplicate)
emits exactly `extras.flatMap (fun e => pairCandidateRowsFor e.1)`, of length
`2 * extras.length`. -/
theorem extraRenamedProjects_candidateRows
    (prog : ImpureProgram) (extras : List (Name × Bool)) :
    (extras.map (fun e => renamedProjectDecl e.1 e.2)).flatMap
        (compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject]) =
      extras.flatMap (fun e => pairCandidateRowsFor e.1) ∧
    (extras.flatMap (fun e => pairCandidateRowsFor e.1)).length = 2 * extras.length := by
  constructor
  · induction extras with
    | nil => rfl
    | cons e rest ih =>
        simp only [List.map_cons, List.flatMap_cons,
          compileClosureCandidatesForTarget_renamedProject, ih]
  · induction extras with
    | nil => rfl
    | cons e rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        have hTwo : (pairCandidateRowsFor e.1).length = 2 := rfl
        omega

/-- Every row emitted by `extras` (with names `≠ `project`) has a
`.closureMatches nm 2 fixed` guard with `nm ≠ `project` and `fixed ∈ {0, 1}`,
is rejected by `keepRow #[`project]`, and does not match the saturated project matcher. -/
theorem extraRenamedProjects_row_properties
    (extras : List (Name × Bool)) (hNe : ∀ e ∈ extras, e.1 ≠ `project)
    {row : List Fir.Wasm.Instruction × List Fir.Wasm.Instruction}
    (hMem : row ∈ extras.flatMap (fun e => pairCandidateRowsFor e.1)) :
    (∃ nm fixed, nm ≠ `project ∧ (fixed = 0 ∨ fixed = 1) ∧
      row.1 = [.localGet c, .call (.runtime (.closureMatches nm 2 fixed))]) ∧
    keepRow #[`project] row = false ∧
    matchesClosureRow `project 2 1 row = false := by
  obtain ⟨e, he, hRow⟩ := List.mem_flatMap.mp hMem
  have hNameNe : e.1 ≠ `project := hNe e he
  simp only [pairCandidateRowsFor, List.mem_cons, List.not_mem_nil, or_false] at hRow
  rcases hRow with rfl | rfl
  · exact ⟨⟨e.1, 0, hNameNe, Or.inl rfl, rfl⟩,
      keepRow_project_pairCandidateRowFixed0 e.1 hNameNe,
      matchesClosureRow_project1_fixed0 e.1⟩
  · exact ⟨⟨e.1, 1, hNameNe, Or.inr rfl, rfl⟩,
      keepRow_project_pairCandidateRowFixed1 e.1 hNameNe,
      matchesClosureRow_project1_fixed1_ne e.1 hNameNe⟩

/-- Exact ordered candidate-row decomposition for
`resumeFilteredProgram first steps extras` (`extras` and `entry` both
before `project`): strictly `2 * (extras.length + 1) + 1` non-matching row
tests precede the saturated project matcher. -/
theorem resumeFilteredProgram_unfiltered_prefix
    (extras : List (Name × Bool)) (first : Bool) (steps : List (Bool × Nat))
    (hNe : ∀ e ∈ extras, e.1 ≠ `project) :
    let prog := resumeFilteredProgram first steps extras
    let rows := prog.decls.toList.flatMap
      (compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject])
    rows = entryFirstPrefix extras ++ [pairCandidateRowFixed1 `project] ∧
    (entryFirstPrefix extras).length = 2 * (extras.length + 1) + 1 ∧
    (∀ row ∈ entryFirstPrefix extras, matchesClosureRow `project 2 1 row = false) ∧
    rows.takeWhile (fun row => !matchesClosureRow `project 2 1 row) =
      entryFirstPrefix extras ∧
    rows.findIdx (matchesClosureRow `project 2 1) = 2 * (extras.length + 1) + 1 := by
  dsimp only
  set prog := resumeFilteredProgram first steps extras
  have hDecls : prog.decls.toList =
      PairProgram.entry steps :: (extras.map (fun e => renamedProjectDecl e.1 e.2) ++
        [PairProgram.project first]) := by
    simp [prog, resumeFilteredProgram, renamedProjectDecl]
  obtain ⟨hExtraRows, hExtraLen⟩ := extraRenamedProjects_candidateRows prog extras
  have hEntry :
      compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject]
          (PairProgram.entry steps) =
        pairCandidateRowsFor `main :=
    compileClosureCandidatesForTarget_entry prog first steps
      (findDecl?_project_resumeFilteredProgram first steps extras (by
        simp only [List.mem_map]
        rintro ⟨e, mem, he⟩
        exact hNe e mem he))
  have hRows :
      prog.decls.toList.flatMap
          (compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject]) =
        entryFirstPrefix extras ++ [pairCandidateRowFixed1 `project] := by
    rw [hDecls]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hExtraRows, hEntry, compileClosureCandidatesForTarget_project, pairCandidateRowsFor,
      entryFirstPrefix, List.append_assoc, List.singleton_append]
  have hPrefLen :
      (entryFirstPrefix extras).length = 2 * (extras.length + 1) + 1 := by
    simp only [entryFirstPrefix, List.length_append, hExtraLen,
      List.length_singleton]
    have hMain : (pairCandidateRowsFor `main).length = 2 := rfl
    omega
  have hPrefFalse : ∀ row ∈ entryFirstPrefix extras,
      matchesClosureRow `project 2 1 row = false := by
    intro row hMem
    rcases List.mem_append.mp hMem with hBefore | hZero
    · rcases List.mem_append.mp hBefore with hMain | hExtra
      · simp only [pairCandidateRowsFor, List.mem_cons, List.not_mem_nil, or_false] at hMain
        rcases hMain with rfl | rfl
        · exact matchesClosureRow_project1_fixed0 `main
        · exact matchesClosureRow_project1_fixed1_ne `main (by decide)
      · exact (extraRenamedProjects_row_properties extras hNe hExtra).2.2
    · rw [List.mem_singleton.mp hZero]
      exact matchesClosureRow_project1_fixed0 `project
  refine ⟨hRows, hPrefLen, hPrefFalse, ?_, ?_⟩
  · rw [hRows]
    exact list_takeWhile_not_append_cons (matchesClosureRow `project 2 1) _ [] _
      hPrefFalse matchesClosureRow_project1_self
  · rw [hRows, list_findIdx_append_cons (matchesClosureRow `project 2 1) _ [] _
      hPrefFalse matchesClosureRow_project1_self, hPrefLen]

/-- Filtering `resumeFilteredProgram first steps extras` by the singleton project filter
leaves `[pairCandidateRowFixed0 `project]` before `pairCandidateRowFixed1 `project`
(`1` preceding test instead of `2 * (extras.length + 1) + 1`), saving exactly
`2 * (extras.length + 1)` row tests. -/
theorem resumeFilteredProgram_filtered_savings
    (extras : List (Name × Bool)) (first : Bool) (steps : List (Bool × Nat))
    (hNe : ∀ e ∈ extras, e.1 ≠ `project) :
    let prog := resumeFilteredProgram first steps extras
    let unfilteredRows := prog.decls.toList.flatMap
      (compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject])
    let filteredRows := (prog.decls.filter (fun d => #[`project].contains d.name)).toList.flatMap
      (compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject])
    filteredRows = projectFilteredPrefix ++ [pairCandidateRowFixed1 `project] ∧
    filteredRows.takeWhile (fun row => !matchesClosureRow `project 2 1 row) =
      projectFilteredPrefix ∧
    filteredRows.findIdx (matchesClosureRow `project 2 1) = 1 ∧
    unfilteredRows.findIdx (matchesClosureRow `project 2 1) -
      filteredRows.findIdx (matchesClosureRow `project 2 1) = 2 * (extras.length + 1) := by
  dsimp only
  set prog := resumeFilteredProgram first steps extras
  obtain ⟨hUnfRows, _, _, _, hUnfIdx⟩ :=
    resumeFilteredProgram_unfiltered_prefix extras first steps hNe
  have hFiltRows :
      (prog.decls.filter (fun d => #[`project].contains d.name)).toList.flatMap
          (compileClosureCandidatesForTarget prog r c .tobject [.localGet p] #[.tobject]) =
        projectFilteredPrefix ++ [pairCandidateRowFixed1 `project] := by
    rw [closureCandidateRows_filtered_eq_filter_keepRow, hUnfRows]
    simp only [entryFirstPrefix, List.append_assoc, List.singleton_append,
      List.filter_append, filter_keepRow_extraRows extras hNe,
      filter_keepRow_pairCandidateRowsFor_ne `main (by decide), List.nil_append,
      List.filter_cons, List.filter_nil, keepRow_project_pairCandidateRowFixed0_self,
      keepRow_project_pairCandidateRowFixed1_self, ↓reduceIte,
      projectFilteredPrefix]
  have hFiltPrefFalse : ∀ row ∈ projectFilteredPrefix,
      matchesClosureRow `project 2 1 row = false := by
    intro row hMem
    rw [List.mem_singleton.mp hMem]
    exact matchesClosureRow_project1_fixed0 `project
  have hFiltTake :
      (projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]).takeWhile
          (fun row => !matchesClosureRow `project 2 1 row) =
        projectFilteredPrefix :=
    list_takeWhile_not_append_cons (matchesClosureRow `project 2 1) _ [] _
      hFiltPrefFalse matchesClosureRow_project1_self
  have hFiltIdx :
      (projectFilteredPrefix ++ [pairCandidateRowFixed1 `project]).findIdx
          (matchesClosureRow `project 2 1) = 1 :=
    list_findIdx_append_cons (matchesClosureRow `project 2 1) _ [] _
      hFiltPrefFalse matchesClosureRow_project1_self
  refine ⟨hFiltRows, ?_, ?_, ?_⟩
  · rw [hFiltRows]; exact hFiltTake
  · rw [hFiltRows]; exact hFiltIdx
  · rw [hUnfIdx, hFiltRows, hFiltIdx]
    omega

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
