import FirBlueprint.Targets.PapTargets
import Fir.Wasm.Lower

/-! Order-preserving inclusion and exact membership facts for filtered
closure-dispatch candidate chains.

These results relate the declaration slices produced by filtering `p.decls`
with two name arrays `small ⊆ large` (or comparing a filtered slice against the
unfiltered declaration list) and lift `List.Sublist` and owner-directed
membership equivalences to the flattened candidate rows emitted by
`compileClosureCandidatesForTarget`. -/

open Lean Lean.Compiler Fir.Wasm Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem list_filter_sublist_of_imp {α : Type _} {p q : α → Bool}
    (hImp : ∀ a, p a = true → q a = true) :
    ∀ xs : List α, (xs.filter p).Sublist (xs.filter q)
  | [] => .slnil
  | a :: xs => by
      have ih := list_filter_sublist_of_imp hImp xs
      cases hp : p a with
      | false =>
          cases hq : q a with
          | false => simpa [List.filter, hp, hq] using ih
          | true => simpa [List.filter, hp, hq] using List.Sublist.cons a ih
      | true =>
          have hq : q a = true := hImp a hp
          simpa [List.filter, hp, hq] using List.Sublist.cons_cons a ih

private theorem list_flatMap_sublist {α β : Type _} (f : α → List β)
    {xs ys : List α} (hSub : xs.Sublist ys) :
    (xs.flatMap f).Sublist (ys.flatMap f) := by
  induction hSub with
  | slnil => exact .slnil
  | cons a _ ih =>
      simp only [List.flatMap_cons]
      exact ih.trans (List.sublist_append_right (f a) _)
  | cons_cons a _ ih =>
      simp only [List.flatMap_cons]
      exact List.Sublist.append (List.Sublist.refl (f a)) ih

private theorem matcher_of_compileClosureCandidateAt_eq_some
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure} {paramKinds : Array AbiKind}
    {fixed : Nat} {row : List Instruction × List Instruction}
    (hAt : compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
      target paramKinds fixed = some row) :
    fixed < paramKinds.size ∧
      fixed + argumentKinds.size ≤ paramKinds.size ∧
      row.1 = [.localGet closureId,
        .call (.runtime (.closureMatches target.name paramKinds.size fixed))] := by
  unfold compileClosureCandidateAt at hAt
  by_cases hBounds : fixed ≥ paramKinds.size || fixed + argumentKinds.size > paramKinds.size
  · simp only [hBounds, ↓reduceIte] at hAt
    contradiction
  · simp only [hBounds] at hAt
    have hLt : fixed < paramKinds.size := by
      have hNotGe : ¬ fixed ≥ paramKinds.size := by
        intro hGe
        apply hBounds
        simp [hGe]
      omega
    have hLe : fixed + argumentKinds.size ≤ paramKinds.size := by
      have hNotGt : ¬ fixed + argumentKinds.size > paramKinds.size := by
        intro hGt
        apply hBounds
        simp [hGt]
      omega
    refine ⟨hLt, hLe, ?_⟩
    by_cases hCompat :
        (!kindsLeanCompatible argumentKinds (paramKinds.extract fixed (fixed + argumentKinds.size))) = true
    · simp only [hCompat, ↓reduceIte] at hAt
      contradiction
    · simp only [hCompat] at hAt
      by_cases hPartial : fixed + argumentKinds.size < paramKinds.size
      · simp only [hPartial, ↓reduceIte] at hAt
        by_cases hObj : (!resultKind.isObjectLike) = true
        · simp only [hObj, ↓reduceIte] at hAt
          contradiction
        · simp only [hObj] at hAt
          have hEq := Option.some.inj hAt
          rw [← hEq]
      · simp only [hPartial, ↓reduceIte] at hAt
        cases hRes : effectiveDeclarationResultKind? target with
        | none =>
            simp only [hRes, Bind.bind, Option.bind] at hAt
            contradiction
        | some targetResult =>
            simp only [hRes, Bind.bind, Option.bind] at hAt
            by_cases hResCompat : (!targetResult.leanCompatible resultKind) = true
            · simp only [hResCompat, ↓reduceIte] at hAt
              contradiction
            · simp only [hResCompat] at hAt
              have hEq := Option.some.inj hAt
              rw [← hEq]

/-- Filtering declarations by a smaller array of names yields an ordered sublist
of filtering by any superset name array. -/
theorem filteredDecls_sublist_of_subset
    (p : ImpureProgram) {small large : Array Name}
    (hSub : ∀ n ∈ small, n ∈ large) :
    (p.decls.filter fun d => small.contains d.name).toList.Sublist
      (p.decls.filter fun d => large.contains d.name).toList := by
  rw [Array.toList_filter, Array.toList_filter]
  apply list_filter_sublist_of_imp
  intro d hSmall
  exact Array.contains_iff_mem.mpr (hSub d.name (Array.contains_iff_mem.mp hSmall))

/-- Filtering declarations by any name array yields an ordered sublist of the
unfiltered declaration list. -/
theorem filteredDecls_sublist_all
    (p : ImpureProgram) (names : Array Name) :
    (p.decls.filter fun d => names.contains d.name).toList.Sublist
      p.decls.toList := by
  rw [Array.toList_filter]
  exact List.filter_sublist

/-- For optional closure-target filters matching `lowerWithClosureTargetFilter`,
a more restrictive filter yields an ordered sublist of declarations. -/
theorem filteredDecls_option_sublist
    (p : ImpureProgram) {small? large? : Option (Array Name)}
    (hSub : ∀ large, large? = some large →
      ∃ small, small? = some small ∧ ∀ n ∈ small, n ∈ large) :
    ((small?.map fun names => p.decls.filter fun d => names.contains d.name).getD p.decls).toList.Sublist
      ((large?.map fun names => p.decls.filter fun d => names.contains d.name).getD p.decls).toList := by
  cases large? with
  | none =>
      cases small? with
      | none => exact List.Sublist.refl _
      | some small => exact filteredDecls_sublist_all p small
  | some large =>
      obtain ⟨small, hSmallEq, hSubset⟩ := hSub large rfl
      subst hSmallEq
      exact filteredDecls_sublist_of_subset p hSubset

/-- Membership in the filtered declaration list is exact. -/
theorem mem_filteredDecls_iff
    (p : ImpureProgram) (names : Array Name) (d : LCNF.Decl .impure) :
    d ∈ (p.decls.filter fun d => names.contains d.name).toList ↔
      d ∈ p.decls ∧ d.name ∈ names := by
  rw [Array.toList_filter, List.mem_filter, Array.mem_def, Array.contains_iff_mem]

/-- Lifting declaration-list inclusion to the flattened matcher/body candidate
rows produced by `compileClosureCandidatesForTarget`. -/
theorem closureCandidateRows_sublist_of_decls_sublist
    (program : ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    {declsSmall declsLarge : List (LCNF.Decl .impure)}
    (hSub : declsSmall.Sublist declsLarge) :
    (declsSmall.flatMap
      (compileClosureCandidatesForTarget program declId closureId resultKind
        argumentCode argumentKinds)).Sublist
      (declsLarge.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds)) :=
  list_flatMap_sublist
    (compileClosureCandidatesForTarget program declId closureId resultKind
      argumentCode argumentKinds)
    hSub

/-- Candidate rows for a smaller name array form an ordered sublist of the
candidate rows for any superset name array. -/
theorem closureCandidateRows_sublist_of_name_subset
    (program : ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    {small large : Array Name}
    (hSub : ∀ n ∈ small, n ∈ large) :
    ((program.decls.filter fun d => small.contains d.name).toList.flatMap
      (compileClosureCandidatesForTarget program declId closureId resultKind
        argumentCode argumentKinds)).Sublist
      ((program.decls.filter fun d => large.contains d.name).toList.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds)) :=
  closureCandidateRows_sublist_of_decls_sublist program declId closureId resultKind
    argumentCode argumentKinds (filteredDecls_sublist_of_subset program hSub)

/-- Candidate rows for any filtered name array form an ordered sublist of the
unfiltered candidate rows for `program.decls`. -/
theorem closureCandidateRows_sublist_all
    (program : ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (names : Array Name) :
    ((program.decls.filter fun d => names.contains d.name).toList.flatMap
      (compileClosureCandidatesForTarget program declId closureId resultKind
        argumentCode argumentKinds)).Sublist
      (program.decls.toList.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds)) :=
  closureCandidateRows_sublist_of_decls_sublist program declId closureId resultKind
    argumentCode argumentKinds (filteredDecls_sublist_all program names)

/-- Candidate rows for a more restrictive optional closure-target filter form
an ordered sublist of the rows for a less restrictive (or unfiltered) one. -/
theorem closureCandidateRows_option_sublist
    (program : ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    {small? large? : Option (Array Name)}
    (hSub : ∀ large, large? = some large →
      ∃ small, small? = some small ∧ ∀ n ∈ small, n ∈ large) :
    (((small?.map fun names => program.decls.filter fun d => names.contains d.name).getD
        program.decls).toList.flatMap
      (compileClosureCandidatesForTarget program declId closureId resultKind
        argumentCode argumentKinds)).Sublist
      (((large?.map fun names => program.decls.filter fun d => names.contains d.name).getD
          program.decls).toList.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds)) :=
  closureCandidateRows_sublist_of_decls_sublist program declId closureId resultKind
    argumentCode argumentKinds (filteredDecls_option_sublist program hSub)

/-- `compileClosureDispatch` folds `compileClosureCandidateChain` over the
flattened `compileClosureCandidatesForTarget` rows of the selected targets. -/
theorem compileClosureDispatch_eq_chain
    (context : Context) (declId closureId : FVarId)
    (resultKind : AbiKind) (argumentCode : List Instruction)
    (argumentKinds : Array AbiKind) :
    compileClosureDispatch context declId closureId resultKind argumentCode argumentKinds =
      compileClosureCandidateChain
        ((context.closureCandidates?.getD context.program.decls).toList.flatMap
          (compileClosureCandidatesForTarget context.program declId closureId resultKind
            argumentCode argumentKinds)) ++ [.localGet declId] := by
  cases hCand : context.closureCandidates? <;>
    simp [compileClosureDispatch, hCand]

/-- Exact characterization of the candidate rows emitted for one target
declaration. -/
theorem mem_compileClosureCandidatesForTarget_iff
    (program : ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (target : LCNF.Decl .impure)
    (row : List Instruction × List Instruction) :
    row ∈ compileClosureCandidatesForTarget program declId closureId resultKind
        argumentCode argumentKinds target ↔
      ∃ paramKinds fixed,
        declarationParameterKinds? program target = some paramKinds ∧
        argumentKinds.isEmpty = false ∧
        fixed < paramKinds.size ∧
        fixed + argumentKinds.size ≤ paramKinds.size ∧
        compileClosureCandidateAt declId closureId resultKind argumentCode argumentKinds
          target paramKinds fixed = some row := by
  unfold compileClosureCandidatesForTarget
  cases hParams : declarationParameterKinds? program target with
  | none =>
      simp
  | some paramKinds =>
      cases hBad : (argumentKinds.isEmpty || argumentKinds.size > paramKinds.size) with
      | true =>
          simp only [hBad, ↓reduceIte, List.not_mem_nil, false_iff]
          rintro ⟨paramKinds', fixed, hParams', hNonempty, _, hLe, _⟩
          have hEq := Option.some.inj hParams'
          subst hEq
          have hNotGt : ¬ argumentKinds.size > paramKinds.size := by omega
          simp [hNonempty, hNotGt] at hBad
      | false =>
          simp only [hBad, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap, List.mem_range]
          have hNonempty : argumentKinds.isEmpty = false := by
            cases hEmpty : argumentKinds.isEmpty with
            | false => rfl
            | true => simp [hEmpty] at hBad
          have hNotGt : ¬ argumentKinds.size > paramKinds.size := by
            intro hGt
            simp [hGt] at hBad
          constructor
          · rintro ⟨fixed, _, hAt⟩
            obtain ⟨hLt, hLe, _⟩ := matcher_of_compileClosureCandidateAt_eq_some hAt
            exact ⟨paramKinds, fixed, rfl, hNonempty, hLt, hLe, hAt⟩
          · rintro ⟨paramKinds', fixed, hParams', _, _, hLe, hAt⟩
            have hEq := Option.some.inj hParams'
            subst hEq
            exact ⟨fixed, by omega, hAt⟩

/-- Every candidate row generated for `target` has a `.closureMatches` guard
naming `target.name`, its parameter count, and the fixed-capture count. -/
theorem closureCandidateRow_matcher_of_mem_target
    {program : ImpureProgram}
    {declId closureId : FVarId} {resultKind : AbiKind}
    {argumentCode : List Instruction} {argumentKinds : Array AbiKind}
    {target : LCNF.Decl .impure}
    {row : List Instruction × List Instruction}
    (hMem : row ∈ compileClosureCandidatesForTarget program declId closureId resultKind
      argumentCode argumentKinds target) :
    ∃ paramKinds fixed,
      declarationParameterKinds? program target = some paramKinds ∧
      fixed < paramKinds.size ∧
      fixed + argumentKinds.size ≤ paramKinds.size ∧
      row.1 = [.localGet closureId,
        .call (.runtime (.closureMatches target.name paramKinds.size fixed))] := by
  obtain ⟨paramKinds, fixed, hParams, _, _, _, hAt⟩ :=
    (mem_compileClosureCandidatesForTarget_iff program declId closureId resultKind
      argumentCode argumentKinds target row).mp hMem
  obtain ⟨hLt, hLe, hMatcher⟩ := matcher_of_compileClosureCandidateAt_eq_some hAt
  exact ⟨paramKinds, fixed, hParams, hLt, hLe, hMatcher⟩

/-- Exact membership of a candidate row in the filtered dispatch row list. -/
theorem mem_closureCandidateRows_filtered_iff
    (program : ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (names : Array Name)
    (row : List Instruction × List Instruction) :
    row ∈ (program.decls.filter fun d => names.contains d.name).toList.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds) ↔
      ∃ target ∈ program.decls,
        target.name ∈ names ∧
        row ∈ compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds target := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨target, hTargetMem, hRowMem⟩
    obtain ⟨hDeclMem, hNameMem⟩ := (mem_filteredDecls_iff program names target).mp hTargetMem
    exact ⟨target, hDeclMem, hNameMem, hRowMem⟩
  · rintro ⟨target, hDeclMem, hNameMem, hRowMem⟩
    exact ⟨target, (mem_filteredDecls_iff program names target).mpr ⟨hDeclMem, hNameMem⟩, hRowMem⟩

/-- For any candidate row whose guard matches owner `fn`, membership in the
filtered row list holds if and only if `fn ∈ names` and the row belongs to the
unfiltered row list. -/
theorem mem_closureCandidateRows_filtered_iff_all_of_matcher
    (program : ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    (names : Array Name)
    {row : List Instruction × List Instruction}
    {fn : Name} {arity fixed : Nat}
    (hMatcher : row.1 = [.localGet closureId,
      .call (.runtime (.closureMatches fn arity fixed))]) :
    row ∈ (program.decls.filter fun d => names.contains d.name).toList.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds) ↔
      fn ∈ names ∧
      row ∈ program.decls.toList.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds) := by
  rw [mem_closureCandidateRows_filtered_iff, List.mem_flatMap]
  constructor
  · rintro ⟨target, hDeclMem, hNameMem, hRowMem⟩
    obtain ⟨_, _, _, _, _, hTargetMatcher⟩ :=
      closureCandidateRow_matcher_of_mem_target hRowMem
    have hMatcherEq :
        ([Instruction.localGet closureId,
            .call (.runtime (.closureMatches target.name _ _))] : List Instruction) =
          [.localGet closureId, .call (.runtime (.closureMatches fn arity fixed))] :=
      hTargetMatcher.symm.trans hMatcher
    have hNameEq : target.name = fn := by
      injection hMatcherEq with _ hTail
      injection hTail with hCall _
      injection hCall with hTarget
      injection hTarget with hOp
      injection hOp
    subst hNameEq
    exact ⟨hNameMem, target, Array.mem_def.mp hDeclMem, hRowMem⟩
  · rintro ⟨hOwner, target, hDeclMem, hRowMem⟩
    obtain ⟨_, _, _, _, _, hTargetMatcher⟩ :=
      closureCandidateRow_matcher_of_mem_target hRowMem
    have hMatcherEq :
        ([Instruction.localGet closureId,
            .call (.runtime (.closureMatches target.name _ _))] : List Instruction) =
          [.localGet closureId, .call (.runtime (.closureMatches fn arity fixed))] :=
      hTargetMatcher.symm.trans hMatcher
    have hNameEq : target.name = fn := by
      injection hMatcherEq with _ hTail
      injection hTail with hCall _
      injection hCall with hTarget
      injection hTarget with hOp
      injection hOp
    exact ⟨target, Array.mem_def.mpr hDeclMem, hNameEq ▸ hOwner, hRowMem⟩

/-- When `small ⊆ large` and a candidate row's guard names an owner `fn ∈ small`,
the row appears in the `small`-filtered candidate list if and only if it appears
in the `large`-filtered candidate list. -/
theorem mem_closureCandidateRows_subset_iff_of_matcher
    (program : ImpureProgram)
    (declId closureId : FVarId) (resultKind : AbiKind)
    (argumentCode : List Instruction) (argumentKinds : Array AbiKind)
    {small large : Array Name}
    (hSub : ∀ n ∈ small, n ∈ large)
    {row : List Instruction × List Instruction}
    {fn : Name} {arity fixed : Nat}
    (hMatcher : row.1 = [.localGet closureId,
      .call (.runtime (.closureMatches fn arity fixed))])
    (hOwner : fn ∈ small) :
    row ∈ (program.decls.filter fun d => small.contains d.name).toList.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds) ↔
      row ∈ (program.decls.filter fun d => large.contains d.name).toList.flatMap
        (compileClosureCandidatesForTarget program declId closureId resultKind
          argumentCode argumentKinds) := by
  rw [mem_closureCandidateRows_filtered_iff_all_of_matcher program declId closureId resultKind
        argumentCode argumentKinds small hMatcher,
      mem_closureCandidateRows_filtered_iff_all_of_matcher program declId closureId resultKind
        argumentCode argumentKinds large hMatcher]
  have hOwnerLarge : fn ∈ large := hSub fn hOwner
  simp [hOwner, hOwnerLarge]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
