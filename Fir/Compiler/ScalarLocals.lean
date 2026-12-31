module

public import Fir.Compiler.Coverage

/-!
# Scalar compiler local lookup bridge

This file connects the source local table used by scalar lowering with the
parameter and effective-row tables emitted by Wasm lowering.
-/

@[expose] public section

namespace Fir.Compiler.Coverage

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler.Contract Fir.Wasm

private theorem localNamesNodup_to_pairwise
    (locals : Fir.Wasm.LocalKinds)
    (unique : (locals.map fun row => row.fst.name).Nodup) :
    (locals.map Prod.fst).Pairwise fun left right => left.name ≠ right.name := by
  induction locals with
  | nil => simp
  | cons row rest ih =>
      simp only [List.map_cons, List.nodup_cons] at unique
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih unique.2⟩
      intro id member same
      obtain ⟨tailRow, tailMember, tailEq⟩ := List.mem_map.mp member
      apply unique.1
      exact List.mem_map.mpr ⟨tailRow, tailMember, by
        calc
          tailRow.fst.name = id.name := congrArg FVarId.name tailEq
          _ = row.fst.name := same.symm⟩

private theorem fvarNamesNodup_of_pairwise
    (ids : List FVarId)
    (unique : Fir.LeanIR.ImpureHygiene.BinderNamesUnique ids) :
    (ids.map FVarId.name).Nodup := by
  induction ids with
  | nil => simp
  | cons id rest ih =>
      simp only [Fir.LeanIR.ImpureHygiene.BinderNamesUnique,
        List.pairwise_cons] at unique
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih unique.2⟩
      intro member
      obtain ⟨other, otherMember, nameEq⟩ := List.mem_map.mp member
      exact unique.1 other otherMember nameEq.symm

private theorem findLocalKind?_append_localRows
    (left right : Fir.Wasm.LocalKinds) (query : FVarId) :
    Fir.Wasm.findLocalKind? (left ++ right) query =
      match Fir.Wasm.findLocalKind? left query with
      | some kind => some kind
      | none => Fir.Wasm.findLocalKind? right query := by
  induction left with
  | nil => rfl
  | cons row rest ih =>
      obtain ⟨id, kind⟩ := row
      by_cases same : id.name = query.name
      · simp [Fir.Wasm.findLocalKind?, same]
      · simp [Fir.Wasm.findLocalKind?, same, ih]

private theorem findLocalKind?_none_of_localNames_differ
    (locals : Fir.Wasm.LocalKinds) (query : FVarId)
    (different : ∀ row ∈ locals, row.fst.name ≠ query.name) :
    Fir.Wasm.findLocalKind? locals query = none := by
  induction locals with
  | nil => rfl
  | cons row rest ih =>
      obtain ⟨id, kind⟩ := row
      have headDifferent := different (id, kind) (by simp)
      have tailDifferent : ∀ item ∈ rest, item.fst.name ≠ query.name := by
        intro item member
        exact different item (by simp [member])
      simp [Fir.Wasm.findLocalKind?, headDifferent, ih tailDifferent]

private theorem findLocalKind?_reverse_localRows
    (locals : Fir.Wasm.LocalKinds) (query : FVarId)
    (unique : (locals.map fun row => row.fst.name).Nodup) :
    Fir.Wasm.findLocalKind? locals.reverse query =
      Fir.Wasm.findLocalKind? locals query := by
  induction locals with
  | nil => rfl
  | cons row rest ih =>
      obtain ⟨id, kind⟩ := row
      simp only [List.map_cons, List.nodup_cons] at unique
      by_cases headMatches : id.name = query.name
      · rw [List.reverse_cons, findLocalKind?_append_localRows]
        have restAvoids : ∀ item ∈ rest, item.fst.name ≠ query.name := by
          intro item member same
          apply unique.1
          exact List.mem_map.mpr ⟨item, member, same.trans headMatches.symm⟩
        have reverseAvoids : ∀ item ∈ rest.reverse, item.fst.name ≠ query.name := by
          intro item member same
          have original : item ∈ rest := by simpa using member
          exact restAvoids item original same
        have reverseNone := findLocalKind?_none_of_localNames_differ
          rest.reverse query reverseAvoids
        simp [Fir.Wasm.findLocalKind?, headMatches, reverseNone]
      · rw [List.reverse_cons, findLocalKind?_append_localRows]
        have restUnique : (rest.map fun item => item.fst.name).Nodup := unique.2
        rw [ih restUnique]
        cases found : Fir.Wasm.findLocalKind? rest query <;>
          simp [Fir.Wasm.findLocalKind?, headMatches, found]

private theorem insertLocal_names_nodup_localRows
    (locals : Fir.Wasm.LocalKinds) (id : FVarId) (kind : AbiKind)
    (unique : (locals.map fun row => row.fst.name).Nodup) :
    ((Fir.Wasm.insertLocal locals id kind).map fun row => row.fst.name).Nodup := by
  simp only [Fir.Wasm.insertLocal, List.map_cons, List.nodup_cons]
  constructor
  · intro member
    obtain ⟨row, rowMember, nameEq⟩ := List.mem_map.mp member
    have filtered := List.mem_filter.mp rowMember
    simp [nameEq] at filtered
  · exact (List.filter_sublist.map
      (fun row : FVarId × AbiKind => row.fst.name)).nodup unique

private def scalarSupportedParamStep (program : ImpureProgram)
    (decl : LCNF.Decl .impure) (locals : Fir.Wasm.LocalKinds)
    (param : LCNF.Param .impure) : Option Fir.Wasm.LocalKinds := do
  if !abiTypeKnown param.type then none
  let kind ← declarationParamKind? program decl param
  return Fir.Wasm.insertLocal locals param.fvarId kind

private theorem insertLocal_name_mem_localRows
    (locals : Fir.Wasm.LocalKinds) (id : FVarId) (kind : AbiKind)
    (row : FVarId × AbiKind)
    (member : row ∈ Fir.Wasm.insertLocal locals id kind) :
    row.fst.name = id.name ∨ row.fst.name ∈ locals.map fun item => item.fst.name := by
  simp only [Fir.Wasm.insertLocal, List.mem_cons, List.mem_filter] at member
  rcases member with same | ⟨oldMember, _⟩
  · exact Or.inl (congrArg (fun pair : FVarId × AbiKind => pair.fst.name) same)
  · exact Or.inr (List.mem_map.mpr ⟨row, oldMember, rfl⟩)

private theorem insertLocal_names_mem_localRows
    (locals : Fir.Wasm.LocalKinds) (id : FVarId) (kind : AbiKind)
    (name : Name)
    (member : name ∈ (Fir.Wasm.insertLocal locals id kind).map
      fun row => row.fst.name) :
    name = id.name ∨ name ∈ locals.map fun row => row.fst.name := by
  change name ∈ id.name ::
    (locals.filter fun row => row.fst.name != id.name).map fun row => row.fst.name at member
  rcases List.mem_cons.mp member with same | filteredMember
  · exact Or.inl same
  · obtain ⟨row, rowMember, nameEq⟩ := List.mem_map.mp filteredMember
    exact Or.inr (List.mem_map.mpr ⟨row, (List.mem_filter.mp rowMember).1, nameEq⟩)

private theorem applyLocal_names_mem
    (locals : Fir.Wasm.LocalKinds) (insertions : List (FVarId × AbiKind))
    (name : Name)
    (member : name ∈ (Fir.Wasm.applyLocalKindInsertions locals insertions).map
      fun item => item.fst.name) :
    name ∈
      (insertions.reverse.map fun item => item.fst.name) ++
        (locals.map fun item => item.fst.name) := by
  induction insertions generalizing locals with
  | nil => exact List.mem_append.mpr (Or.inr member)
  | cons insertion rest ih =>
      obtain ⟨id, kind⟩ := insertion
      change name ∈ (Fir.Wasm.applyLocalKindInsertions
        (Fir.Wasm.insertLocal locals id kind) rest).map (fun item => item.fst.name) at member
      have prior := ih (Fir.Wasm.insertLocal locals id kind) member
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ⊢
      rcases List.mem_append.mp prior with inRest | inHeadOrLocals
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl inRest)))
      · rcases insertLocal_names_mem_localRows locals id kind name inHeadOrLocals with
          same | inLocals
        · exact List.mem_append.mpr
            (Or.inl (List.mem_append.mpr (Or.inr (by simp [same]))))
        · exact List.mem_append.mpr (Or.inr inLocals)

private theorem findLocalKind?_applyLocal_eq_reverse_append
    (locals : Fir.Wasm.LocalKinds) (insertions : List (FVarId × AbiKind))
    (query : FVarId)
    (unique : (insertions.map Prod.fst).Pairwise
      fun left right => left.name ≠ right.name)
    (disjoint : ∀ row ∈ insertions, ∀ localRow ∈ locals,
      row.fst.name ≠ localRow.fst.name) :
    Fir.Wasm.findLocalKind? (Fir.Wasm.applyLocalKindInsertions locals insertions) query =
      Fir.Wasm.findLocalKind? (insertions.reverse ++ locals) query := by
  induction insertions generalizing locals with
  | nil => rfl
  | cons insertion rest ih =>
      obtain ⟨id, kind⟩ := insertion
      simp only [List.map_cons, List.pairwise_cons] at unique
      have tailDisjoint : ∀ row ∈ rest, ∀ localRow ∈ Fir.Wasm.insertLocal locals id kind,
          row.fst.name ≠ localRow.fst.name := by
        intro row rowMember localRow localMember same
        rcases insertLocal_name_mem_localRows locals id kind localRow localMember with
          localHead | localOriginal
        · have headDiff := unique.1 row.fst
            (List.mem_map.mpr ⟨row, rowMember, rfl⟩)
          exact headDiff ((same.trans localHead).symm)
        · obtain ⟨source, sourceMember, sourceEq⟩ := List.mem_map.mp localOriginal
          exact disjoint row (by simp [rowMember]) source sourceMember
            (same.trans sourceEq.symm)
      have tailUnique : (rest.map Prod.fst).Pairwise
          fun left right => left.name ≠ right.name := unique.2
      have tailEq := ih (Fir.Wasm.insertLocal locals id kind) tailUnique tailDisjoint
      have headAvoidsLocals : ∀ localRow ∈ locals, id.name ≠ localRow.fst.name := by
        intro localRow localMember
        exact disjoint (id, kind) (by simp) localRow localMember
      have insertedEq : Fir.Wasm.insertLocal locals id kind = (id, kind) :: locals := by
        unfold Fir.Wasm.insertLocal
        congr 1
        apply List.filter_eq_self.mpr
        intro localRow localMember
        have differs := headAvoidsLocals localRow localMember
        exact bne_iff_ne.mpr (Ne.symm differs)
      calc
        Fir.Wasm.findLocalKind?
            (Fir.Wasm.applyLocalKindInsertions locals ((id, kind) :: rest)) query =
          Fir.Wasm.findLocalKind?
            (Fir.Wasm.applyLocalKindInsertions
              (Fir.Wasm.insertLocal locals id kind) rest) query := rfl
        _ = Fir.Wasm.findLocalKind?
            (rest.reverse ++ Fir.Wasm.insertLocal locals id kind) query := tailEq
        _ = Fir.Wasm.findLocalKind? (((id, kind) :: rest).reverse ++ locals) query := by
          rw [insertedEq]
          simp [List.reverse_cons, List.append_assoc]

private theorem findLocalKind?_some_mem_localRows
    (locals : Fir.Wasm.LocalKinds) (query : FVarId) (kind : AbiKind)
    (found : Fir.Wasm.findLocalKind? locals query = some kind) :
    ∃ id rowKind, (id, rowKind) ∈ locals ∧ id.name = query.name ∧ rowKind = kind := by
  induction locals with
  | nil => simp [Fir.Wasm.findLocalKind?] at found
  | cons row rest ih =>
      obtain ⟨id, rowKind⟩ := row
      by_cases same : id.name = query.name
      · simp [Fir.Wasm.findLocalKind?, same] at found
        subst kind
        exact ⟨id, rowKind, by simp, same, rfl⟩
      · have tailFound : Fir.Wasm.findLocalKind? rest query = some kind := by
          simpa [Fir.Wasm.findLocalKind?, same] using found
        obtain ⟨nextId, nextKind, nextMember, nextName, nextKindEq⟩ := ih tailFound
        exact ⟨nextId, nextKind, by simp [nextMember], nextName, nextKindEq⟩

private theorem supportedParamFold_facts
    (program : ImpureProgram) (decl : LCNF.Decl .impure)
    (params : List (LCNF.Param .impure)) (initial : Fir.Wasm.LocalKinds)
    {result : Fir.Wasm.LocalKinds}
    (success : params.foldlM (scalarSupportedParamStep program decl)
      initial = some result)
    (initialUnique : (initial.map fun row => row.fst.name).Nodup) :
    (result.map fun row => row.fst.name).Nodup ∧
      ∀ row ∈ result,
        row.fst.name ∈ params.map (fun param => param.fvarId.name) ++
          initial.map (fun row => row.fst.name) := by
  induction params generalizing initial result with
  | nil =>
      change some initial = some result at success
      cases success
      refine ⟨initialUnique, ?_⟩
      intro row member
      change row.fst.name ∈ [] ++ initial.map (fun item => item.fst.name)
      simp only [List.nil_append]
      exact List.mem_map.mpr ⟨row, member, rfl⟩
  | cons param rest ih =>
      simp only [List.foldlM_cons] at success
      cases stepResult : scalarSupportedParamStep program decl initial param with
      | none => simp [stepResult] at success
      | some next =>
          have stepShape : ∃ kind, next = Fir.Wasm.insertLocal initial param.fvarId kind := by
            unfold scalarSupportedParamStep at stepResult
            by_cases known : abiTypeKnown param.type = true
            · simp only [known, Bool.not_true, Bind.bind, Option.bind] at stepResult
              cases kindResult : declarationParamKind? program decl param with
              | none => simp [kindResult] at stepResult
              | some kind =>
                  have eq : some (Fir.Wasm.insertLocal initial param.fvarId kind) = some next := by
                    simpa [kindResult] using stepResult
                  exact ⟨kind, (Option.some.inj eq).symm⟩
            · have unknown : abiTypeKnown param.type = false := Bool.eq_false_iff.mpr known
              simp [unknown] at stepResult
          obtain ⟨kind, nextEq⟩ := stepShape
          have nextUnique : (next.map fun row => row.fst.name).Nodup := by
            rw [nextEq]
            exact insertLocal_names_nodup_localRows initial param.fvarId kind initialUnique
          have tailSuccess : rest.foldlM (scalarSupportedParamStep program decl)
              next = some result := by simpa [stepResult] using success
          obtain ⟨resultUnique, resultMem⟩ := ih next tailSuccess nextUnique
          refine ⟨resultUnique, ?_⟩
          intro row member
          have prior := resultMem row member
          rcases List.mem_append.mp prior with inRest | inNext
          · exact List.mem_append.mpr
              (Or.inl (List.mem_cons.mpr (Or.inr inRest)))
          · rw [nextEq] at inNext
            rcases insertLocal_names_mem_localRows initial param.fvarId kind
                row.fst.name inNext with same | inInitial
            · exact List.mem_append.mpr
                (Or.inl (List.mem_cons.mpr (Or.inl same)))
            · exact List.mem_append.mpr (Or.inr inInitial)

/-- The source parameter-plus-local lookup used while lowering a scalar body
is preserved by the emitted reversed parameter/local tables, provided the
real supported declaration and both production row collectors succeeded. -/
theorem scalarLocalLookup
    {p : ImpureProgram} {d : LCNF.Decl .impure} {code : LCNF.Code .impure}
    {params rows : Fir.Wasm.LocalKinds} {x : FVarId} {k : AbiKind}
    (supported : WasmSupported p) (member : d ∈ p.decls)
    (isCode : d.value = .code code)
    (pars : Fir.Wasm.addSupportedDeclarationParams? p d = some params)
    (raw : Fir.Wasm.collectLocalKindInsertions code = .ok rows)
    (effective : Fir.Wasm.collectEffectiveLocalKindUpdates p code = .ok rows)
    (found : Fir.Wasm.findLocalKind? (Fir.Wasm.applyLocalKindInsertions params rows) x = some k) :
    Fir.Wasm.findLocalKind?
      (params.reverse ++
        (Fir.Wasm.applyEffectiveLocalKindUpdates
          (Fir.Wasm.applyLocalKindInsertions [] rows) rows).reverse) x = some k := by
  have paramFold : d.params.toList.foldlM
      (scalarSupportedParamStep p d) [] = some params := by
    have h := pars
    unfold Fir.Wasm.addSupportedDeclarationParams? at h
    rw [← Array.foldlM_toList] at h
    change d.params.toList.foldlM (scalarSupportedParamStep p d) [] = some params
      at h
    exact h
  obtain ⟨paramsUnique, paramsNameMem⟩ :=
    supportedParamFold_facts p d d.params.toList [] paramFold (by simp)
  have paramNamesMem : ∀ row ∈ params,
      row.fst.name ∈ (Fir.LeanIR.ImpureHygiene.paramIds d.params).map FVarId.name := by
    intro row rowMember
    have h := paramsNameMem row rowMember
    simpa [Fir.LeanIR.ImpureHygiene.paramIds] using h
  have declSupported := WasmSupported.supportedDecl_of_mem supported member
  have declHygiene := Fir.Wasm.supportedDecl_declHygienic declSupported
  have binderUnique := Fir.LeanIR.ImpureHygiene.declHygienic_binderNamesUnique
    declHygiene
  have sourceUnique : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
      (Fir.LeanIR.ImpureHygiene.paramIds d.params ++
        Fir.LeanIR.ImpureHygiene.codeBinders code) := by
    simpa [Fir.LeanIR.ImpureHygiene.declBinders, isCode] using binderUnique
  have codeHygiene : Fir.LeanIR.ImpureHygiene.BinderNamesUnique
      (Fir.LeanIR.ImpureHygiene.codeBinders code) :=
    Fir.LeanIR.ImpureHygiene.BinderNamesUnique.right_of_append sourceUnique
  have codeNamesUnique := fvarNamesNodup_of_pairwise
    (Fir.LeanIR.ImpureHygiene.codeBinders code) codeHygiene
  have rawSubIds := Fir.Wasm.collectLocalKindInsertions_names_sublist code rows raw
  have rawSubNames : (rows.map fun row => row.fst.name).Sublist
      ((Fir.LeanIR.ImpureHygiene.codeBinders code).map FVarId.name) := by
    simpa [List.map_map, Function.comp_def] using rawSubIds.map FVarId.name
  have rowsNamesUnique := rawSubNames.nodup codeNamesUnique
  have rowsUnique := localNamesNodup_to_pairwise rows rowsNamesUnique
  have sourceCross := (List.pairwise_append.mp sourceUnique).2.2
  have rowsAvoidParams : ∀ row ∈ rows, ∀ paramRow ∈ params,
      row.fst.name ≠ paramRow.fst.name := by
    intro row rowMember paramRow paramMember same
    have rowNameMember : row.fst.name ∈
        (Fir.LeanIR.ImpureHygiene.codeBinders code).map FVarId.name :=
      rawSubNames.mem (List.mem_map.mpr ⟨row, rowMember, rfl⟩)
    obtain ⟨codeId, codeIdMember, codeNameEq⟩ := List.mem_map.mp rowNameMember
    have paramNameMember := paramNamesMem paramRow paramMember
    obtain ⟨sourceParam, sourceParamMember, paramNameEq⟩ :=
      List.mem_map.mp paramNameMember
    exact sourceCross sourceParam sourceParamMember codeId codeIdMember
      (paramNameEq.trans (same.symm.trans codeNameEq.symm))
  have sourceShape := findLocalKind?_applyLocal_eq_reverse_append
    params rows x rowsUnique rowsAvoidParams
  have sourceLookup : Fir.Wasm.findLocalKind? (rows.reverse ++ params) x = some k := by
    rw [← sourceShape]
    exact found
  rw [findLocalKind?_append_localRows] at sourceLookup
  let finalRows : Fir.Wasm.LocalKinds := Fir.Wasm.applyEffectiveLocalKindUpdates
    (Fir.Wasm.applyLocalKindInsertions [] rows) rows
  have finalNamesEq : finalRows.map (fun row => row.fst.name) =
      (Fir.Wasm.applyLocalKindInsertions [] rows).map (fun row => row.fst.name) := by
    exact Fir.Wasm.applyEffectiveLocalKindUpdates_names
      (Fir.Wasm.applyLocalKindInsertions [] rows) rows
  have finalNamesUnique : (finalRows.map fun row => row.fst.name).Nodup := by
    rw [finalNamesEq]
    exact Fir.Wasm.applyLocalKindInsertions_names_nodup [] rows (by simp)
  have finalNameMemRaw : ∀ row ∈ finalRows,
      row.fst.name ∈ rows.map (fun item => item.fst.name) := by
    intro row rowMember
    have finalMember : row.fst.name ∈ finalRows.map (fun item => item.fst.name) :=
      List.mem_map.mpr ⟨row, rowMember, rfl⟩
    rw [finalNamesEq] at finalMember
    have insertedMember := applyLocal_names_mem [] rows row.fst.name finalMember
    simpa using insertedMember
  cases paramLookup : Fir.Wasm.findLocalKind? params x with
  | none =>
      have rowsLookup : Fir.Wasm.findLocalKind? rows.reverse x = some k := by
        cases rowLookup : Fir.Wasm.findLocalKind? rows.reverse x with
        | none => simp [paramLookup, rowLookup] at sourceLookup
        | some rowKind =>
            simp only [rowLookup] at sourceLookup
            exact sourceLookup
      obtain ⟨rowId, rowKind, rowMemberRev, rowNameEq, rowKindEq⟩ :=
        findLocalKind?_some_mem_localRows rows.reverse x k rowsLookup
      have rowIdEq : rowId = x := by
        cases rowId
        cases x
        simp_all
      subst rowId
      have rowMemberRaw : (x, rowKind) ∈ rows :=
        List.mem_reverse.mp rowMemberRev
      have rowMember : (x, k) ∈ rows := by
        simpa [rowKindEq] using rowMemberRaw
      have finalLookup : Fir.Wasm.findLocalKind? finalRows x = some k := by
        exact Fir.Wasm.findLocalKind?_of_collected_effective_mem
          p code [] rows rows raw effective codeHygiene x k rowMember
      have paramsAvoidX : ∀ row ∈ params, row.fst.name ≠ x.name := by
        intro paramRow paramMember same
        have different := rowsAvoidParams (x, k) rowMember paramRow paramMember
        exact different same.symm
      have reverseParamsAvoidX : ∀ row ∈ params.reverse,
          row.fst.name ≠ x.name := by
        intro row rowMember
        have original : row ∈ params := by simpa using rowMember
        exact paramsAvoidX row original
      have paramsReverseNone := findLocalKind?_none_of_localNames_differ
        params.reverse x reverseParamsAvoidX
      have finalReverseLookup := (findLocalKind?_reverse_localRows
        finalRows x finalNamesUnique).trans finalLookup
      change Fir.Wasm.findLocalKind? (params.reverse ++ finalRows.reverse) x = some k
      rw [findLocalKind?_append_localRows, paramsReverseNone, finalReverseLookup]
  | some paramKind =>
      obtain ⟨paramId, paramRowKind, paramMember, paramNameEq, _⟩ :=
        findLocalKind?_some_mem_localRows params x paramKind paramLookup
      have rowsReverseAvoidX : ∀ row ∈ rows.reverse, row.fst.name ≠ x.name := by
        intro row rowMember same
        have original : row ∈ rows := by simpa using rowMember
        have different := rowsAvoidParams row original
          (paramId, paramRowKind) paramMember
        exact different (same.trans paramNameEq.symm)
      have rowsReverseNone := findLocalKind?_none_of_localNames_differ
        rows.reverse x rowsReverseAvoidX
      have kindEq : paramKind = k := by
        simp only [rowsReverseNone, paramLookup] at sourceLookup
        exact Option.some.inj sourceLookup
      have finalAvoidsX : ∀ row ∈ finalRows, row.fst.name ≠ x.name := by
        intro row rowMember same
        have rawNameMember := finalNameMemRaw row rowMember
        obtain ⟨rawRow, rawMember, rawNameEq⟩ := List.mem_map.mp rawNameMember
        have namesDifferent := rowsAvoidParams rawRow rawMember
          (paramId, paramRowKind) paramMember
        exact namesDifferent (rawNameEq.trans (same.trans paramNameEq.symm))
      have reverseFinalAvoidsX : ∀ row ∈ finalRows.reverse,
          row.fst.name ≠ x.name := by
        intro row rowMember
        have original : row ∈ finalRows := by simpa using rowMember
        exact finalAvoidsX row original
      have finalReverseNone := findLocalKind?_none_of_localNames_differ
        finalRows.reverse x reverseFinalAvoidsX
      have paramReverseLookup := (findLocalKind?_reverse_localRows
        params x paramsUnique).trans paramLookup
      change Fir.Wasm.findLocalKind? (params.reverse ++ finalRows.reverse) x = some k
      rw [findLocalKind?_append_localRows, paramReverseLookup, finalReverseNone]
      exact congrArg some kindEq

end Fir.Compiler.Coverage
