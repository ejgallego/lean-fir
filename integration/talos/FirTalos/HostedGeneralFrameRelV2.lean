import Batteries.Tactic.OpenPrivate
import FirTalos.HostedGeneralInternalFallback
import FirTalos.HostedGeneralErasure

/-!
# Erased calls and cache continuations in the general hosted simulation

The caller's own lowering determines the local kind of a named call result.
`callerLetErasedAlign_of_lowerDecl` recovers its agreement with the source
binder, and `generalFrameV2_openStepObligations` consumes this fact together
with the named-argument invariant of the accepted path.

`GeneralFrameV2` records erased-result continuations and the code and slot
metadata needed when a lazy evaluator returns. The frame relation itself
does not postulate a cache update. Entry with an initializer frame is
unreachable under `Accepted`. The remaining callbacks in
`generalFrameV2_general_step` are cold entry, external calls and cache
publication. Its lowering premise describes the module before routing
and tail-call elimination.
-/

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private bind_success from FirTalos.HostedEntry
open private filterMapM_source_of_mem findDecl_of_nameUnique_mem from FirTalos.HostedBackend
open private lowerWithClosureTargetFilter_fields lowerDeclWithClosureCandidates_name_eq
  from FirTalos.HostedGeneralInternalFallback
open private declaredParameterKinds? straightLineResultKind? from Fir.Wasm.Lower

private theorem effectiveResult_erased_implies_sourceErased
    {decl : Spec.Decl} {body : Spec.Code} {ty : ImpureType}
    (hCode : decl.value = .code body)
    (hTy : ImpureType.ofExpr? decl.type = some ty)
    (hEff : effectiveDeclarationResultKind? decl = some .erased) :
    ty = .erased := by
  have hAbi : Fir.Wasm.abiKind? decl.type = .ok (Fir.Wasm.impureTypeToAbiKind? ty) :=
    Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type ty hTy
  cases ty with
  | erased => rfl
  | void => simp [effectiveDeclarationResultKind?, hAbi, Fir.Wasm.impureTypeToAbiKind?] at hEff
  | object => simp [effectiveDeclarationResultKind?, hAbi, Fir.Wasm.impureTypeToAbiKind?] at hEff
  | tagged => simp [effectiveDeclarationResultKind?, hAbi, Fir.Wasm.impureTypeToAbiKind?] at hEff
  | scalar s => cases s <;> simp [effectiveDeclarationResultKind?, hAbi,
      Fir.Wasm.impureTypeToAbiKind?] at hEff
  | tobject =>
      unfold effectiveDeclarationResultKind? at hEff
      rw [hCode] at hEff
      rw [hAbi] at hEff
      simp [Fir.Wasm.impureTypeToAbiKind?, Bind.bind] at hEff
      cases hLoc : declaredParameterKinds? decl with
      | none => simp [hLoc] at hEff
      | some locals =>
          cases hActual : straightLineResultKind? locals body with
          | none => simp [hLoc, hActual] at hEff
          | some actual =>
              cases actual <;> simp [hLoc, hActual, AbiKind.refines] at hEff

private theorem sourceErased_of_loweredErasedResult
    {program : ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)} {decl : Spec.Decl} {body : Spec.Code}
    {fn : Fir.Wasm.Function} {ty : ImpureType}
    (hCode : decl.value = .code body)
    (hTy : ImpureType.ofExpr? decl.type = some ty)
    (hLower : lowerDeclWithClosureCandidates program caches closureCands decl = .ok (some fn))
    (hResults : fn.results = #[.erased]) :
    ty = .erased := by
  obtain ⟨_, _, _, _, results, _, _, _, _, hResultShape, _, _, hFnResults, _, _⟩ :=
    Fir.Compiler.Coverage.lowerDecl_code_success_fields hCode hLower
  have hResults' : results = #[.erased] := hFnResults.symm.trans hResults
  cases hEff : effectiveDeclarationResultKind? decl with
  | some kind =>
      simp only [hEff] at hResultShape
      have hKind : kind = .erased := by
        have hEq : #[kind] = #[.erased] := hResultShape.symm.trans hResults'
        have hListEq : [kind] = [.erased] := congrArg Array.toList hEq
        exact (List.cons.inj hListEq).1
      subst kind
      exact effectiveResult_erased_implies_sourceErased hCode hTy hEff
  | none =>
      simp only [hEff] at hResultShape
      rw [hResults'] at hResultShape
      have hAbi : Fir.Wasm.abiKind? decl.type = .ok (Fir.Wasm.impureTypeToAbiKind? ty) :=
        Fir.Wasm.abiKind?_eq_impureType_ofExpr? decl.type ty hTy
      cases ty with
      | erased =>
          have hSome : effectiveDeclarationResultKind? decl = some .erased := by
            simp [effectiveDeclarationResultKind?, hAbi, Fir.Wasm.impureTypeToAbiKind?]
          rw [hSome] at hEff
      | void => simp [Fir.Wasm.resultKinds, hAbi, Fir.Wasm.impureTypeToAbiKind?, Bind.bind,
          Except.bind, pure, Except.pure] at hResultShape
      | object => simp [Fir.Wasm.resultKinds, hAbi, Fir.Wasm.impureTypeToAbiKind?, Bind.bind,
          Except.bind, pure, Except.pure] at hResultShape
      | tagged => simp [Fir.Wasm.resultKinds, hAbi, Fir.Wasm.impureTypeToAbiKind?, Bind.bind,
          Except.bind, pure, Except.pure] at hResultShape
      | tobject => simp [Fir.Wasm.resultKinds, hAbi, Fir.Wasm.impureTypeToAbiKind?, Bind.bind,
          Except.bind, pure, Except.pure] at hResultShape
      | scalar s => cases s <;> simp [Fir.Wasm.resultKinds, hAbi,
          Fir.Wasm.impureTypeToAbiKind?, Bind.bind, Except.bind, pure, Except.pure] at hResultShape

/-! ## 1. Discharging `hCallerLetErasedAlign` from `collectLocals` + `refineNamedCallLocalKinds` -/

private theorem subCode_codeBinders_subset {c root : Spec.Code}
    (hSub : SubCode c root) :
    ∀ x ∈ ImpureHygiene.codeBinders c, x ∈ ImpureHygiene.codeBinders root := by
  induction hSub with
  | refl _ => intro x hx; exact hx
  | letTail _ ih =>
      intro x hx
      exact ih x (by simp [ImpureHygiene.codeBinders, hx])
  | incTail _ ih =>
      intro x hx
      exact ih x (by simpa [ImpureHygiene.codeBinders] using hx)
  | decTail _ ih =>
      intro x hx
      exact ih x (by simpa [ImpureHygiene.codeBinders] using hx)
  | osetTail _ ih =>
      intro x hx
      exact ih x (by simpa [ImpureHygiene.codeBinders] using hx)
  | usetTail _ ih =>
      intro x hx
      exact ih x (by simpa [ImpureHygiene.codeBinders] using hx)
  | ssetTail _ ih =>
      intro x hx
      exact ih x (by simpa [ImpureHygiene.codeBinders] using hx)
  | setTagTail _ ih =>
      intro x hx
      exact ih x (by simpa [ImpureHygiene.codeBinders] using hx)
  | delTail _ ih =>
      intro x hx
      exact ih x (by simpa [ImpureHygiene.codeBinders] using hx)
  | @casesAlt _ alt _ hAlt _ ih =>
      intro x hx
      apply ih x
      simp only [ImpureHygiene.codeBinders]
      have go : ∀ (alts : List (LCNF.Alt .impure)), alt ∈ alts →
          x ∈ ImpureHygiene.codeBinders alt.getCode →
          x ∈ ImpureHygiene.altsBinders alts := by
        intro alts hIn hX
        induction alts with
        | nil => cases hIn
        | cons a rest ihA =>
            simp only [ImpureHygiene.altsBinders]
            rcases List.mem_cons.mp hIn with rfl | hR
            · cases alt with
              | alt _ _ _ h => nomatch h
              | ctorAlt _ _ => exact List.mem_append_left _ hX
              | default _ => exact List.mem_append_left _ hX
            · exact List.mem_append_right _ (ihA hR)
      exact go _ hAlt hx
  | jpBody _ ih =>
      intro x hx
      apply ih x
      simp [ImpureHygiene.codeBinders, hx]
  | jpCont _ ih =>
      intro x hx
      apply ih x
      simp [ImpureHygiene.codeBinders, hx]

private theorem collectEffectiveLocalKindUpdatesAlts_mem
    {program : ImpureProgram} {alts : List (LCNF.Alt .impure)} {alt : LCNF.Alt .impure}
    {upds : List (FVarId × AbiKind)}
    (hMem : alt ∈ alts)
    (hOk : collectEffectiveLocalKindUpdatesAlts program alts = .ok upds) :
    ∃ aUpds, collectEffectiveLocalKindUpdates program alt.getCode = .ok aUpds ∧
      ∀ u ∈ aUpds, u ∈ upds := by
  induction alts generalizing upds with
  | nil => cases hMem
  | cons a rest ih =>
      unfold collectEffectiveLocalKindUpdatesAlts at hOk
      obtain ⟨cur, hCur, hOk⟩ := bind_success hOk
      obtain ⟨rst, hRst, hEq⟩ := bind_success hOk
      simp only [pure, Except.pure, Except.ok.injEq] at hEq
      subst upds
      rcases List.mem_cons.mp hMem with rfl | hTail
      · exact ⟨cur, hCur, fun u hu => List.mem_append_left _ hu⟩
      · obtain ⟨aUpds, hA, hSub⟩ := ih hTail hRst
        exact ⟨aUpds, hA, fun u hu => List.mem_append_right _ (hSub u hu)⟩

private theorem subCode_collectEffectiveUpdates
    {program : ImpureProgram} {c root : Spec.Code} {rootUpds : List (FVarId × AbiKind)}
    (hSub : SubCode c root)
    (hOk : collectEffectiveLocalKindUpdates program root = .ok rootUpds) :
    ∃ cUpds, collectEffectiveLocalKindUpdates program c = .ok cUpds ∧
      ∀ u ∈ cUpds, u ∈ rootUpds := by
  induction hSub with
  | refl _ => exact ⟨rootUpds, hOk, fun _ hu => hu⟩
  | letTail _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      unfold collectEffectiveLocalKindUpdates at hU0
      obtain ⟨k, _, hU0⟩ := bind_success hU0
      obtain ⟨rst, hRst, hEq⟩ := bind_success hU0
      simp only [pure, Except.pure, Except.ok.injEq] at hEq
      subst u0
      exact ⟨rst, hRst, fun u hu => hSub0 u (List.mem_cons_of_mem _ hu)⟩
  | incTail _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      exact ⟨u0, by simpa [collectEffectiveLocalKindUpdates] using hU0, hSub0⟩
  | decTail _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      exact ⟨u0, by simpa [collectEffectiveLocalKindUpdates] using hU0, hSub0⟩
  | osetTail _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      exact ⟨u0, by simpa [collectEffectiveLocalKindUpdates] using hU0, hSub0⟩
  | usetTail _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      exact ⟨u0, by simpa [collectEffectiveLocalKindUpdates] using hU0, hSub0⟩
  | ssetTail _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      exact ⟨u0, by simpa [collectEffectiveLocalKindUpdates] using hU0, hSub0⟩
  | setTagTail _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      exact ⟨u0, by simpa [collectEffectiveLocalKindUpdates] using hU0, hSub0⟩
  | delTail _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      exact ⟨u0, by simpa [collectEffectiveLocalKindUpdates] using hU0, hSub0⟩
  | casesAlt hAlt _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      unfold collectEffectiveLocalKindUpdates at hU0
      obtain ⟨aUpds, hA, hSubA⟩ := collectEffectiveLocalKindUpdatesAlts_mem hAlt hU0
      exact ⟨aUpds, hA, fun u hu => hSub0 u (hSubA u hu)⟩
  | jpBody _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      unfold collectEffectiveLocalKindUpdates at hU0
      obtain ⟨bUpds, hB, hU0⟩ := bind_success hU0
      obtain ⟨rUpds, _, hEq⟩ := bind_success hU0
      simp only [pure, Except.pure, Except.ok.injEq] at hEq
      subst u0
      exact ⟨bUpds, hB, fun u hu => hSub0 u (List.mem_append_left _ hu)⟩
  | jpCont _ ih =>
      obtain ⟨u0, hU0, hSub0⟩ := ih hOk
      unfold collectEffectiveLocalKindUpdates at hU0
      obtain ⟨bUpds, _, hU0⟩ := bind_success hU0
      obtain ⟨rUpds, hR, hEq⟩ := bind_success hU0
      simp only [pure, Except.pure, Except.ok.injEq] at hEq
      subst u0
      exact ⟨rUpds, hR, fun u hu => hSub0 u (List.mem_append_right _ hu)⟩

private theorem insertLocal_names_nodup {locals : LocalKinds} {x : FVarId} {k : AbiKind}
    (hNodup : (locals.map (·.fst.name)).Nodup) :
    ((insertLocal locals x k).map (·.fst.name)).Nodup := by
  unfold insertLocal
  simp only [List.map_cons, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hIn
    obtain ⟨p, hp, hEq⟩ := List.mem_map.mp hIn
    have hF := (List.mem_filter.mp hp).2
    simp [hEq] at hF
  · exact List.Pairwise.sublist (List.Sublist.map _ (List.filter_sublist)) hNodup

private theorem applyLocalKindInsertions_names_nodup
    (locals : LocalKinds) (ins : List (FVarId × AbiKind))
    (hNodup : (locals.map (·.fst.name)).Nodup) :
    ((applyLocalKindInsertions locals ins).map (·.fst.name)).Nodup := by
  induction ins generalizing locals with
  | nil => exact hNodup
  | cons p rest ih =>
      exact ih (insertLocal locals p.1 p.2) (insertLocal_names_nodup hNodup)

private theorem findLocalKind?_append_of_avoids (xs ys : LocalKinds) (q : FVarId)
    (hAv : ∀ p ∈ xs, p.fst.name ≠ q.name) :
    findLocalKind? (xs ++ ys) q = findLocalKind? ys q := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      have hNe : p.fst.name ≠ q.name := hAv p List.mem_cons_self
      have hRest : ∀ p' ∈ rest, p'.fst.name ≠ q.name :=
        fun p' hp' => hAv p' (List.mem_cons_of_mem _ hp')
      simp [findLocalKind?, beq_eq_false_iff_ne.mpr hNe, ih hRest]

private theorem findLocalKind?_reverse_of_nodup (xs : LocalKinds) (q : FVarId)
    (hNodup : (xs.map (·.fst.name)).Nodup) :
    findLocalKind? xs.reverse q = findLocalKind? xs q := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      obtain ⟨hNotIn, hRestNd⟩ := hNodup
      simp only [List.reverse_cons, findLocalKind?]
      by_cases hEq : p.fst.name = q.name
      · have hAv : ∀ r ∈ rest.reverse, r.fst.name ≠ q.name := by
          intro r hr hR
          apply hNotIn
          exact List.mem_map.mpr ⟨r, List.mem_reverse.mp hr, hR.trans hEq.symm⟩
        rw [findLocalKind?_append_of_avoids _ _ _ hAv]
        simp [findLocalKind?, hEq]
      · have hAppend : findLocalKind? (rest.reverse ++ [p]) q = findLocalKind? rest.reverse q := by
          clear ih hNotIn hRestNd
          induction rest.reverse with
          | nil => simp [findLocalKind?, beq_eq_false_iff_ne.mpr hEq]
          | cons r rs ihr =>
              simp only [List.cons_append, findLocalKind?]
              by_cases hR : r.fst.name = q.name
              · simp [hR]
              · simp [beq_eq_false_iff_ne.mpr hR, ihr]
        rw [hAppend, ih hRestNd, beq_eq_false_iff_ne.mpr hEq]
        rfl

private theorem addDeclarationParams_names_subset
    {program : ImpureProgram} {decl : Spec.Decl} {paramLocals : LocalKinds}
    (hParams : addDeclarationParams program decl = .ok paramLocals) :
    ∀ p ∈ paramLocals, p.fst.name ∈ (ImpureHygiene.paramIds decl.params).map (·.name) := by
  unfold addDeclarationParams at hParams
  rw [← Array.foldlM_toList] at hParams
  have go : ∀ (ps : List Spec.Param) (acc out : LocalKinds),
      ps.foldlM (fun locals param => do
        let kind ← checkedDeclarationParamKind program decl param
        return insertLocal locals param.fvarId kind) acc = .ok out →
      (∀ p ∈ acc, p.fst.name ∈ (ImpureHygiene.paramIds decl.params).map (·.name)) →
      (∀ pm ∈ ps, pm.fvarId.name ∈ (ImpureHygiene.paramIds decl.params).map (·.name)) →
      ∀ p ∈ out, p.fst.name ∈ (ImpureHygiene.paramIds decl.params).map (·.name) := by
    intro ps
    induction ps with
    | nil =>
        intro acc out hF hAcc _ p hp
        simp [pure, Except.pure] at hF; subst out; exact hAcc p hp
    | cons pm rest ih =>
        intro acc out hF hAcc hPs
        rw [List.foldlM_cons] at hF
        obtain ⟨next, hStep, hRest⟩ := bind_success hF
        obtain ⟨k, _, hStep⟩ := bind_success hStep
        simp only [pure, Except.pure, Except.ok.injEq] at hStep
        subst next
        refine ih (insertLocal acc pm.fvarId k) out hRest ?_ (fun x hx => hPs x (List.mem_cons_of_mem _ hx))
        intro p hp
        unfold insertLocal at hp
        rcases List.mem_cons.mp hp with rfl | hFilt
        · exact hPs pm List.mem_cons_self
        · exact hAcc p (List.mem_filter.mp hFilt).1
  refine go decl.params.toList [] paramLocals hParams (fun _ h => nomatch h) ?_
  intro pm hpm
  simp only [ImpureHygiene.paramIds, List.map_map, Function.comp_def]
  exact List.mem_map.mpr ⟨pm, hpm, rfl⟩

/-- **Discharging Premise #2 (`hCallerLetErasedAlign`) for any lowered caller declaration:**
If `decl` is lowered by `lowerDeclWithClosureCandidates` to `fn` in a `Spec.checkModule`-checked
module, then for every `.let d tail` sub-code with `d.value = .fap callee args` and
`ImpureType.ofExpr? d.type = some tDecl`, the caller's compiled local kind `ky` for `d.fvarId`
satisfies `tDecl = .erased ↔ ky = .erased`. -/
theorem callerLetErasedAlign_of_lowerDecl
    {mod : Spec.Module} {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {decl : Spec.Decl} {declBody : Spec.Code} {fn : Fir.Wasm.Function}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {tDecl : ImpureType} {ky : AbiKind}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hDeclMem : decl ∈ mod.program.decls)
    (hDeclCode : decl.value = .code declBody)
    (hLowerDecl : lowerDeclWithClosureCandidates mod.program caches closureCands decl = .ok (some fn))
    (hSub : SubCode (.let d tail) declBody)
    (hVal : d.value = .fap callee args)
    (hTyDecl : ImpureType.ofExpr? d.type = some tDecl)
    (hFindY : findLocalKind? (fn.params.toList ++ fn.locals.toList) d.fvarId = some ky) :
    tDecl = .erased ↔ ky = .erased := by
  -- 1. Extract the exact `addDeclarationParams`, `collectLocals`, and `refineNamedCallLocalKinds` steps.
  have hLow := hLowerDecl
  unfold lowerDeclWithClosureCandidates at hLow
  simp only [hDeclCode] at hLow
  obtain ⟨paramLocals, hParams, hLow⟩ := bind_success hLow
  obtain ⟨bodyLocals0, hCollect, hLow⟩ := bind_success hLow
  obtain ⟨bodyLocals, hRefine, hLow⟩ := bind_success hLow
  obtain ⟨_, _, hLow⟩ := bind_success hLow
  have hFnParams : fn.params = paramLocals.reverse.toArray := by
    cases hEff : effectiveDeclarationResultKind? decl with
    | some _ =>
        simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
          Option.some.injEq] at hLow
        rw [← hLow]
    | none =>
        simp only [hEff] at hLow
        cases hRK : resultKinds decl.type with
        | error _ => simp [hRK, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hLow
        | ok _ =>
            simp only [hRK, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
              Option.some.injEq] at hLow
            rw [← hLow]
  have hFnLocals : fn.locals = bodyLocals.reverse.toArray := by
    cases hEff : effectiveDeclarationResultKind? decl with
    | some _ =>
        simp only [hEff, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
          Option.some.injEq] at hLow
        rw [← hLow]
    | none =>
        simp only [hEff] at hLow
        cases hRK : resultKinds decl.type with
        | error _ => simp [hRK, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hLow
        | ok _ =>
            simp only [hRK, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq,
              Option.some.injEq] at hLow
            rw [← hLow]
  unfold collectLocals at hCollect
  obtain ⟨insertions, hIns, hBody0Eq⟩ := bind_success hCollect
  simp only [pure, Except.pure, Except.ok.injEq] at hBody0Eq
  subst bodyLocals0
  unfold refineNamedCallLocalKinds at hRefine
  obtain ⟨updates, hUpd, hBodyEq⟩ := bind_success hRefine
  simp only [pure, Except.pure, Except.ok.injEq] at hBodyEq
  subst bodyLocals
  -- 2. Declaration-wide hygiene from `Spec.checkModule`.
  have hDeclHyg := Array.all_eq_true_iff_forall_mem.mp
    (Spec.checkModule_sound hChecked).typed.hygiene decl hDeclMem
  have hBNU := ImpureHygiene.declHygienic_binderNamesUnique hDeclHyg
  simp only [ImpureHygiene.declBinders, hDeclCode] at hBNU
  have hBodyHyg : ImpureHygiene.BinderNamesUnique (ImpureHygiene.codeBinders declBody) :=
    ImpureHygiene.BinderNamesUnique.right_of_append hBNU
  -- 3. `d.fvarId` is a binder of `declBody` and hence disjoint from `decl.params`.
  have hDInBody : d.fvarId ∈ ImpureHygiene.codeBinders declBody :=
    subCode_codeBinders_subset hSub d.fvarId (by simp [ImpureHygiene.codeBinders])
  have hDNotParam : ∀ p ∈ paramLocals.reverse, p.fst.name ≠ d.fvarId.name := by
    intro p hp hEq
    have hInP := addDeclarationParams_names_subset hParams p (List.mem_reverse.mp hp)
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hInP
    have hDisj := (List.pairwise_append.mp hBNU).2.2 q hq d.fvarId hDInBody
    exact hDisj (hqEq.trans hEq)
  -- 4. `bodyLocals` has pairwise distinct names, so reversing preserves `findLocalKind?`.
  have hBodyNd : ((applyEffectiveLocalKindUpdates
      (applyLocalKindInsertions [] insertions) updates).map (·.fst.name)).Nodup := by
    rw [applyEffectiveLocalKindUpdates_names]
    exact applyLocalKindInsertions_names_nodup [] insertions List.nodup_nil
  -- 5. Extract `effectiveLetValueKind mod.program d = .ok effKind` with `(d.fvarId, effKind) ∈ updates`.
  obtain ⟨cUpds, hCUpds, hSubUpds⟩ := subCode_collectEffectiveUpdates hSub hUpd
  unfold collectEffectiveLocalKindUpdates at hCUpds
  obtain ⟨effKind, hEffKind, hCUpds⟩ := bind_success hCUpds
  obtain ⟨_, _, hCUpdsEq⟩ := bind_success hCUpds
  simp only [pure, Except.pure, Except.ok.injEq] at hCUpdsEq
  have hMemUpd : (d.fvarId, effKind) ∈ updates :=
    hSubUpds (d.fvarId, effKind) (hCUpdsEq ▸ List.mem_cons_self)
  -- 6. By `findLocalKind?_of_collected_effective_mem`, `ky = effKind`.
  have hEffFound : findLocalKind?
      (applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] insertions) updates) d.fvarId =
      some effKind :=
    findLocalKind?_of_collected_effective_mem mod.program declBody [] insertions updates
      hIns hUpd hBodyHyg d.fvarId effKind hMemUpd
  have hFnParamsL : fn.params.toList = paramLocals.reverse := by simp [hFnParams]
  have hFnLocalsL : fn.locals.toList =
      (applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] insertions) updates).reverse := by
    simp [hFnLocals]
  rw [hFnParamsL, hFnLocalsL,
    findLocalKind?_append_of_avoids _ _ _ hDNotParam,
    findLocalKind?_reverse_of_nodup _ _ hBodyNd, hEffFound] at hFindY
  cases hFindY
  -- 7. Unfold `effectiveLetValueKind` and connect `effKind` to `tDecl`.
  unfold effectiveLetValueKind at hEffKind
  obtain ⟨declared, hDeclK, hEffKind⟩ := bind_success hEffKind
  simp only [hVal] at hEffKind
  cases hFindC : mod.program.findDecl? callee with
  | none => simp [hFindC, throw, throwThe, MonadExceptOf.throw] at hEffKind
  | some target =>
      simp only [hFindC] at hEffKind
      cases hAct : effectiveDeclarationResultKind? target with
      | none => simp [hAct, throw, throwThe, MonadExceptOf.throw] at hEffKind
      | some actual =>
          simp only [hAct] at hEffKind
          by_cases hCompat : actual.leanCompatible declared = true
          · simp only [hCompat, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hEffKind
            subst ky
            have hCompatEr : actual = .erased ↔ declared = .erased := by
              cases actual <;> cases declared <;>
                simp [AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike] at hCompat ⊢
            -- Connect `declared` to `tDecl` via `letValueKind` (`d.value = .fap _ _`).
            unfold letValueKind at hDeclK
            simp only [hVal] at hDeclK
            unfold checkedAbiKind Fir.Wasm.abiKind at hDeclK
            have hAbiEq : Fir.Wasm.abiKind? d.type = .ok (Fir.Wasm.impureTypeToAbiKind? tDecl) :=
              Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type tDecl hTyDecl
            have hDeclEr : tDecl = .erased ↔ declared = .erased := by
              cases hT : tDecl with
              | erased =>
                  rw [hT] at hAbiEq
                  simp [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, pure, Except.pure,
                    Bind.bind, Except.bind] at hDeclK
                  subst declared; simp
              | void =>
                  rw [hT] at hAbiEq
                  simp [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, throw, throwThe,
                    MonadExceptOf.throw, Bind.bind, Except.bind] at hDeclK
              | object | tagged | tobject =>
                  rw [hT] at hAbiEq
                  simp [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, pure, Except.pure,
                    Bind.bind, Except.bind] at hDeclK
                  subst declared; simp
              | scalar s =>
                  rw [hT] at hAbiEq
                  cases s <;> (
                    simp [hAbiEq, Fir.Wasm.impureTypeToAbiKind?, pure, Except.pure,
                      Bind.bind, Except.bind] at hDeclK
                    subst declared; simp)
            exact hDeclEr.trans hCompatEr.symm
          · simp [hCompat, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hEffKind

/-- Module-level form of `callerLetErasedAlign_of_lowerDecl`: given any pre-tail-call
lowered module `Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic`,
any function `fn ∈ art.symbolic.functions` with `fn.name = decl.name` is the exact lowered
function of `decl`, hence satisfies `tDecl = .erased ↔ ky = .erased` at every `.fap` let-site. -/
theorem callerLetErasedAlign_of_lower
    {mod : Spec.Module} {art : HostedArtifact} {closureTargets? : Option (Array Name)}
    {decl : Spec.Decl} {declBody : Spec.Code} {fn : Fir.Wasm.Function}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {tDecl : ImpureType} {ky : AbiKind}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hFnMem : fn ∈ art.symbolic.functions)
    (hFnName : fn.name = decl.name)
    (hDeclMem : decl ∈ mod.program.decls)
    (hDeclCode : decl.value = .code declBody)
    (hSub : SubCode (.let d tail) declBody)
    (hVal : d.value = .fap callee args)
    (hTyDecl : ImpureType.ofExpr? d.type = some tDecl)
    (hFindY : findLocalKind? (fn.params.toList ++ fn.locals.toList) d.fvarId = some ky) :
    tDecl = .erased ↔ ky = .erased := by
  let caches := cachedDeclarationNames mod.program
  let closureCands := closureTargets?.map fun names =>
    mod.program.decls.filter fun target => names.contains target.name
  have hRows := (lowerWithClosureTargetFilter_fields hLower).1
  have hRowsList : mod.program.decls.toList.filterMapM
      (lowerDeclWithClosureCandidates mod.program caches closureCands) =
      .ok art.symbolic.functions.toList := by
    rw [← Array.toList_filterMapM, hRows]; rfl
  obtain ⟨d', hd'Mem, hd'Lower⟩ :=
    filterMapM_source_of_mem hRowsList (Array.mem_toList_iff.mpr hFnMem)
  have hd'Name : d'.name = decl.name :=
    (lowerDeclWithClosureCandidates_name_eq hd'Lower).symm.trans hFnName
  have names := (Spec.checkModule_sound hChecked).typed.names
  have hFind1 := findDecl_of_nameUnique_mem names hDeclMem rfl
  have hFind2 := findDecl_of_nameUnique_mem names (Array.mem_toList_iff.mp hd'Mem) hd'Name
  rw [hFind1] at hFind2
  have hEqD : d' = decl := Option.some.inj hFind2.symm
  subst hEqD
  exact callerLetErasedAlign_of_lowerDecl hChecked hDeclMem hDeclCode hd'Lower hSub hVal hTyDecl hFindY

/-! ## 2. Unreachability of `Spec.Frame.init` Under `Accepted` -/

/-- State invariant: no `Spec.Frame.init` appears on the frame stack, and any
`.initialize` control has an empty initializer list. -/
def NoInitFrame {a : WordSize} (s : Spec.State a) : Prop :=
  (∀ f ∈ s.frames, ∀ name kind rest entry args, f ≠ .init name kind rest entry args) ∧
  (∀ rest entry args, s.control = .initialize rest entry args → rest = [])

private theorem noInitFrame_cons_ne {a : WordSize}
    {fr : Spec.Frame a} {frames : List (Spec.Frame a)}
    (hFr : ∀ name kind rest entry args, fr ≠ .init name kind rest entry args)
    (hFrames : ∀ f ∈ frames, ∀ name kind rest entry args, f ≠ .init name kind rest entry args) :
    ∀ f ∈ fr :: frames, ∀ name kind rest entry args, f ≠ .init name kind rest entry args := by
  intro f hf name kind rest entry args
  rcases List.mem_cons.mp hf with rfl | hf'
  · exact hFr name kind rest entry args
  · exact hFrames f hf' name kind rest entry args

private theorem noInitFrame_continueLet {a : WordSize}
    {st next : Spec.State a} {s : Spec.Scope a} {x : FVarId} {t : ImpureType}
    {k : Spec.Code} {v : Spec.Value a}
    (hFrames : ∀ f ∈ st.frames, ∀ name kind rest entry args, f ≠ .init name kind rest entry args)
    (hOk : Spec.continueLet st s x t k v = .ok next) :
    NoInitFrame next := by
  unfold Spec.continueLet at hOk
  obtain ⟨_, _, hOk⟩ := bind_success hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hOk
  subst next
  exact ⟨hFrames, fun _ _ _ h => nomatch h⟩

private theorem noInitFrame_evalLet {a : WordSize} {m : Spec.Module}
    {policy : Spec.ExclusivityPolicy a}
    {st next : Spec.State a} {s : Spec.Scope a} {d : LCNF.LetDecl .impure} {k : Spec.Code}
    (hFrames : ∀ f ∈ st.frames, ∀ name kind rest entry args, f ≠ .init name kind rest entry args)
    (hOk : Spec.evalLet m policy st s d k = .ok next) :
    NoInitFrame next := by
  unfold Spec.evalLet at hOk
  obtain ⟨t, _, hOk⟩ := bind_success hOk
  cases hV : d.value with
  | fap _ _ =>
      simp only [hV] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      simp only [pure, Except.pure, Except.ok.injEq] at hOk
      subst next
      exact ⟨noInitFrame_cons_ne (fun _ _ _ _ _ h => nomatch h) hFrames,
        fun _ _ _ h => nomatch h⟩
  | fvar _ xs =>
      simp only [hV] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      simp only [pure, Except.pure, Except.ok.injEq] at hOk
      subst next
      exact ⟨noInitFrame_cons_ne (fun _ _ _ _ _ h => nomatch h) hFrames,
        fun _ _ _ h => nomatch h⟩
  | erased =>
      simp only [hV] at hOk
      obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
      exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
  | proj _ _ h => nomatch h
  | reset _ _ | reuse _ _ _ _ =>
      simp [hV, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOk
  | pap _ _ =>
      simp only [hV] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
      exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
  | lit _ =>
      simp only [hV] at hOk
      obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
      exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
  | ctor i _ =>
      simp only [hV] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      by_cases hRef : i.isRef = true
      · simp only [hRef, ↓reduceIte] at hOk
        obtain ⟨_, _, hOk⟩ := bind_success hOk
        obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
        exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
      · simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨_, _, hOk⟩ := bind_success hOk
        obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
        exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
  | oproj _ _ =>
      simp only [hV] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
      exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
  | uproj _ _ =>
      simp only [hV] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
      exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
  | sproj _ _ _ =>
      simp only [hV] at hOk
      cases t with
      | scalar _ =>
          simp only at hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
          exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOk
  | box _ _ =>
      simp only [hV] at hOk
      obtain ⟨v, _, hOk⟩ := bind_success hOk
      cases v with
      | scalar sv =>
          simp only at hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          by_cases hTag : sv.type.boxIsTagged a = true
          · simp only [hTag, ↓reduceIte] at hOk
            obtain ⟨_, _, hOk⟩ := bind_success hOk
            obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
            exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
          · simp only [hTag, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
            exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOk
  | unbox _ =>
      simp only [hV] at hOk
      cases t with
      | scalar _ =>
          simp only at hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
          exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
      | _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOk
  | isShared _ =>
      simp only [hV] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨⟨h', _⟩, _, hCont⟩ := bind_success hOk
      exact noInitFrame_continueLet (st := { st with rt.heap := h' }) hFrames hCont
  | const _ _ h => nomatch h

private theorem noInitFrame_runCode {a : WordSize} {m : Spec.Module}
    {policy : Spec.ExclusivityPolicy a}
    {st next : Spec.State a} {s : Spec.Scope a} {body : Spec.Code}
    (hFrames : ∀ f ∈ st.frames, ∀ name kind rest entry args, f ≠ .init name kind rest entry args)
    (hOk : Spec.runCode m policy st s body = .ok next) :
    NoInitFrame next := by
  cases body with
  | «let» d k =>
      exact noInitFrame_evalLet hFrames hOk
  | jp d k =>
      simp only [Spec.runCode, pure, Except.pure, Except.ok.injEq] at hOk
      subst next
      exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
  | jmp j args =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      simp only [pure, Except.pure, Except.ok.injEq] at hOk
      subst next
      exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
  | «return» x =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨v, _, hOk⟩ := bind_success hOk
      cases hRes : s.result with
      | none =>
          simp only [hRes, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at hOk
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
      | some t =>
          simp only [hRes] at hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          simp only [pure, Except.pure, Except.ok.injEq] at hOk
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
  | unreach _ =>
      simp [Spec.runCode, throw, throwThe, MonadExceptOf.throw] at hOk
  | cases cs =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨discr, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨alt, _, hOk⟩ := bind_success hOk
      cases alt with
      | alt _ _ _ | default _ =>
          simp only [pure, Except.pure, Except.ok.injEq] at hOk
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
      | ctorAlt info _ =>
          simp only at hOk
          by_cases hRef : info.isRef = true
          · simp only [hRef, ↓reduceIte] at hOk
            obtain ⟨_, _, hOk⟩ := bind_success hOk
            simp only [pure, Except.pure, Except.ok.injEq] at hOk
            subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
          · simp only [hRef, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
              Except.ok.injEq] at hOk
            subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
  | inc x n check persistent k =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      by_cases hp : persistent = true
      · simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hOk
        subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨_, _, hOk⟩ := bind_success hOk
        obtain ⟨_, _, hOk⟩ := bind_success hOk
        simp only [pure, Except.pure, Except.ok.injEq] at hOk
        subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
  | dec x n check persistent count k =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      by_cases hp : persistent = true
      · simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hOk
        subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨_, _, hOk⟩ := bind_success hOk
        obtain ⟨_, _, hOk⟩ := bind_success hOk
        simp only [pure, Except.pure, Except.ok.injEq] at hOk
        subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
  | del x k =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨v, _, hOk⟩ := bind_success hOk
      cases v with
      | erased =>
          simp only [pure, Except.pure, Except.ok.injEq] at hOk
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
      | object _ | scalar _ =>
          simp only at hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨c, _, hOk⟩ := bind_success hOk
          cases hObj : c.object with
          | ctor _ =>
              simp only [hObj] at hOk
              obtain ⟨_, _, hOk⟩ := bind_success hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hOk
              subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
          | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hOk
  | oset x i y k =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨v, _, hOk⟩ := bind_success hOk
      cases v with
      | scalar _ => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOk
      | object _ | erased =>
          simp only at hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          simp only [pure, Except.pure, Except.ok.injEq] at hOk
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
  | uset x i y k =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨v, _, hOk⟩ := bind_success hOk
      cases v with
      | scalar s =>
          cases s with
          | usize _ =>
              simp only at hOk
              obtain ⟨_, _, hOk⟩ := bind_success hOk
              obtain ⟨_, _, hOk⟩ := bind_success hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hOk
              subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at hOk
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at hOk
  | sset x i off y ty k =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨v, _, hOk⟩ := bind_success hOk
      cases v with
      | scalar _ =>
          simp only at hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          simp only [pure, Except.pure, Except.ok.injEq] at hOk
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
      | _ => simp [throw, throwThe, MonadExceptOf.throw] at hOk
  | setTag x n k =>
      unfold Spec.runCode at hOk; dsimp only at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      simp only [pure, Except.pure, Except.ok.injEq] at hOk
      subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
  | «fun» _ _ h => nomatch h

private theorem noInitFrame_invoke {a : WordSize} {m : Spec.Module}
    {oracle : Spec.ExternalOracle a}
    {st next : Spec.State a} {f : Name} {args : Array (Spec.Value a)}
    (hFrames : ∀ fr ∈ st.frames, ∀ name kind rest entry args, fr ≠ .init name kind rest entry args)
    (hOk : Spec.invoke m oracle st f args = .ok next) :
    NoInitFrame next := by
  unfold Spec.invoke at hOk
  obtain ⟨d, _, hOk⟩ := bind_success hOk
  obtain ⟨env, _, hOk⟩ := bind_success hOk
  obtain ⟨result, _, hOk⟩ := bind_success hOk
  have hAfterFrames : ∀ (frames' : List (Spec.Frame a)),
      (∀ fr ∈ frames', ∀ name kind rest entry args, fr ≠ .init name kind rest entry args) →
      ((match d.value with
       | .code body =>
           pure { st with control := .code { env, result := some result } body, frames := frames' }
       | .extern attr => do
           let args' ← d.params.mapM fun p => Spec.need (env.lookup p.fvarId)
           let req := Spec.Request.mk f d.params result args' (m.metaOf f).publicIO attr (m.metaOf f).resultMode
           let (rt, v) ← Spec.external oracle req st.rt
           return ⟨.ret v (m.metaOf f).resultMode, frames', rt⟩) : Spec.Exec (Spec.State a)) = .ok next →
      NoInitFrame next := by
    intro frames' hFr' hVal
    cases hDV : d.value with
    | code body =>
        simp only [hDV, pure, Except.pure, Except.ok.injEq] at hVal
        subst next
        exact ⟨hFr', fun _ _ _ h => nomatch h⟩
    | extern attr =>
        simp only [hDV] at hVal
        obtain ⟨_, _, hVal⟩ := bind_success hVal
        obtain ⟨⟨rt', v'⟩, _, hVal⟩ := bind_success hVal
        simp only [pure, Except.pure, Except.ok.injEq] at hVal
        subst next
        exact ⟨hFr', fun _ _ _ h => nomatch h⟩
  cases hIC : (m.metaOf f).initClass with
  | regular =>
      simp only [hIC] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hOk
      exact hAfterFrames st.frames hFrames hOk
  | simpleGround =>
      simp only [hIC] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hOk
      exact hAfterFrames (.ground :: st.frames)
        (noInitFrame_cons_ne (fun _ _ _ _ _ h => nomatch h) hFrames) hOk
  | closedLazy =>
      simp only [hIC] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      cases hLook : st.rt.globals.lookup f with
      | some v =>
          simp only [hLook, pure, Except.pure, Except.ok.injEq] at hOk
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
      | none =>
          simp only [hLook] at hOk
          have hNotIo : (DeclInitClass.closedLazy == DeclInitClass.ioInit) = false := rfl
          simp only [hNotIo, Bool.false_eq_true, ↓reduceIte] at hOk
          obtain ⟨_, _, hOk⟩ := bind_success hOk
          simp only [pure, Except.pure, Bind.bind, Except.bind] at hOk
          exact hAfterFrames (.cache f :: st.frames)
            (noInitFrame_cons_ne (fun _ _ _ _ _ h => nomatch h) hFrames) hOk
  | ioInit =>
      simp only [hIC] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      cases hLook : st.rt.globals.lookup f with
      | some v =>
          simp only [hLook, pure, Except.pure, Except.ok.injEq] at hOk
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
      | none =>
          have hIsIo : (DeclInitClass.ioInit == DeclInitClass.ioInit) = true := rfl
          simp [hLook, hIsIo, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOk
  | initEffect | moduleInit =>
      simp only [hIC] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      simp only [pure, Except.pure, Bind.bind, Except.bind] at hOk
      exact hAfterFrames st.frames hFrames hOk

private theorem noInitFrame_applyClosure {a : WordSize} {m : Spec.Module}
    {st next : Spec.State a} {v : Spec.Value a} {args : Array (Spec.Value a)}
    (hFrames : ∀ fr ∈ st.frames, ∀ name kind rest entry args, fr ≠ .init name kind rest entry args)
    (hOk : Spec.applyClosure m st v args = .ok next) :
    NoInitFrame next := by
  unfold Spec.applyClosure at hOk
  obtain ⟨_, _, hOk⟩ := bind_success hOk
  obtain ⟨c, _, hOk⟩ := bind_success hOk
  cases hObj : c.object with
  | closure f arity fixed =>
      simp only [hObj] at hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      obtain ⟨_, _, hOk⟩ := bind_success hOk
      have hAfterH : ∀ (h : Spec.Heap a),
          ((if (fixed ++ args).size < arity then
              let (heap, w) := Spec.alloc h (.closure f arity (fixed ++ args))
              pure { st with control := .ret w, rt.heap := heap }
            else
              let frames := if arity < (fixed ++ args).size then
                .apply ((fixed ++ args).extract arity (fixed ++ args).size) :: st.frames
                else st.frames
              pure { st with
                control := .call f ((fixed ++ args).extract 0 arity),
                frames := frames,
                rt.heap := h }) : Spec.Exec (Spec.State a)) = .ok next →
          NoInitFrame next := by
        intro h hEq
        by_cases hLt : (fixed ++ args).size < arity
        · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hEq
          subst next; exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
        · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hEq
          subst next
          refine ⟨?_, fun _ _ _ h => nomatch h⟩
          by_cases hGt : arity < (fixed ++ args).size
          · simp only [hGt, ↓reduceIte]
            exact noInitFrame_cons_ne (fun _ _ _ _ _ h => nomatch h) hFrames
          · simp only [hGt, ↓reduceIte]; exact hFrames
      by_cases hExcl : c.exclusive = true
      · simp only [hExcl, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind] at hOk
        exact hAfterH _ hOk
      · simp only [hExcl, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨_, _, hOk⟩ := bind_success hOk
        obtain ⟨h', _, hOk⟩ := bind_success hOk
        exact hAfterH h' hOk
  | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hOk

private theorem noInitFrame_step {a : WordSize} {m : Spec.Module}
    {policy : Spec.ExclusivityPolicy a} {oracle : Spec.ExternalOracle a}
    {s s' : Spec.State a}
    (hInv : NoInitFrame s)
    (hStep : Spec.step m policy oracle s = .inr s') :
    NoInitFrame s' := by
  obtain ⟨hFrames, hCtrl⟩ := hInv
  unfold Spec.step at hStep
  cases hAdv : Spec.advance m policy oracle s with
  | error err => cases err <;> simp [hAdv] at hStep
  | ok res =>
      rw [hAdv] at hStep
      cases res with
      | inl _ => cases hStep
      | inr next =>
          have hEq : next = s' := Sum.inr.inj hStep
          subst hEq
          cases s with
          | mk ctrl frames rt =>
              dsimp only at hFrames hCtrl
              cases ctrl with
              | «initialize» ns e xs =>
                  have hNil : ns = [] := hCtrl ns e xs rfl
                  subst hNil
                  simp [Spec.advance, Spec.initNext, pure, Except.pure, Bind.bind, Except.bind] at hAdv
                  subst next
                  exact ⟨hFrames, fun _ _ _ h => nomatch h⟩
              | call f xs =>
                  unfold Spec.advance at hAdv; dsimp only at hAdv
                  obtain ⟨sNext, hInvOk, hEqN⟩ := bind_success hAdv
                  simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEqN
                  subst sNext
                  exact noInitFrame_invoke hFrames hInvOk
              | apply v xs =>
                  unfold Spec.advance at hAdv; dsimp only at hAdv
                  obtain ⟨sNext, hAppOk, hEqN⟩ := bind_success hAdv
                  simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEqN
                  subst sNext
                  exact noInitFrame_applyClosure hFrames hAppOk
              | code sc body =>
                  unfold Spec.advance at hAdv; dsimp only at hAdv
                  obtain ⟨sNext, hRunOk, hEqN⟩ := bind_success hAdv
                  simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEqN
                  subst sNext
                  exact noInitFrame_runCode hFrames hRunOk
              | ret v _ =>
                  cases frames with
                  | nil =>
                      unfold Spec.advance at hAdv; dsimp only at hAdv
                      obtain ⟨_, _, hEqN⟩ := bind_success hAdv
                      simp [pure, Except.pure] at hEqN
                  | cons fr rest =>
                      have hRest : ∀ f ∈ rest, ∀ n k rs e xs, f ≠ .init n k rs e xs :=
                        fun f hf => hFrames f (List.mem_cons_of_mem _ hf)
                      cases fr with
                      | bind sc x t k =>
                          unfold Spec.advance at hAdv; dsimp only at hAdv
                          obtain ⟨sNext, hContOk, hEqN⟩ := bind_success hAdv
                          simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEqN
                          subst sNext
                          exact noInitFrame_continueLet hRest hContOk
                      | apply _ =>
                          simp only [Spec.advance, pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hAdv
                          subst next
                          exact ⟨hRest, fun _ _ _ h => nomatch h⟩
                      | ground =>
                          unfold Spec.advance at hAdv; dsimp only at hAdv
                          obtain ⟨_, _, hEqN⟩ := bind_success hAdv
                          simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEqN
                          subst next
                          exact ⟨hRest, fun _ _ _ h => nomatch h⟩
                      | cache _ =>
                          unfold Spec.advance at hAdv; dsimp only at hAdv
                          obtain ⟨_, _, hEqN⟩ := bind_success hAdv
                          simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEqN
                          subst next
                          exact ⟨hRest, fun _ _ _ h => nomatch h⟩
                      | init n k rs e xs =>
                          exact False.elim (hFrames (.init n k rs e xs) List.mem_cons_self n k rs e xs rfl)

/-- **Unreachability of `Spec.Frame.init` under `Accepted`:**
For any Tier-1 `Accepted` module `mod` and entry `entry`, `mod.initOrder = []` and at every
time `n`, NO `Spec.Frame.init` frame is EVER pushed or reached. Consequently, `GeneralFrameV2`
needs no `.init` constructor. -/
theorem init_frame_unreachable_of_accepted
    {mod : Spec.Module} {entry : Name}
    (hAcc : Accepted mod entry)
    (policy : Spec.ExclusivityPolicy .bits32) (oracle : Spec.ExternalOracle .bits32)
    (args : Array (Spec.Value .bits32)) (rt : Spec.Runtime .bits32) :
    ∀ (n : Nat) (s : Spec.State .bits32),
      Spec.atTime mod policy oracle (Spec.start mod entry args rt) n = .inr s →
      NoInitFrame s := by
  have hInitNil : mod.initOrder = [] := (accepted_start hAcc).2
  intro n
  induction n with
  | zero =>
      intro s hs
      simp only [Spec.atTime, Spec.start, Sum.inr.injEq] at hs
      subst s
      refine ⟨(fun _ h => nomatch h), fun rest e xs h => ?_⟩
      cases h; exact hInitNil
  | succ k ih =>
      intro s hs
      rw [Spec.atTime] at hs
      cases hPrev : Spec.atTime mod policy oracle (Spec.start mod entry args rt) k with
      | inl _ => simp [hPrev] at hs
      | inr sPrev =>
          rw [hPrev] at hs
          exact noInitFrame_step (ih sPrev hPrev) hs

/-! ## 3. `GeneralFrameV2`: `.erasedBind`, `cacheTop`, `cacheBind`, `cacheNested` -/

/-- Wasm publication sequence for a lazy-cache slot: call host `cacheSet`, write value global
`2 * slot + 1`, then set initialized flag `2 * slot := 1`. Matches `CacheSite.continuation`
and `ExportRoutingRefinement.Slot.publish` identically. -/
def cachePublishProg (setId slot : Nat) : Wasm.Program :=
  [.call setId, .globalSet (2 * slot + 1), .const 1, .globalSet (2 * slot)]

/-- Wasm cached-export return sequence: read value global `2 * slot + 1` and return.
Matches `ExportRoutingRefinement.Slot.read` identically. -/
def cacheReadRetProg (slot : Nat) : Wasm.Program :=
  [.globalGet (2 * slot + 1), .ret]

/-- The initializer slot and concrete import index for its publication. -/
structure CacheSlotRef (art : HostedArtifact) (name : Name) (slot : Nat)
    (kind : AbiKind) (setId : Nat) : Prop where
  slotAt : art.symbolic.initializers[slot]? = some name
  setCall : callIndex? art.symbolic (.runtime (.cacheSet name kind)) = some setId

/-- The continuations carried by the custom part of `GeneralFrameStackRel`.

* `erasedBind` resumes a caller expecting an erased value.
* `cacheTop` returns through the exported guard's publication and read.
* `cacheBind` returns through the inline guard and a local write.
* `cacheNested` retains both continuations if the inline guard calls a routed
  wrapper for the same slot. -/
inductive GeneralFrameV2
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl)) :
    List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop where
  | erasedBind
      {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerJoinsCtx : Fir.Wasm.JoinPoints} {callerCheckLabels : List Fir.Wasm.LabelTarget}
      {callerFlow : Flow} {callerSc : Spec.Scope .bits32} {y : FVarId}
      {callerResTy : ImpureType} {yIdx : Nat}
      {restCode : List Instruction} {restProg callerOuter : Wasm.Program}
      {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {callerRetKind ky : AbiKind}
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerCompiled : compileCode
        { program := mod.program
          localKinds := callerFn.params.toList ++ callerFn.locals.toList
          joins := callerJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked :
        checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
          (some []) restCode = .ok callerFlow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : AbiKind.erased.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerHygiene : ImpureHygiene.BinderNamesUnique
        (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
          (y :: ImpureHygiene.codeBinders tail)))
      (callerLabelStack : LabelStackRel mod art.symbolic callerFn caches closureCands
        callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
        callerSc.env callerCheckLabels callerFlow)
      (amExt : amSaved.Extends am)
      (tailStack : GeneralFrameStackRel mod art caches closureCands
        (GeneralFrameV2 mod art caches closureCands) sRest wRest amSaved callerRetKind) :
      GeneralFrameV2 mod art caches closureCands
        (.bind callerSc y .erased tail :: sRest)
        (.call 1 [] callerLs (.localSet yIdx :: (restProg ++ callerOuter)) ::
          (callerCurLabels ++ wRest))
        am .erased
  | cacheTop
      {name : Name} {slot setId : Nat} {kind : AbiKind}
      {decl : Spec.Decl} {evalTy : ImpureType}
      {guardLs : Wasm.Locals} {am : AddrMap}
      (slotRef : CacheSlotRef art name slot kind setId)
      (declMem : decl ∈ mod.program.decls)
      (declName : decl.name = name)
      (declLazy : (mod.metaOf name).initClass = .closedLazy)
      (declTy : ImpureType.ofExpr? decl.type = some evalTy)
      (guardEmpty : guardLs.values = []) :
      GeneralFrameV2 mod art caches closureCands
        [.cache name]
        [.call 1 [] guardLs (cachePublishProg setId slot),
         .label 0 [] (cacheReadRetProg slot)]
        am kind
  | cacheBind
      {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {name : Name} {slot setId : Nat} {kind : AbiKind}
      {decl : Spec.Decl} {evalTy : ImpureType}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerJoinsCtx : Fir.Wasm.JoinPoints} {callerCheckLabels : List Fir.Wasm.LabelTarget}
      {callerFlow : Flow} {callerSc : Spec.Scope .bits32} {y : FVarId}
      {letTy callerResTy : ImpureType} {yIdx : Nat}
      {restCode : List Instruction} {restProg callerOuter : Wasm.Program}
      {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {callerRetKind ky : AbiKind}
      (slotRef : CacheSlotRef art name slot kind setId)
      (declMem : decl ∈ mod.program.decls)
      (declName : decl.name = name)
      (declLazy : (mod.metaOf name).initClass = .closedLazy)
      (declTy : ImpureType.ofExpr? decl.type = some evalTy)
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerCompiled : compileCode
        { program := mod.program
          localKinds := callerFn.params.toList ++ callerFn.locals.toList
          joins := callerJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked :
        checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
          (some []) restCode = .ok callerFlow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : kind.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerEmpty : callerLs.values = [])
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerHygiene : ImpureHygiene.BinderNamesUnique
        (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
          (y :: ImpureHygiene.codeBinders tail)))
      (callerLabelStack : LabelStackRel mod art.symbolic callerFn caches closureCands
        callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
        callerSc.env callerCheckLabels callerFlow)
      (amExt : amSaved.Extends am)
      (tailStack : GeneralFrameStackRel mod art caches closureCands
        (GeneralFrameV2 mod art caches closureCands) sRest wRest amSaved callerRetKind) :
      GeneralFrameV2 mod art caches closureCands
        (.cache name :: .bind callerSc y letTy tail :: sRest)
        (.call 1 [] callerLs (cachePublishProg setId slot) ::
         .label 0 [] (.globalGet (2 * slot + 1) :: .localSet yIdx :: (restProg ++ callerOuter)) ::
         (callerCurLabels ++ wRest))
        am kind
  | cacheNested
      {sRest : List (Spec.Frame .bits32)} {wRest : List StructuredWasmFrame}
      {name : Name} {slot setId : Nat} {kind : AbiKind}
      {decl : Spec.Decl} {evalTy : ImpureType}
      {guardLs : Wasm.Locals}
      {callerDecl : Spec.Decl} {callerBody tail : Spec.Code}
      {callerFn : Fir.Wasm.Function} {callerLabels : LabelContext}
      {callerJoinsCtx : Fir.Wasm.JoinPoints} {callerCheckLabels : List Fir.Wasm.LabelTarget}
      {callerFlow : Flow} {callerSc : Spec.Scope .bits32} {y : FVarId}
      {letTy callerResTy : ImpureType} {yIdx : Nat}
      {restCode : List Instruction} {restProg callerOuter : Wasm.Program}
      {callerLs : Wasm.Locals} {callerCurLabels : List StructuredWasmFrame}
      {amSaved am : AddrMap} {callerRetKind ky : AbiKind}
      (slotRef : CacheSlotRef art name slot kind setId)
      (declMem : decl ∈ mod.program.decls)
      (declName : decl.name = name)
      (declLazy : (mod.metaOf name).initClass = .closedLazy)
      (declTy : ImpureType.ofExpr? decl.type = some evalTy)
      (guardEmpty : guardLs.values = [])
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerCompiled : compileCode
        { program := mod.program
          localKinds := callerFn.params.toList ++ callerFn.locals.toList
          joins := callerJoinsCtx
          cachedDeclarations := caches
          closureCandidates? := closureCands } tail = .ok restCode)
      (callerEmitted : instructions art.symbolic callerFn callerLabels restCode = .ok restProg)
      (callerRestChecked :
        checkInstructions (fnCheckContextWithLabels art.symbolic callerFn callerCheckLabels)
          (some []) restCode = .ok callerFlow)
      (callerYSlot : findFVar? (callerFn.params.toList ++ callerFn.locals.toList) y = some yIdx)
      (callerYKind : findLocalKind? (callerFn.params.toList ++ callerFn.locals.toList) y = some ky)
      (callerCompat : kind.leanCompatible ky = true)
      (callerNodup : ((callerFn.params.toList ++ callerFn.locals.toList).map fun r => r.fst.name).Nodup)
      (callerRetSound : ∀ ky' v, callerRetKind.leanCompatible ky' = true →
        v.matchesType callerResTy = true → ValueMatchesKind ky' v)
      (callerEmpty : callerLs.values = [])
      (callerImage : LocalImage amSaved callerSc (fun _ => True) callerFn callerLs)
      (callerKindSound : KindSound (callerFn.params.toList ++ callerFn.locals.toList) callerSc)
      (callerHygiene : ImpureHygiene.BinderNamesUnique
        (callerSc.env.map Prod.fst ++ callerSc.joins.map Prod.fst ++
          (y :: ImpureHygiene.codeBinders tail)))
      (callerLabelStack : LabelStackRel mod art.symbolic callerFn caches closureCands
        callerSc.result callerBody callerLabels callerCurLabels callerJoinsCtx callerSc.joins
        callerSc.env callerCheckLabels callerFlow)
      (amExt : amSaved.Extends am)
      (tailStack : GeneralFrameStackRel mod art caches closureCands
        (GeneralFrameV2 mod art caches closureCands) sRest wRest amSaved callerRetKind) :
      GeneralFrameV2 mod art caches closureCands
        (.cache name :: .bind callerSc y letTy tail :: sRest)
        (.call 1 [] guardLs (cachePublishProg setId slot) ::
         .label 0 [] (cacheReadRetProg slot) ::
         .call 1 [] callerLs (cachePublishProg setId slot) ::
         .label 0 [] (.globalGet (2 * slot + 1) :: .localSet yIdx :: (restProg ++ callerOuter)) ::
         (callerCurLabels ++ wRest))
        am kind

/-! ## 4. `AddrMap` Monotonicity & `.erasedBind` Push/Return Realization -/

/-- O(1) `AddrMap` monotonicity for `GeneralFrameV2`, discharging
`OpenStepObligations.customFrameMono` directly. -/
theorem GeneralFrameV2.mono
    {mod : Spec.Module} {art : HostedArtifact}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame}
    {am am' : AddrMap} {rk : AbiKind}
    (h : GeneralFrameV2 mod art caches closureCands sf wf am rk)
    (hExt : am.Extends am') :
    GeneralFrameV2 mod art caches closureCands sf wf am' rk := by
  cases h with
  | erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      exact .erasedBind
        (callerMem := a1) (callerCode := a2) (callerLowered := a3) (callerResults := a4)
        (callerTailSub := a5) (callerCheck := a6) (callerDeclTy := a7) (callerResEq := a8)
        (callerCompiled := a9) (callerEmitted := a10) (callerRestChecked := a11)
        (callerYSlot := a12) (callerYKind := a13) (callerCompat := a14) (callerNodup := a15)
        (callerRetSound := a16) (callerImage := a17) (callerKindSound := a18)
        (callerHygiene := a19) (callerLabelStack := a20) (amExt := amExt.trans hExt) tailStack
  | cacheTop s1 d1 d2 d3 d4 g1 =>
      exact .cacheTop s1 d1 d2 d3 d4 g1
  | cacheBind s1 d1 d2 d3 d4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 amExt tailStack =>
      exact .cacheBind s1 d1 d2 d3 d4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
        (amExt.trans hExt) tailStack
  | cacheNested s1 d1 d2 d3 d4 g1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 amExt tailStack =>
      exact .cacheNested s1 d1 d2 d3 d4 g1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
        (amExt.trans hExt) tailStack

/-- Exact instantiation of `PushesErasedBind` for `GeneralFrameV2`. -/
theorem generalFrameV2_pushesErasedBind
    (mod : Spec.Module) (art : HostedArtifact)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl)) :
    PushesErasedBind mod art caches closureCands
      (GeneralFrameV2 mod art caches closureCands) := by
  intro sf wf am rk hData
  cases hData with
  | mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
      exact .erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack

/-- Real push lemma for `GeneralFrameV2.erasedBind`: entering an internal `.erased`-returning
callee pushes `GeneralFrameV2.erasedBind` onto `GeneralFrameStackRel`. -/
theorem generalFrameV2_erasedCall_enter
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (hChecked : Spec.checkModule .bits32 mod = true)
    (hValid : validateModule art.symbolic = .ok ())
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands (GeneralFrameV2 mod art caches closureCands) budgetGuard input init am0 initial)
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg} {tail : Spec.Code}
    {calleeDecl : Spec.Decl} {calleeBody : Spec.Code}
    (hCalleeMem : calleeDecl ∈ mod.program.decls)
    (hCalleeVal : calleeDecl.value = .code calleeBody)
    (hEntry : GeneralInternalFuncEntry mod art caches closureCands calleeDecl calleeBody)
    (hBody : st.body = .let d tail)
    (hVal : d.value = .fap callee args)
    (hEmptyArgs : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hReg : (mod.metaOf callee).initClass = .regular)
    (hTyEr : ImpureType.ofExpr? d.type = some .erased)
    (hCalleeTyEr : ImpureType.ofExpr? calleeDecl.type = some .erased)
    (hErParamOk : ∀ (i : Nat) (p : Spec.Param) (a : Spec.Arg),
      calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → st.sc.arg a = .ok .erased) :
    Nonempty (GeneralStepOutcome st) :=
  erasedCall_enter_obligation hChecked hValid
    (generalFrameV2_pushesErasedBind mod art caches closureCands)
    st hCalleeMem hCalleeVal hEntry hBody hVal hEmptyArgs hFind hReg hTyEr hCalleeTyEr hErParamOk

/-- Real return lemma for `GeneralFrameV2.erasedBind`: returning `.erased` into a
`GeneralFrameV2.erasedBind` frame pops the Wasm call frame, binds `y` in the caller,
and resumes `tail` in `SimStateRel`. -/
theorem generalFrameV2_erasedBind_return
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      caches closureCands (GeneralFrameV2 mod art caches closureCands) budgetGuard input init am0 initial)
    {x : FVarId}
    (hBody : st.body = .return x)
    (hResEr : st.resTy = .erased)
    {sRest : List (Spec.Frame .bits32)}
    {callerSc : Spec.Scope .bits32} {y : FVarId} {tail : Spec.Code}
    (hSf : st.sFrames = .bind callerSc y .erased tail :: sRest)
    (hFrame : GeneralFrameV2 mod art caches closureCands st.sFrames st.restWasm st.am st.retKind)
    (hValErased : ∀ v, st.sc.get x = .ok v → v = .erased) :
    Nonempty (GeneralStepOutcome st) := by
  have hData : ErasedBindFrameData mod art caches closureCands
      (GeneralFrameV2 mod art caches closureCands) st.sFrames st.restWasm st.am st.retKind := by
    generalize hS : st.sFrames = sf at hFrame hSf ⊢
    generalize hW : st.restWasm = wf at hFrame ⊢
    generalize hA : st.am = am at hFrame ⊢
    generalize hR : st.retKind = rk at hFrame ⊢
    cases hFrame with
    | erasedBind a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack =>
        exact .mk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 amExt tailStack
    | cacheTop _ _ _ _ _ _ => cases hSf
    | cacheBind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hSf
    | cacheNested _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => cases hSf
  exact erasedBind_return_obligation
    (CustomFrame := GeneralFrameV2 mod art caches closureCands)
    (fun h hE => GeneralFrameV2.mono h hE) st hBody hResEr hData hValErased

/-! ## 5. Assemble the Remaining Open Cases and Consume `general_step` -/

/-- Build the open-step record from its remaining semantic cases. Direct-call fallback
uses the state’s own declaration lowering and the accepted path’s named-argument evidence. -/
noncomputable def generalFrameV2_openStepObligations
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (cachedCall : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial)
      (d : LCNF.LetDecl .impure) (callee : Name) (tail : Spec.Code),
      st.body = .let d tail → d.value = .fap callee #[] →
      st.rt.globals.lookup callee = none →
      Nonempty (GeneralStepOutcome st))
    (externalCall : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (attr : ExternAttrData),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl → calleeDecl.value = .extern attr →
      Nonempty (GeneralStepOutcome st))
    (cacheFrameReturn : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial)
      (x : FVarId),
      st.body = .return x →
      GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        st.sFrames st.restWasm st.am st.retKind →
      ¬ ErasedBindFrameData mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        st.sFrames st.restWasm st.am st.retKind →
      (∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) →
      Nonempty (GeneralStepOutcome st)) :
    OpenStepObligations mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial := by
  have hChecked : Spec.checkModule .bits32 mod = true := (accepted_start accepted).1
  refine {
    customFrameMono := fun h hExt => GeneralFrameV2.mono h hExt
    internalFunc? := internalFuncOfLower hChecked hLower hValid
    cachedCall := cachedCall
    externalCall := externalCall
    internalCallFallback := ?_
    customFrameReturn := ?_ }
  · intro st d callee args tail calleeDecl calleeBody hMem hCode hBody hVal hNonempty hFind hFall
    have hAlign : ∀ tDecl ky,
        ImpureType.ofExpr? d.type = some tDecl →
        findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some ky →
        (tDecl = .erased ↔ ky = .erased) := by
      intro tDecl ky hT hKy
      exact callerLetErasedAlign_of_lowerDecl hChecked st.declMem st.declCode st.lowered
        (hBody ▸ st.bodySub) hVal hT hKy
    have hSrcAt := st.sourceAt
    rw [hBody] at hSrcAt
    have hProducer : Spec.RC.KeptProducer mod st.sc d :=
      checked_representation accepted entryArgs owned admissible hSrcAt
    simp only [Spec.RC.KeptProducer, hVal] at hProducer
    exact internalCallFallback_obligation hChecked hLower hValid
      (generalFrameV2_pushesErasedBind mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      st d callee args tail calleeDecl calleeBody hMem hCode hBody hVal hNonempty hFind hAlign
      (fun i p a hP hA hEr => named_erased_argument hProducer.1 hFind hP hA hEr) hFall
  · intro st x hBody hFrame hReturn
    by_cases hData : ErasedBindFrameData mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        st.sFrames st.restWasm st.am st.retKind
    · have hRetEr : st.retKind = .erased := by
        generalize hS : st.sFrames = sf at hData ⊢
        generalize hW : st.restWasm = wf at hData ⊢
        generalize hA : st.am = am at hData ⊢
        generalize hR : st.retKind = rk at hData ⊢
        cases hData
        rfl
      have hResultsEr : st.fn.results = #[.erased] := by rw [st.results, hRetEr]
      have hResEr : st.resTy = .erased :=
        sourceErased_of_loweredErasedResult st.declCode st.declTy st.lowered hResultsEr
      have hValErased : ∀ v, st.sc.get x = .ok v → v = .erased := by
        intro v hGet
        obtain ⟨v', hGet', hMatches⟩ := hReturn
        have hEq : v = v' := Except.ok.inj (hGet.symm.trans hGet')
        subst v'
        rw [hResEr] at hMatches
        cases v with
        | erased => rfl
        | object ref =>
            cases ref with
            | heap loc =>
                simp only [Spec.Value.matchesType] at hMatches
                have hFalseObj : (ImpureType.erased == ImpureType.object) = false := rfl
                have hFalseTObj : (ImpureType.erased == ImpureType.tobject) = false := rfl
                simp [hFalseObj, hFalseTObj] at hMatches
            | tagged payload bound =>
                simp only [Spec.Value.matchesType] at hMatches
                have hFalseTag : (ImpureType.erased == ImpureType.tagged) = false := rfl
                have hFalseObj : (ImpureType.erased == ImpureType.tobject) = false := rfl
                simp [hFalseTag, hFalseObj] at hMatches
        | scalar value =>
            simp only [Spec.Value.matchesType] at hMatches
            have hFalse : (ImpureType.erased == ImpureType.scalar value.type) = false := by
              cases value.type <;> rfl
            simp [hFalse] at hMatches
      exact erasedBind_return_obligation
        (CustomFrame := GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        (fun h hExt => GeneralFrameV2.mono h hExt) (st := st) hBody hResEr hData hValErased
    · exact cacheFrameReturn st x hBody hFrame hData hReturn

/-- The frame proof consumes the general one-step theorem directly after filling the internal
fallback and erased-bind return cases. Only cache misses, externals, and cache-frame returns
remain as semantic inputs. -/
theorem generalFrameV2_general_step
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {closureTargets? : Option (Array Name)}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (hLower : Fir.Wasm.lowerWithClosureTargetFilter mod.program closureTargets? = .ok art.symbolic)
    (hValid : validateModule art.symbolic = .ok ())
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHosts art.symbolic = .ok hosts)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (owned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (cachedCall : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial)
      (d : LCNF.LetDecl .impure) (callee : Name) (tail : Spec.Code),
      st.body = .let d tail → d.value = .fap callee #[] →
      st.rt.globals.lookup callee = none →
      Nonempty (GeneralStepOutcome st))
    (externalCall : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (attr : ExternAttrData),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl → calleeDecl.value = .extern attr →
      Nonempty (GeneralStepOutcome st))
    (cacheFrameReturn : ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt
        (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        budgetGuard input init am0 initial)
      (x : FVarId),
      st.body = .return x →
      GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        st.sFrames st.restWasm st.am st.retKind →
      ¬ ErasedBindFrameData mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
        (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
          (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
        st.sFrames st.restWasm st.am st.retKind →
      (∃ v, st.sc.get x = .ok v ∧ v.matchesType st.resTy = true) →
      Nonempty (GeneralStepOutcome st))
    (st : SimStateRel mod entry art tables hosts services oracle tgt
      (cachedDeclarationNames mod.program)
      (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name)
      (GeneralFrameV2 mod art (cachedDeclarationNames mod.program)
        (closureTargets?.map fun names => mod.program.decls.filter fun target => names.contains target.name))
      budgetGuard input init am0 initial) :
    Nonempty (GeneralStepOutcome st) := by
  have hOpen := generalFrameV2_openStepObligations hLower hValid accepted admissible entryArgs owned
    cachedCall externalCall cacheFrameReturn
  exact general_step art accepted admissible resolved entryArgs owned hOpen st

end FirTalos.HostedSteps
