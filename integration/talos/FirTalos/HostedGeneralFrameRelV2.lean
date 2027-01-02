module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.HostedCallFrames
public import FirTalos.HostedGeneralInternalFallback
public import FirTalos.HostedGeneralErasure
import all FirTalos.HostedEntry
import all FirTalos.HostedBackend
import all FirTalos.HostedGeneralInternalFallback
import all Fir.Wasm.Lower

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
`generalFrameV2_general_step` in `HostedGeneralCases` are external calls and cache
publication. Its lowering premise describes the module before routing
and tail-call elimination.
-/

@[expose] public section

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

theorem sourceErased_of_loweredErasedResult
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

/-- The declared cache row and concrete import index for its publication. -/
structure CacheSlotRef (art : HostedArtifact) (name : Name) (slot : Nat)
    (kind : AbiKind) (setId : Nat) : Prop where
  slotAt : (cacheDeclarations art.symbolic)[slot]? = some (name, kind)
  setCall : callIndex? art.symbolic (.runtime (.cacheSet name kind)) = some setId

/-- The continuations carried by the custom part of `GeneralFrameStackRel`.

* `erasedBind` resumes a caller expecting an erased value
  (constructed by `HostedGeneralInternalFallback`).
* `cacheTop` returns through the exported guard's publication and read
  (constructed by routed export entry miss `ExportRoutingRefinementEntry`).
* `cacheBind` returns through the inline guard and a local write
  (constructed by `HostedGeneralColdCall`).
* `cacheNested` retains both continuations if the inline guard calls a routed
  wrapper for the same slot (constructed by routed inline double-publication miss).
* `apply` holds the frames of a closure call. It carries the facts about the apply functions of the module, so
  a return needs no premise about closures. -/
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
      (callerResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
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
      (declLazy : (mod.metaOf name).initClass = .simpleGround ∨
        (mod.metaOf name).initClass = .closedLazy)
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
      (declLazy : (mod.metaOf name).initClass = .simpleGround ∨
        (mod.metaOf name).initClass = .closedLazy)
      (declTy : ImpureType.ofExpr? decl.type = some evalTy)
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerLetKept : letTy ≠ .erased ∧ letTy ≠ .void)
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
      (declLazy : (mod.metaOf name).initClass = .simpleGround ∨
        (mod.metaOf name).initClass = .closedLazy)
      (declTy : ImpureType.ofExpr? decl.type = some evalTy)
      (guardEmpty : guardLs.values = [])
      (callerMem : callerDecl ∈ mod.program.decls)
      (callerCode : callerDecl.value = .code callerBody)
      (callerLowered : lowerDeclWithClosureCandidates mod.program caches closureCands callerDecl =
        .ok (some callerFn))
      (callerResults : callerResTy ≠ .void → callerFn.results = #[callerRetKind])
      (callerTailSub : SubCode tail callerBody)
      (callerCheck : ∃ g, Spec.Check.code g tail = .ok ())
      (callerDeclTy : ImpureType.ofExpr? callerDecl.type = some callerResTy)
      (callerResEq : callerSc.result = some callerResTy)
      (callerLetKept : letTy ≠ .erased ∧ letTy ≠ .void)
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

  | apply
      {sf : List (Spec.Frame .bits32)} {wf : List StructuredWasmFrame} {am : AddrMap} {kind : AbiKind}
      (facts : ApplyFacts mod art caches closureCands (closureCands.getD mod.program.decls))
      (frame : ApplyFrame mod art caches closureCands
        (GeneralFrameStackRel mod art caches closureCands (GeneralFrameV2 mod art caches closureCands)) sf wf am kind) :
      GeneralFrameV2 mod art caches closureCands sf wf am kind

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
  | cacheBind s1 d1 d2 d3 d4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 amExt tailStack =>
      exact .cacheBind s1 d1 d2 d3 d4 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        (amExt.trans hExt) tailStack
  | cacheNested s1 d1 d2 d3 d4 g1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 amExt tailStack =>
      exact .cacheNested s1 d1 d2 d3 d4 g1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22
        (amExt.trans hExt) tailStack
  | apply facts frame => exact .apply facts (frame.mono hExt)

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

end FirTalos.HostedSteps
