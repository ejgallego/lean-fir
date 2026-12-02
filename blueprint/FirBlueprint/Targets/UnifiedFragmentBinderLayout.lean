import FirBlueprint.Targets.UnifiedFragmentLowering

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete FirTalos.Correctness
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open Fir.LeanIR.ImpureHygiene

namespace FirBlueprint.Targets.UnifiedFragment

private abbrev names (rows : LocalKinds) := rows.map (·.1.name)

/-- Raw join parameters and effective let binders occupy disjoint names. The
raw row supplies a slot only when the effective row has no override. -/
private structure RowsAgree (bindings raw updates : LocalKinds) : Prop where
  unique : (names raw).Nodup
  effective : ∀ row ∈ updates, findLocalKind? bindings row.1 = some row.2
  original : ∀ row ∈ raw, row.1.name ∉ names updates → findLocalKind? bindings row.1 = some row.2

private theorem updateSubset {program code raw updates}
    (hr : collectLocalKindInsertions code = .ok raw)
    (hu : collectEffectiveLocalKindUpdates program code = .ok updates) :
    names updates ⊆ names raw := by
  simpa [names, List.map_map, Function.comp_def] using
    ((collectEffectiveLocalKindUpdates_names_sublist _ _ _ _ hr hu).map FVarId.name).subset

private theorem RowsAgree.split {bs r₁ r₂ u₁ u₂}
    (rows : RowsAgree bs (r₁ ++ r₂) (u₁ ++ u₂))
    (left : names u₁ ⊆ names r₁) (right : names u₂ ⊆ names r₂) :
    RowsAgree bs r₁ u₁ ∧ RowsAgree bs r₂ u₂ := by
  have unique := rows.unique
  rw [names, List.map_append, List.nodup_append] at unique
  refine ⟨⟨unique.1, fun p h => rows.effective p (List.mem_append_left _ h), ?_⟩,
    ⟨unique.2.1, fun p h => rows.effective p (List.mem_append_right _ h), ?_⟩⟩
  · intro p hp fresh
    apply rows.original p (List.mem_append_left _ hp)
    rw [names, List.map_append, List.mem_append]
    rintro (hit | hit)
    · exact fresh hit
    · exact unique.2.2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩) _ (right hit) rfl
  · intro p hp fresh
    apply rows.original p (List.mem_append_right _ hp)
    rw [names, List.map_append, List.mem_append]
    rintro (hit | hit)
    · exact unique.2.2 _ (left hit) _ (List.mem_map.mpr ⟨p, hp, rfl⟩) rfl
    · exact fresh hit

/-- The compiler's binding table restricted to a residual source expression. -/
def BinderLayout (program : ImpureProgram) (bindings : LocalKinds) (code : LCNF.Code .impure) : Prop :=
  ∃ raw updates, collectLocalKindInsertions code = .ok raw ∧
    collectEffectiveLocalKindUpdates program code = .ok updates ∧ RowsAgree bindings raw updates

theorem BinderLayout.ofDeclaration {program entry ctx code symbolic fn target hosts}
    (src : UnifiedProgram program entry)
    (spec : ConcreteSupportedFunction program ctx code symbolic fn target hosts) :
    BinderLayout program (functionBindings fn) code := by
  have member : spec.sourceDeclaration ∈ program.decls.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some spec.sourceDeclarationFound)
  obtain ⟨ps, raw, updates, ls, hps, hr, hu, hl, kinds⟩ := unifiedDeclarationBinderKinds src member spec.sourceDeclarationBody
  obtain ⟨row⟩ := spec.loweredInternalDeclaration
  have psEq := Except.ok.inj (row.paramsAdded.symm.trans hps)
  have rawEq : row.rawBodyLocals = applyLocalKindInsertions [] raw := by
    have r := row.localsCollected
    simpa [collectLocals, hr, Bind.bind, Except.bind, pure, Except.pure] using r.symm
  have lsEq := Except.ok.inj (row.localsRefined.symm.trans (rawEq ▸ hl))
  have bindings : functionBindings fn = ps.reverse ++ ls.reverse := by simp [functionBindings, row.sourceFunctionEq, psEq, lsEq]
  rw [bindings]
  have hygienic := declHygienic_binderNamesUnique
    (Array.all_eq_true'.mp src.supported.impureHygienic _ (Array.mem_toList_iff.mp member))
  simp only [declBinders, spec.sourceDeclarationBody] at hygienic
  refine ⟨raw, updates, hr, hu, ⟨?_, fun (id,k) h => kinds id k (.inl h), ?_⟩⟩
  · have unique := (hygienic.right_of_append.sublist (collectLocalKindInsertions_names_sublist _ _ hr))
    simpa [names, List.Nodup, List.pairwise_map, Function.comp_def] using unique
  · rintro ⟨id,k⟩ member fresh
    apply kinds id k (.inr ⟨member, ?_⟩)
    intro u mem same
    exact fresh (List.mem_map.mpr ⟨u, mem, same⟩)

theorem BinderLayout.letParts {program bindings decl tail kind}
    (layout : BinderLayout program bindings (.let decl tail))
    (selected : effectiveLetValueKind program decl = .ok kind) :
    findLocalKind? bindings decl.fvarId = some kind ∧ BinderLayout program bindings tail := by
  obtain ⟨raw, updates, hr, hu, rows⟩ := layout
  cases h₁ : letValueKind decl <;> cases h₂ : collectLocalKindInsertions tail <;>
    simp [collectLocalKindInsertions, h₁, h₂, Bind.bind, Except.bind, pure, Except.pure] at hr
  rename_i rawKind tailRaw
  cases h₃ : collectEffectiveLocalKindUpdates program tail <;>
    simp [collectEffectiveLocalKindUpdates, selected, h₃, Bind.bind, Except.bind, pure, Except.pure] at hu
  rename_i us
  subst raw updates
  have parts := RowsAgree.split (r₁ := [(decl.fvarId,rawKind)]) (u₁ := [(decl.fvarId, kind)]) rows
    (by simp [names]) (updateSubset h₂ h₃)
  exact ⟨parts.1.effective (decl.fvarId,kind) (by simp), _, _, h₂, h₃, parts.2⟩

private theorem paramMem {join ps rows} (compiled : collectJoinParamKindInsertions join ps = .ok rows) :
    ∀ p ∈ ps, ∀ k, checkedJoinParamKind join p = .ok k → (p.fvarId,k) ∈ rows := by
  induction ps generalizing rows with
  | nil => simp
  | cons p ps ih =>
    cases hk : checkedJoinParamKind join p <;> cases ht : collectJoinParamKindInsertions join ps <;>
      simp [collectJoinParamKindInsertions, hk, ht, Bind.bind, Except.bind, pure, Except.pure] at compiled
    subst rows
    intro q h k typed
    rcases List.mem_cons.mp h with rfl | tail
    · obtain rfl := Except.ok.inj (hk.symm.trans typed)
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ht q tail k typed)

theorem BinderLayout.joinParts {program bindings join tail}
    (layout : BinderLayout program bindings (.jp join tail)) :
    (∀ p ∈ join.params.toList, ∀ k, checkedJoinParamKind join p = .ok k →
      findLocalKind? bindings p.fvarId = some k) ∧
    BinderLayout program bindings join.value ∧ BinderLayout program bindings tail := by
  obtain ⟨raw, updates, hr, hu, rows⟩ := layout
  cases hp : collectJoinParamKindInsertions join join.params.toList <;>
    cases hb : collectLocalKindInsertions join.value <;> cases ht : collectLocalKindInsertions tail <;>
    simp [collectLocalKindInsertions, hp, hb, ht, Bind.bind, Except.bind, pure, Except.pure] at hr
  rename_i ps rb rt
  cases hb' : collectEffectiveLocalKindUpdates program join.value <;>
    cases ht' : collectEffectiveLocalKindUpdates program tail <;>
    simp [collectEffectiveLocalKindUpdates, hb', ht', Bind.bind, Except.bind, pure, Except.pure] at hu
  rename_i ub ut
  subst raw updates
  have tailParts := RowsAgree.split (r₁ := ps ++ rb) (r₂ := rt) (u₁ := ub) (u₂ := ut)
    (by simpa only [List.append_assoc] using rows : RowsAgree bindings ((ps ++ rb) ++ rt) (ub ++ ut))
    (fun _ h => by simpa [names] using List.mem_append_right (names ps) (updateSubset hb hb' h)) (updateSubset ht ht')
  have bodyParts := RowsAgree.split (r₁ := ps) (r₂ := rb) (u₁ := []) (u₂ := ub) tailParts.1
    (by simp [names]) (updateSubset hb hb')
  exact ⟨fun p mem k hk => bodyParts.1.original _ (paramMem hp p mem k hk) (by simp [names]),
    ⟨_, _, hb, hb', bodyParts.2⟩, ⟨_, _, ht, ht', tailParts.2⟩⟩

private theorem altUpdateSubset (alts : List (LCNF.Alt .impure)) {program raw updates}
    (hr : collectLocalKindInsertionsAlts alts = .ok raw)
    (hu : collectEffectiveLocalKindUpdatesAlts program alts = .ok updates) :
    names updates ⊆ names raw := by
  induction alts generalizing raw updates with
  | nil =>
    simp [collectEffectiveLocalKindUpdatesAlts] at hu
    subst updates
    simp [names]
  | cons a rest ih =>
    cases ha : collectLocalKindInsertions a.getCode <;> cases ht : collectLocalKindInsertionsAlts rest <;>
      simp [collectLocalKindInsertionsAlts, ha, ht, Bind.bind, Except.bind, pure, Except.pure] at hr
    cases ha' : collectEffectiveLocalKindUpdates program a.getCode <;>
      cases ht' : collectEffectiveLocalKindUpdatesAlts program rest <;>
      simp [collectEffectiveLocalKindUpdatesAlts, ha', ht', Bind.bind, Except.bind, pure, Except.pure] at hu
    subst raw updates
    simp only [names, List.map_append]
    intro n h
    rcases List.mem_append.mp h with left | right
    · exact List.mem_append_left _ (updateSubset ha ha' left)
    · exact List.mem_append_right _ (ih ht ht' right)

theorem BinderLayout.caseAlternative {program bindings cases} {alt : LCNF.Alt .impure}
    (layout : BinderLayout program bindings (.cases cases)) (member : alt ∈ cases.alts.toList) :
    BinderLayout program bindings alt.getCode := by
  obtain ⟨raw, updates, hr, hu, rows⟩ := layout
  rw [collectLocalKindInsertions] at hr
  rw [collectEffectiveLocalKindUpdates] at hu
  generalize cases.alts.toList = alts at hr hu member
  induction alts generalizing raw updates with
  | nil => cases member
  | cons a rest ih =>
    cases ha : collectLocalKindInsertions a.getCode <;> cases ht : collectLocalKindInsertionsAlts rest <;>
      simp [collectLocalKindInsertionsAlts, ha, ht, Bind.bind, Except.bind, pure, Except.pure] at hr
    cases ha' : collectEffectiveLocalKindUpdates program a.getCode <;>
      cases ht' : collectEffectiveLocalKindUpdatesAlts program rest <;>
      simp [collectEffectiveLocalKindUpdatesAlts, ha', ht', Bind.bind, Except.bind, pure, Except.pure] at hu
    subst raw updates
    have parts := rows.split (updateSubset ha ha') (altUpdateSubset _ ht ht')
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_, _, ha, ha', parts.1⟩
    · exact ih _ _ parts.2 ht ht' tail

open Fir.LeanIR.Impure
open private joinScope? from FirBlueprint.Contracts.UnifiedFragment
open private checkedJoinParam_of_selected abiOfUnified from FirBlueprint.Targets.UnifiedFragmentLowering

private theorem joinLookup {joins : JoinEnv} (id : FVarId) :
    Fir.LeanIR.Impure.findJoinPoint? joins id = Fir.Wasm.findJoinPoint? joins id := by
  induction joins with
  | nil => rfl
  | cons row rest ih => cases row; simp [Fir.LeanIR.Impure.findJoinPoint?, Fir.Wasm.findJoinPoint?, ih]

private theorem joinMember {joins : JoinEnv} {id join}
    (found : Fir.Wasm.findJoinPoint? joins id = some join) :
    ∃ row ∈ joins, row.1.name = id.name ∧ row.2 = join := by
  induction joins with
  | nil => cases found
  | cons row rest ih =>
    obtain ⟨j, decl⟩ := row
    by_cases same : j.name = id.name
    · simp [Fir.Wasm.findJoinPoint?, same] at found
      exact ⟨_, .head _, same, found⟩
    · obtain ⟨row, mem, named, eq⟩ := ih (by simpa [Fir.Wasm.findJoinPoint?, same] using found)
      exact ⟨row, List.mem_cons_of_mem _ mem, named, eq⟩

private def JoinSlots (ctx : Context) (decl : LCNF.FunDecl .impure) : Prop :=
  (decl.params.toList.map (·.fvarId.name)).Nodup ∧ ∀ p ∈ decl.params.toList, ∀ k,
    checkedJoinParamKind decl p = .ok k → getLocal ctx p.fvarId = .ok (.localGet p.fvarId, k)

/-- Static information for the body induction. A join's own label is visible
in its continuation and omitted from its body by source admission. -/
structure PreparedBody (program : ImpureProgram) (ctx : Context) (scope : LocalKinds)
    (joins : JoinEnv) (result : AbiKind) (code : LCNF.Code .impure) : Prop where
  checked : checkUnifiedCode program scope joins result code = true
  validated : ∃ vs expected facts sharing, ConcreteStructuredValidationFocus program vs scope expected facts sharing code
  aligned : ConcreteStructuredValidationLocalsAgree ctx scope
  binders : BinderLayout program ctx.localKinds code
  unique : (codeBinders code).Pairwise fun a b => a.name ≠ b.name
  visible : ∀ {id j}, Fir.Wasm.findJoinPoint? joins id = some j → Fir.Wasm.findJoinPoint? ctx.joins id = some j
  active : ∀ row ∈ joins, JoinSlots ctx row.2
  fresh : ∀ b ∈ codeBinders code, ∀ row ∈ joins, b.name ≠ row.1.name

theorem PreparedBody.entry {program entry ctx code symbolic fn target hosts}
    (src : UnifiedProgram program entry)
    (spec : ConcreteSupportedFunction program ctx code symbolic fn target hosts) :
    ∃ scope, PreparedBody program ctx scope [] spec.sourceResultKind code := by
  have member : spec.sourceDeclaration ∈ program.decls.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some spec.sourceDeclarationFound)
  obtain ⟨scope, pars, valid⟩ := spec.rootValidation rfl
  have declaration := src.declarations _ member
  rw [checkUnifiedDecl, Bool.and_eq_true] at declaration
  have admitted := declaration.2
  cases h : unifiedAbi? spec.sourceDeclaration.type with
  | none => simp [h] at admitted
  | some k =>
    have checked : checkUnifiedCode program scope [] spec.sourceResultKind code = true := by
      simpa only [h, Option.any_some, spec.sourceDeclarationBody, pars, spec.sourceResultSelected] using admitted
    have read : ConcreteStructuredValidationLocalsAgree ctx scope := by
      obtain ⟨row⟩ := spec.loweredInternalDeclaration
      have ps := Except.ok.inj (row.paramsAdded.symm.trans (addSupportedDeclarationParams?_lowered pars))
      intro id kind found
      have old := findLocalKind?_reverse_eq_some (addSupportedDeclarationParams?_namesNodup pars) found
      have full : findLocalKind? (functionBindings fn) id = some kind := by
        simp only [functionBindings, row.sourceFunctionEq, List.toList_toArray, ps]
        exact findLocalKind?_append_eq_some old
      simp [getLocal, spec.localKindsExact, full]
    have unique := declHygienic_binderNamesUnique
      (Array.all_eq_true'.mp src.supported.impureHygienic _ (Array.mem_toList_iff.mp member))
    simp only [declBinders, spec.sourceDeclarationBody] at unique
    exact ⟨scope, checked, ⟨_, _, _, _, valid⟩, read,
      spec.localKindsExact.symm ▸ BinderLayout.ofDeclaration src spec, unique.right_of_append,
      by simp [Fir.Wasm.findJoinPoint?], by simp, by simp⟩

theorem PreparedBody.letParts {program ctx scope joins result decl tail}
    (ready : PreparedBody program ctx scope joins result (.let decl tail)) :
    ∃ declared kind, unifiedAbi? decl.type = some declared ∧ checkLet program scope declared decl.value = true ∧
      supportedLetDeclKind? program scope decl = some kind ∧
      getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, kind) ∧
      PreparedBody program ctx (insertLocal scope decl.fvarId kind) joins result tail := by
  have checked := ready.checked
  rw [checkUnifiedCode] at checked
  cases a : unifiedAbi? decl.type with
  | none => simp [a] at checked
  | some declared =>
    cases hk : supportedLetDeclKind? program scope decl with
    | none => simp [a, hk] at checked
    | some kind =>
      simp only [a, hk, Option.any_some, Bool.and_eq_true] at checked
      obtain ⟨slot, binder⟩ := ready.binders.letParts (supportedLetDeclKind?_effectiveLetValueKind hk)
      have get : getLocal ctx decl.fvarId = .ok (.localGet decl.fvarId, kind) := by simp [getLocal, slot]
      obtain ⟨_, _, _, _, valid⟩ := ready.validated
      obtain ⟨_, eq, tailValid⟩ := valid.let_eq
      obtain rfl := Option.some.inj (eq.symm.trans hk)
      have unique := ready.unique
      simp only [codeBinders, List.pairwise_cons] at unique
      exact ⟨_, _, rfl, checked.1, rfl, get, checked.2, ⟨_, _, _, _, tailValid⟩, ConcreteStructuredValidationLocalsAgree.insert ready.aligned get,
        binder, unique.2, ready.visible, ready.active,
        fun b mem => ready.fresh b (by simpa only [codeBinders] using List.mem_cons_of_mem decl.fvarId mem)⟩

private theorem joinScopeAgrees {locals bodyScope join ctx}
    (checked : joinScope? locals join = some bodyScope)
    (aligned : ConcreteStructuredValidationLocalsAgree ctx locals)
    (slots : ∀ p ∈ join.params.toList, ∀ k, checkedJoinParamKind join p = .ok k →
      findLocalKind? ctx.localKinds p.fvarId = some k) :
    ConcreteStructuredValidationLocalsAgree ctx bodyScope ∧
      join.params.foldlM (init := locals) (fun scope p => do
        let k ← joinParamAbiKind? join p
        some (insertLocal scope p.fvarId k)) = some bodyScope := by
  let step (scope : LocalKinds) (p : LCNF.Param .impure) : Option LocalKinds := do
    let _ ← unifiedAbi? p.type
    let k ← joinParamAbiKind? join p
    some (insertLocal scope p.fvarId k)
  change join.params.foldlM step locals = some bodyScope at checked
  rw [← Array.foldlM_toList] at checked ⊢
  generalize join.params.toList = ps at slots checked ⊢
  induction ps generalizing locals with
  | nil =>
    cases checked
    exact ⟨aligned, rfl⟩
  | cons p ps ih =>
    cases a : unifiedAbi? p.type <;> cases k : joinParamAbiKind? join p <;>
      simp [List.foldlM_cons, step, a, k] at checked
    have head := slots p (.head _) _ (checkedJoinParam_of_selected k)
    have next := ih (ConcreteStructuredValidationLocalsAgree.insert aligned (by simp [getLocal, head]))
      (fun p h => slots p (List.mem_cons_of_mem _ h)) checked
    exact ⟨next.1, by simpa [List.foldlM_cons, k] using next.2⟩

theorem PreparedBody.joinParts {program ctx scope joins result join tail}
    (ready : PreparedBody program ctx scope joins result (.jp join tail)) :
    let inner := {ctx with joins := (join.fvarId, join) :: ctx.joins}
    ∃ bodyScope, PreparedBody program inner bodyScope joins result join.value ∧
      PreparedBody program inner scope ((join.fvarId, join) :: joins) result tail := by
  obtain ⟨params, bodyBinders, tailBinders⟩ := ready.binders.joinParts
  have checked := ready.checked
  rw [checkUnifiedCode] at checked
  cases hs : joinScope? scope join with
  | none => simp [hs] at checked
  | some bodyScope =>
    simp only [hs, Option.any_some, Bool.and_eq_true] at checked
    have ⟨aligned, eq⟩ := joinScopeAgrees hs ready.aligned params
    obtain ⟨_, _, _, _, valid⟩ := ready.validated
    obtain ⟨_, eq', _, _, bodyValid, tailValid⟩ := valid.join_eq
    obtain rfl := Option.some.inj (eq'.symm.trans eq)
    have unique := ready.unique
    simp only [codeBinders, List.pairwise_cons, List.pairwise_append] at unique
    have paramSlots : JoinSlots ctx join := by
      refine ⟨?_, fun p mem k hk => ?_⟩
      · simpa [paramIds, List.Nodup, List.pairwise_map, Function.comp_def] using unique.2.1.1
      · simp [getLocal, params p mem k hk]
    have visible {id j} (found : Fir.Wasm.findJoinPoint? joins id = some j) :
        Fir.Wasm.findJoinPoint? ((join.fvarId, join) :: ctx.joins) id = some j := by
      obtain ⟨p, mem, named, _⟩ := joinMember found
      have neq := ready.fresh join.fvarId (by simp [codeBinders]) p mem
      simpa [Fir.Wasm.findJoinPoint?, named ▸ neq] using ready.visible found
    refine ⟨_, ⟨checked.1.2, ⟨_, _, _, _, bodyValid⟩, aligned, bodyBinders, unique.2.1.2.1,
      fun h => visible h, ready.active, ?_⟩, ⟨checked.2, ⟨_, _, _, _, tailValid⟩, ready.aligned, tailBinders,
      unique.2.2.1, ?_, ?_, ?_⟩⟩
    · intro b mem
      apply ready.fresh b
      simp [codeBinders, mem]
    · intro id j found
      by_cases named : join.fvarId.name = id.name
      · simpa [Fir.Wasm.findJoinPoint?, named] using found
      · exact visible (by simpa [Fir.Wasm.findJoinPoint?, named] using found)
    · intro row mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact paramSlots
      · exact ready.active row old
    · intro b mem row h
      rcases List.mem_cons.mp h with rfl | h
      · exact Ne.symm (unique.1 b (by simp [mem]))
      · exact ready.fresh b (by simp [codeBinders, mem]) row h

theorem PreparedBody.jumpParts {program ctx scope joins result id args join}
    (ready : PreparedBody program ctx scope joins result (.jmp id args))
    (found : Fir.LeanIR.Impure.findJoinPoint? joins id = some join) :
    Fir.Wasm.findJoinPoint? ctx.joins id = some join ∧ JoinSlots ctx join ∧
      checkUnifiedCode program scope ctx.joins result (.jmp id args) = true := by
  rw [joinLookup] at found
  have actual := ready.visible found
  obtain ⟨entry, mem, _, eq⟩ := joinMember found
  obtain rfl := eq
  refine ⟨actual, ready.active entry mem, ?_⟩
  have h := ready.checked
  simpa only [checkUnifiedCode, found, actual] using h

private theorem altNames {a : LCNF.Alt .impure} (alts : List (LCNF.Alt .impure)) (mem : a ∈ alts) :
    (codeBinders a.getCode).Sublist (altsBinders alts) := by
  induction alts with
  | nil => cases mem
  | cons h t ih =>
    rw [altsBinders]
    rcases List.mem_cons.mp mem with rfl | m
    · exact List.sublist_append_left ..
    · exact (ih m).trans (List.sublist_append_right ..)

theorem PreparedBody.caseArm {program ctx scope joins result cases} {alt : LCNF.Alt .impure}
    (ready : PreparedBody program ctx scope joins result (.cases cases))
    (member : alt ∈ cases.alts.toList) : PreparedBody program ctx scope joins result alt.getCode := by
  have checked := ready.checked
  rw [checkUnifiedCode, Bool.and_eq_true, Array.all_eq_true'] at checked
  let a := (⟨alt, Array.mem_toList_iff.mp member⟩ : {x // x ∈ cases.alts})
  have sub : (codeBinders alt.getCode).Sublist (codeBinders (.cases cases)) := by
    rw [codeBinders]; exact altNames _ member
  refine ⟨checked.2 a (by simp [a]), ?_, ready.aligned, ready.binders.caseAlternative member,
    ready.unique.sublist sub, ready.visible, ready.active, fun b h => ready.fresh b (sub.subset h)⟩
  obtain ⟨_, _, _, _, valid⟩ := ready.validated
  cases alt with
  | ctorAlt info body =>
    obtain ⟨_, _, altValid⟩ := valid.constructorAlt (Array.mem_toList_iff.mp member)
    exact ⟨_, _, _, _, altValid⟩
  | default body => exact ⟨_, _, _, _, valid.defaultAlt (Array.mem_toList_iff.mp member)⟩
  | alt _ _ _ h => nomatch h

theorem PreparedBody.incParts {program ctx scope joins result id n tail}
    (ready : PreparedBody program ctx scope joins result (.inc id n true false tail)) :
    ∃ k, findLocalKind? scope id = some k ∧ k.isObjectLike = true ∧
      PreparedBody program ctx scope joins result tail := by
  have h := ready.checked
  cases read : findLocalKind? scope id with
  | none => simp [checkUnifiedCode, read] at h
  | some k =>
    simp [checkUnifiedCode, read] at h
    obtain ⟨_, _, _, _, valid⟩ := ready.validated
    refine ⟨_, rfl, h.1, h.2, ⟨_, _, _, _, valid.incContinuation⟩, ready.aligned, ?_, ?_,
      ready.visible, ready.active, ?_⟩
    · simpa only [BinderLayout, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] using ready.binders
    · simpa only [codeBinders] using ready.unique
    · simpa only [codeBinders] using ready.fresh

theorem PreparedBody.decParts {program ctx scope joins result id n fields tail}
    (ready : PreparedBody program ctx scope joins result (.dec id n true false fields tail)) :
    ∃ k, findLocalKind? scope id = some k ∧ k.isObjectLike = true ∧
      PreparedBody program ctx scope joins result tail := by
  have h := ready.checked
  cases read : findLocalKind? scope id with
  | none => simp [checkUnifiedCode, read] at h
  | some k =>
    simp [checkUnifiedCode, read] at h
    obtain ⟨_, _, _, _, valid⟩ := ready.validated
    refine ⟨_, rfl, h.1, h.2, ⟨_, _, _, _, valid.decContinuation⟩, ready.aligned, ?_, ?_,
      ready.visible, ready.active, ?_⟩
    · simpa only [BinderLayout, collectLocalKindInsertions, collectEffectiveLocalKindUpdates] using ready.binders
    · simpa only [codeBinders] using ready.unique
    · simpa only [codeBinders] using ready.fresh

end FirBlueprint.Targets.UnifiedFragment
