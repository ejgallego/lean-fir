import Batteries.Tactic.OpenPrivate
import FirBlueprint.Contracts.UnifiedFragment
import FirTalos.ConcreteFinalLcnfTyping

/-! The shared cache collector sees only saturated nonempty named calls in the
unified fragment. The proof covers join bodies, their continuations, and
every branch. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment

private theorem foldUnchanged {α β : Type} (xs : List α) (initial : β) (step : β → α → β)
    (unchanged : ∀ x ∈ xs, step initial x = initial) :
    xs.foldl step initial = initial := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, unchanged x (by simp)]
    exact ih fun y member => unchanged y (by simp [member])

private theorem cachedCallsAlt_eq (names : Array Name) (alt : LCNF.Alt .impure) :
    collectCachedCallsAlt names alt = collectCachedCallsCode names alt.getCode := by
  cases alt with
  | alt _ _ _ impossible => nomatch impossible
  | default | ctorAlt => simp [collectCachedCallsAlt, LCNF.Alt.getCode]

open private caseBodySmaller joinBodySmaller joinScope? from FirBlueprint.Contracts.UnifiedFragment

private theorem codeCache (program : ImpureProgram) (locals : LocalKinds)
    (joins : JoinPoints) (result : AbiKind) (code : LCNF.Code .impure) (names : Array Name)
    (checked : checkUnifiedCode program locals joins result code = true) :
    collectCachedCallsCode names code = names := by
  cases equation : code <;> rw [equation] at checked
  case «return» id => exact collectCachedCallsCode_return _ _
  case «let» decl tail =>
    rw [checkUnifiedCode] at checked
    cases annotation : unifiedAbi? decl.type with
    | none => simp [annotation] at checked
    | some declared =>
      cases selected : supportedLetDeclKind? program locals decl with
      | none => simp [annotation, selected] at checked
      | some kind =>
        simp only [annotation, selected, Option.any_some, Bool.and_eq_true] at checked
        have tailCache := codeCache program _ joins result tail names checked.2
        cases source : decl.value with
        | fap target args =>
          have head := checked.1
          rw [source, checkLet, Bool.and_eq_true] at head
          have nonempty : args.isEmpty = false := by simpa using head.1
          rw [collectCachedCallsCode_nonemptyFap _ _ _ _ _ source nonempty, tailCache]
        | _ => simpa [collectCachedCallsCode, source] using tailCache
  case jp join tail =>
    rw [checkUnifiedCode] at checked
    simp only [Bool.and_eq_true] at checked
    cases scope : joinScope? locals join with
    | none => simp [scope] at checked
    | some localScope =>
      have bodyCheck := checked.1.2
      simp only [scope, Option.any_some] at bodyCheck
      have bodyCache := codeCache program localScope joins result join.value names bodyCheck
      have tailCache := codeCache program locals _ result tail names checked.2
      rw [collectCachedCallsCode, bodyCache, tailCache]
  case jmp => simp [collectCachedCallsCode]
  case cases cases =>
    rw [checkUnifiedCode, Bool.and_eq_true, Array.all_eq_true'] at checked
    rw [collectCachedCallsCode, ← Array.foldl_toList]
    apply foldUnchanged
    intro alt _
    rw [cachedCallsAlt_eq]
    exact codeCache program locals joins result alt.val.getCode names (checked.2 alt (by simp))
  case inc id amount check persist tail _ =>
    simp only [checkUnifiedCode, Bool.and_eq_true] at checked
    simpa [collectCachedCallsCode] using codeCache program locals joins result tail names checked.2
  case dec id amount check persist fields tail _ =>
    simp only [checkUnifiedCode, Bool.and_eq_true] at checked
    simpa [collectCachedCallsCode] using codeCache program locals joins result tail names checked.2
  all_goals simp [checkUnifiedCode] at checked
termination_by sizeOf code
decreasing_by
  all_goals rw [equation]
  all_goals first
    | exact caseBodySmaller _ _ alt.property
    | exact joinBodySmaller _ _
    | simp_wf

theorem unifiedCacheEmpty {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply foldUnchanged
  intro decl member
  cases value : decl.value with
  | extern _ => rfl
  | code code =>
    have accepted := source.declarations decl member
    rw [checkUnifiedDecl, Bool.and_eq_true] at accepted
    have body := accepted.2
    cases annotation : unifiedAbi? decl.type with
    | none => simp [annotation] at body
    | some declared =>
      cases params : addSupportedDeclarationParams? program decl with
      | none => simp [annotation, value, params] at body
      | some scope =>
        cases result : effectiveDeclarationResultKind? decl with
        | none => simp [annotation, value, params, result] at body
        | some kind =>
          simp only [annotation, value, params, result, Option.any_some] at body
          simpa only [value] using codeCache program scope [] kind code #[] body

/-- Every admitted fragment program passes the production source validation
used by `lowerSupported`. -/
theorem unifiedValidateSupported {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) :
    validateSupported program = .ok () := by
  have supported := source.supported
  simp only [WasmSupported, supportedProgram, reuseCapacitySafeProgram, Bool.and_eq_true,
    Array.all_eq_true'] at supported
  have checked (decl : LCNF.Decl .impure) (member : decl ∈ program.decls) :
      validateSupportedDecl program decl = .ok () := by
    have shape := supported.1.1 decl member
    have capacity := supported.2 decl member
    cases value : decl.value <;>
      simp_all [validateSupportedDecl, pure, Except.pure]
  change forM program.decls (validateSupportedDecl program) = .ok ()
  rw [← Array.toArray_toList (xs := program.decls), List.forM_toArray]
  have all : ∀ decl ∈ program.decls.toList, validateSupportedDecl program decl = .ok () :=
    fun decl member => checked decl (Array.mem_toList_iff.mp member)
  generalize program.decls.toList = declarations at all ⊢
  induction declarations with
  | nil => rfl
  | cons decl tail ih =>
    change forM (decl :: tail) (validateSupportedDecl program) = .ok ()
    rw [List.forM_cons, all decl (by simp)]
    exact ih fun d member => all d (by simp [member])

private theorem abiOfUnified {type : Expr} {kind : AbiKind}
    (admitted : unifiedAbi? type = some kind) : abiKind? type = .ok (some kind) := by
  unfold unifiedAbi? at admitted
  split at admitted <;> cases admitted <;> rfl

open private eq_of_sameParamType from FirBlueprint.Contracts.UnifiedFragment

/-- The unified source check determines both the raw metadata and the physical
signature used by the production declaration and import compilers. -/
theorem unifiedExternalImport {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) {decl : LCNF.Decl .impure}
    (member : decl ∈ program.decls.toList) {data : ExternAttrData}
    (external : decl.value = .extern data) :
    ∃ op imp, UnifiedExternal.ofName decl.name = some op ∧ externalImport decl = .ok imp ∧
      imp.key = .external decl.name ∧ imp.signature = op.signature ∧
      decl.params.map (·.type) = op.paramTypes ∧
      declarationParameterKinds? program decl = some op.params ∧
      effectiveDeclarationResultKind? decl = some op.resultKind := by
  have check := source.declarations decl member
  rw [checkUnifiedDecl, Bool.and_eq_true] at check
  have checked := check.2
  cases result : unifiedAbi? decl.type with
  | none => simp [result] at checked
  | some kind =>
    simp only [result, Option.any_some, external] at checked
    cases named : UnifiedExternal.ofName decl.name with
    | none => simp [named] at checked
    | some op =>
      simp only [named, Option.any_some, Bool.and_eq_true, beq_iff_eq] at checked
      obtain ⟨rfl, typed⟩ := checked
      obtain ⟨size, elements⟩ := Array.isEqv_iff_rel.mp typed
      have types : decl.params.map (·.type) = op.paramTypes :=
        Array.ext size (fun i hi _ => eq_of_sameParamType (elements i hi))
      have output := abiOfUnified result
      let classifyType (type : Expr) : Option AbiKind :=
        match abiKind? type with
        | .ok k => some (k.getD .erased)
        | .error _ => none
      have classify : declarationParamKind? program decl = classifyType ∘ (·.type) := by
        funext p
        cases k : abiKind? p.type with
        | error => simp [declarationParamKind?, classifyType, k]
        | ok kind =>
          cases kind <;> simp [declarationParamKind?, classifyType, k, erasedOnlyParameter, external]
      have parameters : declarationParameterKinds? program decl = some op.params := by
        rw [declarationParameterKinds?, classify, ← Array.mapM_map, types, Array.mapM_eq_mapM_toList]
        cases op with
        | nat => rfl
        | array op => cases op <;> rfl
      have sig : (ExternalTypes.mk op.paramTypes decl.type).signature = .ok op.signature := by
        have results : resultKinds decl.type = .ok #[op.resultKind] := by
          simp [resultKinds, output, Bind.bind, Except.bind, pure, Except.pure]
        unfold ExternalTypes.signature
        simp only [results]
        cases op with
        | nat => rfl
        | array op => cases op <;> rfl
      let imp : Fir.Wasm.Import := {
        key := .external decl.name
        moduleName := "lean.extern"
        itemName := decl.name.toString
        signature := op.signature
        externalTypes? := some ⟨op.paramTypes, decl.type⟩ }
      exact ⟨op, imp, rfl,
        by simp [externalImport, types, sig, imp, Bind.bind, Except.bind, pure, Except.pure],
        rfl, rfl, types, parameters, by simp [effectiveDeclarationResultKind?, external, output]⟩

theorem UnifiedExternal.paramTypes_size (op : UnifiedExternal) :
    op.paramTypes.size = op.signature.params.size := by
  cases op <;> simp [UnifiedExternal.paramTypes, UnifiedExternal.signature, UnifiedExternal.params]

private theorem joinInsertions {join : LCNF.FunDecl .impure} {scope result : LocalKinds}
    (checked : joinScope? scope join = some result) :
    ∃ rows, collectJoinParamKindInsertions join join.params.toList = .ok rows := by
  let step (acc : LocalKinds) (p : LCNF.Param .impure) : Option LocalKinds := do
    let _ ← unifiedAbi? p.type
    let k ← joinParamAbiKind? join p
    return insertLocal acc p.fvarId k
  change join.params.foldlM step scope = some result at checked
  rw [← Array.foldlM_toList] at checked
  generalize join.params.toList = ps at checked ⊢
  induction ps generalizing scope with
  | nil => exact ⟨[], rfl⟩
  | cons p ps ih =>
    cases a : unifiedAbi? p.type with
    | none => simp [List.foldlM_cons, step, a] at checked
    | some k =>
      have abi := abiOfUnified a
      let chosen := if k == .tobject && guardedObjectJoinParam join p then .object else k
      have selected : joinParamAbiKind? join p = some chosen := by
        simp only [joinParamAbiKind?, abi, chosen]
        split <;> rfl
      have compiled : checkedJoinParamKind join p = .ok chosen := by
        simp [checkedJoinParamKind, checkedAbiKind, abiKind, abi, chosen, Bind.bind, Except.bind,
          pure, Except.pure]
      obtain ⟨tail, ht⟩ := ih (scope := insertLocal scope p.fvarId chosen)
        (by simpa [List.foldlM_cons, step, a, selected] using checked)
      exact ⟨(p.fvarId, chosen) :: tail, by simp [collectJoinParamKindInsertions, compiled, ht,
        Bind.bind, Except.bind, pure, Except.pure]⟩

private abbrev CollectedLocals (program : ImpureProgram) (code : LCNF.Code .impure) : Prop :=
  ∃ raw updates, collectLocalKindInsertions code = .ok raw ∧
    collectEffectiveLocalKindUpdates program code = .ok updates

private theorem collectedAlts (program : ImpureProgram) (alts : List (LCNF.Alt .impure))
    (each : ∀ a ∈ alts, CollectedLocals program a.getCode) :
    ∃ raw updates, collectLocalKindInsertionsAlts alts = .ok raw ∧
      collectEffectiveLocalKindUpdatesAlts program alts = .ok updates := by
  induction alts with
  | nil => exact ⟨[], [], by rw [collectLocalKindInsertionsAlts], by rw [collectEffectiveLocalKindUpdatesAlts]⟩
  | cons a rest ih =>
    obtain ⟨raw, updates, hr, hu⟩ := each a (by simp)
    obtain ⟨rs, us, hrs, hus⟩ := ih fun b h => each b (List.mem_cons_of_mem _ h)
    exact ⟨raw ++ rs, updates ++ us, by simp [collectLocalKindInsertionsAlts, hr, hrs,
      Bind.bind, Except.bind, pure, Except.pure], by simp [collectEffectiveLocalKindUpdatesAlts,
      hu, hus, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem collectBody (program : ImpureProgram) (scope : LocalKinds)
    (joins : JoinPoints) (result : AbiKind) (code : LCNF.Code .impure)
    (checked : checkUnifiedCode program scope joins result code = true) :
    CollectedLocals program code := by
  cases eq : code <;> rw [eq] at checked
  case «return» | jmp =>
    exact ⟨[], [], by rw [collectLocalKindInsertions], by rw [collectEffectiveLocalKindUpdates]⟩
  case «let» decl tail =>
    rw [checkUnifiedCode] at checked
    cases annotation : unifiedAbi? decl.type with
    | none => simp [annotation] at checked
    | some declared =>
      cases selected : supportedLetDeclKind? program scope decl with
      | none => simp [annotation, selected] at checked
      | some kind =>
        simp only [annotation, selected, Option.any_some, Bool.and_eq_true] at checked
        have effective := FirTalos.Concrete.supportedLetDeclKind?_effectiveLetValueKind selected
        cases rawEq : letValueKind decl with
        | error e => simp [effectiveLetValueKind, rawEq, Bind.bind, Except.bind] at effective
        | ok rawKind =>
          obtain ⟨rs, us, hrs, hus⟩ := collectBody program _ joins result tail checked.2
          exact ⟨(decl.fvarId, rawKind) :: rs, (decl.fvarId, kind) :: us,
            by simp [collectLocalKindInsertions, rawEq, hrs, Bind.bind, Except.bind, pure, Except.pure],
            by simp [collectEffectiveLocalKindUpdates, effective, hus, Bind.bind, Except.bind, pure, Except.pure]⟩
  case jp join tail =>
    rw [checkUnifiedCode] at checked
    simp only [Bool.and_eq_true] at checked
    cases row : joinScope? scope join with
    | none => simp [row] at checked
    | some localScope =>
      obtain ⟨params, hp⟩ := joinInsertions row
      obtain ⟨rb, ub, hrb, hub⟩ := collectBody program localScope joins result join.value
        (by simpa [row] using checked.1.2)
      obtain ⟨rt, ut, hrt, hut⟩ := collectBody program scope _ result tail checked.2
      exact ⟨params ++ rb ++ rt, ub ++ ut,
        by simp [collectLocalKindInsertions, hp, hrb, hrt, Bind.bind, Except.bind, pure, Except.pure],
        by simp [collectEffectiveLocalKindUpdates, hub, hut, Bind.bind, Except.bind, pure, Except.pure]⟩
  case cases table =>
    rw [checkUnifiedCode, Bool.and_eq_true, Array.all_eq_true'] at checked
    change ∃ raw updates, collectLocalKindInsertions _ = .ok raw ∧
      collectEffectiveLocalKindUpdates program _ = .ok updates
    rw [collectLocalKindInsertions, collectEffectiveLocalKindUpdates]
    apply collectedAlts
    intro alt h
    let a : {x // x ∈ table.alts} := ⟨alt, Array.mem_toList_iff.mp h⟩
    exact collectBody program scope joins result alt.getCode (checked.2 a (by simp [a]))
  case inc id amount check persist tail _ | dec id amount check persist _ tail _ =>
    simp only [checkUnifiedCode, Bool.and_eq_true] at checked
    simpa only [CollectedLocals, collectLocalKindInsertions, collectEffectiveLocalKindUpdates]
      using collectBody program scope joins result tail checked.2
  all_goals simp [checkUnifiedCode] at checked
termination_by sizeOf code
decreasing_by
  all_goals rw [eq]
  all_goals first
    | exact caseBodySmaller _ _ (Array.mem_toList_iff.mp ‹_›)
    | exact joinBodySmaller _ _
    | simp_wf

/-- Production lowering constructs the entire local layout of every admitted
code declaration, including join parameters and lets in unselected arms. -/
theorem unifiedDeclarationLocals {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) {decl : LCNF.Decl .impure}
    (member : decl ∈ program.decls.toList) {body : LCNF.Code .impure}
    (code : decl.value = .code body) :
    ∃ params raw locals, addDeclarationParams program decl = .ok params ∧
      collectLocals [] body = .ok raw ∧ refineNamedCallLocalKinds program raw body = .ok locals := by
  have check := source.declarations decl member
  rw [checkUnifiedDecl, Bool.and_eq_true] at check
  have accepted := check.2
  cases annotation : unifiedAbi? decl.type with
  | none => simp [annotation] at accepted
  | some declared =>
    cases params : addSupportedDeclarationParams? program decl with
    | none => simp [annotation, code, params] at accepted
    | some scope =>
      cases result : effectiveDeclarationResultKind? decl with
      | none => simp [annotation, code, params, result] at accepted
      | some kind =>
        simp only [annotation, code, params, result, Option.any_some] at accepted
        obtain ⟨rs, us, hrs, hus⟩ := collectBody program scope [] kind body accepted
        let raw := applyLocalKindInsertions [] rs
        exact ⟨scope, raw, applyEffectiveLocalKindUpdates raw us,
          FirTalos.Concrete.addSupportedDeclarationParams?_lowered params,
          by simp [raw, collectLocals, hrs, Bind.bind, Except.bind, pure, Except.pure],
          by simp [refineNamedCallLocalKinds, hus, Bind.bind, Except.bind, pure, Except.pure]⟩

open FirTalos.Concrete Fir.LeanIR.ImpureHygiene
open private FirTalos.Concrete.declarationParamStep FirTalos.Concrete.declarationParamFold_name_mem
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

/-- Lookups in the complete parameter-and-local table produced by lowering.
A named-call refinement takes precedence over its raw annotation. Join
parameters retain their raw kind when they have no refinement row. -/
theorem unifiedDeclarationBinderKinds {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) {decl : LCNF.Decl .impure}
    (member : decl ∈ program.decls.toList) {body : LCNF.Code .impure}
    (code : decl.value = .code body) :
    ∃ params raw updates locals, addDeclarationParams program decl = .ok params ∧
      collectLocalKindInsertions body = .ok raw ∧
      collectEffectiveLocalKindUpdates program body = .ok updates ∧
      refineNamedCallLocalKinds program (applyLocalKindInsertions [] raw) body = .ok locals ∧
      ∀ id kind, (id, kind) ∈ updates ∨
        ((id, kind) ∈ raw ∧ ∀ u ∈ updates, u.fst.name ≠ id.name) →
        findLocalKind? (params.reverse ++ locals.reverse) id = some kind := by
  obtain ⟨params, slots, locals, hp, hs, hl⟩ := unifiedDeclarationLocals source member code
  unfold collectLocals at hs
  cases hr : collectLocalKindInsertions body with
  | error => simp [hr, Bind.bind, Except.bind] at hs
  | ok raw =>
    change (collectLocalKindInsertions body).bind _ = _ at hs
    simp [hr, Except.bind, pure, Except.pure] at hs
    subst slots
    unfold refineNamedCallLocalKinds at hl
    cases hu : collectEffectiveLocalKindUpdates program body with
    | error => simp [hu, Bind.bind, Except.bind] at hl
    | ok updates =>
      simp [hu, Bind.bind, Except.bind, pure, Except.pure] at hl
      subst locals
      refine ⟨params, raw, updates,
        applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] raw) updates, hp, rfl, rfl, ?_, ?_⟩
      · simp [refineNamedCallLocalKinds, hu, Bind.bind, Except.bind, pure, Except.pure]
      intro id kind row
      have hygienic := declHygienic_binderNamesUnique
        (Array.all_eq_true'.mp source.supported.impureHygienic decl (Array.mem_toList_iff.mp member))
      simp only [declBinders, code] at hygienic
      have sub := collectLocalKindInsertions_names_sublist _ _ hr
      have rmem : id ∈ raw.map Prod.fst := by
        rcases row with update | ⟨inserted, _⟩
        · exact (collectEffectiveLocalKindUpdates_names_sublist _ _ _ _ hr hu).subset
            (List.mem_map.mpr ⟨_, update, rfl⟩)
        · exact List.mem_map.mpr ⟨_, inserted, rfl⟩
      apply findLocalKind?_append_eq_some_of_left_avoids
      · intro p present
        have added := hp
        unfold addDeclarationParams at added
        change decl.params.foldlM (FirTalos.Concrete.declarationParamStep program decl) [] = .ok params at added
        rw [← Array.foldlM_toList] at added
        have pmem := FirTalos.Concrete.declarationParamFold_name_mem added (List.mem_reverse.mp present)
        simp only [List.map_nil, List.append_nil] at pmem
        obtain ⟨param, pm, eq⟩ := List.mem_map.mp pmem
        rw [← eq]
        exact (List.pairwise_append.mp hygienic).2.2 _ (List.mem_map.mpr ⟨param, pm, rfl⟩)
          id (sub.subset rmem)
      apply findLocalKind?_reverse_eq_some
      · rw [applyEffectiveLocalKindUpdates_names]
        exact applyLocalKindInsertions_names_nodup [] raw (by simp)
      rcases row with update | ⟨inserted, avoids⟩
      · exact findLocalKind?_of_collected_effective_mem _ _ _ _ _ hr hu hygienic.right_of_append
          _ _ update
      · rw [findLocalKind?_applyEffectiveLocalKindUpdates_of_avoids _ _ id avoids]
        exact findLocalKind?_applyLocalKindInsertions_of_mem _ _ _ _
          (hygienic.right_of_append.sublist sub) inserted

/-- The production value compiler succeeds for every admitted let in a
context that has the source operand kinds. This includes saturated calls to
internal functions and externs in any declaration order. -/
theorem unifiedLetCompiled {context : Context} {scope : LocalKinds}
    {decl : LCNF.LetDecl .impure} {declared effective : AbiKind}
    (annotation : unifiedAbi? decl.type = some declared)
    (admitted : checkLet context.program scope declared decl.value = true)
    (selected : supportedLetDeclKind? context.program scope decl = some effective)
    (aligned : FirTalos.Concrete.ConcreteStructuredValidationLocalsAgree context scope) :
    ∃ tape, compileLetValue context decl = .ok tape := by
  have sourceAbi : abiValueKind? decl.type = some declared := by
    simp [abiValueKind?, abiOfUnified annotation]
  have backend := FirTalos.Concrete.checkedAbiKind_of_abiValueKind? sourceAbi
  simp only [supportedLetDeclKind?, sourceAbi] at selected
  cases v : decl.value <;> rw [v] at admitted selected
  case lit lit =>
    have fits : declared.acceptsLiteralInvariant lit = true := by
      by_contra h
      simp [h] at selected
    have accepted := AbiKind.acceptsLiteral_of_acceptsLiteralInvariant fits
    exact ⟨compileLiteral declared lit, by simp [compileLetValue, letValueKind, v, backend, accepted,
      Bind.bind, Except.bind, pure, Except.pure]⟩
  case ctor info args _ =>
    cases hk : args.mapM (supportedArgKind? scope) with
    | none => simp [hk] at selected
    | some kinds =>
      have tag : constructorTagFitsI32 info = true := by
        by_contra h
        simp [hk, h] at selected
      obtain ⟨code, compiled⟩ := aligned.compileArgs_of_supported hk
      exact ⟨code ++ [.call (.runtime (.allocCtor info kinds declared))], by
        simp [compileLetValue, letValueKind, v, backend, tag, compiled,
        Bind.bind, Except.bind, pure, Except.pure]⟩
  case oproj idx id _ =>
    cases localKind : findLocalKind? scope id with
    | none => simp [localKind] at selected
    | some kind =>
      exact ⟨[.localGet id, .call (.runtime (.objectProj idx declared))], by
        simp [compileLetValue, letValueKind, v, backend, aligned localKind,
        Bind.bind, Except.bind, pure, Except.pure]⟩
  case unbox id _ =>
    cases localKind : findLocalKind? scope id with
    | none => simp [localKind] at selected
    | some kind =>
      exact ⟨[.localGet id, .call (.runtime (.unbox declared))], by
        simp [compileLetValue, letValueKind, v, backend, aligned localKind,
        Bind.bind, Except.bind, pure, Except.pure]⟩
  case box type id _ =>
    cases localKind : findLocalKind? scope id with
    | none => simp [localKind] at selected
    | some kind =>
      cases boxType : abiValueKind? type with
      | none => simp [localKind, boxType] at selected
      | some abi =>
        have same : abi = kind := by
          by_contra different
          cases upstream : upstreamBoxResultKind? type <;>
            simp [localKind, boxType, upstream, different] at selected
        subst abi
        have checked := FirTalos.Concrete.checkedAbiKind_of_abiValueKind? boxType
        exact ⟨[.localGet id, .call (.runtime (.box kind (boxResultKind type declared)))], by
          simp [compileLetValue, letValueKind, v, backend, aligned localKind, checked,
          Bind.bind, Except.bind, pure, Except.pure]⟩
  case fap name args _ =>
    simp only [checkLet, Bool.and_eq_true, Bool.not_eq_true'] at admitted
    cases found : context.program.findDecl? name with
    | none => simp [found] at admitted
    | some target =>
      cases ps : declarationParameterKinds? context.program target with
      | none => simp [found, ps] at admitted
      | some params =>
        cases normal : supportedDeclarationArgumentKinds? context.program scope target args with
        | none =>
          cases val : target.value <;> cases res : effectiveDeclarationResultKind? target <;>
            simp [supportedNamedCall, found, val, res, normal] at selected
        | some normalized =>
          obtain ⟨_, _, rows⟩ := FirTalos.Concrete.DeclarationArgumentsSupported.ofValidation ps normal
          obtain ⟨code, compiled⟩ := rows.compileDeclarationArguments aligned
          exact ⟨code ++ [.call (.declaration name)], by
            simp [compileLetValue, letValueKind, v, backend, admitted.1, found, compiled,
            Bind.bind, Except.bind, pure, Except.pure]⟩
  all_goals simp [checkLet] at admitted

open private checkOperands operandKind? from FirBlueprint.Contracts.UnifiedFragment

/-- Each admitted jump reads a local at its actual ABI and assigns it to a
parameter whose effective ABI it refines. All reads precede the writes. -/
inductive JumpOperands (scope : LocalKinds) (join : LCNF.FunDecl .impure) :
    List (LCNF.Param .impure) → List (LCNF.Arg .impure) → List Instruction → Prop where
  | nil : JumpOperands scope join [] [] []
  | cons {param : LCNF.Param .impure} {id : FVarId}
      (parameter : checkedJoinParamKind join param = .ok expected)
      (read : findLocalKind? scope id = some actual) (fits : actual.refines expected = true)
      (rest : JumpOperands scope join params args reads) :
      JumpOperands scope join (param :: params) (.fvar id :: args) (.localGet id :: reads)

private theorem checkedJoinParam_of_selected {join : LCNF.FunDecl .impure}
    {param : LCNF.Param .impure} {kind : AbiKind}
    (selected : joinParamAbiKind? join param = some kind) :
    checkedJoinParamKind join param = .ok kind := by
  cases h : abiKind? param.type with
  | error => simp [joinParamAbiKind?, h] at selected
  | ok opt =>
    cases opt with
    | none => simp [joinParamAbiKind?, h] at selected
    | some k =>
      simp only [joinParamAbiKind?, h] at selected
      split at selected <;> rename_i test <;> cases selected <;>
        simp [checkedJoinParamKind, checkedAbiKind, abiKind, h, test,
        Bind.bind, Except.bind, pure, Except.pure]

private theorem jumpOperandsFromList (scope : LocalKinds) (join : LCNF.FunDecl .impure)
    (ps : List (LCNF.Param .impure)) (args : List (LCNF.Arg .impure)) (kinds : List AbiKind)
    (selected : ps.mapM (joinParamAbiKind? join) = some kinds)
    (arity : args.length = kinds.length)
    (fits : ∀ pair ∈ args.zip kinds, (operandKind? scope pair.1).any (·.refines pair.2) = true) :
    ∃ reads, JumpOperands scope join ps args reads := by
  induction ps generalizing args kinds with
  | nil =>
    simp at selected
    subst kinds
    have := List.length_eq_zero_iff.mp arity
    subst args
    exact ⟨_, .nil⟩
  | cons p ps ih =>
    cases hp : joinParamAbiKind? join p with
    | none => simp [List.mapM_cons, hp] at selected
    | some k =>
      cases ht : ps.mapM (joinParamAbiKind? join) with
      | none => simp [List.mapM_cons, hp, ht] at selected
      | some ks =>
        have same : k :: ks = kinds := by simpa [List.mapM_cons, hp, ht] using selected
        subst kinds
        cases args with
        | nil => simp at arity
        | cons arg args =>
          obtain ⟨reads, tail⟩ := ih args ks ht (by simpa using arity)
            (fun v hv => fits v (List.mem_cons_of_mem _ hv))
          have head := fits (arg, k) (by simp)
          cases arg with
          | erased => simp [operandKind?] at head
          | type _ h => nomatch h
          | fvar id =>
            cases read : findLocalKind? scope id with
            | none => simp [operandKind?, read] at head
            | some actual =>
              exact ⟨_, .cons (checkedJoinParam_of_selected hp) read
                (by simpa [operandKind?, read] using head) tail⟩

private theorem JumpOperands.foldReads {scope : LocalKinds} {join : LCNF.FunDecl .impure}
    {ps args reads} (rows : JumpOperands scope join ps args reads)
    (step : List Instruction → LCNF.Param .impure × LCNF.Arg .impure → Except CompileError (List Instruction))
    (appendRead : ∀ acc p id expected actual, checkedJoinParamKind join p = .ok expected →
      findLocalKind? scope id = some actual → actual.refines expected = true →
      step acc (p, .fvar id) = .ok (acc ++ [.localGet id]))
    (acc : List Instruction) :
    (ps.zip args).foldlM step acc = .ok (acc ++ reads) := by
  induction rows generalizing acc with
  | nil => simp [pure, Except.pure]
  | @cons _ _ _ _ _ _ id parameter read fits rest ih =>
    rw [List.zip_cons_cons, List.foldlM_cons, appendRead _ _ _ _ _ parameter read fits]
    exact (ih (acc ++ [.localGet id])).trans (congrArg Except.ok (List.append_assoc _ _ _))

/-- At every admitted jump site, the production compiler emits the operand
reads, the reversed parallel assignments, and a branch to the source label. -/
theorem unifiedJumpCompiled {program : ImpureProgram} {scope : LocalKinds}
    {context : Context} {result : AbiKind} {label : FVarId} {args : Array (LCNF.Arg .impure)}
    (admitted : checkUnifiedCode program scope context.joins result (.jmp label args) = true)
    (aligned : FirTalos.Concrete.ConcreteStructuredValidationLocalsAgree context scope) :
    ∃ join reads, findJoinPoint? context.joins label = some join ∧
      JumpOperands scope join join.params.toList args.toList reads ∧
      compileCode context (.jmp label args) = .ok
        (reads ++ join.params.toList.reverse.map (fun p => .localSet p.fvarId) ++ [.br label]) := by
  rw [checkUnifiedCode] at admitted
  cases found : findJoinPoint? context.joins label with
  | none => simp [found] at admitted
  | some join =>
    cases kinds : join.params.mapM (joinParamAbiKind? join) with
    | none => simp [found, kinds] at admitted
    | some ks =>
      simp only [found, kinds, Option.any_some, Bool.and_eq_true, checkOperands,
        beq_iff_eq, Array.all_eq_true'] at admitted
      have typed : join.params.toList.mapM (joinParamAbiKind? join) = some ks.toList :=
        by
          rw [Array.mapM_eq_mapM_toList] at kinds
          cases h : join.params.toList.mapM (joinParamAbiKind? join) with
          | none => simp [h] at kinds
          | some items =>
            have eq : items.toArray = ks := by simpa [h] using kinds
            simp [← eq]
      obtain ⟨reads, rows⟩ := jumpOperandsFromList scope join _ args.toList _ typed
        (by simpa using admitted.2.1)
        (fun v hv => admitted.2.2 v (Array.mem_toList_iff.mp (by simpa only [Array.toList_zip] using hv)))
      have count : args.size = join.params.size := by
        change args.toList.length = join.params.toList.length
        generalize join.params.toList = ps at rows ⊢
        generalize args.toList = as at rows ⊢
        induction rows <;> simp_all
      refine ⟨join, reads, rfl, rows, finishCompileResult_eq_ok_iff.mpr ?_⟩
      rw [compileCodeCore.eq_def]
      change liftCompileResult (compileJump context label args) = _
      unfold compileJump
      simp only [found, count, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        ← Array.foldlM_toList, Array.toList_zip]
      conv_lhs =>
        pattern (List.foldlM _ [] _)
        tactic =>
          refine Eq.trans (b := Except.ok reads) ?_ rfl
          apply rows.foldReads (acc := [])
          intro acc p id expected actual parameter read fits
          have get := aligned read
          have arg : compileArg context (.fvar id) = .ok ([.localGet id], actual) := by
            unfold getLocal at get
            cases h : findLocalKind? context.localKinds id <;> simp [h] at get
            subst_vars
            simp [compileArg, h]
          have compat := AbiKind.leanCompatible_of_refines fits
          have normal : expected = .object → actual ≠ .tobject := by
            rintro rfl rfl
            contradiction
          cases expected <;> simp_all [Bind.bind, Except.bind, pure, Except.pure]
      rfl

end FirBlueprint.Targets.UnifiedFragment
