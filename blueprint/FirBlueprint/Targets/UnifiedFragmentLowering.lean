import Batteries.Tactic.OpenPrivate
import FirBlueprint.Contracts.UnifiedFragment
import FirTalos.ConcreteStructuredValidation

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

/-- Every admitted external lowers to the two-object ABI consumed by
the natural provider. The source operation selects its result lane. -/
theorem unifiedExternalImport {program : ImpureProgram} {entryName : Name}
    (source : UnifiedProgram program entryName) {decl : LCNF.Decl .impure}
    (member : decl ∈ program.decls.toList) {data : ExternAttrData}
    (external : decl.value = .extern data) :
    ∃ op imp, NatOperation.ofName decl.name = some op ∧ externalImport decl = .ok imp ∧
      imp.key = .external decl.name ∧ imp.signature = ⟨#[.tobject, .tobject], #[op.resultKind]⟩ := by
  have checked := source.declarations decl member
  rw [checkUnifiedDecl, Bool.and_eq_true] at checked
  have valid := checked.2
  cases result : unifiedAbi? decl.type with
  | none => simp [result] at valid
  | some kind =>
    simp only [result, Option.any_some, external, Bool.and_eq_true, beq_iff_eq] at valid
    obtain ⟨operation, parameters⟩ := valid
    cases named : NatOperation.ofName decl.name with
    | none => simp [named] at operation
    | some op =>
      have same : op.resultKind = kind := by simpa [named] using operation
      have output := abiOfUnified result
      rw [← same] at output
      obtain ⟨left, right, pair⟩ : ∃ left right, decl.params = #[left, right] := by
        have len := congrArg Array.size parameters
        simp at len
        have count : decl.params.toList.length = 2 := by simpa using len
        have pair := congrArg List.toArray (List.eq_getElem_of_length_eq_two _ count)
        exact ⟨_, _, by simpa using pair⟩
      rw [pair] at parameters
      have two : [unifiedAbi? left.type, unifiedAbi? right.type] = [some .tobject, some .tobject] := by
        simpa [Function.comp_def] using congrArg Array.toList parameters
      simp only [List.cons.injEq, and_true] at two
      let imp : Fir.Wasm.Import := {
        key := .external decl.name
        moduleName := "lean.extern"
        itemName := decl.name.toString
        signature := ⟨#[.tobject, .tobject], #[op.resultKind]⟩
        externalTypes? := some ⟨#[left.type, right.type], decl.type⟩ }
      refine ⟨op, imp, rfl, ?_, rfl, rfl⟩
      simp [externalImport, ExternalTypes.signature, resultKinds, pair,
        imp, abiOfUnified two.1, abiOfUnified two.2, output, Bind.bind, Except.bind, pure, Except.pure]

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

end FirBlueprint.Targets.UnifiedFragment
