import FirBlueprint.Targets.UnifiedFragmentBinderLayout
import FirBlueprint.Targets.UnifiedFragmentStackAcceptance

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open Fir.LeanIR (ImpureProgram)
open FirBlueprint.Contracts.UnifiedFragment
open Fir.LeanIR.ImpureHygiene

namespace FirBlueprint.Targets.UnifiedFragment

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

open private names RowsAgree.mk joinMember from FirBlueprint.Targets.UnifiedFragmentBinderLayout
open private caseBodySmaller joinBodySmaller from FirBlueprint.Contracts.UnifiedFragment
open private FirTalos.Concrete.findLocalKind?_of_getLocal from FirTalos.ConcreteStructuredValidation

private theorem labelsAppend (a b : List Instruction) :
    collectLabels (a ++ b) = collectLabels a ++ collectLabels b := by
  simp [collectLabels_eq_flatMap, List.flatMap_append]

private theorem labelsCons (i : Instruction) (xs : List Instruction) :
    collectLabels (i :: xs) = collectLabelsInstruction i ++ collectLabels xs := by
  simp [collectLabels_eq_flatMap]

private theorem labelsNil : collectLabels [] = [] := by simp [collectLabels_eq_flatMap]

local macro "unified_labels" : tactic =>
  `(tactic| simp only [labelsAppend, labelsCons, labelsNil, collectLabelsInstruction, List.append_nil,
    List.nil_append, List.cons_append, List.count_append, List.count_cons, List.count_nil, Nat.add_zero,
    Nat.zero_add, codeBinders, altsBinders, LCNF.Alt.getCode] at *)

private abbrev CompiledArm (ctx : Context) (labels : List FVarId) (result : AbiKind)
    (binders : List FVarId) (tape : List Instruction) :=
  HasReadyImports tape ∧ BodyTyping ctx.program ctx.localKinds result labels tape ∧ LabelBound tape binders

private theorem compileAlternatives {ctx : Context} {id : FVarId} {alts : List (LCNF.Alt .impure)}
    {labels : List FVarId} {result kind} (read : findLocalKind? ctx.localKinds id = some kind)
    (mode : supportedCaseDiscriminatorMode? kind = some (caseDiscriminatorMode ctx id))
    (normalized : caseAltsNormalized alts = true)
    (bounds : ∀ info body, LCNF.Alt.ctorAlt info body ∈ alts →
      caseConstructorTagFits (caseDiscriminatorMode ctx id) info = true)
    (arms : ∀ alt ∈ alts, ∃ tape, compileCode ctx alt.getCode = .ok tape ∧ CompiledArm ctx labels result (codeBinders alt.getCode) tape) :
    ∃ fallback tape, compileCaseFallback ctx alts = .ok fallback ∧
      compileCaseChain ctx id alts fallback = .ok tape ∧ CompiledArm ctx labels result (altsBinders alts) tape := by
  induction alts with
  | nil => exact ⟨_, [.unreachable], rfl, by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure], by unified_plain_imports, .unreachable, emptyLabelBound (by unified_labels) _⟩
  | cons alt rest ih =>
    obtain ⟨yes, emitted, yesOk, yesTyped, yesBound⟩ := arms alt (.head _)
    cases alt with
    | alt _ _ _ h => nomatch h
    | default body =>
      have empty : rest = [] := by simpa [caseAltsNormalized] using normalized
      subst rest
      exact ⟨yes, yes, by simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt,
        LCNF.Alt.getCode] using emitted, by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure], yesOk, yesTyped, by simpa [altsBinders, LCNF.Alt.getCode] using yesBound⟩
    | ctorAlt info body =>
      obtain ⟨fallback, no, hf, hn, noOk, noTyped, noBound⟩ := ih normalized
        (fun i b h => bounds i b (.tail _ h)) (fun a h => arms a (.tail _ h))
      have fits := bounds info body (.head _)
      refine ⟨fallback, caseTagTest (caseDiscriminatorMode ctx id) id info ++
        [caseTagEq (caseDiscriminatorMode ctx id), .ifElse yes no], ?_, ?_, ?_, .branch read mode yesTyped noTyped, ?_⟩
      · simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using hf
      · unfold compileCaseChain compileCaseChainWith at hn ⊢
        change compileCode ctx body = .ok yes at emitted
        rw [compileCaseChainWithM.eq_def]
        simp [fits, emitted, hn, Bind.bind, Except.bind, pure, Except.pure]

      · have branches := HasReadyImports.branch yesOk noOk
        cases caseDiscriminatorMode ctx id with
        | scalarUInt8 =>
          exact HasReadyImports.append (a := [.localGet id, .i32Const .uint8 (UInt32.ofNat info.cidx), .i32Eq])
            (by unified_plain_imports) branches
        | objectTag =>
          have tag : HasReadyImports [.call (.runtime .getTag)] := .call ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
          exact ((HasReadyImports.append (a := [.localGet id]) (by unified_plain_imports) tag).append
            (b := [.i64Const .uint64 (UInt64.ofNat info.cidx), .i64Eq]) (by unified_plain_imports)).append branches

      · intro key
        have a := yesBound key
        have b := noBound key
        cases caseDiscriminatorMode ctx id <;> simp only [caseTagTest, caseTagEq] <;> unified_labels <;> omega

/-- Every residual body compiles under the local and join layouts established
by source validation. The induction includes unreachable case arms and join bodies. -/
theorem PreparedBody.compiles {ctx : Context} {scope joins result code}
    (ready : PreparedBody ctx.program ctx scope joins result code) :
    ∃ tape, compileCode ctx code = .ok tape ∧ CompiledArm ctx (joins.map Prod.fst) result (codeBinders code) tape := by
  cases eq : code <;> rw [eq] at ready
  case «return» id =>
    have h := ready.checked
    cases read : findLocalKind? scope id with
    | none => simp [checkUnifiedCode, read] at h
    | some k =>
      exact ⟨_, compileCode_return (ready.aligned read), by unified_plain_imports,
        .ret (FirTalos.Concrete.findLocalKind?_of_getLocal (ready.aligned read)) (AbiKind.leanCompatible_of_refines
          (by simpa [checkUnifiedCode, read] using h)), emptyLabelBound (by unified_labels) _⟩
  case «let» decl tail =>
    obtain ⟨_, _, ann, val, selected, write, rest⟩ := ready.letParts
    obtain ⟨_, head⟩ := unifiedLetCompiled ann val selected ready.aligned
    obtain ⟨_, compiled, tailOk, tailTyped, tailBound⟩ := PreparedBody.compiles rest
    have typed := letTyping ann val selected ready.aligned head
    refine ⟨_, compileCode_let head compiled,
      ((letImports ann val selected ready.aligned head).append (b := [.localSet decl.fvarId]) (by unified_plain_imports)).append tailOk,
      .letBind typed (FirTalos.Concrete.findLocalKind?_of_getLocal write) tailTyped, ?_⟩
    intro key
    have old := tailBound key
    simp only [labelsAppend, typed.labels, List.nil_append]
    unified_labels
    omega
  case jp join tail =>
    obtain ⟨_, dest, entry⟩ := ready.joinParts
    let inner := { ctx with joins := (join.fvarId, join) :: ctx.joins }
    obtain ⟨_, he, entryOk, entryTyped, entryBound⟩ := PreparedBody.compiles (ctx := inner) entry
    obtain ⟨_, hd, destOk, destTyped, destBound⟩ := PreparedBody.compiles (ctx := inner) dest
    refine ⟨_, ?_, (entryOk.block join.fvarId).append destOk, .joinPoint entryTyped destTyped, ?_⟩
    case refine_2 =>
      intro key
      have a := entryBound key
      have b := destBound key
      unified_labels
      omega
    apply finishCompileResult_eq_ok_iff.mpr
    rw [compileCodeCore.eq_def]
    change (do
      let e ← compileCodeCore inner tail
      let d ← compileCodeCore inner join.value
      pure ([.block join.fvarId e] ++ d) : CompileM _) = _
    rw [finishCompileResult_eq_ok_iff.mp he, finishCompileResult_eq_ok_iff.mp hd]
    rfl
  case jmp id args =>
    have h := ready.checked
    cases found : Fir.Wasm.findJoinPoint? joins id with
    | none => simp [checkUnifiedCode, found] at h
    | some join =>
      have actual := ready.visible found
      have valid : checkUnifiedCode ctx.program scope ctx.joins result (.jmp id args) = true := by
        simpa only [checkUnifiedCode, found, actual] using h
      obtain ⟨_, _, sameJoin, rows, compiled⟩ := unifiedJumpCompiled valid ready.aligned
      obtain rfl := Option.some.inj (actual.symm.trans sameJoin)
      obtain ⟨row, member, nameEq, rfl⟩ := joinMember found
      have transfer := transferTyping rows ready.aligned (ready.active row member).2
      have named : row.1 = id := congrArg FVarId.mk nameEq
      refine ⟨_, compiled, jumpImports id rows, .jump (List.mem_map.mpr ⟨row, member, named⟩) transfer,
        emptyLabelBound ?_ _⟩
      simp only [labelsAppend, transfer.labels.1, transfer.labels.2]
      unified_labels
  case cases cases =>
    obtain ⟨_, _, _, _, valid⟩ := ready.validated
    obtain ⟨kind, mode, read, selected, _, _, norm, alts⟩ := valid.cases_eq
    have lookup := FirTalos.Concrete.findLocalKind?_of_getLocal (ready.aligned read)
    have modeEq : caseDiscriminatorMode ctx cases.discr = mode := by
      cases kind <;> simp_all [caseDiscriminatorMode, supportedCaseDiscriminatorMode?]
    obtain ⟨_, _, fallback, chain, ops, typed, bound⟩ := compileAlternatives (ctx := ctx) (id := cases.discr) lookup (modeEq.symm ▸ selected) norm
      (fun info body member => by
        have h := supportedAltWithJoins_of_mem alts member
        rw [modeEq]
        simp only [supportedAltWithJoins, Bool.and_eq_true] at h
        exact h.1)
      (fun alt member => PreparedBody.compiles (ready.caseArm member))
    exact ⟨_, compileCode_cases fallback chain, ops, typed, by simpa only [codeBinders] using bound⟩
  case inc id n check persist tail _ =>
    have h := ready.checked
    cases check <;> cases persist <;> simp [checkUnifiedCode] at h
    obtain ⟨k, read, object, rest⟩ := ready.incParts
    obtain ⟨_, compiled, tailOk, tailTyped, tailBound⟩ := PreparedBody.compiles rest
    refine ⟨_, compileCode_inc (ready.aligned read) compiled, ?_,
      .effect (FirTalos.Concrete.findLocalKind?_of_getLocal (ready.aligned read))
        (by cases k <;> first | rfl | contradiction) rfl tailTyped, ?_⟩
    case refine_2 =>
      intro key
      have old := tailBound key
      unified_labels
      exact old
    exact (HasReadyImports.append (a := [.localGet id]) (by unified_plain_imports)
      (HasReadyImports.call (op := .inc n true) ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩)).append tailOk
  case dec id n check persist fields tail _ =>
    have h := ready.checked
    cases check <;> cases persist <;> simp [checkUnifiedCode] at h
    obtain ⟨k, read, object, rest⟩ := ready.decParts
    obtain ⟨_, compiled, tailOk, tailTyped, tailBound⟩ := PreparedBody.compiles rest
    refine ⟨_, compileCode_dec (ready.aligned read) compiled, ?_,
      .effect (FirTalos.Concrete.findLocalKind?_of_getLocal (ready.aligned read))
        (by cases k <;> first | rfl | contradiction) rfl tailTyped, ?_⟩
    case refine_2 =>
      intro key
      have old := tailBound key
      unified_labels
      exact old
    exact (HasReadyImports.append (a := [.localGet id]) (by unified_plain_imports)
      (HasReadyImports.call (op := .dec n true fields) ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩)).append tailOk
  all_goals have h := ready.checked; simp [checkUnifiedCode] at h
termination_by sizeOf code
decreasing_by
  all_goals rw [eq]
  all_goals first
    | exact caseBodySmaller _ _ (Array.mem_toList_iff.mp member)
    | exact joinBodySmaller _ _
    | simp_wf

open private FirTalos.Concrete.declarationParamStep FirTalos.Concrete.declarationParamFold_name_mem
  from FirTalos.ConcreteReuseCapacityCacheCorrectness

private theorem insertedNames {name : Name} (rows initial : LocalKinds)
    (member : name ∈ (applyLocalKindInsertions initial rows).map (·.fst.name)) :
    name ∈ initial.map (·.fst.name) ∨ name ∈ rows.map (·.fst.name) := by
  induction rows generalizing initial with
  | nil => exact .inl member
  | cons row rest ih =>
    rcases ih (insertLocal initial row.1 row.2) member with h | h
    · simp only [insertLocal, List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr (.head _)
      · obtain ⟨entry, present, rfl⟩ := List.mem_map.mp h
        exact .inl (List.mem_map.mpr ⟨entry, (List.mem_filter.mp present).1, rfl⟩)
    · exact .inr (.tail _ h)

/-- Stack and control-flow evidence for an emitted function, including
the uniqueness check on all nested block labels. -/
structure FunctionTyping (program : ImpureProgram) (fn : Function) : Prop where
  imports : HasReadyImports fn.body
  stack : ∃ result, fn.results = #[result] ∧
    BodyTyping program (fn.params ++ fn.locals).toList result [] fn.body
  labels : (collectLabels fn.body).Nodup
  localsUnique : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup

/-- Production lowering emits a function for each source-admitted code
declaration, independently of whether that declaration is ever called. -/
theorem unifiedCodeDeclarationLowered {program : ImpureProgram} {entry : Name}
    (source : UnifiedProgram program entry) {decl : LCNF.Decl .impure}
    (member : decl ∈ program.decls.toList) {body : LCNF.Code .impure} (code : decl.value = .code body) :
    ∃ fn, lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn) ∧ fn.name = decl.name ∧ FunctionTyping program fn := by
  have check := source.declarations _ member
  rw [checkUnifiedDecl, Bool.and_eq_true] at check
  have checked := check.2
  cases ann : unifiedAbi? decl.type with
  | none => simp [ann] at checked
  | some declared =>
    cases pars : addSupportedDeclarationParams? program decl with
    | none => simp [ann, code, pars] at checked
    | some scope =>
      cases selected : effectiveDeclarationResultKind? decl with
      | none => simp [ann, code, pars, selected] at checked
      | some result =>
        simp only [ann, code, pars, selected, Option.any_some] at checked
        have all := source.supported
        simp only [WasmSupported, supportedProgram, Bool.and_eq_true, Array.all_eq_true'] at all
        have supported := all.1.1 decl (Array.mem_toList_iff.mp member)
        simp only [supportedDecl, code, pars, selected, Bool.and_eq_true] at supported
        have valid : ConcreteStructuredValidationFocus program [] scope (some result) [] [] body :=
          ⟨by simpa [supportedDecl, code, pars, selected, supportedCode] using
            supported.2.2⟩
        obtain ⟨ps, raw, updates, ls, hps, hr, hu, hl, kinds⟩ := unifiedDeclarationBinderKinds source member code
        have same := Except.ok.inj (hps.symm.trans (addSupportedDeclarationParams?_lowered pars))
        subst ps
        let ctx : Context := {program, localKinds := scope.reverse ++ ls.reverse, cachedDeclarations := #[]}
        have unique := declHygienic_binderNamesUnique
          (Array.all_eq_true'.mp source.supported.impureHygienic _ (Array.mem_toList_iff.mp member))
        simp only [declBinders, code] at unique
        have layout : BinderLayout program ctx.localKinds body := by
          refine ⟨raw, updates, hr, hu, RowsAgree.mk ?_ (fun (id,k) h => kinds id k (.inl h)) ?_⟩
          · have nodup := unique.right_of_append.sublist (collectLocalKindInsertions_names_sublist _ _ hr)
            simpa [names, List.Nodup, List.pairwise_map, Function.comp_def] using nodup
          · rintro ⟨id,k⟩ inserted fresh
            exact kinds _ _ (.inr ⟨inserted, fun u mem same => fresh (List.mem_map.mpr ⟨u, mem, same⟩)⟩)
        have ready : PreparedBody program ctx scope [] result body := by
          refine ⟨checked, ⟨_, _, _, _, valid⟩, ?_, layout, unique.right_of_append,
            fun h => h, by simp, by simp⟩
          intro id k found
          have read := findLocalKind?_reverse_eq_some (addSupportedDeclarationParams?_namesNodup pars) found
          simp [ctx, getLocal, findLocalKind?_append_eq_some (right := ls.reverse) read]
        obtain ⟨tape, compiled, ops, typed, labels⟩ := PreparedBody.compiles (ctx := ctx) ready
        have rawEq : collectLocals [] body = .ok (applyLocalKindInsertions [] raw) := by
          simp [collectLocals, hr, Bind.bind, Except.bind, pure, Except.pure]
        have ids : (codeBinders body).Nodup :=
          unique.right_of_append.imp (fun h e => h (congrArg FVarId.name e))
        have noLabelsRepeated := List.nodup_iff_count.mpr (fun id =>
          (labels id).trans (List.nodup_iff_count.mp ids id))
        have localNames : ls.map (·.fst.name) =
            (applyLocalKindInsertions [] raw).map (·.fst.name) := by
          have eq : applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] raw) updates = ls := by
            simpa [refineNamedCallLocalKinds, hu, Bind.bind, Except.bind, pure, Except.pure] using hl
          rw [← eq, applyEffectiveLocalKindUpdates_names]
        have distinct : ((scope.reverse ++ ls.reverse).map (·.fst.name)).Nodup := by
          simp only [List.map_append, List.map_reverse, List.nodup_append, List.nodup_reverse, localNames]
          refine ⟨addSupportedDeclarationParams?_namesNodup pars,
            applyLocalKindInsertions_names_nodup [] raw (by simp), ?_⟩
          intro left hleft right hright
          obtain ⟨p, present, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hleft)
          have added := hps
          change decl.params.foldlM (FirTalos.Concrete.declarationParamStep program decl) [] = .ok scope at added
          rw [← Array.foldlM_toList] at added
          have pm := FirTalos.Concrete.declarationParamFold_name_mem added present
          simp only [List.map_nil, List.append_nil] at pm
          obtain ⟨param, pm, eq⟩ := List.mem_map.mp pm
          have rm := insertedNames raw [] (List.mem_reverse.mp hright)
          simp only [List.map_nil, List.not_mem_nil, false_or] at rm
          obtain ⟨r, hr', rfl⟩ := List.mem_map.mp rm
          rw [← eq]
          exact (List.pairwise_append.mp unique).2.2 _ (List.mem_map.mpr ⟨param, pm, rfl⟩) _
            ((collectLocalKindInsertions_names_sublist _ _ hr).subset (List.mem_map.mpr ⟨r, hr', rfl⟩))
        unfold lowerDeclWithClosureCandidates
        simp [code, hps, rawEq, hl, show ({ program := program, localKinds := scope.reverse ++ ls.reverse, cachedDeclarations := #[], closureCandidates? := none } : Context) = ctx from rfl, compiled, selected,
          Bind.bind, Except.bind, pure, Except.pure]
        exact ⟨ops, ⟨result, rfl, by simpa [ctx] using typed⟩, noLabelsRepeated, by simpa using distinct⟩

open FirBlueprint.Contracts.CoreFragment (isCodeDecl)
open private Collected Collected.unique Collected.ready from FirBlueprint.Targets.UnifiedFragmentImportAcceptance
open private emitExternal from FirBlueprint.Targets.UnifiedFragmentAcceptance
open private foldUnchanged from FirBlueprint.Targets.UnifiedFragmentLowering
open private FirTalos.Concrete.resolveImports from FirTalos.ConcreteResolver
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

private theorem loweredFunctions {program : ImpureProgram} {entry : Name}
    (source : UnifiedProgram program entry) :
    ∃ functions, program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok functions ∧
      functions.toList.map Function.name = (program.decls.toList.filter isCodeDecl).map (·.name) ∧
      ∀ fn ∈ functions.toList, FunctionTyping program fn := by
  have go (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ (fns : List Function), ds.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok fns ∧
        fns.map Function.name = (ds.filter isCodeDecl).map (·.name) ∧
        ∀ fn ∈ fns, FunctionTyping program fn := by
    induction ds with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons d rest ih =>
      obtain ⟨fns, lowered, namesEq, facts⟩ := ih (fun x h => members x (.tail _ h))
      cases value : d.value with
      | extern =>
        have skip : lowerDeclWithClosureCandidates program #[] none d = .ok none := by
          simp [lowerDeclWithClosureCandidates, value, pure, Except.pure]
        exact ⟨fns, by simpa [List.filterMapM_cons, skip, Bind.bind, Except.bind] using lowered,
          by simpa [isCodeDecl, value] using namesEq, facts⟩
      | code body =>
        obtain ⟨fn, emit, name, ready⟩ := unifiedCodeDeclarationLowered source (members d (.head _)) value
        exact ⟨fn :: fns, by simp [List.filterMapM_cons, emit, lowered, Bind.bind, Except.bind, pure, Except.pure],
          by simp [isCodeDecl, value, name, namesEq], List.forall_mem_cons.mpr ⟨ready, facts⟩⟩
  obtain ⟨fns, emitted, namesEq, ready⟩ := go program.decls.toList (fun _ h => h)
  exact ⟨fns.toArray, by rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, emitted]; rfl,
    by simpa using namesEq, by simpa using ready⟩

private theorem collectedOperations (fns : Array Function)
    (ready : ∀ fn ∈ fns.toList, HasReadyImports fn.body) :
    (collectRuntimeOps fns).toList.Nodup ∧ ∀ op ∈ collectRuntimeOps fns, RuntimeImportReady op := by
  have loop (xs : List Function) (good : ∀ fn ∈ xs, HasReadyImports fn.body)
      (st : Array RuntimeOp × Std.HashSet RuntimeOp) (initial : Collected st) :
      Collected (xs.foldl (fun s f => f.body.foldl collectInstruction s) st) := by
    induction xs generalizing st with
    | nil => exact initial
    | cons f fs ih => exact ih (fun g h => good g (.tail _ h)) _ (good f (.head _) st initial)
  have init : Collected (#[], Std.HashSet.emptyWithCapacity fns.size) := by
    constructor <;> simp
  have final := loop fns.toList ready _ init
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, Array.size_empty, Nat.zero_add]
  exact ⟨Collected.unique final, Collected.ready final⟩

/-- The runtime prefix resolves at any starting offset before an already
resolvable external suffix. Import numbering remains in production order. -/
private theorem resolvePrefix (ops : List RuntimeOp) (good : ∀ op ∈ ops, RuntimeImportReady op)
    (exts : List Fir.Wasm.Import) (suffix : ∀ offset, ∃ hosts, FirTalos.Concrete.resolveImports offset exts = .ok hosts)
    (start index : Nat) :
    ∃ hosts, FirTalos.Concrete.resolveImports index (((ops.zipIdx start).map fun (op,i) => runtimeImport i op) ++ exts) = .ok hosts := by
  induction ops generalizing index start with
  | nil => simpa using suffix index
  | cons op rest ih =>
    obtain ⟨tail, ht⟩ := ih (fun o h => good o (.tail _ h)) (start + 1) (index + 1)
    have ready := good op (.head _)
    obtain ⟨host, fn, params, results⟩ := ready.host
    refine ⟨{ key := .runtime op, function := host } :: tail, ?_⟩
    have self (ks : List AbiKind) : (ks.map FirTalos.abiKind == ks.map FirTalos.abiKind) = true := by
      induction ks with
      | nil => rfl
      | cons k ks ih =>
        change ((_ == _) && (ks.map FirTalos.abiKind == ks.map FirTalos.abiKind)) = true
        rw [ih]
        cases k <;> rfl
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append, FirTalos.Concrete.resolveImports, runtimeImport,
      ready.wellFormed, fn, params, results, beq_self_eq_true, bne, self, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    erw [ht]

/-- The production lowerer emits one export per code declaration, followed
in the import table by precisely the source externals in declaration order. -/
def unifiedSymbolicModule (fns : Array Function) (exts : Array Fir.Wasm.Import) : Fir.Wasm.Module :=
  let ops := collectRuntimeOps fns
  { imports := ops.mapIdx runtimeImport ++ exts, functions := fns, exports := fns.map Function.name,
    initializers := #[], runtimeOperations := ops, closureDispatch := #[], closureDescriptors := #[] }

structure UnifiedModule (program : ImpureProgram) (symbolic : Fir.Wasm.Module) : Prop where
  shape : ∃ exts, program.decls.filterMapM emitExternal = .ok exts ∧
    symbolic = unifiedSymbolicModule symbolic.functions exts
  operationsUnique : symbolic.runtimeOperations.toList.Nodup
  operations : ∀ op ∈ symbolic.runtimeOperations, RuntimeImportReady op
  names : symbolic.functions.toList.map Function.name = (program.decls.toList.filter isCodeDecl).map (·.name)
  functionsTyped : ∀ fn ∈ symbolic.functions.toList, FunctionTyping program fn
  importsResolved : ∃ hs, FirTalos.Concrete.resolveImports 0 symbolic.imports.toList = .ok hs

/-- The lowerer succeeds on source admission alone. Its exact first-use import
table is unique, ABI-correct, and resolvable before symbolic validation. -/
theorem unifiedLowering {program : ImpureProgram} {entry : Name} (source : UnifiedProgram program entry) :
    ∃ symbolic, lowerSupported program = .ok symbolic ∧
      UnifiedModule program symbolic := by
  obtain ⟨fns, emitted, namesEq, good⟩ := loweredFunctions source
  obtain ⟨unique, ready⟩ := collectedOperations fns (fun fn h => (good fn h).imports)
  let ops := collectRuntimeOps fns
  have wf : ops.all RuntimeOp.abiWellFormed = true := Array.all_eq_true'.mpr fun op mem => (ready op mem).wellFormed
  obtain ⟨exts, external, suffix⟩ := unifiedExternalImports source
  have noTargets : collectClosureDispatch ops = #[] := by
    unfold collectClosureDispatch
    rw [← Array.foldl_toList]
    exact foldUnchanged _ _ _ fun op mem => by simp [(ready op (Array.mem_toList_iff.mp mem)).noTarget]
  have noDescriptors : collectClosureDescriptors ops = #[] := by
    unfold collectClosureDescriptors
    rw [← Array.foldl_toList]
    exact foldUnchanged _ _ _ fun op mem => by simp [(ready op (Array.mem_toList_iff.mp mem)).noDescriptor]
  let symbolic := unifiedSymbolicModule fns exts
  refine ⟨symbolic, ?_, ⟨exts, external, rfl⟩, unique, ready, namesEq, good, ?_⟩
  · rw [lowerSupported, unifiedValidateSupported source]
    simp only [lower, lowerWithClosureTargetFilter, unifiedCacheEmpty source, Option.map_none, emitted,
      Bind.bind, Except.bind, pure, Except.pure, ← show ops = collectRuntimeOps fns from rfl, wf, ↓reduceIte]
    erw [external]
    simp only [noTargets, noDescriptors]; rfl
  · have all := resolvePrefix ops.toList (fun op h => ready op (Array.mem_toList_iff.mp h)) exts.toList suffix 0 0
    have ordering : (ops.mapIdx runtimeImport).toList = ops.toList.zipIdx.map (fun (op,i) => runtimeImport i op) := by
      apply List.ext_getElem <;> simp [List.getElem_zipIdx]
    change ∃ hs, FirTalos.Concrete.resolveImports 0 (ops.mapIdx runtimeImport ++ exts).toList = .ok hs
    simpa only [Array.toList_append, ordering] using all

/-- Symbolic validation is the resolver’s sole remaining test on this import table. -/
theorem UnifiedModule.resolved {program symbolic} (mod : UnifiedModule program symbolic)
    (validated : validateModule symbolic = .ok ()) : ∃ hosts, resolveHosts symbolic = .ok hosts := by
  obtain ⟨hs, imports⟩ := mod.importsResolved
  exact ⟨⟨hs⟩, by simp [resolveHosts, validated, imports, Bind.bind, Except.bind, pure, Except.pure]⟩

end FirBlueprint.Targets.UnifiedFragment
