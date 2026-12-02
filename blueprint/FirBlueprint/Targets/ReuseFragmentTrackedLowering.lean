import FirBlueprint.Contracts.ReuseFragmentTracked
import FirBlueprint.Targets.CoreFragmentLowering
import FirTalos.ConcreteSourceValidation

/-! Static admission for the capacity-tracked reuse fragment. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds declBinders codeBinders)
open FirBlueprint.Contracts.ReuseFragment
open FirBlueprint.Contracts.CoreFragment (CoreLet CoreCaseTable ScopedArg ScopedArgs)
open private targetMember callTarget foldPreserves ParameterABI parameterRows objectArgRows
  supportedArgRows supportedNamedArgs objectKindFacts ctorTagFits ctorRefines normalizedCaseTable
  StableLocals extendLocals altBindersSublist arrayForM_ok
  from FirBlueprint.Targets.CoreFragmentLowering
open private bindersUniqueOfNames insertObjectRows findObjectRow from FirBlueprint.Targets.NatFragmentLowering
open private erasedOnlyParameterAux parameterAcceptsErasedForwardingAux erasedParameterTraversalFuel
  namedArgsForwardToErasedParameterAux letValueForwardsToErasedParameterAux
  fvarForwardedToErasedParameterAux fvarForwardedToErasedParameterAltAux from Fir.Wasm.Lower

namespace FirBlueprint.Targets.ReuseFragment

open FirBlueprint.Targets.CoreFragment (ObjectLocal coreObjectCompatible)
open FirBlueprint.Targets.NatFragment (objectRows)

variable {program : ImpureProgram} {entryName : Name} {scope : Scope}
variable {code : LCNF.Code .impure} {decl : LCNF.Decl .impure}

private theorem lookupInVars {vars : List FVarId} {id : FVarId}
    (member : id.name ∈ vars.map (·.name)) : vars.contains id = true := by
  obtain ⟨old, present, same⟩ := List.mem_map.mp member
  have equal : old = id := by cases old; cases id; cases same; rfl
  simpa [equal] using present

private theorem codeScoped (valid : ReuseCode program scope code)
    (typed : checkReuseAnnotations code = true) (vars : List FVarId)
    (objects : ∀ name ∈ scope.vars, name ∈ vars.map (·.name))
    (tokens : ∀ name ∈ scope.tokens, name ∈ vars.map (·.name)) :
    Fir.LeanIR.ImpureHygiene.codeScoped { vars } code = true := by
  induction valid generalizing vars with
  | ret inScope =>
    simpa [Fir.LeanIR.ImpureHygiene.codeScoped] using lookupInVars (objects _ inScope)
  | @letBind scope decl tail valid _ ih =>
    rw [checkReuseAnnotations, Bool.and_eq_true, decide_eq_true_eq] at typed
    have operands {args : Array (LCNF.Arg .impure)} (valid : ScopedArgs scope.toScope args) :
        Fir.LeanIR.ImpureHygiene.argsScoped vars args = true := by
      apply Array.all_eq_true'.mpr
      intro arg member
      have argValid := valid arg (Array.mem_toList_iff.mpr member)
      cases arg with
      | fvar id => exact lookupInVars (objects _ argValid)
      | erased => exact False.elim argValid
      | type _ impossible => nomatch impossible
    have scopedValue : Fir.LeanIR.ImpureHygiene.letValueScoped vars decl.value = true := by
      cases eq : decl.value <;> simp only [eq, ReuseLet] at valid
      case reset => exact lookupInVars (objects _ valid)
      case reuse => exact Bool.and_eq_true_iff.mpr ⟨lookupInVars (tokens _ valid.1), operands valid.2.2⟩
      all_goals
        first
        | exact (by cases valid; first | rfl | exact operands (by assumption) |
            exact lookupInVars (objects _ (by assumption)))
        | cases valid
    have push (name : Name) (old : name ∈ vars.map (·.name)) :
        name ∈ ((decl.fvarId :: vars).map (·.name)) := List.mem_cons_of_mem _ old
    have nextObjects : ∀ name ∈ (scope.bind program decl).vars,
        name ∈ ((decl.fvarId :: vars).map (·.name)) := by
      intro name member
      cases eq : decl.value <;>
        simp only [Scope.bind, eq, FirBlueprint.Contracts.CoreFragment.Scope.bind] at member
      case reset => exact push name (objects name (List.mem_of_mem_erase member))
      all_goals
        rcases List.mem_cons.mp member with rfl | old
        · exact List.mem_cons_self
        · exact push _ (objects _ old)
    have nextTokens : ∀ name ∈ (scope.bind program decl).tokens,
        name ∈ ((decl.fvarId :: vars).map (·.name)) := by
      intro name member
      cases eq : decl.value <;> simp only [Scope.bind, eq] at member
      case reset =>
        rcases List.mem_cons.mp member with rfl | old
        · exact List.mem_cons_self
        · exact push _ (tokens _ old)
      case reuse => exact push _ (tokens _ (List.mem_of_mem_erase member))
      all_goals exact push _ (tokens _ member)
    simpa [Fir.LeanIR.ImpureHygiene.codeScoped, typed.1, LCNF.ImpureType.tobject,
      scopedValue] using ih typed.2 (decl.fvarId :: vars) nextObjects nextTokens
  | @cases scope cases inScope table _ ih =>
    rw [checkReuseAnnotations, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at typed
    have branches (alts : List (LCNF.Alt .impure))
        (verified : ∀ alt ∈ alts, Fir.LeanIR.ImpureHygiene.codeScoped { vars } alt.getCode = true) :
        Fir.LeanIR.ImpureHygiene.altsScoped { vars } alts = true := by
      induction alts with
      | nil => simp [Fir.LeanIR.ImpureHygiene.altsScoped]
      | cons alt rest ih =>
        have head := verified alt (by simp)
        have tail := ih fun other member => verified other (List.mem_cons_of_mem _ member)
        cases alt with
        | ctorAlt info body =>
          simpa [Fir.LeanIR.ImpureHygiene.altsScoped, LCNF.Alt.getCode, tail] using head
        | default body =>
          simpa [Fir.LeanIR.ImpureHygiene.altsScoped, LCNF.Alt.getCode, tail] using head
        | alt _ _ _ impossible => nomatch impossible
    have found : cases.discr ∈ vars := by simpa using lookupInVars (objects _ inScope)
    simp only [Fir.LeanIR.ImpureHygiene.codeScoped, typed.1, LCNF.ImpureType.tobject,
      Fir.LeanIR.ImpureHygiene.exprScoped_const, List.contains_iff_mem.mpr found, Bool.true_and]
    apply branches
    intro alt member
    have inArray := Array.mem_toList_iff.mp member
    exact ih alt member (typed.2 ⟨alt, inArray⟩ (by simp)) vars objects tokens
  | @inc scope id amount check persistent tail inScope _ ih =>
    rw [checkReuseAnnotations] at typed
    simpa only [Fir.LeanIR.ImpureHygiene.codeScoped, lookupInVars (id := id) (objects _ inScope),
      Bool.true_and] using ih typed vars objects tokens
  | @dec scope id amount tail inScope _ ih =>
    rw [checkReuseAnnotations] at typed
    simpa only [Fir.LeanIR.ImpureHygiene.codeScoped, lookupInVars (id := id) (objects _ inScope),
      Bool.true_and] using ih typed vars objects tokens

private theorem declarationHygiene (valid : ReuseDecl program decl) (typed : CanonicalReuseDecl decl) :
    Fir.LeanIR.ImpureHygiene.declHygienic decl = true := by
  have signature : decl.params.all (fun param =>
      Fir.LeanIR.ImpureHygiene.exprScoped (paramIds decl.params) param.type) = true := by
    apply Array.all_eq_true'.mpr
    intro param member
    simp [typed.2.1 param (Array.mem_toList_iff.mpr member), LCNF.ImpureType.tobject]
  have distinct := bindersUniqueOfNames valid.2.1
  cases value : decl.value with
  | extern _ => simpa [Fir.LeanIR.ImpureHygiene.declHygienic, declBinders, value,
      signature, typed.1, LCNF.ImpureType.tobject] using distinct
  | code body =>
    have bodyValid : ReuseCode program { vars := (paramIds decl.params).map (·.name) } body :=
      by simpa only [value] using valid.2.2
    have annotations : checkReuseAnnotations body = true := by simpa only [value] using typed.2.2
    have bodyScoped := codeScoped bodyValid annotations (paramIds decl.params)
      (fun _ h => h) (by simp)
    simpa [Fir.LeanIR.ImpureHygiene.declHygienic, declBinders, value,
      signature, typed.1, LCNF.ImpureType.tobject, bodyScoped] using distinct

private theorem codeCache (valid : ReuseCode program scope code) (acc : Array Name) :
    collectCachedCallsCode acc code = acc := by
  induction valid with
  | ret => apply collectCachedCallsCode_return
  | @letBind scope decl tail value _ ih =>
    cases valueEq : decl.value with
    | fap name args =>
      simp only [valueEq, ReuseLet] at value
      cases value with
      | call call _ =>
        obtain ⟨_, _, nonempty, _⟩ := callTarget call
        have notEmpty : args.isEmpty = false := by
          have notNil : args ≠ #[] := by intro eq; simp [eq] at nonempty
          simpa using notNil
        rw [collectCachedCallsCode_nonemptyFap _ _ _ _ _ valueEq notEmpty, ih]
    | _ => simpa [collectCachedCallsCode, valueEq] using ih
  | @cases scope cases _ _ _ ih =>
    rw [collectCachedCallsCode, ← Array.foldl_toList]
    apply foldPreserves
    intro alt _
    have valid := ih alt.val (Array.mem_toList_iff.mpr alt.property)
    obtain ⟨alt, member⟩ := alt
    cases alt with
    | ctorAlt info body => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using valid
    | default body => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using valid
    | alt _ _ _ impossible => nomatch impossible
  | inc _ _ ih => simpa [collectCachedCallsCode] using ih
  | dec _ _ ih => simpa [collectCachedCallsCode] using ih

theorem trackedReuseCacheEmpty (source : ReuseProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply foldPreserves
  intro decl member
  have valid := (source.declarations decl member).2.2
  cases value : decl.value with
  | extern _ => rfl
  | code code => exact codeCache (by simpa only [value] using valid) #[]

private theorem noForwarding (valid : ReuseCode program scope code) (fuel : Nat)
    (visited : List (Name × Name)) (id : FVarId)
    (noSink : ∀ target ∈ program.decls.toList, ∀ param ∈ target.params.toList,
      parameterAcceptsErasedForwardingAux program fuel visited target param = false) :
    fvarForwardedToErasedParameterAux program fuel visited id code = false := by
  induction valid with
  | ret => simp [fvarForwardedToErasedParameterAux]
  | @letBind scope decl tail value _ ih =>
    rw [fvarForwardedToErasedParameterAux, ih, Bool.or_false]
    have named (name : Name) (args : Array (LCNF.Arg .impure)) :
        namedArgsForwardToErasedParameterAux program fuel visited id name args = false := by
      rw [namedArgsForwardToErasedParameterAux]
      split
      · rename_i target found
        apply Bool.and_eq_false_iff.mpr
        right
        apply Array.any_eq_false'.mpr
        intro pair _
        obtain ⟨i, hi, eq⟩ := Array.mem_extract_iff_getElem.mp (Array.of_mem_zip pair.property).1
        have member : pair.val.fst ∈ target.params.toList :=
          Array.mem_toList_iff.mpr (eq ▸ Array.getElem_mem (by omega))
        have rejects := noSink target (targetMember found) pair.val.fst member
        cases arg : pair.val.snd with
        | fvar id => simp [rejects]
        | erased => simp
        | type _ impossible => nomatch impossible
      · rfl
    cases valueEq : decl.value <;> simp [letValueForwardsToErasedParameterAux, named]
  | @cases scope cases _ _ _ ih =>
    rw [fvarForwardedToErasedParameterAux]
    apply Array.any_eq_false'.mpr
    intro alt _
    have body := ih alt.val (Array.mem_toList_iff.mpr alt.property)
    obtain ⟨alt, member⟩ := alt
    cases alt with
    | ctorAlt info code =>
      simpa [fvarForwardedToErasedParameterAltAux, LCNF.Alt.getCode] using body
    | default code => simpa [fvarForwardedToErasedParameterAltAux, LCNF.Alt.getCode] using body
    | alt _ _ _ impossible => nomatch impossible
  | inc _ _ ih => simpa [fvarForwardedToErasedParameterAux] using ih
  | dec _ _ ih => simpa [fvarForwardedToErasedParameterAux] using ih

private theorem noErasedSink (source : ReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) (fuel : Nat) (visited : List (Name × Name))
    (decl : LCNF.Decl .impure) (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) (paramMember : param ∈ decl.params.toList) :
    parameterAcceptsErasedForwardingAux program fuel visited decl param = false := by
  induction fuel generalizing visited decl param with
  | zero =>
    rw [parameterAcceptsErasedForwardingAux, (canonical decl member).2.1 param paramMember]
    simp [erasedParameterSinkType_tobject, erasedParameterCarrierType, erasedOnlyParameterAux]
  | succ fuel ih =>
    have noPath : erasedOnlyParameterAux program (fuel + 1) visited decl param = false := by
      cases value : decl.value with
      | extern data => simp [erasedOnlyParameterAux, value]
      | code body =>
        have valid : ReuseCode program { vars := (paramIds decl.params).map (·.name) } body :=
          by simpa only [value] using (source.declarations decl member).2.2
        have absent := noForwarding valid fuel ((decl.name, param.fvarId.name) :: visited)
          param.fvarId (fun target found p pFound => ih _ target found p pFound)
        simp [erasedOnlyParameterAux, value, absent]
    rw [parameterAcceptsErasedForwardingAux, (canonical decl member).2.1 param paramMember]
    simp [erasedParameterSinkType_tobject, noPath]

private theorem parameterRetained (source : ReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) : erasedOnlyParameter program decl param = false := by
  cases value : decl.value with
  | extern data => simp [erasedOnlyParameter, value]
  | code body =>
    have valid : ReuseCode program { vars := (paramIds decl.params).map (·.name) } body :=
      by simpa only [value] using (source.declarations decl member).2.2
    simp [erasedOnlyParameter, value, fvarForwardedToErasedParameter,
      noForwarding valid _ [] param.fvarId (noErasedSink source canonical _ [])]


private theorem coreResultKind (typed : decl.type = LCNF.ImpureType.tobject) :
    ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ kind.isObjectLike = true := by
  have compatible := FirBlueprint.Targets.tobjectResultCompatible decl
    (by rw [typed, abiKind?_tobject])
  cases selected : effectiveDeclarationResultKind? decl with
  | none => simp [selected, resultKindCompatible] at compatible
  | some kind =>
    refine ⟨kind, rfl, ?_⟩
    cases kind <;> first | rfl | simp [selected, resultKindCompatible, AbiKind.leanCompatible,
      AbiKind.refines, AbiKind.isObjectLike] at compatible

private theorem externalResultKind (typed : decl.type = LCNF.ImpureType.tobject) {data : Lean.ExternAttrData}
    (value : decl.value = .extern data) : effectiveDeclarationResultKind? decl = some .tobject := by
  simp [effectiveDeclarationResultKind?, typed, value, abiKind?_tobject,
    Bind.bind, Option.bind, pure, Pure.pure]

private theorem parameterABI (source : ReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) (member : decl ∈ program.decls.toList) :
    ParameterABI program decl :=
  fun param occurs => ⟨(canonical decl member).2.1 param occurs,
    parameterRetained source canonical member param⟩

private theorem supportedValue (source : ReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) {locals : LocalKinds} {binder : LCNF.LetDecl .impure}
    (valid : CoreLet program scope.toScope binder.value) (typed : binder.type = LCNF.ImpureType.tobject)
    (localKinds : StableLocals locals scope.toScope) :
    ∃ kind, supportedLetDeclKind? program locals binder = some kind ∧ kind.isObjectLike = true ∧
      (binder.fvarId.name ∉ (scope.toScope.bind program binder).internalResults → kind = .tobject) := by
  have abi : abiValueKind? binder.type = some .tobject := by rw [typed]; rfl
  cases value : binder.value with
  | lit literal =>
    rw [value] at valid
    cases valid with
    | literal n => exact ⟨.tobject, by simp [supportedLetDeclKind?, abi, value,
        AbiKind.acceptsLiteralInvariant], rfl, fun _ => rfl⟩
  | ctor info args =>
    rw [value] at valid
    cases valid with
    | ctor layout fields =>
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows fields localKinds.1
      have kinds : args.mapM (supportedArgKind? locals) = some (rows.map Prod.snd).toArray := by
        simp [Array.mapM_eq_mapM_toList, argLayout, supportedArgRows rows reads]
      have allFields : ((rows.map Prod.snd).toArray).all AbiKind.isObjectField = true := by
        simp only [← Array.all_toList, List.all_map, List.all_eq_true]
        exact fun row occurs => (objectKindFacts (reads row occurs).2).1
      exact ⟨.tobject, by simp only [supportedLetDeclKind?, abi, value, kinds, ctorTagFits layout,
        layout.2.1, allFields, ctorRefines, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        Bind.bind, Option.bind], rfl, fun _ => rfl⟩
  | oproj index id =>
    rw [value] at valid
    cases valid with
    | proj _ occurs stable => exact ⟨.tobject, by simp [supportedLetDeclKind?, abi, value,
        localKinds.2 id occurs stable, AbiKind.isObjectField], rfl, fun _ => rfl⟩
  | fap name args =>
    rw [value] at valid
    cases valid with
    | call called operands =>
      obtain ⟨target, found, _, arity⟩ := callTarget called
      have targetTyped := canonical target (targetMember found)
      obtain ⟨result, selected, object⟩ := coreResultKind targetTyped.1
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows operands localKinds.1
      have arguments := supportedNamedArgs (parameterABI source canonical (targetMember found))
        argLayout reads arity
      have supported : supportedNamedCall program locals .tobject name args = true := by
        cases body : target.value <;>
          simp [supportedNamedCall, found, body, selected, arguments, (objectKindFacts object).2.1]
      refine ⟨result, by simp [supportedLetDeclKind?, abi, value, supported, found, selected], object, ?_⟩
      intro stable
      cases body : target.value with
      | extern data => exact Option.some.inj (selected.symm.trans (externalResultKind targetTyped.1 body))
      | code body => exact False.elim (stable (by simp [FirBlueprint.Contracts.CoreFragment.Scope.bind, value, found, body]))
  | _ => rw [value] at valid; cases valid

private def ScopeLocals (locals : LocalKinds) (scope : Scope) : Prop :=
  StableLocals locals scope.toScope ∧
    ∀ id : FVarId, id.name ∈ scope.tokens → findLocalKind? locals id = some .reuseToken

private abbrev binderNames (code : LCNF.Code .impure) := (codeBinders code).map FVarId.name

private theorem nextBinderNames {binder : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (unique : (scope.vars ++ scope.tokens ++ binderNames (.let binder tail)).Nodup) :
    ((scope.bind program binder).vars ++ (scope.bind program binder).tokens ++
      binderNames tail).Nodup := by
  have flat : (binder.fvarId.name :: scope.vars ++ scope.tokens ++ binderNames tail).Nodup := by
    have order : (scope.vars ++ scope.tokens ++ binder.fvarId.name :: binderNames tail).Perm
        (binder.fvarId.name :: (scope.vars ++ scope.tokens ++ binderNames tail)) :=
      List.perm_middle
    exact order.nodup (by simpa only [binderNames, codeBinders, List.map_cons] using unique)
  cases eq : binder.value <;>
    simp only [Scope.bind, eq, FirBlueprint.Contracts.CoreFragment.Scope.bind]
  case reset count operand purity =>
    have order : ((scope.vars ++ binder.fvarId.name :: scope.tokens) ++ binderNames tail).Perm
        (binder.fvarId.name :: scope.vars ++ scope.tokens ++ binderNames tail) :=
      List.perm_middle.append_right _
    have moved := order.symm.nodup flat
    have sublist : (scope.vars.erase operand.name ++ (binder.fvarId.name :: scope.tokens) ++
        binderNames tail).Sublist (scope.vars ++ (binder.fvarId.name :: scope.tokens) ++
        binderNames tail) := List.erase_sublist.append_right _ |>.append_right _
    exact List.Nodup.sublist sublist moved
  case reuse =>
    exact flat.sublist (List.Sublist.cons_cons _ (((List.Sublist.refl _).append
      List.erase_sublist).append (List.Sublist.refl _)))
  all_goals exact flat

private theorem tokenRowsAfterBind {locals : LocalKinds} {binder : LCNF.LetDecl .impure}
    {kind : AbiKind} {tail : LCNF.Code .impure}
    (rows : ScopeLocals locals scope)
    (unique : (scope.vars ++ scope.tokens ++ binderNames (.let binder tail)).Nodup)
    (resetKind : ∀ count id, binder.value = .reset count id → kind = .reuseToken) :
    ∀ id : FVarId, id.name ∈ (scope.bind program binder).tokens →
      findLocalKind? (insertLocal locals binder.fvarId kind) id = some .reuseToken := by
  have different (id : FVarId) (old : id.name ∈ scope.tokens) : binder.fvarId.name ≠ id.name := by
    intro eq
    have separate := (List.nodup_append.mp unique).2.2
    exact separate _ (List.mem_append_right _ old) _
      (by rw [binderNames, codeBinders, List.map_cons, eq]; exact List.mem_cons_self) eq.symm
  have keep (id : FVarId) (old : id.name ∈ scope.tokens) :
      findLocalKind? (insertLocal locals binder.fvarId kind) id = some .reuseToken := by
    simpa [findLocalKind?_insertLocal, different id old] using rows.2 id old
  intro id member
  cases eq : binder.value <;> simp only [Scope.bind, eq] at member
  case reset count operand purity =>
    rcases List.mem_cons.mp member with same | old
    · simp [findLocalKind?_insertLocal, same, resetKind _ _ eq]
    · exact keep id old
  case reuse => exact keep id (List.mem_of_mem_erase member)
  all_goals exact keep id member

private theorem supportedReuseValue (source : ReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) {locals : LocalKinds}
    {binder : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (valid : ReuseLet program scope binder.value) (typed : binder.type = LCNF.ImpureType.tobject)
    (rows : ScopeLocals locals scope)
    (unique : (scope.vars ++ scope.tokens ++ binderNames (.let binder tail)).Nodup) :
    ∃ kind, supportedLetDeclKind? program locals binder = some kind ∧
      ScopeLocals (insertLocal locals binder.fvarId kind) (scope.bind program binder) := by
  have abi : abiValueKind? binder.type = some .tobject := by rw [typed]; rfl
  have fresh (id : FVarId) (old : id.name ∈ scope.vars) : binder.fvarId.name ≠ id.name := by
    intro eq
    have separate := (List.nodup_append.mp unique).2.2
    exact separate _ (List.mem_append_left _ old) _
      (by rw [binderNames, codeBinders, List.map_cons, eq]; exact List.mem_cons_self) eq.symm
  cases eq : binder.value
  case reset count operand purity =>
    simp only [eq, ReuseLet] at valid
    obtain ⟨kind, lookup, object⟩ := rows.1.1 operand valid
    refine ⟨.reuseToken, by simp [supportedLetDeclKind?, abi, eq, lookup, object], ?_,
      tokenRowsAfterBind rows unique (by intro count id reset; rw [eq] at reset)⟩
    simp only [Scope.bind, eq]
    constructor
    · intro id member
      have old := List.mem_of_mem_erase member
      obtain ⟨prior, found, object⟩ := rows.1.1 id old
      exact ⟨prior, by simpa [findLocalKind?_insertLocal, fresh id old, ObjectLocal] using
        (show findLocalKind? locals id = some prior ∧ prior.isObjectLike = true from ⟨found, object⟩)⟩
    · intro id member stable
      have old := List.mem_of_mem_erase member
      have different : id.name ≠ operand.name := by
        intro same
        have distinct := ((List.nodup_append.mp unique).1.sublist
          (List.sublist_append_left scope.vars scope.tokens))
        have absent := List.Nodup.not_mem_erase (a := operand.name) distinct
        exact absent (same ▸ member)
      have found := rows.1.2 id old (fun refined => stable ((List.mem_erase_of_ne different).2 refined))
      simpa [findLocalKind?_insertLocal, fresh id old] using found
  case reuse token info update args purity =>
    simp only [eq, ReuseLet] at valid
    obtain ⟨operands, layout, reads⟩ := objectArgRows valid.2.2 rows.1.1
    have kinds : args.mapM (supportedArgKind? locals) = some (operands.map Prod.snd).toArray := by
      simp [Array.mapM_eq_mapM_toList, layout, supportedArgRows operands reads]
    have fields : ((operands.map Prod.snd).toArray).all AbiKind.isObjectField = true := by
      simp only [← Array.all_toList, List.all_map, List.all_eq_true]
      exact fun row occurs => (objectKindFacts (reads row occurs).2).1
    refine ⟨.tobject, by simp only [supportedLetDeclKind?, abi, eq, rows.2 token valid.1,
      kinds, ctorTagFits valid.2.1, valid.2.1.2.1, fields, ctorRefines, beq_self_eq_true,
      Bool.and_self, ↓reduceIte, Bind.bind, Option.bind], ?_,
      tokenRowsAfterBind rows unique (by simp [eq])⟩
    simpa only [Scope.bind, eq] using extendLocals (program := program) (binder := binder)
      rows.1 (rfl : AbiKind.tobject.isObjectLike = true) (fun _ => rfl)
  all_goals
    simp only [eq, ReuseLet] at valid
    obtain ⟨kind, found, object, stable⟩ := supportedValue source canonical (by rw [eq]; exact valid) typed rows.1
    exact ⟨kind, found, by simpa only [Scope.bind, eq] using extendLocals rows.1 object stable,
      tokenRowsAfterBind rows unique (by simp [eq])⟩

private theorem supportedBody (source : ReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) (valid : ReuseCode program scope code)
    (typed : checkReuseAnnotations code = true) {expected : AbiKind}
    (result : expected.isObjectLike = true) {locals : LocalKinds} (rows : ScopeLocals locals scope)
    (unique : (scope.vars ++ scope.tokens ++ binderNames code).Nodup)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    supportedCodeWithJoins program [] locals (some expected) facts sharing code = true := by
  induction valid generalizing locals facts sharing with
  | ret occurs =>
    obtain ⟨_, found, object⟩ := rows.1.1 _ occurs
    simp [supportedCodeWithJoins, found, coreObjectCompatible object result]
  | @letBind scope binder tail value _ ih =>
    rw [checkReuseAnnotations, Bool.and_eq_true, decide_eq_true_eq] at typed
    obtain ⟨kind, found, locals⟩ := supportedReuseValue source canonical value typed.1 rows unique
    have nextSupported := ih typed.2 locals (nextBinderNames unique) facts
      (eraseSupportedSharingFact sharing binder.fvarId)
    cases valueEq : binder.value <;>
      first | simpa only [supportedCodeWithJoins, found, valueEq] using nextSupported
            | (rw [valueEq] at value; cases value)
  | @cases scope cases occurs table _ ih =>
    obtain ⟨kind, found, object⟩ := rows.1.1 _ occurs
    have mode : supportedCaseDiscriminatorMode? kind = some .objectTag := by
      cases kind <;> first | rfl | cases object
    rw [checkReuseAnnotations, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at typed
    have arms (alts : List (LCNF.Alt .impure)) (shape : CoreCaseTable alts)
        (accepted : ∀ alt ∈ alts, ∀ facts,
          supportedCodeWithJoins program [] locals (some expected) facts sharing alt.getCode = true) :
        supportedAltsWithJoins program [] locals (some expected) facts sharing .objectTag
          cases.discr alts = true := by
      induction alts with
      | nil => simp [supportedAltsWithJoins]
      | cons alt rest tail =>
        have head := accepted alt (by simp)
        have others := fun other occurs => accepted other (List.mem_cons_of_mem _ occurs)
        cases alt with
        | ctorAlt info body =>
          rw [CoreCaseTable] at shape
          have tag : caseConstructorTagFits .objectTag info = true := decide_eq_true shape.1
          simp [supportedAltsWithJoins, tag, LCNF.Alt.getCode] at head ⊢
          exact ⟨head _, tail shape.2 others⟩
        | default body =>
          rw [CoreCaseTable] at shape
          subst rest
          simpa [supportedAltsWithJoins, LCNF.Alt.getCode] using
            head (eraseSupportedCaseFact facts cases.discr)
        | alt _ _ _ impossible => nomatch impossible
    have allArms := arms _ table fun alt member branchFacts => by
      have inArray := Array.mem_toList_iff.mp member
      have sublist := (List.Sublist.refl (scope.vars ++ scope.tokens)).append
        ((altBindersSublist member).map FVarId.name)
      rw [binderNames, codeBinders] at unique
      exact ih alt member (typed.2 ⟨alt, inArray⟩ (by simp)) rows
        (unique.sublist sublist) branchFacts sharing
    simp [supportedCodeWithJoins, typed.1, abiTypeKnown, abiValueKind?, abiKind?_tobject,
      resultKindCompatible, coreObjectCompatible (rfl : AbiKind.tobject.isObjectLike = true) result,
      normalizedCaseTable table, found, mode, allArms]

  | @inc scope id amount check persistent tail occurs _ ih =>
    rw [checkReuseAnnotations] at typed
    obtain ⟨kind, found, object⟩ := rows.1.1 id occurs
    have next : (scope.vars ++ scope.tokens ++ binderNames tail).Nodup := by
      simpa only [binderNames, codeBinders] using unique
    cases persistent <;> simp [supportedCodeWithJoins, found, object, ih typed rows next facts sharing]
  | @dec scope id amount tail occurs _ ih =>
    rw [checkReuseAnnotations] at typed
    obtain ⟨kind, found, object⟩ := rows.1.1 id occurs
    have next : (scope.vars ++ scope.tokens ++ binderNames tail).Nodup := by
      simpa only [binderNames, codeBinders] using unique
    simp [supportedCodeWithJoins, found, object, ih typed rows next facts sharing]

private theorem uniqueParams (valid : ReuseDecl program decl) :
    ((paramIds decl.params).map (·.name)).Nodup := by
  have unique := valid.2.1
  cases value : decl.value with
  | extern _ => simpa [declBinders, value] using unique
  | code body =>
    simp only [declBinders, value, List.map_append, List.nodup_append] at unique
    exact unique.1

private theorem uniqueParamIds (valid : ReuseDecl program decl) :
    declarationParameterIdsUnique decl = true := by
  have go (vars : List FVarId) (distinct : (vars.map (·.name)).Nodup) :
      ∀ id ∈ vars, vars.filter (sameFVar id) = [id] := by
    induction vars with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at distinct
      intro id member
      rcases List.mem_cons.mp member with rfl | inTail
      · have rest : tl.filter (sameFVar id) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro other occurs equal
          exact distinct.1 (List.mem_map.mpr ⟨other, occurs,
            (beq_iff_eq.mp (show (id.name == other.name) = true from equal)).symm⟩)
        simp [sameFVar, rest]
      · have diff : id.name ≠ hd.name := fun eq => distinct.1 (List.mem_map.mpr ⟨id, inTail, eq⟩)
        simp only [List.filter_cons, show sameFVar id hd = false by simp [sameFVar, diff],
          Bool.false_eq_true, ↓reduceIte]
        exact ih distinct.2 id inTail
  unfold declarationParameterIdsUnique
  apply List.all_eq_true.mpr
  intro id member
  change ((paramIds decl.params).filter (sameFVar id)).length == 1
  simp [go _ (uniqueParams valid) id member]

private theorem supportedDeclaration (source : ReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) (member : decl ∈ program.decls.toList) :
    supportedDecl program decl = true := by
  have valid := source.declarations decl member
  have typed := canonical decl member
  let params := paramIds decl.params
  have inserted : applyLocalKindInsertions [] (objectRows params) = objectRows params.reverse := by
    exact insertObjectRows [] params (by simpa [params] using uniqueParams valid)
  have rows := (parameterRows (parameterABI source canonical member)).1
  change addSupportedDeclarationParams? program decl [] = some (applyLocalKindInsertions [] (objectRows params)) at rows
  rw [inserted] at rows
  have head : abiTypeKnown decl.type = true := by rw [typed.1]; rfl
  have existsLocal : ScopeLocals (objectRows params.reverse) { vars := params.map (·.name) } := by
    have lookup (id : FVarId) (mem : id.name ∈ params.map (·.name)) :
        findLocalKind? (objectRows params.reverse) id = some .tobject :=
      findObjectRow (by simpa [List.map_reverse] using mem)
    exact ⟨⟨fun id member => ⟨.tobject, lookup id member, rfl⟩,
      fun id member _ => lookup id member⟩, by simp⟩
  simp only [supportedDecl, declarationHygiene valid typed, uniqueParamIds valid,
    head, rows, Bool.true_and]
  cases value : decl.value with
  | extern _ => rfl
  | code body =>
    have bodyValid : ReuseCode program { vars := params.map (·.name) } body :=
      by simpa only [value] using valid.2.2
    have annotated : checkReuseAnnotations body = true := by simpa only [value] using typed.2.2
    obtain ⟨kind, selected, object⟩ := coreResultKind typed.1
    simp only [supportedCode, selected]
    exact supportedBody source canonical bodyValid annotated object existsLocal
      (by simpa [params, binderNames, declBinders, value] using valid.2.1) [] []

private theorem closureSafe (valid : ReuseCode program scope code) (shapes : ClosureShapes) :
    closureFlowSafeCode program shapes code = true := by
  induction valid generalizing shapes with
  | ret => simp
  | @letBind scope binder tail value _ ih =>
    have head : closureApplicationSafe shapes binder.value = true := by
      cases eq : binder.value <;> simp only [eq, ReuseLet] at value
      case fvar => cases value
      all_goals rfl
    simp [closureFlowSafeCode_let, head, ih]
  | @cases scope cases _ _ _ ih =>
    rw [closureFlowSafeCode_cases, Array.all_eq_true']
    intro alt member
    have body := ih alt (Array.mem_toList_iff.mpr member) shapes
    cases alt with
    | ctorAlt info code => simpa [closureFlowSafeAlt, LCNF.Alt.getCode] using body
    | default code => simpa [closureFlowSafeAlt, LCNF.Alt.getCode] using body
    | alt _ _ _ impossible => nomatch impossible
  | inc _ _ ih => simp [closureFlowSafeCode, ih]
  | dec _ _ ih => simp [closureFlowSafeCode, ih]

/-- Every canonical tracked reuse program passes production source admission. -/
theorem trackedReuseWasmSupported (source : TrackedReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) : WasmSupported program := by
  unfold WasmSupported supportedProgram closureFlowSafeProgram
  simp only [Bool.and_eq_true, Array.all_eq_true']
  refine ⟨⟨fun d member => supportedDeclaration source.source canonical
    (Array.mem_toList_iff.mpr member), ?_⟩, source.capacity⟩
  intro d member
  have valid := (source.source.declarations d (Array.mem_toList_iff.mpr member)).2.2
  cases eq : d.value with
  | extern _ => rfl
  | code body => exact closureSafe (by simpa only [eq] using valid) []

/-- Capacity-tracked canonical programs reach the lowering stage with
object-hygienic declarations and no lazy cache. -/
theorem trackedReuseStaticAdmission (source : TrackedReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
      cachedDeclarationNames program = #[] ∧ validateSupported program = .ok () := by
  have supported := trackedReuseWasmSupported source canonical
  refine ⟨source.source.namesUnique, supported.impureHygienic, supported,
    trackedReuseCacheEmpty source.source, ?_⟩
  apply arrayForM_ok
  intro decl member
  have accepted := supportedDeclaration source.source canonical (Array.mem_toList_iff.mpr member)
  cases eq : decl.value with
  | extern _ => simp [validateSupportedDecl, eq, accepted, pure, Except.pure]
  | code code =>
    have capacity := reuseCapacitySafeProgram_code program decl code source.capacity member eq
    simp [validateSupportedDecl, eq, accepted, capacity, pure, Except.pure]

/-- Capacity provenance is precisely the remaining source validation
condition for canonical programs of the original reuse fragment. -/
theorem reuseValidation_iff_tracked (source : ReuseProgram program entryName)
    (canonical : CanonicalReuseProgram program) :
    validateSupported program = .ok () ↔ TrackedReuseProgram program entryName := by
  constructor
  · intro validated
    exact ⟨source, (FirTalos.Concrete.validateSupported_facts validated).2⟩
  · intro tracked
    exact (trackedReuseStaticAdmission tracked canonical).2.2.2.2

end FirBlueprint.Targets.ReuseFragment
