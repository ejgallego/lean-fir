import FirBlueprint.Contracts.JoinFragment
import FirBlueprint.Targets.CoreFragmentLowering

/-! Static admission and symbolic code generation for local join points. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.Impure (JoinEnv)
open Fir.LeanIR.ImpureHygiene (paramIds codeBinders altsBinders declBinders)
open FirBlueprint.Contracts.CoreFragment FirBlueprint.Contracts.JoinFragment
open FirBlueprint.Targets.CoreFragment (ObjectLocal coreObjectCompatible)
open private bindersUniqueOfNames insertObjectRows findObjectRow
  from FirBlueprint.Targets.NatFragmentLowering
open private erasedOnlyParameterAux parameterAcceptsErasedForwardingAux
  erasedParameterTraversalFuel namedArgsForwardToErasedParameterAux
  letValueForwardsToErasedParameterAux fvarForwardedToErasedParameterAux
  fvarForwardedToErasedParameterAltAux replaceLocalKind from Fir.Wasm.Lower

open private FirBlueprint.Targets.CoreFragment.altBindersSublist
  FirBlueprint.Targets.CoreFragment.targetMember
  FirBlueprint.Targets.CoreFragment.callTarget
  FirBlueprint.Targets.CoreFragment.alt_all
  FirBlueprint.Targets.CoreFragment.foldPreserves
  FirBlueprint.Targets.CoreFragment.objectKindFacts
  FirBlueprint.Targets.CoreFragment.ParameterABI
  FirBlueprint.Targets.CoreFragment.parameterRows
  FirBlueprint.Targets.CoreFragment.Covers
  FirBlueprint.Targets.CoreFragment.objectArgRows
  FirBlueprint.Targets.CoreFragment.supportedArgRows
  FirBlueprint.Targets.CoreFragment.supportedNamedArgs
  FirBlueprint.Targets.CoreFragment.ctorTagFits
  FirBlueprint.Targets.CoreFragment.ctorRefines
  FirBlueprint.Targets.CoreFragment.normalizedCaseTable
  FirBlueprint.Targets.CoreFragment.arrayForM_ok
  from FirBlueprint.Targets.CoreFragmentLowering

open private FirBlueprint.Targets.CoreFragment.compileArgsFromRows
  FirBlueprint.Targets.CoreFragment.compileNamedArgs
  FirBlueprint.Targets.CoreFragment.compilerCaseMode
  FirBlueprint.Targets.CoreFragment.collectRuntimeStep
  FirBlueprint.Targets.CoreFragment.RuntimeIndexGood
  FirBlueprint.Targets.CoreFragment.collectReads
  FirBlueprint.Targets.CoreFragment.lookupObjectRow
  FirBlueprint.Targets.CoreFragment.allObjectUpdates
  FirBlueprint.Targets.CoreFragment.coreLetValueKind
  from FirBlueprint.Targets.CoreFragmentLowering

namespace FirBlueprint.Targets.JoinFragment

open CoreFragment (CoreRuntimeOp CoreValueCall CallAvailable readInstructions
  coreExternalImports coreSymbolicModule compileCoreLiteral compileCoreCtor compileCoreProj
  compileCoreCall compileCoreReturn compileCoreCaseArm)
open NatFragment (objectRows additionImport)

variable {program : ImpureProgram} {entryName : Name} {scope : Scope} {joins : JoinEnv}
variable {code : LCNF.Code .impure} {decl : LCNF.Decl .impure}

theorem findCompilerJoinPoint (joins : JoinEnv) (id : FVarId) :
    Fir.Wasm.findJoinPoint? joins id = Fir.LeanIR.Impure.findJoinPoint? joins id := by
  induction joins with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨candidate, decl⟩ := pair
    simp [Fir.Wasm.findJoinPoint?, Fir.LeanIR.Impure.findJoinPoint?, ih]

private theorem joinTargetMember {joins : JoinEnv} {id : FVarId} {target : LCNF.FunDecl .impure}
    (found : Fir.LeanIR.Impure.findJoinPoint? joins id = some target) :
    id ∈ joins.map Prod.fst ∧ ∃ candidate, (candidate, target) ∈ joins := by
  induction joins with
  | nil => simp [Fir.LeanIR.Impure.findJoinPoint?] at found
  | cons pair rest ih =>
    obtain ⟨candidate, decl⟩ := pair
    by_cases same : candidate.name = id.name
    · have eq : candidate = id := by cases candidate; cases id; cases same; rfl
      have eqDecl : decl = target := by simpa [Fir.LeanIR.Impure.findJoinPoint?, same] using found
      subst id
      subst target
      exact ⟨by simp, candidate, by simp⟩
    · have tail := ih (by simpa [Fir.LeanIR.Impure.findJoinPoint?, same] using found)
      obtain ⟨candidate', member⟩ := tail.2
      exact ⟨by simp [tail.1], candidate', by simp [member]⟩

private theorem codeScope (valid : JoinCode program scope joins code)
    (typed : checkJoinAnnotations code = true) (vars : List FVarId)
    (ids : vars.map (·.name) = scope.vars) :
    Fir.LeanIR.ImpureHygiene.codeScoped { vars, joins := joins.map Prod.fst } code = true := by
  have contains (vars : List FVarId) (id : FVarId) (member : id.name ∈ vars.map (·.name)) :
      vars.contains id = true := by
    obtain ⟨old, present, same⟩ := List.mem_map.mp member
    have equal : old = id := by cases old; cases id; cases same; rfl
    simpa [equal] using present
  have scopedArgs (scope : Scope) (args : Array (LCNF.Arg .impure)) (vars : List FVarId)
      (ids : vars.map (·.name) = scope.vars) (operands : ScopedArgs scope args) :
      Fir.LeanIR.ImpureHygiene.argsScoped vars args = true := by
    apply Array.all_eq_true'.mpr
    intro arg member
    have valid := operands arg (Array.mem_toList_iff.mpr member)
    cases arg with
    | fvar id => exact contains vars id (ids ▸ valid)
    | erased => exact False.elim valid
    | type _ impossible => nomatch impossible
  induction valid generalizing vars with
  | ret inScope => simpa [Fir.LeanIR.ImpureHygiene.codeScoped] using contains vars _ (ids ▸ inScope)
  | @letBind scope joins decl tail valid _ ih =>
    obtain ⟨annotation, next⟩ := joinAnnotations_let typed
    have scopedValue : Fir.LeanIR.ImpureHygiene.letValueScoped vars decl.value = true := by
      generalize decl.value = value at valid ⊢
      cases valid with
      | literal => rfl
      | ctor _ fields => exact scopedArgs _ _ vars ids fields
      | proj _ inScope _ => exact contains vars _ (ids ▸ inScope)
      | call _ args => exact scopedArgs _ _ vars ids args
    have nextIds : (decl.fvarId :: vars).map (·.name) = (scope.bind program decl).vars :=
      congrArg (decl.fvarId.name :: ·) ids
    simpa [Fir.LeanIR.ImpureHygiene.codeScoped, annotation, LCNF.ImpureType.tobject,
      scopedValue] using ih next (decl.fvarId :: vars) nextIds
  | @cases scope joins cases inScope table _ ih =>
    obtain ⟨annotation, typedBranches⟩ := joinAnnotations_cases typed
    have branches (alts : List (LCNF.Alt .impure))
        (verified : ∀ alt ∈ alts, Fir.LeanIR.ImpureHygiene.codeScoped { vars, joins := joins.map Prod.fst } alt.getCode = true) :
        Fir.LeanIR.ImpureHygiene.altsScoped { vars, joins := joins.map Prod.fst } alts = true := by
      induction alts with
      | nil => simp [Fir.LeanIR.ImpureHygiene.altsScoped]
      | cons alt rest ih =>
        have head := verified alt (by simp)
        have tail := ih fun other member => verified other (List.mem_cons_of_mem _ member)
        cases alt with
        | ctorAlt info body => simpa [Fir.LeanIR.ImpureHygiene.altsScoped, LCNF.Alt.getCode,
            tail] using head
        | default body => simpa [Fir.LeanIR.ImpureHygiene.altsScoped, LCNF.Alt.getCode, tail] using head
        | alt _ _ _ impossible => nomatch impossible
    have found : cases.discr ∈ vars := by simpa using contains vars _ (ids ▸ inScope)
    simp [Fir.LeanIR.ImpureHygiene.codeScoped, annotation, LCNF.ImpureType.tobject,
      found, branches _ (fun alt member => ih alt member (typedBranches alt member) vars ids)]

  | @join scope joins decl continuation _ _ body next =>
    obtain ⟨annotation, paramTypes, typedBody, typedNext⟩ := joinAnnotations_join typed
    have params : decl.params.all (fun param =>
        Fir.LeanIR.ImpureHygiene.exprScoped (paramIds decl.params ++ vars) param.type) = true := by
      apply Array.all_eq_true'.mpr
      intro param member
      simp [paramTypes param (Array.mem_toList_iff.mpr member), LCNF.ImpureType.tobject]
    have bodyIds : (paramIds decl.params ++ vars).map (·.name) = (joinBodyScope scope decl).vars :=
      by simp [joinBodyScope, ids]
    have bodyScoped := body typedBody (paramIds decl.params ++ vars) bodyIds
    have nextScoped := next typedNext vars ids
    simp only [List.map_cons] at nextScoped
    simp [Fir.LeanIR.ImpureHygiene.codeScoped, annotation, LCNF.ImpureType.tobject,
      params, bodyScoped, nextScoped]
  | jump found _ operands =>
    simp [Fir.LeanIR.ImpureHygiene.codeScoped, (joinTargetMember found).1,
      scopedArgs _ _ vars ids operands]

private theorem declarationHygiene (valid : JoinDecl program decl) (typed : CanonicalJoinDecl decl) :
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
    have bodyValid : JoinCode program { vars := (paramIds decl.params).map (·.name) } [] body :=
      by simpa only [value] using valid.2.2
    have annotations : checkJoinAnnotations body = true := by simpa only [value] using typed.2.2
    have bodyScoped : Fir.LeanIR.ImpureHygiene.codeScoped { vars := paramIds decl.params } body = true :=
      codeScope bodyValid annotations (paramIds decl.params) rfl
    simpa [Fir.LeanIR.ImpureHygiene.declHygienic, declBinders, value,
      signature, typed.1, LCNF.ImpureType.tobject, bodyScoped] using distinct

private theorem codeCache (valid : JoinCode program scope joins code) (acc : Array Name) :
    collectCachedCallsCode acc code = acc := by
  induction valid with
  | ret => apply collectCachedCallsCode_return
  | @letBind scope joins decl tail value _ ih =>
    cases valueEq : decl.value with
    | fap name args =>
      rw [valueEq] at value
      cases value with
      | call call _ =>
        obtain ⟨_, _, nonempty, _⟩ := FirBlueprint.Targets.CoreFragment.callTarget call
        have notEmpty : args.isEmpty = false := by
          have notNil : args ≠ #[] := by intro eq; simp [eq] at nonempty
          simpa using notNil
        rw [collectCachedCallsCode_nonemptyFap _ _ _ _ _ valueEq notEmpty, ih]
    | _ => simpa [collectCachedCallsCode, valueEq] using ih
  | @cases scope joins cases _ _ _ ih =>
    rw [collectCachedCallsCode, ← Array.foldl_toList]
    apply FirBlueprint.Targets.CoreFragment.foldPreserves
    intro alt _
    have valid := ih alt.val (Array.mem_toList_iff.mpr alt.property)
    obtain ⟨alt, member⟩ := alt
    cases alt with
    | ctorAlt info body => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using valid
    | default body => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using valid
    | alt _ _ _ impossible => nomatch impossible

  | join _ _ body next => rw [collectCachedCallsCode, body, next]
  | jump => rw [collectCachedCallsCode]

theorem joinCacheEmpty (source : JoinProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply FirBlueprint.Targets.CoreFragment.foldPreserves
  intro decl member
  have valid := (source.declarations decl member).2.2
  cases value : decl.value with
  | extern _ => rfl
  | code code => exact codeCache (by simpa only [value] using valid) #[]

private theorem codeStaticSafety (valid : JoinCode program scope joins code) :
    (∀ shapes, closureFlowSafeCode program shapes code = true) ∧
      (∀ facts, reuseCapacitySafeCode facts code = true) := by
  induction valid with
  | ret => simp [reuseCapacitySafeCode]
  | @letBind scope joins decl tail value _ ih =>
    have closureSafe (shapes : ClosureShapes) : closureApplicationSafe shapes decl.value = true :=
      by generalize decl.value = v at value ⊢; cases value <;> rfl
    have reuseFacts (facts : ReuseCapacityFacts) :
        ∃ nextFacts, reuseCapacityLetFacts? facts decl = some nextFacts := by
      unfold reuseCapacityLetFacts?
      generalize decl.value = v at value ⊢
      cases value <;> exact ⟨_, rfl⟩
    refine ⟨fun shapes => by rw [closureFlowSafeCode_let]; simp [closureSafe, ih.1], ?_⟩
    intro facts
    obtain ⟨_, next⟩ := reuseFacts facts
    simp [reuseCapacitySafeCode, next, ih.2]
  | @cases scope joins cases _ _ _ ih =>
    constructor
    · intro shapes
      rw [closureFlowSafeCode_cases]
      apply FirBlueprint.Targets.CoreFragment.alt_all
      intro alt member
      have body := (ih alt member).1 shapes
      cases alt with
      | ctorAlt info code => simpa [LCNF.Alt.getCode] using body
      | default code => simpa [LCNF.Alt.getCode] using body
      | alt _ _ _ impossible => nomatch impossible
    · intro facts
      rw [reuseCapacitySafeCode]
      have check (alts : List (LCNF.Alt .impure))
          (valid : ∀ alt ∈ alts, reuseCapacitySafeCode facts alt.getCode = true) :
          reuseCapacitySafeAlts facts alts = true := by
        induction alts with
        | nil => simp [reuseCapacitySafeAlts]
        | cons alt rest ih =>
          have head := valid alt (by simp)
          have tail := ih fun other member => valid other (List.mem_cons_of_mem _ member)
          cases alt with
          | ctorAlt info code => simpa [reuseCapacitySafeAlts, LCNF.Alt.getCode, tail] using head
          | default code => simpa [reuseCapacitySafeAlts, LCNF.Alt.getCode, tail] using head
          | alt _ _ _ impossible => nomatch impossible
      exact check _ fun alt member => (ih alt member).2 facts

  | join _ _ body next =>
    exact ⟨fun shapes => by rw [closureFlowSafeCode_jp, body.1, next.1, Bool.and_self],
      fun facts => by rw [reuseCapacitySafeCode, body.2, next.2, Bool.and_self]⟩
  | jump => simp [closureFlowSafeCode_jmp, reuseCapacitySafeCode]

/-- With no erased sink, a finite forwarding path cannot arise, even in a
recursive component of the declaration graph. -/
private theorem noForwarding (valid : JoinCode program scope joins code) (fuel : Nat)
    (visited : List (Name × Name)) (id : FVarId)
    (noSink : ∀ target ∈ program.decls.toList, ∀ param ∈ target.params.toList,
      parameterAcceptsErasedForwardingAux program fuel visited target param = false) :
    fvarForwardedToErasedParameterAux program fuel visited id code = false := by
  induction valid with
  | ret => simp [fvarForwardedToErasedParameterAux]
  | @letBind scope joins decl tail value _ ih =>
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
        have rejects := noSink target (FirBlueprint.Targets.CoreFragment.targetMember found) pair.val.fst member
        cases arg : pair.val.snd with
        | fvar id => simp [rejects]
        | erased => simp
        | type _ impossible => nomatch impossible
      · rfl
    cases valueEq : decl.value <;> simp [letValueForwardsToErasedParameterAux, named]
  | @cases scope joins cases _ _ _ ih =>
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

  | join _ _ body next => simp [fvarForwardedToErasedParameterAux, body, next]
  | jump => rw [fvarForwardedToErasedParameterAux]

private theorem noErasedSink (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) (fuel : Nat) (visited : List (Name × Name))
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
        have valid : JoinCode program { vars := (paramIds decl.params).map (·.name) } [] body :=
          by simpa only [value] using (source.declarations decl member).2.2
        have absent := noForwarding valid fuel ((decl.name, param.fvarId.name) :: visited)
          param.fvarId (fun target found p pFound => ih _ target found p pFound)
        simp [erasedOnlyParameterAux, value, absent]
    rw [parameterAcceptsErasedForwardingAux, (canonical decl member).2.1 param paramMember]
    simp [erasedParameterSinkType_tobject, noPath]

private theorem parameterRetained (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) : erasedOnlyParameter program decl param = false := by
  cases value : decl.value with
  | extern data => simp [erasedOnlyParameter, value]
  | code body =>
    have valid : JoinCode program { vars := (paramIds decl.params).map (·.name) } [] body :=
      by simpa only [value] using (source.declarations decl member).2.2
    simp [erasedOnlyParameter, value, fvarForwardedToErasedParameter,
      noForwarding valid _ [] param.fvarId (noErasedSink source canonical _ [])]

private theorem coreResultKind (typed : CanonicalJoinDecl decl) :
    ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ kind.isObjectLike = true := by
  have compatible := FirBlueprint.Targets.tobjectResultCompatible decl
    (by rw [typed.1, abiKind?_tobject])
  cases selected : effectiveDeclarationResultKind? decl with
  | none => simp [selected, resultKindCompatible] at compatible
  | some kind =>
    refine ⟨kind, rfl, ?_⟩
    cases kind <;> first | rfl | simp [selected, resultKindCompatible, AbiKind.leanCompatible,
      AbiKind.refines, AbiKind.isObjectLike] at compatible

private theorem externalResultKind (typed : CanonicalJoinDecl decl) {data : Lean.ExternAttrData}
    (value : decl.value = .extern data) : effectiveDeclarationResultKind? decl = some .tobject := by
  simp [effectiveDeclarationResultKind?, typed.1, value, abiKind?_tobject,
    Bind.bind, Option.bind, pure, Pure.pure]

private theorem parameterABI (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) (member : decl ∈ program.decls.toList) :
    FirBlueprint.Targets.CoreFragment.ParameterABI program decl :=
  fun param occurs => ⟨(canonical decl member).2.1 param occurs,
    parameterRetained source canonical member param⟩

private def StableLocals (locals : LocalKinds) (scope : Scope) : Prop :=
  FirBlueprint.Targets.CoreFragment.Covers locals scope.vars ∧ ∀ id : FVarId, id.name ∈ scope.vars → id.name ∉ scope.internalResults →
    findLocalKind? locals id = some .tobject ∨ findLocalKind? locals id = some .object

private theorem extendLocals {scope : Scope} {locals : LocalKinds} {binder : LCNF.LetDecl .impure}
    {kind : AbiKind} (valid : StableLocals locals scope) (object : kind.isObjectLike = true)
    (stable : binder.fvarId.name ∉ (scope.bind program binder).internalResults → kind = .tobject) :
    StableLocals (insertLocal locals binder.fvarId kind) (scope.bind program binder) := by
  have preserves : ∀ name ∈ scope.internalResults, name ∈ (scope.bind program binder).internalResults := by
    intro name occurs
    have keep (new : Bool) : name ∈ (if new then binder.fvarId.name :: scope.internalResults
        else scope.internalResults) := by split <;> simp [occurs]
    exact keep _
  constructor
  · intro id member
    have occurs : id.name ∈ binder.fvarId.name :: scope.vars := member
    rw [List.mem_cons] at occurs
    by_cases same : binder.fvarId.name = id.name
    · exact ⟨kind, by simp [ObjectLocal, findLocalKind?_insertLocal, same, object]⟩
    · have old := occurs.resolve_left (Ne.symm same)
      obtain ⟨k, found, object⟩ := valid.1 id old
      exact ⟨k, by simpa [findLocalKind?_insertLocal, same] using found, object⟩
  · intro id member notRefined
    rw [findLocalKind?_insertLocal]
    split
    · rename_i same
      rw [stable (by simpa [same] using notRefined)]
      exact Or.inl rfl
    · rename_i different
      have occurs : id.name ∈ binder.fvarId.name :: scope.vars := member
      exact valid.2 id ((List.mem_cons.mp occurs).resolve_left (Ne.symm different))
        (fun old => notRefined (preserves _ old))

private theorem supportedValue (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) {locals : LocalKinds} {binder : LCNF.LetDecl .impure}
    (valid : CoreLet program scope binder.value) (typed : binder.type = LCNF.ImpureType.tobject)
    (localKinds : StableLocals locals scope) :
    ∃ kind, supportedLetDeclKind? program locals binder = some kind ∧ kind.isObjectLike = true ∧
      (binder.fvarId.name ∉ (scope.bind program binder).internalResults → kind = .tobject) := by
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
      obtain ⟨rows, argLayout, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows fields localKinds.1
      have kinds : args.mapM (supportedArgKind? locals) = some (rows.map Prod.snd).toArray := by
        simp [Array.mapM_eq_mapM_toList, argLayout, FirBlueprint.Targets.CoreFragment.supportedArgRows rows reads]
      have allFields : ((rows.map Prod.snd).toArray).all AbiKind.isObjectField = true := by
        simp only [← Array.all_toList, List.all_map, List.all_eq_true]
        exact fun row occurs => (FirBlueprint.Targets.CoreFragment.objectKindFacts (reads row occurs).2).1
      exact ⟨.tobject, by simp only [supportedLetDeclKind?, abi, value, kinds, FirBlueprint.Targets.CoreFragment.ctorTagFits layout,
        layout.2.1, allFields, FirBlueprint.Targets.CoreFragment.ctorRefines, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        Bind.bind, Option.bind], rfl, fun _ => rfl⟩
  | oproj index id =>
    rw [value] at valid
    cases valid with
    | proj _ occurs stable =>
      rcases localKinds.2 id occurs stable with found | found <;>
        exact ⟨.tobject, by simp [supportedLetDeclKind?, abi, value, found, AbiKind.isObjectField],
          rfl, fun _ => rfl⟩
  | fap name args =>
    rw [value] at valid
    cases valid with
    | call called operands =>
      obtain ⟨target, found, _, arity⟩ := FirBlueprint.Targets.CoreFragment.callTarget called
      have targetTyped := canonical target (FirBlueprint.Targets.CoreFragment.targetMember found)
      obtain ⟨result, selected, object⟩ := coreResultKind targetTyped
      obtain ⟨rows, argLayout, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands localKinds.1
      have arguments := FirBlueprint.Targets.CoreFragment.supportedNamedArgs (parameterABI source canonical (FirBlueprint.Targets.CoreFragment.targetMember found))
        argLayout reads arity
      have supported : supportedNamedCall program locals .tobject name args = true := by
        cases body : target.value <;>
          simp [supportedNamedCall, found, body, selected, arguments, (FirBlueprint.Targets.CoreFragment.objectKindFacts object).2.1]
      refine ⟨result, by simp [supportedLetDeclKind?, abi, value, supported, found, selected], object, ?_⟩
      intro stable
      cases body : target.value with
      | extern data => exact Option.some.inj (selected.symm.trans (externalResultKind targetTyped body))
      | code body => exact False.elim (stable (by simp [Scope.bind, value, found, body]))
  | _ => rw [value] at valid; cases valid

/-- The guarded reset test is opaque on expression equality in this toolchain.
Both branches select a kind in the same object-family lane. -/
private theorem joinParameterKind {decl : LCNF.FunDecl .impure}
    (typed : ∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject)
    {param : LCNF.Param .impure} (member : param ∈ decl.params.toList) :
    ∃ kind, joinParamAbiKind? decl param = some kind ∧ checkedJoinParamKind decl param = .ok kind ∧
      (kind = .tobject ∨ kind = .object) := by
  cases guard : guardedObjectJoinParam decl param with
  | false =>
    exact ⟨.tobject, by simp [joinParamAbiKind?, typed param member, abiKind?_tobject, guard],
      by simp [checkedJoinParamKind, checkedAbiKind, abiKind, typed param member, abiKind?_tobject,
        guard, Bind.bind, Except.bind, pure, Except.pure], Or.inl rfl⟩
  | true =>
    exact ⟨.object, by simp [joinParamAbiKind?, typed param member, abiKind?_tobject, guard],
      by simp [checkedJoinParamKind, checkedAbiKind, abiKind, typed param member, abiKind?_tobject,
        guard, Bind.bind, Except.bind, pure, Except.pure], Or.inr rfl⟩

private theorem joinParameterLocals {scope : Scope} {decl : LCNF.FunDecl .impure}
    {locals : LocalKinds} (rows : StableLocals locals scope)
    (typed : ∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject) :
    ∃ bodyLocals,
      decl.params.foldlM (init := locals) (fun locals param => do
        let kind ← joinParamAbiKind? decl param
        some (insertLocal locals param.fvarId kind)) = some bodyLocals ∧
      StableLocals bodyLocals (joinBodyScope scope decl) := by
  have insert (params : List (LCNF.Param .impure)) (locals : LocalKinds) (scope : Scope)
      (rows : StableLocals locals scope) (members : ∀ p ∈ params, p ∈ decl.params.toList) :
      ∃ bodyLocals, params.foldlM (fun locals param => do
        let kind ← joinParamAbiKind? decl param
        some (insertLocal locals param.fvarId kind)) locals = some bodyLocals ∧
        StableLocals bodyLocals
          { scope with vars := params.reverse.map (·.fvarId.name) ++ scope.vars } := by
    induction params generalizing locals scope with
    | nil => exact ⟨locals, rfl, by simpa using rows⟩
    | cons param rest ih =>
      obtain ⟨kind, classified, _, representation⟩ := joinParameterKind typed (members param (by simp))
      have object : kind.isObjectLike = true := by rcases representation with rfl | rfl <;> rfl
      let extended := { scope with vars := param.fvarId.name :: scope.vars }
      have stable : StableLocals (insertLocal locals param.fvarId kind) extended := by
        constructor
        · intro id member
          by_cases same : param.fvarId.name = id.name
          · exact ⟨kind, by simp [ObjectLocal, findLocalKind?_insertLocal, same, object]⟩
          · have old : id.name ∈ scope.vars :=
              (List.mem_cons.mp member).resolve_left (Ne.symm same)
            obtain ⟨kind, found, object⟩ := rows.1 id old
            exact ⟨kind, by simpa [findLocalKind?_insertLocal, same] using found, object⟩
        · intro id member notRefined
          rw [findLocalKind?_insertLocal]
          split
          · exact representation.imp (congrArg some) (congrArg some)
          · rename_i different
            exact rows.2 id ((List.mem_cons.mp member).resolve_left (Ne.symm different)) notRefined
      obtain ⟨target, inserted, verified⟩ :=
        ih _ extended stable (fun p member => members p (List.mem_cons_of_mem _ member))
      exact ⟨target, by simpa [List.foldlM_cons, classified]
        using inserted, by simpa [extended, List.map_append, List.append_assoc] using verified⟩
  obtain ⟨bodyLocals, compiled, verified⟩ := insert decl.params.toList locals scope rows (fun _ h => h)
  refine ⟨bodyLocals, by simpa [← Array.foldlM_toList] using compiled, ?_⟩
  constructor
  · intro id member
    exact verified.1 id (by simpa [joinBodyScope, paramIds] using member)
  · intro id member stable
    exact verified.2 id (by simpa [joinBodyScope, paramIds] using member) stable

private def CanonicalJoinEnv (joins : JoinEnv) : Prop :=
  ∀ pair ∈ joins, pair.2.type = LCNF.ImpureType.tobject ∧
    ∀ param ∈ pair.2.params.toList, param.type = LCNF.ImpureType.tobject

private theorem supportedJump {locals : LocalKinds} {decl : LCNF.FunDecl .impure}
    {args : Array (LCNF.Arg .impure)} (rows : StableLocals locals scope)
    (typed : ∀ param ∈ decl.params.toList, param.type = LCNF.ImpureType.tobject)
    (arity : args.size = decl.params.size) (operands : ScopedArgs scope args)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    supportedJumpArgs locals facts sharing decl args = true := by
  obtain ⟨inputs, layout, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands rows.1
  unfold supportedJumpArgs
  rw [arity, beq_self_eq_true, Bool.true_and]
  apply Array.all_eq_true'.mpr
  intro pair member
  have paramMember := Array.mem_toList_iff.mpr (Array.of_mem_zip member).1
  have argMember := Array.mem_toList_iff.mpr (Array.of_mem_zip member).2
  rw [layout] at argMember
  obtain ⟨row, listed, same⟩ := List.mem_map.mp argMember
  have lookup := (reads row listed).1
  obtain ⟨kind, classified, _, representation⟩ := joinParameterKind typed paramMember
  have object : kind.isObjectLike = true := by rcases representation with rfl | rfl <;> rfl
  have compatible := coreObjectCompatible (reads row listed).2 object
  simp [← same, supportedArgKind?, lookup, classified, compatible]

private def VisibleJoins (source backend : JoinEnv) : Prop :=
  ∀ id target, Fir.LeanIR.Impure.findJoinPoint? source id = some target →
    Fir.Wasm.findJoinPoint? backend id = some target

private theorem joinNames {joins : JoinEnv} {decl : LCNF.FunDecl .impure}
    {continuation : LCNF.Code .impure}
    (unique : (((joins.map Prod.fst) ++ codeBinders (.jp decl continuation)).map (·.name)).Nodup) :
    (decl.fvarId.name ∉ (joins.map (fun p => p.1.name))) ∧
        ((((decl.fvarId, decl) :: joins).map Prod.fst ++ codeBinders continuation).map (·.name)).Nodup ∧
        (((joins.map Prod.fst) ++ codeBinders decl.value).map (·.name)).Nodup := by
  simp only [codeBinders, List.map_append, List.map_cons, List.map_map,
    Function.comp_def] at unique ⊢
  grind [List.nodup_append, List.nodup_cons, List.disjoint_left]

private theorem VisibleJoins.extend {joins backendJoins : JoinEnv}
    {decl : LCNF.FunDecl .impure} (visible : VisibleJoins joins backendJoins)
    (fresh : decl.fvarId.name ∉ joins.map (fun p => p.1.name)) :
    VisibleJoins joins ((decl.fvarId, decl) :: backendJoins) ∧
      VisibleJoins ((decl.fvarId, decl) :: joins) ((decl.fvarId, decl) :: backendJoins) := by
  have bodyVisible (id target) (found : Fir.LeanIR.Impure.findJoinPoint? joins id = some target) :
      Fir.Wasm.findJoinPoint? ((decl.fvarId, decl) :: backendJoins) id = some target := by
    have distinct : decl.fvarId.name ≠ id.name := by
      intro same
      apply fresh
      exact by simpa only [List.map_map, Function.comp_def] using
        (List.mem_map.mpr ⟨id, (joinTargetMember found).1, same.symm⟩ :
          decl.fvarId.name ∈ (joins.map Prod.fst).map FVarId.name)
    simp [Fir.Wasm.findJoinPoint?, distinct, visible _ _ found]
  have nextVisible (id target)
      (found : Fir.LeanIR.Impure.findJoinPoint? ((decl.fvarId, decl) :: joins) id = some target) :
      Fir.Wasm.findJoinPoint? ((decl.fvarId, decl) :: backendJoins) id = some target := by
    by_cases same : decl.fvarId.name = id.name
    · simpa [Fir.Wasm.findJoinPoint?, Fir.LeanIR.Impure.findJoinPoint?, same] using found
    · simp only [Fir.LeanIR.Impure.findJoinPoint?, beq_iff_eq, same, ↓reduceIte] at found
      exact bodyVisible id target found
  exact ⟨bodyVisible, nextVisible⟩

private theorem supportedBody (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) (valid : JoinCode program scope joins code)
    (typed : checkJoinAnnotations code = true) {expected : AbiKind}
    (result : expected.isObjectLike = true) {locals : LocalKinds} (rows : StableLocals locals scope)
    {backendJoins : JoinEnv} (joinTypes : CanonicalJoinEnv joins)
    (visible : VisibleJoins joins backendJoins)
    (unique : (((joins.map Prod.fst) ++ codeBinders code).map (·.name)).Nodup) (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    supportedCodeWithJoins program backendJoins locals (some expected) facts sharing code = true := by
  induction valid generalizing backendJoins locals expected facts sharing with
  | ret occurs =>
    obtain ⟨_, found, object⟩ := rows.1 _ occurs
    simp [supportedCodeWithJoins, found, coreObjectCompatible object result]
  | @letBind scope joins binder tail value _ ih =>
    obtain ⟨annotation, next⟩ := joinAnnotations_let typed
    obtain ⟨kind, found, object, stable⟩ := supportedValue source canonical value annotation rows
    have tailNames : (((joins.map Prod.fst) ++ codeBinders tail).map (·.name)).Nodup :=
      (((List.sublist_cons_self _ _).append_left _).map FVarId.name).nodup
        (by simpa only [codeBinders] using unique)
    have nextSupported := ih next result (extendLocals rows object stable)
      joinTypes visible tailNames facts
      (eraseSupportedSharingFact sharing binder.fvarId)
    cases valueEq : binder.value <;>
      first | simpa only [supportedCodeWithJoins, found, valueEq] using nextSupported
            | (rw [valueEq] at value; cases value)
  | @cases scope joins cases occurs table _ ih =>
    obtain ⟨kind, found, object⟩ := rows.1 _ occurs
    have mode : supportedCaseDiscriminatorMode? kind = some .objectTag := by
      cases kind <;> first | rfl | cases object
    obtain ⟨annotation, next⟩ := joinAnnotations_cases typed
    have arms (alts : List (LCNF.Alt .impure)) (shape : CoreCaseTable alts)
        (accepted : ∀ alt ∈ alts, ∀ facts,
          supportedCodeWithJoins program backendJoins locals (some expected) facts sharing alt.getCode = true) :
        supportedAltsWithJoins program backendJoins locals (some expected) facts sharing .objectTag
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
      have sub := (FirBlueprint.Targets.CoreFragment.altBindersSublist member).append_left (joins.map Prod.fst)
      exact ih alt member (next alt member) result rows joinTypes visible
        ((sub.map FVarId.name).nodup (by simpa only [codeBinders] using unique)) branchFacts sharing
    simp [supportedCodeWithJoins, annotation, abiTypeKnown, abiValueKind?, abiKind?_tobject,
      resultKindCompatible, coreObjectCompatible (rfl : AbiKind.tobject.isObjectLike = true) result,
      FirBlueprint.Targets.CoreFragment.normalizedCaseTable table, found, mode, allArms]

  | @join scope joins decl continuation _ _ body next =>
    obtain ⟨annotation, typedParams, typedBody, typedNext⟩ := joinAnnotations_join typed
    obtain ⟨bodyLocals, inserted, bodyRows⟩ := joinParameterLocals rows typedParams
    have extended : CanonicalJoinEnv ((decl.fvarId, decl) :: joins) := by
      intro pair member
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨annotation, typedParams⟩
      · exact joinTypes pair old
    obtain ⟨fresh, nextUnique, bodyUnique⟩ := joinNames unique
    obtain ⟨bodyVisible, nextVisible⟩ := visible.extend fresh
    have bodySupported := body typedBody (rfl : AbiKind.tobject.isObjectLike = true)
      bodyRows joinTypes bodyVisible bodyUnique [] []
    have nextSupported := next typedNext result rows extended nextVisible nextUnique facts sharing
    rw [supportedCodeWithJoins, inserted]
    simp [annotation, abiTypeKnown, abiValueKind?,
      abiKind?_tobject, resultKindCompatible,
      coreObjectCompatible (rfl : AbiKind.tobject.isObjectLike = true) result,
      bodySupported, nextSupported]
  | jump found arity operands =>
    obtain ⟨candidate, member⟩ := (joinTargetMember found).2
    obtain ⟨type, params⟩ := joinTypes (candidate, _) member
    have allowed := supportedJump rows params arity operands facts sharing
    simp [supportedCodeWithJoins, visible _ _ found, type, abiValueKind?,
      abiKind?_tobject, resultKindCompatible,
      coreObjectCompatible (rfl : AbiKind.tobject.isObjectLike = true) result, allowed]

private theorem uniqueParams (valid : JoinDecl program decl) :
    ((paramIds decl.params).map (·.name)).Nodup := by
  have unique := valid.2.1
  cases value : decl.value with
  | extern _ => simpa [declBinders, value] using unique
  | code body =>
    simp only [declBinders, value, List.map_append, List.nodup_append] at unique
    exact unique.1

private theorem uniqueParamIds (valid : JoinDecl program decl) :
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

private theorem supportedDeclaration (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) (member : decl ∈ program.decls.toList) :
    supportedDecl program decl = true := by
  have valid := source.declarations decl member
  have typed := canonical decl member
  let params := paramIds decl.params
  have inserted : applyLocalKindInsertions [] (objectRows params) = objectRows params.reverse := by
    exact insertObjectRows [] params (by simpa [params] using uniqueParams valid)
  have rows := (FirBlueprint.Targets.CoreFragment.parameterRows (parameterABI source canonical member)).1
  change addSupportedDeclarationParams? program decl [] = some (applyLocalKindInsertions [] (objectRows params)) at rows
  rw [inserted] at rows
  have head : abiTypeKnown decl.type = true := by rw [typed.1]; rfl
  have existsLocal : StableLocals (objectRows params.reverse) { vars := params.map (·.name) } := by
    have lookup (id : FVarId) (mem : id.name ∈ params.map (·.name)) :
        findLocalKind? (objectRows params.reverse) id = some .tobject :=
      findObjectRow (by simpa [List.map_reverse] using mem)
    exact ⟨fun id member => ⟨.tobject, lookup id member, rfl⟩, fun id member _ => Or.inl (lookup id member)⟩
  simp only [supportedDecl, declarationHygiene valid typed, uniqueParamIds valid,
    head, rows, Bool.true_and]
  cases value : decl.value with
  | extern _ => rfl
  | code body =>
    have bodyValid : JoinCode program { vars := params.map (·.name) } [] body :=
      by simpa only [value] using valid.2.2
    have annotated : checkJoinAnnotations body = true := by simpa only [value] using typed.2.2
    obtain ⟨kind, selected, object⟩ := coreResultKind typed
    simp only [supportedCode, selected]
    apply supportedBody source canonical bodyValid annotated object existsLocal (by simp [CanonicalJoinEnv])
      (by simp [VisibleJoins, Fir.LeanIR.Impure.findJoinPoint?]) _ [] []
    have unique := valid.2.1
    simp only [declBinders, value, List.map_append, List.nodup_append] at unique
    simpa using unique.2.1

theorem joinWasmSupported (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) : WasmSupported program := by
  unfold WasmSupported supportedProgram closureFlowSafeProgram reuseCapacitySafeProgram
  simp only [Bool.and_eq_true, Array.all_eq_true']
  refine ⟨⟨fun d member => supportedDeclaration source canonical (Array.mem_toList_iff.mpr member), ?_⟩, ?_⟩
  · intro d member
    have valid := (source.declarations d (Array.mem_toList_iff.mpr member)).2.2
    cases eq : d.value with
    | extern _ => rfl
    | code body => exact (codeStaticSafety (by simpa only [eq] using valid)).1 []
  · intro d member
    have valid := (source.declarations d (Array.mem_toList_iff.mpr member)).2.2
    cases eq : d.value with
    | extern _ => rfl
    | code body => exact (codeStaticSafety (by simpa only [eq] using valid)).2 []


private theorem compiledValue (source : JoinProgram program entryName) (canonical : CanonicalJoinProgram program)
    {context : Context} (ctx : context.program = program) {binder : LCNF.LetDecl .impure}
    (valid : CoreLet program scope binder.value) (typed : binder.type = LCNF.ImpureType.tobject)
    (covers : FirBlueprint.Targets.CoreFragment.Covers context.localKinds scope.vars) :
    ∃ (inputs : LocalKinds) (target : CallTarget),
      (∀ row ∈ inputs, ObjectLocal context.localKinds row) ∧
      CoreValueCall program target inputs.length ∧
      compileLetValue context binder = .ok (readInstructions inputs ++ [.call target]) := by
  cases value : binder.value with
  | lit literal =>
    rw [value] at valid
    cases valid with
    | literal n =>
      exact ⟨[], _, by simp, .runtime (.literal n) rfl rfl, compileCoreLiteral context typed value⟩
  | ctor info args =>
    rw [value] at valid
    cases valid with
    | ctor layout fields =>
      obtain ⟨rows, argLayout, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows fields covers
      have sizes : args.size = rows.length := by simpa using congrArg List.length argLayout
      have fieldSize : ((rows.map Prod.snd).toArray).size = rows.length := by simp
      have objectFields : ((rows.map Prod.snd).toArray).all AbiKind.isObjectLike = true := by
        simp only [← Array.all_toList, List.all_map, List.all_eq_true]
        exact fun row member => (reads row member).2
      have runtime : CoreRuntimeOp (.allocCtor info (rows.map Prod.snd).toArray .tobject) :=
        .ctor (by simpa only [fieldSize, ← sizes] using layout) objectFields
      have call := CoreValueCall.runtime (program := program) runtime
        (by simpa only [RuntimeOp.signature] using fieldSize) rfl
      exact ⟨rows, _, reads, call,
        compileCoreCtor typed value layout (FirBlueprint.Targets.CoreFragment.compileArgsFromRows argLayout reads)⟩
  | oproj index id =>
    rw [value] at valid
    cases valid with
    | proj _ occurs _ =>
      obtain ⟨kind, read⟩ := covers id occurs
      exact ⟨[(id, kind)], _, by simpa using read, .runtime (.proj index) rfl rfl,
        compileCoreProj typed value read.1⟩
  | fap name args =>
    rw [value] at valid
    cases valid with
    | call called operands =>
      obtain ⟨target, found, nonempty, arity⟩ := FirBlueprint.Targets.CoreFragment.callTarget called
      obtain ⟨rows, argLayout, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands covers
      have sizes : args.size = rows.length := by simpa using congrArg List.length argLayout
      have abi : FirBlueprint.Targets.CoreFragment.ParameterABI context.program target := ctx ▸ parameterABI source canonical (FirBlueprint.Targets.CoreFragment.targetMember found)
      exact ⟨rows, _, reads, .named (sizes ▸ called), compileCoreCall typed value (ctx ▸ found) nonempty
        (FirBlueprint.Targets.CoreFragment.compileNamedArgs abi argLayout reads arity)⟩
  | _ => rw [value] at valid; cases valid


/-- The guarded branch changes the symbolic lane of the read. Adaptation
lowers either form to the same physical local index. -/
inductive JoinRead (locals : LocalKinds) : Instruction → Prop where
  | ordinary {id : FVarId} {kind : AbiKind} (read : ObjectLocal locals (id, kind)) :
      JoinRead locals (.localGet id)
  | object {id : FVarId} (read : findLocalKind? locals id = some .tobject) :
      JoinRead locals (.localGetObject id)

inductive JoinBody (program : ImpureProgram) (locals : LocalKinds)
    (available : RuntimeOp → Prop) : List FVarId → List Instruction → Prop where
  | ret {labels : List FVarId} {row : FVarId × AbiKind} (read : ObjectLocal locals row) :
      JoinBody program locals available labels [.localGet row.1, .ret]
  | letCall {labels : List FVarId} {inputs : LocalKinds} {target : CallTarget}
      {result : FVarId × AbiKind} {tail : List Instruction}
      (reads : ∀ row ∈ inputs, ObjectLocal locals row)
      (call : CoreValueCall program target inputs.length)
      (linked : CallAvailable available target) (store : ObjectLocal locals result)
      (next : JoinBody program locals available labels tail) :
      JoinBody program locals available labels
        (readInstructions inputs ++ [.call target, .localSet result.1] ++ tail)
  | branch {labels : List FVarId} {row : FVarId × AbiKind}
      (read : ObjectLocal locals row) (tag : UInt64) (linked : available .getTag)
      {yes no : List Instruction}
      (onTag : JoinBody program locals available labels yes)
      (otherwise : JoinBody program locals available labels no) :
      JoinBody program locals available labels [.localGet row.1, .call (.runtime .getTag),
        .i64Const .uint64 tag, .i64Eq, .ifElse yes no]
  | unreachable {labels : List FVarId} :
      JoinBody program locals available labels [.unreachable]
  | join {labels : List FVarId} {label : FVarId} {entry body : List Instruction}
      (within : JoinBody program locals available (label :: labels) entry)
      (after : JoinBody program locals available labels body) :
      JoinBody program locals available labels (.block label entry :: body)
  | jump {labels : List FVarId} {label : FVarId}
      {gets : List Instruction} {sets : LocalKinds}
      (active : label ∈ labels) (reads : ∀ inst ∈ gets, JoinRead locals inst)
      (writes : ∀ row ∈ sets, ObjectLocal locals row) (arity : gets.length = sets.length) :
      JoinBody program locals available labels (gets ++ sets.map (fun row => .localSet row.1) ++ [.br label])

theorem compileJoinIntroduction {context : Context} {decl : LCNF.FunDecl .impure}
    {continuation : LCNF.Code .impure} {entry body : List Instruction}
    (entryCompiled :
      compileCode { context with joins := (decl.fvarId, decl) :: context.joins } continuation = .ok entry)
    (bodyCompiled :
      compileCode { context with joins := (decl.fvarId, decl) :: context.joins } decl.value = .ok body) :
    compileCode context (.jp decl continuation) = .ok (.block decl.fvarId entry :: body) := by
  apply finishCompileResult_eq_ok_iff.mpr
  have entryCore := finishCompileResult_eq_ok_iff.mp entryCompiled
  have bodyCore := finishCompileResult_eq_ok_iff.mp bodyCompiled
  rw [compileCodeCore.eq_def]
  simp only
  rw [entryCore, bodyCore]
  rfl

theorem compileJoinTransfer {context : Context} {id : FVarId} {args : Array (LCNF.Arg .impure)}
    {tape : List Instruction} (compiled : compileJump context id args = .ok tape) :
    compileCode context (.jmp id args) = .ok tape := by
  apply finishCompileResult_eq_ok_iff.mpr
  rw [compileCodeCore.eq_def]
  simp only
  rw [compiled]
  rfl

/-- Source identity of the two admitted jump-operand read instructions. -/
def joinReadId? : Instruction → Option FVarId
  | .localGet id | .localGetObject id => some id
  | _ => none

private def compileJoinArgStep (context : Context) (decl : LCNF.FunDecl .impure)
    (accumulated : List Instruction) (pair : LCNF.Param .impure × LCNF.Arg .impure) :
      Except CompileError (List Instruction) := do
  let expected ← checkedJoinParamKind decl pair.1
  let (argument, actual) ←
    match pair.2, expected with
    | .erased, .object => pure ([.i32Const .object 0], .object)
    | arg@(.fvar id), .object => do
      let compiled@(_, actual) ← compileArg context arg
      if actual == .tobject && guardedObjectJoinParam decl pair.1 then
        pure ([.localGetObject id], .object)
      else pure compiled
    | arg, _ => compileArg context arg
  unless actual.leanCompatible expected do
    throw (.malformed "jump argument is not Lean-compatible with its join parameter ABI")
  return accumulated ++ argument

private theorem compileJoinArgument {context : Context} {decl : LCNF.FunDecl .impure}
    {param : LCNF.Param .impure} {row : FVarId × AbiKind}
    (read : ObjectLocal context.localKinds row)
    (typed : ∀ p ∈ decl.params.toList, p.type = LCNF.ImpureType.tobject)
    (member : param ∈ decl.params.toList) :
    ∃ inst, JoinRead context.localKinds inst ∧ joinReadId? inst = some row.1 ∧
      ∀ accumulated : List Instruction,
      compileJoinArgStep context decl accumulated (param, .fvar row.1) =
        .ok (accumulated ++ [inst]) := by
  obtain ⟨expected, _, checked, representation⟩ := joinParameterKind typed member
  have arg : compileArg context (.fvar row.1) = .ok ([.localGet row.1], row.2) := by
    simp [compileArg, read.1]
  rcases representation with rfl | rfl
  · exact ⟨_, .ordinary read, rfl, fun accumulated => by
      simp [compileJoinArgStep, checked, arg, coreObjectCompatible read.2 (rfl : AbiKind.tobject.isObjectLike = true),
        Bind.bind, Except.bind, pure, Except.pure]⟩
  · by_cases narrow : (row.2 == .tobject && guardedObjectJoinParam decl param) = true
    · have eq : row.2 = .tobject := beq_iff_eq.mp ((Bool.and_eq_true_iff.mp narrow)).1
      exact ⟨_, .object (read.1.trans (congrArg some eq)), rfl, fun accumulated => by
        simp [compileJoinArgStep, checked, arg, narrow, Bind.bind, Except.bind, pure, Except.pure]
        rfl⟩
    · exact ⟨_, .ordinary read, rfl, fun accumulated => by
        simp [compileJoinArgStep, checked, arg, narrow, coreObjectCompatible read.2
          (rfl : AbiKind.object.isObjectLike = true), Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem compileJoinArguments {context : Context} {decl : LCNF.FunDecl .impure}
    {args : Array (LCNF.Arg .impure)} {rows : LocalKinds}
    (layout : args.toList = rows.map (fun row => .fvar row.1))
    (reads : ∀ row ∈ rows, ObjectLocal context.localKinds row)
    (typed : ∀ p ∈ decl.params.toList, p.type = LCNF.ImpureType.tobject)
    (arity : args.size = decl.params.size)
    {id : FVarId} (found : Fir.Wasm.findJoinPoint? context.joins id = some decl) :
    ∃ gets, (∀ inst ∈ gets, JoinRead context.localKinds inst) ∧ gets.length = decl.params.size ∧
      gets.map joinReadId? = rows.map (fun row => some row.1) ∧
      compileJump context id args = .ok
        (gets ++ (decl.params.toList.reverse.map fun param => .localSet param.fvarId) ++ [.br id]) := by
  let step := compileJoinArgStep context decl
  have run (params : List (LCNF.Param .impure)) (rows : LocalKinds)
      (len : params.length = rows.length)
      (member : ∀ param ∈ params, param ∈ decl.params.toList)
      (reads : ∀ row ∈ rows, ObjectLocal context.localKinds row) :
      ∃ gets, (∀ inst ∈ gets, JoinRead context.localKinds inst) ∧ gets.length = params.length ∧
        gets.map joinReadId? = rows.map (fun row => some row.1) ∧
        ∀ accumulated, (params.zip (rows.map (fun row => .fvar row.1))).foldlM step accumulated =
          .ok (accumulated ++ gets) := by
    induction params generalizing rows with
    | nil =>
      cases rows with
      | nil => exact ⟨[], by simp, rfl, rfl, by simp [pure, Except.pure]⟩
      | cons _ _ => simp at len
    | cons param params ih =>
      cases rows with
      | nil => simp at len
      | cons row rows =>
        obtain ⟨inst, read, named, one⟩ := compileJoinArgument (reads row (by simp)) typed
          (member param (by simp))
        obtain ⟨rest, restReads, count, names, tail⟩ := ih rows (by simpa using len)
          (fun p mem => member p (List.mem_cons_of_mem _ mem))
          (fun r mem => reads r (List.mem_cons_of_mem _ mem))
        refine ⟨inst :: rest, ?_, by simp [count], by simp [named, names], ?_⟩
        · intro i mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact read
          · exact restReads i later
        · intro accumulated
          have head : step accumulated (param, .fvar row.1) = .ok (accumulated ++ [inst]) := one accumulated
          simp [List.foldlM_cons, head, Bind.bind, Except.bind, tail, List.append_assoc]
  have len : decl.params.toList.length = rows.length := by
    have := congrArg List.length layout
    simpa [arity] using this
  obtain ⟨gets, checked, count, names, folded⟩ := run decl.params.toList rows len (fun _ m => m) reads
  refine ⟨gets, checked, by simpa using count, names, ?_⟩
  have foldEq : (decl.params.zip args).foldlM step [] = .ok gets := by
    rw [← Array.foldlM_toList, Array.toList_zip, layout]
    simpa using folded []
  unfold compileJump
  rw [found]
  simp only [arity, bne, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  change ((decl.params.zip args).foldlM step []).bind _ = _
  rw [foldEq]
  rfl


open private Fir.LeanIR.ImpureHygiene.hygieneCaseAlts_sizeOf_lt
  Fir.LeanIR.ImpureHygiene.hygieneFunDeclValue_sizeOf_lt
  Fir.LeanIR.ImpureHygiene.hygieneAltCode_sizeOf_lt_cons from Fir.LeanIR.Hygiene

mutual

/-- Slot binders in source traversal order. A join name denotes a label. -/
def storageBinders : LCNF.Code .impure → List FVarId
  | .let decl tail => decl.fvarId :: storageBinders tail
  | .jp decl continuation =>
      paramIds decl.params ++ storageBinders decl.value ++ storageBinders continuation
  | .cases cases => storageAltBinders cases.alts.toList
  | _ => []
termination_by code => sizeOf code
decreasing_by
  all_goals first
    | apply Fir.LeanIR.ImpureHygiene.hygieneCaseAlts_sizeOf_lt
    | apply Fir.LeanIR.ImpureHygiene.hygieneFunDeclValue_sizeOf_lt
    | simp_wf

def storageAltBinders : List (LCNF.Alt .impure) → List FVarId
  | [] => []
  | alt :: rest => storageBinders alt.getCode ++ storageAltBinders rest
termination_by alts => sizeOf alts
decreasing_by
  · apply Fir.LeanIR.ImpureHygiene.hygieneAltCode_sizeOf_lt_cons
  · simp_wf

end

private theorem storageAltSublist {alt : LCNF.Alt .impure} {alts : List (LCNF.Alt .impure)}
    (member : alt ∈ alts) : (storageBinders alt.getCode).Sublist (storageAltBinders alts) := by
  induction alts with
  | nil => simp at member
  | cons head rest ih =>
    rw [storageAltBinders]
    rcases List.mem_cons.mp member with rfl | tail
    · exact List.sublist_append_left ..
    · exact (ih tail).trans (List.sublist_append_right ..)

private theorem paramInsertions {decl : LCNF.FunDecl .impure}
    (typed : ∀ p ∈ decl.params.toList, p.type = LCNF.ImpureType.tobject) :
    ∃ rows, collectJoinParamKindInsertions decl decl.params.toList = .ok rows ∧
      rows.map Prod.fst = paramIds decl.params ∧ ∀ row ∈ rows, row.2.isObjectLike = true := by
  have collect (params : List (LCNF.Param .impure)) (members : ∀ p ∈ params, p ∈ decl.params.toList) :
      ∃ rows, collectJoinParamKindInsertions decl params = .ok rows ∧
        rows.map Prod.fst = params.map (·.fvarId) ∧ ∀ row ∈ rows, row.2.isObjectLike = true := by
    induction params with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons param rest ih =>
      obtain ⟨rows, tail, same, objectRows⟩ := ih (fun p h => members p (List.mem_cons_of_mem _ h))
      obtain ⟨kind, _, checked, representation⟩ := joinParameterKind typed (members param (by simp))
      have object : kind.isObjectLike = true := by rcases representation with rfl | rfl <;> rfl
      refine ⟨(param.fvarId, kind) :: rows, ?_, by simp [same], ?_⟩
      · simp [collectJoinParamKindInsertions, checked, tail, Bind.bind, Except.bind, pure, Except.pure]
      · intro row member
        rcases List.mem_cons.mp member with rfl | later
        · exact object
        · exact objectRows row later
  exact collect decl.params.toList (fun _ h => h)

private def ObjectRows (ids : List FVarId) (rows : LocalKinds) : Prop :=
  rows.map Prod.fst = ids ∧ ∀ row ∈ rows, row.2.isObjectLike = true

private theorem ObjectRows.append {left right : LocalKinds} {xs ys : List FVarId}
    (l : ObjectRows xs left) (r : ObjectRows ys right) :
    ObjectRows (xs ++ ys) (left ++ right) := by
  refine ⟨by simp [l.1, r.1], ?_⟩
  intro row member
  exact (List.mem_append.mp member).elim (l.2 row) (r.2 row)

private theorem ObjectRows.cons {rows : LocalKinds} {ids : List FVarId} {id : FVarId} {kind : AbiKind}
    (tail : ObjectRows ids rows) (object : kind.isObjectLike = true) :
    ObjectRows (id :: ids) ((id, kind) :: rows) := by
  refine ⟨by simp [tail.1], ?_⟩
  intro row member
  rcases List.mem_cons.mp member with rfl | later
  · exact object
  · exact tail.2 row later

private def UpdatesObject (updates : LocalKinds) : Prop :=
  ∀ row ∈ updates, row.2.isObjectLike = true

private theorem UpdatesObject.append {xs ys : LocalKinds} (left : UpdatesObject xs) (right : UpdatesObject ys) :
    UpdatesObject (xs ++ ys) :=
  fun row member => (List.mem_append.mp member).elim (left row) (right row)

private theorem collectedRows (canonical : CanonicalJoinProgram program)
    (valid : JoinCode program scope joins code) (typed : checkJoinAnnotations code = true) :
    ∃ raw updates,
      collectLocalKindInsertions code = .ok raw ∧ ObjectRows (storageBinders code) raw ∧
      collectEffectiveLocalKindUpdates program code = .ok updates ∧ UpdatesObject updates := by
  induction valid with
  | ret =>
    exact ⟨[], [], by simp [collectLocalKindInsertions],
      by simp [ObjectRows, storageBinders], by simp [collectEffectiveLocalKindUpdates],
      by simp [UpdatesObject]⟩
  | @letBind scope joins binder tail value _ ih =>
    obtain ⟨ann, next⟩ := joinAnnotations_let typed
    obtain ⟨raw, updates, rawEq, rawObjects, effectiveEq, objects⟩ := ih next
    have lane := FirBlueprint.Targets.CoreFragment.coreLetValueKind value ann
    have effective : ∃ kind, effectiveLetValueKind program binder = .ok kind ∧ kind.isObjectLike = true := by
      cases eq : binder.value with
      | fap name args =>
        rw [eq] at value
        cases value with
        | call called _ =>
          obtain ⟨target, found, _, _⟩ := FirBlueprint.Targets.CoreFragment.callTarget called
          obtain ⟨kind, selected, object⟩ :=
            coreResultKind (canonical target (FirBlueprint.Targets.CoreFragment.targetMember found))
          exact ⟨kind, by simp [effectiveLetValueKind, lane, eq, found, selected,
            coreObjectCompatible object (rfl : AbiKind.tobject.isObjectLike = true),
            Bind.bind, Except.bind, pure, Except.pure], object⟩
      | _ => exact ⟨.tobject, by simp [effectiveLetValueKind, lane, eq,
          Bind.bind, Except.bind, pure, Except.pure], rfl⟩
    obtain ⟨kind, eff, object⟩ := effective
    refine ⟨(binder.fvarId, .tobject) :: raw, (binder.fvarId, kind) :: updates, ?_, ?_, ?_, ?_⟩
    · simp [collectLocalKindInsertions, lane, rawEq, Bind.bind, Except.bind, pure, Except.pure]
    · rw [storageBinders]
      exact rawObjects.cons rfl
    · simp [collectEffectiveLocalKindUpdates, eff, effectiveEq, Bind.bind, Except.bind, pure, Except.pure]
    · intro row member
      rcases List.mem_cons.mp member with rfl | mem
      · exact object
      · exact objects row mem
  | @cases scope joins cases _ _ _ ih =>
    have arms (alts : List (LCNF.Alt .impure))
        (rows : ∀ alt ∈ alts, ∃ raw updates,
          collectLocalKindInsertions alt.getCode = .ok raw ∧ ObjectRows (storageBinders alt.getCode) raw ∧
          collectEffectiveLocalKindUpdates program alt.getCode = .ok updates ∧ UpdatesObject updates) :
        ∃ raw updates, collectLocalKindInsertionsAlts alts = .ok raw ∧
          ObjectRows (storageAltBinders alts) raw ∧
          collectEffectiveLocalKindUpdatesAlts program alts = .ok updates ∧ UpdatesObject updates := by
      induction alts with
      | nil =>
        exact ⟨[], [], by simp [collectLocalKindInsertionsAlts], by simp [storageAltBinders, ObjectRows],
          by simp [collectEffectiveLocalKindUpdatesAlts], by simp [UpdatesObject]⟩
      | cons alt rest ih =>
        obtain ⟨raw, updates, rawEq, rawObjects, effective, typed⟩ := rows alt (by simp)
        obtain ⟨rawRest, restRows, rawRestEq, restObjects, effectiveRest, typedRest⟩ :=
          ih (fun other member => rows other (List.mem_cons_of_mem _ member))
        refine ⟨raw ++ rawRest, updates ++ restRows, ?_, ?_, ?_, typed.append typedRest⟩
        · simp [collectLocalKindInsertionsAlts, rawEq, rawRestEq, Bind.bind, Except.bind, pure, Except.pure]
        · rw [storageAltBinders]
          exact rawObjects.append restObjects
        · simp [collectEffectiveLocalKindUpdatesAlts, effective, effectiveRest,
            Bind.bind, Except.bind, pure, Except.pure]
    obtain ⟨_, annotations⟩ := joinAnnotations_cases typed
    simpa only [collectLocalKindInsertions, collectEffectiveLocalKindUpdates, storageBinders] using
      arms cases.alts.toList (fun alt mem => ih alt mem (annotations alt mem))
  | join _ _ body next =>
    obtain ⟨_, typedParams, bodyTyped, nextTyped⟩ := joinAnnotations_join typed
    obtain ⟨params, paramsEq, ids, paramObjects⟩ := paramInsertions typedParams
    obtain ⟨rawBody, bodyUpdates, rawBodyEq, bodyObjects, bodyEffective, bodyObjectUpdates⟩ := body bodyTyped
    obtain ⟨rawNext, nextUpdates, rawNextEq, nextObjects, nextEffective, nextObjectUpdates⟩ := next nextTyped
    refine ⟨params ++ rawBody ++ rawNext, bodyUpdates ++ nextUpdates, ?_, ?_, ?_,
      bodyObjectUpdates.append nextObjectUpdates⟩
    · simp [collectLocalKindInsertions, paramsEq, rawBodyEq, rawNextEq, Bind.bind, Except.bind, pure, Except.pure]
    · rw [storageBinders]
      exact (ObjectRows.append ⟨ids, paramObjects⟩ bodyObjects).append nextObjects
    · simp [collectEffectiveLocalKindUpdates, bodyEffective, nextEffective, Bind.bind, Except.bind, pure, Except.pure]
  | jump =>
    exact ⟨[], [], by simp [collectLocalKindInsertions], by simp [storageBinders, ObjectRows],
      by simp [collectEffectiveLocalKindUpdates], by simp [UpdatesObject]⟩


private theorem appendLabelSubperm {xs ys us vs : List FVarId}
    (left : xs.Subperm us) (right : ys.Subperm vs) : (xs ++ ys).Subperm (us ++ vs) := by
  obtain ⟨left', permLeft, subLeft⟩ := left
  obtain ⟨right', permRight, subRight⟩ := right
  exact ⟨left' ++ right', permLeft.append permRight, subLeft.append subRight⟩

private theorem compileJoinCaseTable {context : Context} {id : FVarId} {kind : AbiKind}
    {labels : List FVarId} (discr : ObjectLocal context.localKinds (id, kind))
    {alts : List (LCNF.Alt .impure)} (table : CoreCaseTable alts)
    (compiled : ∀ alt ∈ alts, ∃ body, compileCode context alt.getCode = .ok body ∧
      JoinBody context.program context.localKinds (fun _ => True) labels body ∧
      (collectLabels body).Subperm (codeBinders alt.getCode)) :
    ∃ fallback body, compileCaseFallback context alts = .ok fallback ∧
      compileCaseChain context id alts fallback = .ok body ∧
      JoinBody context.program context.localKinds (fun _ => True) labels body ∧
      (collectLabels body).Subperm (altsBinders alts) := by
  induction alts with
  | nil =>
    exact ⟨[.unreachable], [.unreachable], rfl,
      by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure],
      .unreachable, by simp [collectLabels_eq_flatMap, collectLabelsInstruction, altsBinders]⟩
  | cons alt rest ih =>
    have compiledArm := compiled alt (by simp)
    cases alt with
    | ctorAlt info arm =>
      rw [CoreCaseTable] at table
      obtain ⟨yes, compiledYes, yesBody, yesLabels⟩ := compiledArm
      obtain ⟨fallback, no, compiledFallback, compiledNo, noBody, noLabels⟩ :=
        ih table.2 fun other mem => compiled other (List.mem_cons_of_mem _ mem)
      refine ⟨fallback, _, ?_,
        compileCoreCaseArm (FirBlueprint.Targets.CoreFragment.compilerCaseMode discr) table.1 compiledYes compiledNo,
        .branch discr _ trivial yesBody noBody, ?_⟩
      · simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using compiledFallback
      · rw [collectLabels_eq_flatMap]
        simpa [collectLabelsInstruction, altsBinders, LCNF.Alt.getCode] using appendLabelSubperm yesLabels noLabels
    | default arm =>
      rw [CoreCaseTable] at table
      subst rest
      obtain ⟨body, compiledArm, valid, labels⟩ := compiledArm
      exact ⟨body, body,
        by simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode] using compiledArm,
        by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure],
        valid, by simpa [altsBinders, LCNF.Alt.getCode] using labels⟩
    | alt _ _ _ impossible => nomatch impossible

private def activeParameters (joins : JoinEnv) : List Name :=
  joins.flatMap (fun pair => (paramIds pair.2.params).map (·.name))

private theorem transferParameters {joins : JoinEnv} {id : FVarId} {decl : LCNF.FunDecl .impure}
    (found : Fir.LeanIR.Impure.findJoinPoint? joins id = some decl) :
    ∀ param ∈ decl.params.toList, param.fvarId.name ∈ activeParameters joins := by
  intro param member
  obtain ⟨candidate, joined⟩ := (joinTargetMember found).2
  exact List.mem_flatMap.mpr ⟨(candidate, decl), joined,
    List.mem_map.mpr ⟨param.fvarId, List.mem_map.mpr ⟨param, member, rfl⟩, rfl⟩⟩

private theorem compileJoinBody (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program)
    {context : Context} (ctx : context.program = program) (valid : JoinCode program scope joins code)
    (typed : checkJoinAnnotations code = true)
    (joinTypes : CanonicalJoinEnv joins) (visible : VisibleJoins joins context.joins)
    (unique : (((joins.map Prod.fst) ++ codeBinders code).map (·.name)).Nodup)
    (covers : ∀ id, id.name ∈ scope.vars ++ activeParameters joins ++ (storageBinders code).map (·.name) →
      ∃ kind, ObjectLocal context.localKinds (id, kind)) :
    ∃ body, compileCode context code = .ok body ∧
      JoinBody context.program context.localKinds (fun _ => True) (joins.map Prod.fst) body ∧
      (collectLabels body).Subperm (codeBinders code) := by
  induction valid generalizing context with
  | @ret scope joins id member =>
    obtain ⟨kind, read⟩ := covers id (by simp [member])
    exact ⟨_, compileCoreReturn read.1, .ret read, by
      simp [collectLabels_eq_flatMap, collectLabelsInstruction, codeBinders]⟩
  | @letBind scope joins binder tail value _ ih =>
    obtain ⟨annotation, next⟩ := joinAnnotations_let typed
    obtain ⟨inputs, target, reads, call, head⟩ := compiledValue source canonical ctx value annotation
      (fun id member => covers id (by simp [member]))
    obtain ⟨kind, store⟩ := covers binder.fvarId (by simp [storageBinders])
    have tailNames : (((joins.map Prod.fst) ++ codeBinders tail).map (·.name)).Nodup :=
      (((List.sublist_cons_self _ _).append_left _).map FVarId.name).nodup
        (by simpa only [codeBinders] using unique)
    obtain ⟨body, compiled, valid, labels⟩ := ih ctx next joinTypes visible tailNames (fun id member =>
      covers id (by simpa [Scope.bind, storageBinders, or_comm, or_left_comm] using member))
    have combined := compileCode_let head compiled
    refine ⟨_, ?_, .letCall reads (ctx ▸ call) (by cases target <;> trivial) store valid, ?_⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using combined
    · rw [collectLabels_eq_flatMap]
      simp only [List.flatMap_append, List.flatMap_cons, collectLabelsInstruction, List.nil_append, List.flatMap_nil]
      have empty : (readInstructions inputs).flatMap collectLabelsInstruction = [] := by
        simp [readInstructions, List.flatMap_map, collectLabelsInstruction]
      rw [empty, List.nil_append, ← collectLabels_eq_flatMap, codeBinders]
      simpa using labels.trans (List.sublist_cons_self binder.fvarId (codeBinders tail)).subperm
  | @cases scope joins cases occurs table _ ih =>
    obtain ⟨kind, discr⟩ := covers cases.discr (by simp [occurs])
    obtain ⟨_, annotated⟩ := joinAnnotations_cases typed
    have arms (alt : LCNF.Alt .impure) (member : alt ∈ cases.alts.toList) := by
      have sub := (FirBlueprint.Targets.CoreFragment.altBindersSublist member).append_left (joins.map Prod.fst)
      apply ih alt member ctx (annotated alt member) joinTypes visible
        ((sub.map FVarId.name).nodup (by simpa only [codeBinders] using unique))
      intro id inArm
      apply covers
      rw [storageBinders]
      rcases List.mem_append.mp inArm with old | new
      · exact List.mem_append_left _ old
      · exact List.mem_append_right _ (((storageAltSublist member).map FVarId.name).subset new)
    obtain ⟨_, body, fallback, chain, valid, labels⟩ := compileJoinCaseTable discr table arms
    exact ⟨body, compileCode_cases fallback chain, valid, by simpa only [codeBinders] using labels⟩
  | @join scope joins decl continuation _ _ body next =>
    obtain ⟨annotation, typedParams, typedBody, typedNext⟩ := joinAnnotations_join typed
    obtain ⟨fresh, nextUnique, bodyUnique⟩ := joinNames unique
    obtain ⟨bodyVisible, nextVisible⟩ := visible.extend fresh
    have extended : CanonicalJoinEnv ((decl.fvarId, decl) :: joins) := by
      intro pair member
      rcases List.mem_cons.mp member with rfl | old
      · exact ⟨annotation, typedParams⟩
      · exact joinTypes pair old
    let backend := { context with joins := (decl.fvarId, decl) :: context.joins }
    obtain ⟨arm, armEq, armValid, armLabels⟩ :=
      body (context := backend) ctx typedBody joinTypes bodyVisible bodyUnique (fun id member =>
        covers id (by
          simp only [joinBodyScope, storageBinders, List.map_append, List.mem_append] at member ⊢
          tauto))
    obtain ⟨entry, entryEq, entryValid, entryLabels⟩ :=
      next (context := backend) ctx typedNext extended nextVisible nextUnique (fun id member =>
        covers id (by
          simp only [activeParameters, List.flatMap_cons, storageBinders, List.map_append,
            List.mem_append] at member ⊢
          tauto))
    refine ⟨_, compileJoinIntroduction entryEq armEq, .join entryValid armValid, ?_⟩
    rw [collectLabels_eq_flatMap, List.flatMap_cons, collectLabelsInstruction, ← collectLabels_eq_flatMap]
    simp only [codeBinders, List.cons_append, List.subperm_cons]
    have combined := appendLabelSubperm entryLabels armLabels
    have ordered : (codeBinders continuation ++ codeBinders decl.value).Perm
        (codeBinders decl.value ++ codeBinders continuation) := List.perm_append_comm
    have skipParams : (codeBinders decl.value ++ codeBinders continuation).Sublist
        (paramIds decl.params ++ codeBinders decl.value ++ codeBinders continuation) := by
      simpa only [List.append_assoc] using
        (List.sublist_append_right (l₁ := paramIds decl.params)
          (l₂ := codeBinders decl.value ++ codeBinders continuation))
    exact combined.trans (ordered.subperm.trans skipParams.subperm)
  | @jump scope joins id args decl found arity operands =>
    obtain ⟨candidate, member⟩ := (joinTargetMember found).2
    obtain ⟨_, typedParams⟩ := joinTypes (candidate, decl) member
    obtain ⟨rows, layout, reads⟩ := FirBlueprint.Targets.CoreFragment.objectArgRows operands
      (fun var member => covers var (by simp [member]))
    obtain ⟨gets, getReads, getCount, _, compiled⟩ := compileJoinArguments layout reads typedParams arity
      (visible _ _ found)
    have paramSlots (param : LCNF.Param .impure) (member : param ∈ decl.params.toList.reverse) :
        ∃ kind, ObjectLocal context.localKinds (param.fvarId, kind) :=
      covers _ (by simp [transferParameters found param (List.mem_reverse.mp member)])
    have gather (ps : List (LCNF.Param .impure))
        (ready : ∀ p ∈ ps, ∃ kind, ObjectLocal context.localKinds (p.fvarId, kind)) :
        ∃ sets : LocalKinds, sets.map Prod.fst = ps.map (·.fvarId) ∧
          ∀ row ∈ sets, ObjectLocal context.localKinds row := by
      induction ps with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons p rest ih =>
        obtain ⟨kind, slot⟩ := ready p (by simp)
        obtain ⟨sets, setIDs, setRows⟩ := ih (fun p h => ready p (List.mem_cons_of_mem _ h))
        refine ⟨(p.fvarId, kind) :: sets, by simp [setIDs], ?_⟩
        intro row member
        rcases List.mem_cons.mp member with rfl | later
        · exact slot
        · exact setRows row later
    obtain ⟨sets, setIDs, setRows⟩ := gather _ paramSlots
    have count : gets.length = sets.length := by
      have size := congrArg List.length setIDs
      simpa [getCount] using size.symm
    have assignments : (decl.params.toList.reverse.map fun param => Instruction.localSet param.fvarId) =
        sets.map (fun row => Instruction.localSet row.1) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map Instruction.localSet) setIDs.symm
    rw [assignments] at compiled
    refine ⟨_, compileJoinTransfer compiled, .jump (joinTargetMember found).1 getReads setRows count, ?_⟩
    have noLabels : gets.flatMap collectLabelsInstruction = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro inst member
      cases getReads inst member <;> simp [collectLabelsInstruction]
    simp [collectLabels_eq_flatMap, noLabels, collectLabelsInstruction, List.flatMap_map,
      codeBinders]


private theorem insertDistinctRows (earlier later : LocalKinds)
    (unique : ((earlier ++ later).map (·.fst.name)).Nodup) :
    applyLocalKindInsertions earlier.reverse later = (earlier ++ later).reverse := by
  induction later generalizing earlier with
  | nil => simp [applyLocalKindInsertions]
  | cons row rest ih =>
    have fresh : row.1.name ∉ earlier.reverse.map (·.fst.name) := by
      intro present
      rw [List.map_append, List.map_cons, List.nodup_append] at unique
      exact unique.2.2 _ (by simpa using present) _ (by simp) rfl
    have insert : insertLocal earlier.reverse row.1 row.2 = row :: earlier.reverse := by
      unfold insertLocal
      congr 1
      apply List.filter_eq_self.mpr
      intro old mem
      have different : old.1.name ≠ row.1.name := fun eq =>
        fresh (List.mem_map.mpr ⟨old, mem, eq⟩)
      simp [different]
    change applyLocalKindInsertions (insertLocal earlier.reverse row.1 row.2) rest = _
    rw [insert]
    simpa [List.reverse_append, List.append_assoc] using
      ih (earlier ++ [row]) (by simpa [List.append_assoc] using unique)

structure JoinFunction (program : ImpureProgram) (decl : LCNF.Decl .impure) (fn : Function) : Prop where
  name : fn.name = decl.name
  params : fn.params = (objectRows (paramIds decl.params)).toArray
  localNames : fn.locals.toList.map (·.fst.name) =
    match decl.value with
    | .code body => (storageBinders body).map (·.name)
    | .extern _ => []
  distinctLocals : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup
  objectLocals : ∀ row ∈ (fn.params ++ fn.locals).toList, row.2.isObjectLike = true
  result : ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ fn.results = #[kind] ∧
    kind.isObjectLike = true
  instructions : JoinBody program (fn.params ++ fn.locals).toList (fun _ => True) [] fn.body
  distinctLabels : ((collectLabels fn.body).map (·.name)).Nodup

private theorem lowerJoinDeclaration (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) (member : decl ∈ program.decls.toList)
    {body : LCNF.Code .impure} (value : decl.value = .code body) :
    ∃ fn, lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn) ∧ JoinFunction program decl fn := by
  have valid := source.declarations decl member
  have typed := canonical decl member
  have paramsInserted := (FirBlueprint.Targets.CoreFragment.parameterRows (parameterABI source canonical member)).2
  let params := paramIds decl.params
  let binders := storageBinders body
  have unique : ((params ++ codeBinders body).map (·.name)).Nodup := by
    simpa only [declBinders, value] using valid.2.1
  have paramRows : addDeclarationParams program decl = .ok (objectRows params.reverse) :=
    paramsInserted.trans (congrArg Except.ok (insertObjectRows [] params (uniqueParams valid)))
  have bodyValid : JoinCode program { vars := params.map (·.name) } [] body := by simpa only [value] using valid.2.2
  have annotation : checkJoinAnnotations body = true := by simpa only [value] using typed.2.2
  obtain ⟨raw, updates, rawEq, rawObjects, effective, objects⟩ := collectedRows canonical bodyValid annotation
  have storage : ((params ++ binders).map (·.name)).Nodup := by
    have sub := collectLocalKindInsertions_names_sublist _ _ rawEq
    rw [rawObjects.1] at sub
    exact ((sub.append_left params).map FVarId.name).nodup unique
  have rawNames : raw.map (·.fst.name) = binders.map (·.name) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map FVarId.name) rawObjects.1
  have rawLocals : collectLocals [] body = .ok raw.reverse := by
    simp only [collectLocals, rawEq, Bind.bind, Except.bind, pure, Except.pure]
    apply congrArg Except.ok
    have distinct : (raw.map (·.fst.name)).Nodup := by
      rw [rawNames]
      exact ((List.sublist_append_right (l₁ := params) binders).map FVarId.name).nodup storage
    exact insertDistinctRows [] raw distinct
  let refined := applyEffectiveLocalKindUpdates raw.reverse updates
  have refinedLocals : refineNamedCallLocalKinds program raw.reverse body = .ok refined := by
    simp [refineNamedCallLocalKinds, effective, refined, Bind.bind, Except.bind, pure, Except.pure]
  let locals := objectRows params ++ refined.reverse
  have allObjects : ∀ row ∈ locals, row.2.isObjectLike = true := by
    intro row member
    rcases List.mem_append.mp member with param | bodyMember
    · obtain ⟨id, _, rfl⟩ := List.mem_map.mp param
      rfl
    · exact FirBlueprint.Targets.CoreFragment.allObjectUpdates _ _
        (fun row mem => rawObjects.2 row (List.mem_reverse.mp mem))
        objects row (List.mem_reverse.mp bodyMember)
  have bodyNames : refined.reverse.map (·.fst.name) = binders.map (·.name) := by
    rw [List.map_reverse, applyEffectiveLocalKindUpdates_names]
    simp [rawNames]
  have names : locals.map (·.fst.name) = (params ++ binders).map (·.name) := by
    simp [locals, List.map_append, bodyNames, objectRows, List.map_map, Function.comp_def]
  let context : Context := { program, localKinds := locals, cachedDeclarations := #[] }
  have bodyUnique : ((codeBinders body).map (·.name)).Nodup := by
    exact ((List.sublist_append_right (l₁ := params) (codeBinders body)).map FVarId.name).nodup unique
  obtain ⟨instructions, compiled, checkedBody, labels⟩ := compileJoinBody source canonical (context := context) rfl
    bodyValid annotation (by simp [CanonicalJoinEnv]) (by simp [VisibleJoins, Fir.LeanIR.Impure.findJoinPoint?])
    bodyUnique (fun id mem => FirBlueprint.Targets.CoreFragment.lookupObjectRow locals allObjects id
      (by simpa [names, activeParameters, binders] using mem))
  obtain ⟨result, selected, objectResult⟩ := coreResultKind typed
  let fn : Function := {
    name := decl.name
    params := (objectRows params).toArray
    locals := refined.reverse.toArray
    results := #[result]
    body := instructions }
  have fnLocals : (fn.params ++ fn.locals).toList = locals := by simp [fn, locals]
  refine ⟨fn, ?_, ⟨rfl, rfl, ?_, ?_, ?_, ⟨result, selected, rfl, objectResult⟩, ?_, ?_⟩⟩
  · have reversed : (objectRows params.reverse).reverse = objectRows params := by simp [objectRows, List.map_reverse]
    simp only [lowerDeclWithClosureCandidates, value, paramRows, rawLocals, refinedLocals,
      reversed, selected, Bind.bind, Except.bind, pure, Except.pure]
    have emitted : compileCode { program, localKinds := objectRows params ++ refined.reverse } body =
        .ok instructions := compiled
    rw [emitted]
  · simpa only [fn, value, List.toList_toArray] using bodyNames
  · simpa only [fnLocals, names] using storage
  · simpa only [fnLocals] using allObjects
  · simpa only [fnLocals, fn, context, List.map_nil] using checkedBody
  · obtain ⟨ys, perm, sub⟩ := labels
    exact (perm.map FVarId.name).nodup_iff.mp ((sub.map FVarId.name).nodup bodyUnique)

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

private theorem joinBodyMono {locals : LocalKinds} {labels : List FVarId} {instructions : List Instruction} {haveOp haveMore : RuntimeOp → Prop}
    (valid : JoinBody program locals haveOp labels instructions) (sub : ∀ op, haveOp op → haveMore op) :
    JoinBody program locals haveMore labels instructions := by
  induction valid with
  | ret read => exact .ret read
  | letCall reads call linked store _ ih =>
    refine .letCall reads call ?_ store ih
    cases call with
    | runtime _ _ _ => exact sub _ linked
    | named _ => trivial
  | branch read tag linked _ _ yes no => exact .branch read tag (sub _ linked) yes no
  | unreachable => exact .unreachable

  | join _ _ inner outer => exact .join inner outer
  | jump active reads writes arity => exact .jump active reads writes arity

private theorem collectJoinBody {locals : LocalKinds} {labels : List FVarId} {instructions : List Instruction}
    (valid : JoinBody program locals (fun _ => True) labels instructions)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : FirBlueprint.Targets.CoreFragment.RuntimeIndexGood state) :
    let next := instructions.foldl collectInstruction state
    FirBlueprint.Targets.CoreFragment.RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧ JoinBody program locals (· ∈ next.1) labels instructions := by
  induction valid generalizing state with
  | ret read =>
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .ret read⟩
  | unreachable =>
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .unreachable⟩
  | @letCall labels inputs target result tail reads call _ store _ ih =>
    simp only [List.foldl_append, FirBlueprint.Targets.CoreFragment.collectReads, List.foldl_cons, List.foldl_nil]
    let next := collectInstruction state (.call target)
    have added : FirBlueprint.Targets.CoreFragment.RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧
        CallAvailable (· ∈ next.1) target := by
      cases call with
      | runtime valid _ _ => exact FirBlueprint.Targets.CoreFragment.collectRuntimeStep state ok valid
      | named _ => exact ⟨by simpa [next, collectInstruction] using ok,
          fun op member => by simpa [next, collectInstruction] using member, trivial⟩
    obtain ⟨good, grows, verified⟩ := ih next added.1
    have linked : CallAvailable (· ∈ (tail.foldl collectInstruction next).1) target := by
      cases target with
      | runtime op => exact grows op added.2.2
      | declaration name => trivial
    have noOp : collectInstruction next (.localSet result.1) = next := by simp [collectInstruction]
    rw [noOp]
    exact ⟨good, fun op member => grows op (added.2.1 op member), .letCall reads call linked store verified⟩
  | @branch labels row read tag _ yes no _ _ ihYes ihNo =>
    let next := collectInstruction state (.call (.runtime .getTag))
    obtain ⟨tagValid, retains, tagPresent⟩ := FirBlueprint.Targets.CoreFragment.collectRuntimeStep state ok .tag
    obtain ⟨yesOk, keepsTag, yesBody⟩ := ihYes next tagValid
    obtain ⟨noOk, keepsYes, noBody⟩ := ihNo (yes.foldl collectInstruction next) yesOk
    have out : FirBlueprint.Targets.CoreFragment.RuntimeIndexGood (no.foldl collectInstruction (yes.foldl collectInstruction next)) ∧
        (∀ op ∈ state.1, op ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1) ∧
        JoinBody program locals (· ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1) labels
          [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag, .i64Eq, .ifElse yes no] :=
      ⟨noOk, fun op mem => keepsYes op (keepsTag op (retains op mem)),
        .branch read tag (keepsYes _ (keepsTag _ tagPresent)) (joinBodyMono yesBody keepsYes) noBody⟩
    simpa only [next, List.foldl_cons, List.foldl_nil, collectInstruction] using out

  | @join labels label entry body _ _ inside after =>
    obtain ⟨entryOk, retains, entryBody⟩ := inside state ok
    obtain ⟨bodyOk, keeps, bodyBody⟩ := after (entry.foldl collectInstruction state) entryOk
    simpa only [List.foldl_cons, collectInstruction] using
      (show FirBlueprint.Targets.CoreFragment.RuntimeIndexGood (body.foldl collectInstruction
        (entry.foldl collectInstruction state)) ∧
        (∀ op ∈ state.1, op ∈ (body.foldl collectInstruction (entry.foldl collectInstruction state)).1) ∧
        JoinBody program locals (· ∈ (body.foldl collectInstruction (entry.foldl collectInstruction state)).1)
          labels (.block label entry :: body) from
        ⟨bodyOk, fun op mem => keeps op (retains op mem), .join (joinBodyMono entryBody keeps) bodyBody⟩)
  | @jump labels label gets sets active reads writes arity =>
    have readStable : gets.foldl collectInstruction state = state := by
      apply FirBlueprint.Targets.CoreFragment.foldPreserves
      intro inst member
      cases reads inst member <;> simp [collectInstruction]
    have writeStable : (sets.map fun row => Instruction.localSet row.1).foldl collectInstruction state = state := by
      apply FirBlueprint.Targets.CoreFragment.foldPreserves
      intro inst member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      simp [collectInstruction]
    simp only [List.foldl_append, readStable, writeStable, List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .jump active reads writes arity⟩

private theorem collectJoinFunctions {functions : Array Function}
    (valid : ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, JoinFunction program d fn) :
    (collectRuntimeOps functions).toList.Nodup ∧
      (∀ op ∈ collectRuntimeOps functions, CoreRuntimeOp op) ∧
      ∀ fn ∈ functions, JoinBody program (fn.params ++ fn.locals).toList (· ∈ collectRuntimeOps functions) [] fn.body := by
  have go (fns : List Function) (facts : ∀ fn ∈ fns,
      JoinBody program (fn.params ++ fn.locals).toList (fun _ => True) [] fn.body)
      (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : FirBlueprint.Targets.CoreFragment.RuntimeIndexGood state) :
      let out := fns.foldl (fun s fn => fn.body.foldl collectInstruction s) state
      FirBlueprint.Targets.CoreFragment.RuntimeIndexGood out ∧ (∀ op ∈ state.1, op ∈ out.1) ∧
        ∀ fn ∈ fns, JoinBody program (fn.params ++ fn.locals).toList (· ∈ out.1) [] fn.body := by
    induction fns generalizing state with
    | nil => exact ⟨ok, fun _ mem => mem, by simp⟩
    | cons fn rest ih =>
      obtain ⟨good, keeps, head⟩ := collectJoinBody (facts fn (by simp)) state ok
      obtain ⟨restGood, restKeeps, tail⟩ := ih
        (fun f mem => facts f (List.mem_cons_of_mem _ mem)) _ good
      refine ⟨restGood, fun op mem => restKeeps op (keeps op mem), ?_⟩
      intro f member
      rcases List.mem_cons.mp member with rfl | mem
      · exact joinBodyMono head restKeeps
      · exact tail f mem
  have result := go functions.toList (fun fn mem =>
    ((valid fn (Array.mem_toList_iff.mp mem)).choose_spec.2).instructions)
    (#[], Std.HashSet.emptyWithCapacity functions.size) (by simp [FirBlueprint.Targets.CoreFragment.RuntimeIndexGood])
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, Array.size_empty, Nat.zero_add]
  exact ⟨result.1.1, result.1.2.1, fun fn member => result.2.2 fn (Array.mem_toList_iff.mpr member)⟩

private theorem validateJoinSupported (source : JoinProgram program entryName)
    (canonical : CanonicalJoinProgram program) : validateSupported program = .ok () := by
  apply FirBlueprint.Targets.CoreFragment.arrayForM_ok
  intro decl member
  have supported := supportedDeclaration source canonical (Array.mem_toList_iff.mpr member)
  have valid := (source.declarations decl (Array.mem_toList_iff.mpr member)).2.2
  cases value : decl.value with
  | extern _ => simp [validateSupportedDecl, value, supported, pure, Except.pure]
  | code body =>
    have reuse := (codeStaticSafety (by simpa only [value] using valid)).2 []
    simp [validateSupportedDecl, value, supported, reuse, pure, Except.pure]

private theorem externalImportCore (valid : JoinDecl program decl) (typed : CanonicalJoinDecl decl)
    {data : Lean.ExternAttrData} (value : decl.value = .extern data) :
    externalImport decl = .ok additionImport := by
  have shape : decl.name = ``Nat.add ∧ decl.params.size = 2 := by simpa only [value] using valid.2.2
  have types : decl.params.map (·.type) = #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject] := by
    apply Array.ext
    · simp [shape.2]
    · intro i hi hj
      simp only [Array.getElem_map]
      have inParams : i < decl.params.size := by simpa using hi
      have origin : decl.params[i].type = LCNF.ImpureType.tobject :=
        typed.2.1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem (by simpa using hi)))
      rw [origin]
      have bound : i < 2 := hj
      interval_cases i <;> rfl
  simp [externalImport, shape.1, typed.1, types, additionImport, ExternalTypes.signature,
    resultKinds, abiKind?_tobject, Bind.bind, Except.bind, pure, Except.pure]

private theorem loweredExternals (source : JoinProgram program entryName) (canonical : CanonicalJoinProgram program) :
    (program.decls.filterMapM fun decl => match decl.value with
      | .extern _ => do
        match externalImport decl with
        | .ok import_ => return some import_
        | .error error => throw (.abi error)
      | .code _ => pure none) = (.ok (coreExternalImports program) : Except CompileError _) := by
  let emit (decl : LCNF.Decl .impure) : Except CompileError (Option Fir.Wasm.Import) :=
    match decl.value with
    | .extern _ => do
      match externalImport decl with
      | .ok import_ => return some import_
      | .error error => throw (.abi error)
    | .code _ => pure none
  have go (decls : List (LCNF.Decl .impure)) (members : ∀ decl ∈ decls, decl ∈ program.decls.toList) :
      decls.filterMapM emit = .ok ((decls.filter (fun decl => !isCodeDecl decl)).map (fun _ => additionImport)) := by
    induction decls with
    | nil => rfl
    | cons hd tl ih =>
      have mem := members hd (by simp)
      have next := ih (fun d m => members d (List.mem_cons_of_mem _ m))
      cases value : hd.value with
      | code _ =>
        have head : emit hd = .ok none := by simp [emit, value, pure, Except.pure]
        simpa [List.filterMapM_cons, head, isCodeDecl, value, Bind.bind, Except.bind] using next
      | extern _ =>
        have imp := externalImportCore (source.declarations hd mem) (canonical hd mem) value
        have head : emit hd = .ok (some additionImport) := by simp [emit, value, imp, pure, Except.pure]
        simp [List.filterMapM_cons, head, next, isCodeDecl, value, Bind.bind, Except.bind, pure, Except.pure]
  change program.decls.filterMapM emit = _
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, go _ (fun _ h => h)]
  apply congrArg Except.ok
  apply Array.toList_inj.mp
  simp [coreExternalImports]

private theorem loweredFunctions (source : JoinProgram program entryName) (canonical : CanonicalJoinProgram program) :
    ∃ functions,
      program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok functions ∧
      functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name) ∧
      ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ JoinFunction program d fn := by
  have go (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ (fns : List Function), ds.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok fns ∧
        fns.map (·.name) = (ds.filter isCodeDecl).map (·.name) ∧
        ∀ fn ∈ fns, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ JoinFunction program d fn := by
    induction ds with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons d rest ih =>
      obtain ⟨fns, lowered, names, facts⟩ := ih (fun item mem => members item (List.mem_cons_of_mem _ mem))
      cases value : d.value with
      | extern _ => exact ⟨fns, by simp [lowerDeclWithClosureCandidates, value, lowered,
          Bind.bind, Except.bind, pure, Except.pure], by simpa [isCodeDecl, value] using names, facts⟩
      | code _ =>
        have present := members d (by simp)
        obtain ⟨fn, compiled, profile⟩ := lowerJoinDeclaration source canonical present value
        refine ⟨fn :: fns, by simp [compiled, lowered, Bind.bind, Except.bind, pure, Except.pure],
          by simp [isCodeDecl, value, profile.name, names], ?_⟩
        intro f member
        rcases List.mem_cons.mp member with rfl | other
        · exact ⟨d, present, by simp [isCodeDecl, value], profile⟩
        · exact facts f other
  obtain ⟨fns, lowered, names, facts⟩ := go program.decls.toList (fun _ h => h)
  exact ⟨fns.toArray, by rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, lowered]; rfl,
    names, fun fn member => facts fn (by simpa using member)⟩

/-- Source declarations, symbolic functions, and runtime imports of the exact
production module. The bodies retain the evidence needed to resolve every
runtime operation they reference. -/
structure JoinModule (program : ImpureProgram) (symbolic : Fir.Wasm.Module) : Prop where
  shape : symbolic = coreSymbolicModule program symbolic.functions
  names : symbolic.functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name)
  functions : ∀ fn ∈ symbolic.functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ JoinFunction program d fn
  operationsUnique : symbolic.runtimeOperations.toList.Nodup
  operations : ∀ op ∈ symbolic.runtimeOperations, CoreRuntimeOp op
  bodies : ∀ fn ∈ symbolic.functions,
    JoinBody program (fn.params ++ fn.locals).toList (· ∈ symbolic.runtimeOperations) [] fn.body

/-- Exact, cache-free symbolic lowering, including the compiler's declaration
and first-use runtime import order. -/
theorem joinFragmentLowering (source : JoinProgram program entryName) (canonical : CanonicalJoinProgram program) :
    ∃ symbolic, lowerSupported program = .ok symbolic ∧ JoinModule program symbolic := by
  obtain ⟨fns, functions, names, facts⟩ := loweredFunctions source canonical
  obtain ⟨unique, operations, bodies⟩ := collectJoinFunctions
    (fun f mem => let ⟨d, member, _, info⟩ := facts f mem; ⟨d, member, info⟩)
  let ops := collectRuntimeOps fns
  have wellFormed : ops.all RuntimeOp.abiWellFormed = true :=
    Array.all_eq_true'.mpr fun op member => (operations op member).wellFormed
  have noTargets : collectClosureDispatch ops = #[] := by
    unfold collectClosureDispatch
    rw [← Array.foldl_toList]
    exact FirBlueprint.Targets.CoreFragment.foldPreserves _ _ _ fun op member => by
      simp [(operations op (Array.mem_toList_iff.mp member)).noClosureTarget]
  have noDescriptors : collectClosureDescriptors ops = #[] := by
    unfold collectClosureDescriptors
    rw [← Array.foldl_toList]
    exact FirBlueprint.Targets.CoreFragment.foldPreserves _ _ _ fun op member => by
      simp [(operations op (Array.mem_toList_iff.mp member)).noClosureDescriptor]
  have imported := loweredExternals source canonical
  simp only [pure, Except.pure] at imported
  dsimp only [ops] at wellFormed noTargets noDescriptors
  refine ⟨coreSymbolicModule program fns, ?_, ⟨rfl, names, facts, unique, operations, bodies⟩⟩
  simp only [lowerSupported, validateJoinSupported source canonical, lower, lowerWithClosureTargetFilter,
    joinCacheEmpty source, functions, show (none : Option (Array Name)).map
      (fun names => program.decls.filter fun d => names.contains d.name) = none from rfl,
    wellFormed, noTargets, noDescriptors, coreSymbolicModule,
    ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern Array.filterMapM _ program.decls
    tactic =>
      apply Eq.trans ?_ imported
      congr 1

end FirBlueprint.Targets.JoinFragment
