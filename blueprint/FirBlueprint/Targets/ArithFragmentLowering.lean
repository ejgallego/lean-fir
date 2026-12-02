import FirBlueprint.Contracts.ArithFragment
import FirBlueprint.Targets.CoreFragmentLowering

/-! Static admission of the arithmetic fragment by the production Wasm checks. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds codeBinders altsBinders declBinders)
open FirBlueprint.Contracts.CoreFragment FirBlueprint.Contracts.ArithFragment
open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)
open FirBlueprint.Targets.CoreFragment
  (ObjectLocal CoreRuntimeOp CoreValueCall CallAvailable readInstructions coreObjectCompatible
    compileCoreLiteral compileCoreCtor compileCoreProj compileCoreReturn)
open private targetMember callTarget alt_all foldPreserves codeCache codeStaticSafety
  noForwarding objectKindFacts ParameterABI parameterRows supportedArgRows supportedNamedArgs
  ctorTagFits ctorRefines normalizedCaseTable arrayForM_ok compileArgsFromRows compileNamedArgs
  compilerCaseMode RuntimeIndexGood collectRuntimeStep collectReads
  from FirBlueprint.Targets.CoreFragmentLowering
open private bindersUniqueOfNames insertObjectRows findObjectRow
  from FirBlueprint.Targets.NatFragmentLowering
open private erasedOnlyParameterAux parameterAcceptsErasedForwardingAux
  erasedParameterTraversalFuel namedArgsForwardToErasedParameterAux
  letValueForwardsToErasedParameterAux fvarForwardedToErasedParameterAux
  fvarForwardedToErasedParameterAltAux from Fir.Wasm.Lower
open private objectArg scalarCaseTags from FirBlueprint.Contracts.ArithFragment

namespace FirBlueprint.Targets.ArithFragment

open NatFragment (objectRows)

variable {program : ImpureProgram} {entryName : Name} {scope : Scope}
variable {code : LCNF.Code .impure} {decl : LCNF.Decl .impure}

private theorem letResultType_cases (program : ImpureProgram) (value : LCNF.LetValue .impure) :
    letResultType program value = LCNF.ImpureType.tobject ∨
      letResultType program value = LCNF.ImpureType.uint8 := by
  unfold letResultType
  split
  · rename_i op _
    cases op <;> first | exact Or.inl rfl | exact Or.inr rfl
  · exact Or.inl rfl

private theorem externalType (typed : CanonicalArithDecl program decl)
    {data : ExternAttrData} (value : decl.value = .extern data) :
    ∃ op, NatOperation.ofName decl.name = some op ∧ decl.type = op.resultType := by
  have known := typed.2
  rw [value] at known
  cases operation : NatOperation.ofName decl.name with
  | none => simp [operation] at known
  | some op => exact ⟨op, rfl, by simpa [operation] using known⟩

private theorem codeScope {scalars : List Name} (valid : CoreCode program scope code)
    (typed : checkArithAnnotations program scalars code = true) (vars : List FVarId)
    (ids : vars.map (·.name) = scope.vars) :
    Fir.LeanIR.ImpureHygiene.codeScoped { vars } code = true := by
  have contains (vars : List FVarId) (id : FVarId) (member : id.name ∈ vars.map (·.name)) :
      vars.contains id = true := by
    obtain ⟨old, present, same⟩ := List.mem_map.mp member
    have equal : old = id := by cases old; cases id; cases same; rfl
    simpa [equal] using present
  induction valid generalizing vars scalars with
  | ret inScope => simpa [Fir.LeanIR.ImpureHygiene.codeScoped] using contains vars _ (ids ▸ inScope)
  | @letBind scope decl tail valid _ ih =>
    obtain ⟨annotation, _, next⟩ := arithAnnotations_let typed
    have operands {args : Array (LCNF.Arg .impure)} (valid : ScopedArgs scope args) :
        Fir.LeanIR.ImpureHygiene.argsScoped vars args = true := by
      apply Array.all_eq_true'.mpr
      intro arg member
      have argValid := valid arg (Array.mem_toList_iff.mpr member)
      cases arg with
      | fvar id => exact contains vars id (ids ▸ argValid)
      | erased => exact False.elim argValid
      | type _ impossible => nomatch impossible
    have scopedValue : Fir.LeanIR.ImpureHygiene.letValueScoped vars decl.value = true := by
      generalize decl.value = value at valid ⊢
      cases valid with
      | literal => rfl
      | ctor _ fields => exact operands fields
      | proj _ inScope _ => exact contains vars _ (ids ▸ inScope)
      | call _ args => exact operands args
    have nextIds : (decl.fvarId :: vars).map (·.name) = (scope.bind program decl).vars :=
      congrArg (decl.fvarId.name :: ·) ids
    rcases letResultType_cases program decl.value with object | scalar
    · simpa [Fir.LeanIR.ImpureHygiene.codeScoped, annotation.trans object,
        LCNF.ImpureType.tobject, scopedValue] using ih next (decl.fvarId :: vars) nextIds
    · simpa [Fir.LeanIR.ImpureHygiene.codeScoped, annotation.trans scalar,
        LCNF.ImpureType.uint8, scopedValue] using ih next (decl.fvarId :: vars) nextIds
  | @cases scope cases inScope table _ ih =>
    obtain ⟨annotation, _, typedBranches⟩ := arithAnnotations_cases typed
    have branches (alts : List (LCNF.Alt .impure))
        (verified : ∀ alt ∈ alts, Fir.LeanIR.ImpureHygiene.codeScoped { vars } alt.getCode = true) :
        Fir.LeanIR.ImpureHygiene.altsScoped { vars } alts = true := by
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

private theorem declarationHygiene (valid : ArithDecl program decl) (typed : CanonicalArithDecl program decl) :
    Fir.LeanIR.ImpureHygiene.declHygienic decl = true := by
  have signature : decl.params.all (fun param =>
      Fir.LeanIR.ImpureHygiene.exprScoped (paramIds decl.params) param.type) = true := by
    apply Array.all_eq_true'.mpr
    intro param member
    simp [typed.1 param (Array.mem_toList_iff.mpr member), LCNF.ImpureType.tobject]
  have distinct := bindersUniqueOfNames valid.2.1
  cases value : decl.value with
  | extern data =>
    obtain ⟨op, _, type⟩ := externalType typed value
    cases op <;>
      simpa [Fir.LeanIR.ImpureHygiene.declHygienic, declBinders, value, signature,
        type, NatOperation.resultType, LCNF.ImpureType.tobject, LCNF.ImpureType.uint8] using distinct
  | code body =>
    have bodyValid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
      by simpa only [value] using valid.2.2
    have annotations : decl.type = LCNF.ImpureType.tobject ∧
        checkArithAnnotations program [] body = true := by simpa only [value] using typed.2
    have bodyScoped := codeScope bodyValid annotations.2 (paramIds decl.params) rfl
    simpa [Fir.LeanIR.ImpureHygiene.declHygienic, declBinders, value, signature,
      annotations.1, LCNF.ImpureType.tobject, bodyScoped] using distinct

theorem arithCacheEmpty (source : ArithProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply foldPreserves
  intro decl member
  have valid := (source.declarations decl member).2.2
  cases value : decl.value with
  | extern _ => rfl
  | code code => exact codeCache (by simpa only [value] using valid) #[]

private theorem noErasedSink (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) (fuel : Nat) (visited : List (Name × Name))
    (decl : LCNF.Decl .impure) (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) (paramMember : param ∈ decl.params.toList) :
    parameterAcceptsErasedForwardingAux program fuel visited decl param = false := by
  induction fuel generalizing visited decl param with
  | zero =>
    rw [parameterAcceptsErasedForwardingAux, (canonical decl member).1 param paramMember]
    simp [erasedParameterSinkType_tobject, erasedParameterCarrierType, erasedOnlyParameterAux]
  | succ fuel ih =>
    have noPath : erasedOnlyParameterAux program (fuel + 1) visited decl param = false := by
      cases value : decl.value with
      | extern data => simp [erasedOnlyParameterAux, value]
      | code body =>
        have valid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
          by simpa only [value] using (source.declarations decl member).2.2
        have absent := noForwarding valid fuel ((decl.name, param.fvarId.name) :: visited)
          param.fvarId (fun target found p pFound => ih _ target found p pFound)
        simp [erasedOnlyParameterAux, value, absent]
    rw [parameterAcceptsErasedForwardingAux, (canonical decl member).1 param paramMember]
    simp [erasedParameterSinkType_tobject, noPath]

private theorem parameterRetained (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) : erasedOnlyParameter program decl param = false := by
  cases value : decl.value with
  | extern data => simp [erasedOnlyParameter, value]
  | code body =>
    have valid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
      by simpa only [value] using (source.declarations decl member).2.2
    simp [erasedOnlyParameter, value, fvarForwardedToErasedParameter,
      noForwarding valid _ [] param.fvarId (noErasedSink source canonical _ [])]

private theorem objectResultKind (typed : decl.type = LCNF.ImpureType.tobject) :
    ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ kind.isObjectLike = true := by
  have compatible := FirBlueprint.Targets.tobjectResultCompatible decl
    (by rw [typed, abiKind?_tobject])
  cases selected : effectiveDeclarationResultKind? decl with
  | none => simp [selected, resultKindCompatible] at compatible
  | some kind =>
    refine ⟨kind, rfl, ?_⟩
    cases kind <;> first | rfl | simp [selected, resultKindCompatible, AbiKind.leanCompatible,
      AbiKind.refines, AbiKind.isObjectLike] at compatible

private theorem parameterABI (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) (member : decl ∈ program.decls.toList) :
    ParameterABI program decl :=
  fun param occurs => ⟨(canonical decl member).1 param occurs,
    parameterRetained source canonical member param⟩

private def StableLocals (locals : LocalKinds) (scope : Scope) (scalars : List Name) : Prop :=
  (∀ id : FVarId, id.name ∈ scope.vars → id.name ∈ scalars →
    findLocalKind? locals id = some .uint8) ∧
  (∀ id : FVarId, id.name ∈ scope.vars → id.name ∉ scalars →
    ∃ kind, ObjectLocal locals (id, kind)) ∧
  (∀ id : FVarId, id.name ∈ scope.vars → id.name ∉ scalars → id.name ∉ scope.internalResults →
    findLocalKind? locals id = some .tobject)

private theorem objectArgRows {locals : LocalKinds} {args : Array (LCNF.Arg .impure)}
    {scalars : List Name} (operands : ScopedArgs scope args)
    (objects : args.all (objectArg scalars) = true) (covers : StableLocals locals scope scalars) :
    ∃ rows : LocalKinds, args.toList = rows.map (fun row => .fvar row.1) ∧
      ∀ row ∈ rows, ObjectLocal locals row := by
  have go (args : List (LCNF.Arg .impure))
      (valid : ∀ arg ∈ args, ScopedArg scope arg ∧ objectArg scalars arg = true) :
      ∃ rows : LocalKinds, args = rows.map (fun row => .fvar row.1) ∧
        ∀ row ∈ rows, ObjectLocal locals row := by
    induction args with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons arg rest ih =>
      obtain ⟨rows, eq, checked⟩ := ih (fun arg member => valid arg (List.mem_cons_of_mem _ member))
      have bound := valid arg (by simp)
      cases arg with
      | fvar id =>
        obtain ⟨kind, object⟩ := covers.2.1 id bound.1 (of_decide_eq_true bound.2)
        refine ⟨(id, kind) :: rows, by simp [eq], ?_⟩
        intro row member
        rcases List.mem_cons.mp member with rfl | member
        · exact object
        · exact checked row member
      | erased => exact False.elim bound.1
      | type _ impossible => nomatch impossible
  exact go _ fun arg mem => ⟨operands arg mem,
    Array.all_eq_true'.mp objects arg (Array.mem_toList_iff.mp mem)⟩

private theorem extendLocals {scope : Scope} {locals : LocalKinds} {binder : LCNF.LetDecl .impure}
    {scalars : List Name} {kind : AbiKind} (valid : StableLocals locals scope scalars)
    (scalar : binder.type = LCNF.ImpureType.uint8 → kind = .uint8)
    (object : binder.type ≠ LCNF.ImpureType.uint8 → kind.isObjectLike = true)
    (stable : binder.type ≠ LCNF.ImpureType.uint8 →
      binder.fvarId.name ∉ (scope.bind program binder).internalResults → kind = .tobject) :
    StableLocals (insertLocal locals binder.fvarId kind) (scope.bind program binder)
      (bindScalars scalars binder) := by
  have preserves : ∀ name ∈ scope.internalResults, name ∈ (scope.bind program binder).internalResults := by
    intro name occurs
    have keep (new : Bool) : name ∈ (if new then binder.fvarId.name :: scope.internalResults
        else scope.internalResults) := by split <;> simp [occurs]
    exact keep _
  have bound (id : FVarId) (different : binder.fvarId.name ≠ id.name) :
      id.name ∈ bindScalars scalars binder ↔ id.name ∈ scalars := by
    unfold bindScalars
    split <;> simp [Ne.symm different]
  have atBinder : ∀ id : FVarId, binder.fvarId.name = id.name →
      (id.name ∈ bindScalars scalars binder ↔ binder.type = LCNF.ImpureType.uint8) := by
    intro id same
    unfold bindScalars
    split <;> simp [*]
  have old (id : FVarId) (occurs : id.name ∈ (scope.bind program binder).vars)
      (different : binder.fvarId.name ≠ id.name) : id.name ∈ scope.vars :=
    (List.mem_cons.mp occurs).resolve_left (Ne.symm different)
  refine ⟨?_, ?_, ?_⟩
  · intro id mem isScalar
    by_cases same : binder.fvarId.name = id.name
    · simp [findLocalKind?_insertLocal, same, scalar ((atBinder id same).mp isScalar)]
    · simpa [findLocalKind?_insertLocal, same] using
        valid.1 id (old id mem same) ((bound id same).mp isScalar)
  · intro id mem isObject
    by_cases same : binder.fvarId.name = id.name
    · exact ⟨kind, by simp [ObjectLocal, findLocalKind?_insertLocal, same,
        object (fun h => isObject ((atBinder id same).mpr h))]⟩
    · obtain ⟨k, found, isObj⟩ := valid.2.1 id (old id mem same) (fun h => isObject ((bound id same).mpr h))
      exact ⟨k, by simpa [findLocalKind?_insertLocal, same] using found, isObj⟩
  · intro id mem isObject notRefined
    rw [findLocalKind?_insertLocal]
    split
    · rename_i same
      simp [stable (fun h => isObject ((atBinder id same).mpr h)) (by simpa [same] using notRefined)]
    · rename_i different
      exact valid.2.2 id (old id mem different) (fun h => isObject ((bound id different).mpr h))
        (fun h => notRefined (preserves _ h))

private theorem objectType_ne_uint8 : LCNF.ImpureType.tobject ≠ LCNF.ImpureType.uint8 := by
  intro equal
  change Expr.const `tobj [] = Expr.const ``UInt8 [] at equal
  injection equal with names
  exact (by decide : (`tobj : Name) ≠ ``UInt8) names

private theorem callResult (canonical : CanonicalArithProgram program)
    {name : Name} {args : Array (LCNF.Arg .impure)} {target : LCNF.Decl .impure}
    (found : program.findDecl? name = some target) (nameEq : target.name = name)
    {binder : LCNF.LetDecl .impure} (value : binder.value = .fap name args)
    (typed : binder.type = letResultType program binder.value) :
    ∃ declared result, abiValueKind? binder.type = some declared ∧
      effectiveDeclarationResultKind? target = some result ∧ result.refines declared = true ∧
      (binder.type = LCNF.ImpureType.uint8 → result = .uint8) ∧
      (binder.type ≠ LCNF.ImpureType.uint8 → result.isObjectLike = true) ∧
      (binder.type ≠ LCNF.ImpureType.uint8 →
        binder.fvarId.name ∉ (scope.bind program binder).internalResults → result = .tobject) := by
  have targetTyped := canonical target (targetMember found)
  cases body : target.value with
  | code code =>
    have annotations := targetTyped.2
    rw [body] at annotations
    have type := annotations.1
    have binderType : binder.type = LCNF.ImpureType.tobject := by
      simpa [letResultType, letOperation?, value, found, isCodeDecl, body] using typed
    obtain ⟨result, selected, object⟩ := objectResultKind type
    exact ⟨.tobject, result, by rw [binderType]; rfl, selected, (objectKindFacts object).2.1,
      fun h => (objectType_ne_uint8 (binderType.symm.trans h)).elim, fun _ => object,
      fun _ stable => False.elim (stable (by simp [Scope.bind, value, found, body]))⟩
  | extern data =>
    obtain ⟨op, opFound, type⟩ := externalType targetTyped body
    have binderType : binder.type = op.resultType := by
      rw [nameEq] at opFound
      simpa [letResultType, letOperation?, value, found, isCodeDecl, body, opFound] using typed
    refine ⟨op.resultKind, op.resultKind, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [binderType]
      cases op <;> rfl
    · cases op <;> simp [effectiveDeclarationResultKind?, type, body, NatOperation.resultType,
        abiKind?_tobject, abiKind?_uint8, Bind.bind, Option.bind, pure, Pure.pure, NatOperation.resultKind]
    · cases op <;> rfl
    · cases op <;> simp [binderType, NatOperation.resultType, NatOperation.resultKind, objectType_ne_uint8]
    · cases op <;> simp [binderType, NatOperation.resultType, NatOperation.resultKind, AbiKind.isObjectLike, objectType_ne_uint8]
    · cases op <;> simp [binderType, NatOperation.resultType, NatOperation.resultKind, objectType_ne_uint8]

private theorem supportedValue (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) {locals : LocalKinds} {binder : LCNF.LetDecl .impure}
    {scalars : List Name} (valid : CoreLet program scope binder.value)
    (typed : binder.type = letResultType program binder.value)
    (operands : objectOperands scalars binder.value = true)
    (localKinds : StableLocals locals scope scalars) :
    ∃ kind, supportedLetDeclKind? program locals binder = some kind ∧
      (binder.type = LCNF.ImpureType.uint8 → kind = .uint8) ∧
      (binder.type ≠ LCNF.ImpureType.uint8 → kind.isObjectLike = true) ∧
      (binder.type ≠ LCNF.ImpureType.uint8 →
        binder.fvarId.name ∉ (scope.bind program binder).internalResults → kind = .tobject) := by
  have abi (object : letResultType program binder.value = LCNF.ImpureType.tobject) :
      abiValueKind? binder.type = some .tobject := by rw [typed, object]; rfl
  have nonscalar (object : letResultType program binder.value = LCNF.ImpureType.tobject)
      (equal : binder.type = LCNF.ImpureType.uint8) : False := by exact objectType_ne_uint8 ((typed.trans object).symm.trans equal)
  cases value : binder.value with
  | lit literal =>
    rw [value] at valid
    cases valid with
    | literal n =>
      have object : letResultType program binder.value = LCNF.ImpureType.tobject := by rw [value]; rfl
      exact ⟨.tobject, by simp [supportedLetDeclKind?, abi object, value,
        AbiKind.acceptsLiteralInvariant], fun h => (nonscalar object h).elim, fun _ => rfl, fun _ _ => rfl⟩
  | ctor info args =>
    rw [value] at valid
    cases valid with
    | ctor layout fields =>
      have object : letResultType program binder.value = LCNF.ImpureType.tobject := by rw [value]; rfl
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows fields (by simpa [value, objectOperands] using operands) localKinds
      have kinds : args.mapM (supportedArgKind? locals) = some (rows.map Prod.snd).toArray := by
        simp [Array.mapM_eq_mapM_toList, argLayout, supportedArgRows rows reads]
      have allFields : ((rows.map Prod.snd).toArray).all AbiKind.isObjectField = true := by
        simp only [← Array.all_toList, List.all_map, List.all_eq_true]
        exact fun row occurs => (objectKindFacts (reads row occurs).2).1
      exact ⟨.tobject, by simp only [supportedLetDeclKind?, abi object, value, kinds, ctorTagFits layout,
        layout.2.1, allFields, ctorRefines, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        Bind.bind, Option.bind], fun h => (nonscalar object h).elim, fun _ => rfl, fun _ _ => rfl⟩
  | oproj index id =>
    rw [value] at valid
    cases valid with
    | proj _ occurs stable =>
      have object : letResultType program binder.value = LCNF.ImpureType.tobject := by rw [value]; rfl
      have notScalar : id.name ∉ scalars := by simpa [value, objectOperands] using operands
      exact ⟨.tobject, by simp [supportedLetDeclKind?, abi object, value,
        localKinds.2.2 id occurs notScalar stable, AbiKind.isObjectField],
        fun h => (nonscalar object h).elim, fun _ => rfl, fun _ _ => rfl⟩
  | fap name args =>
    rw [value] at valid
    cases valid with
    | call called actualArgs =>
      obtain ⟨target, found, _, arity⟩ := callTarget called
      have targetName : target.name = name := by
        have h := Array.find?_some found
        exact beq_iff_eq.mp h
      obtain ⟨declared, result, abi, selected, refines, scalar, object, stable⟩ :=
        callResult (scope := scope) canonical found targetName value typed
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows actualArgs
        (by simpa [value, objectOperands] using operands) localKinds
      have arguments := supportedNamedArgs (parameterABI source canonical (targetMember found))
        argLayout reads arity
      have supported : supportedNamedCall program locals declared name args = true := by
        cases body : target.value <;>
          simp [supportedNamedCall, found, body, selected, arguments, refines]
      exact ⟨result, by simp [supportedLetDeclKind?, abi, value, supported, found, selected], scalar, object, stable⟩
  | _ => rw [value] at valid; cases valid

private theorem supportedBody (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) (valid : CoreCode program scope code)
    {scalars : List Name} (typed : checkArithAnnotations program scalars code = true) {expected : AbiKind}
    (result : expected.isObjectLike = true) {locals : LocalKinds} (rows : StableLocals locals scope scalars)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    supportedCodeWithJoins program [] locals (some expected) facts sharing code = true := by
  induction valid generalizing locals facts sharing scalars with
  | ret occurs =>
    have notScalar := of_decide_eq_true (by simpa only [checkArithAnnotations] using typed)
    obtain ⟨_, found, object⟩ := rows.2.1 _ occurs notScalar
    simp [supportedCodeWithJoins, found, coreObjectCompatible object result]
  | @letBind scope binder tail value _ ih =>
    obtain ⟨annotation, operands, next⟩ := arithAnnotations_let typed
    obtain ⟨kind, found, scalar, object, stable⟩ := supportedValue source canonical value annotation operands rows
    have nextSupported := ih next (extendLocals rows scalar object stable) facts
      (eraseSupportedSharingFact sharing binder.fvarId)
    cases valueEq : binder.value <;>
      first | simpa only [supportedCodeWithJoins, found, valueEq] using nextSupported
            | (rw [valueEq] at value; cases value)
  | @cases scope cases occurs table _ ih =>
    obtain ⟨annotation, tagBounds, next⟩ := arithAnnotations_cases typed
    have arms (mode : CaseDiscriminatorMode) (alts : List (LCNF.Alt .impure))
        (shape : CoreCaseTable alts)
        (tags : ∀ info body, .ctorAlt info body ∈ alts → caseConstructorTagFits mode info = true)
        (accepted : ∀ alt ∈ alts, ∀ facts,
          supportedCodeWithJoins program [] locals (some expected) facts sharing alt.getCode = true) :
        supportedAltsWithJoins program [] locals (some expected) facts sharing mode
          cases.discr alts = true := by
      induction alts with
      | nil => simp [supportedAltsWithJoins]
      | cons alt rest tail =>
        have head := accepted alt (by simp)
        have others := fun other occurs => accepted other (List.mem_cons_of_mem _ occurs)
        cases alt with
        | ctorAlt info body =>
          rw [CoreCaseTable] at shape
          have tag := tags info body (by simp)
          simp [supportedAltsWithJoins, tag, LCNF.Alt.getCode] at head ⊢
          exact ⟨head _, tail shape.2 (fun info body member => tags info body (by simp [member])) others⟩
        | default body =>
          rw [CoreCaseTable] at shape
          subst rest
          simpa [supportedAltsWithJoins, LCNF.Alt.getCode] using
            head (eraseSupportedCaseFact facts cases.discr)
        | alt _ _ _ impossible => nomatch impossible
    have accepted := fun alt member branchFacts => ih alt member (next alt member) rows branchFacts sharing
    by_cases scalar : cases.discr.name ∈ scalars
    · have found := rows.1 _ occurs scalar
      have allArms := arms .scalarUInt8 _ table (fun info body mem => by
        have bound := Array.all_eq_true'.mp (tagBounds scalar) (.ctorAlt info body)
          (Array.mem_toList_iff.mp mem)
        exact bound) accepted
      simp [supportedCodeWithJoins, annotation, abiTypeKnown, abiValueKind?, abiKind?_tobject,
        resultKindCompatible, coreObjectCompatible (rfl : AbiKind.tobject.isObjectLike = true) result,
        normalizedCaseTable table, found, supportedCaseDiscriminatorMode?, allArms]
    · obtain ⟨kind, found, object⟩ := rows.2.1 _ occurs scalar
      have mode : supportedCaseDiscriminatorMode? kind = some .objectTag := by
        cases kind <;> first | rfl | cases object
      have tags (alts : List (LCNF.Alt .impure)) (table : CoreCaseTable alts) :
          ∀ info body, .ctorAlt info body ∈ alts → caseConstructorTagFits .objectTag info = true := by
        induction alts with
        | nil => simp
        | cons alt rest ih =>
          intro info body mem
          cases alt with
          | ctorAlt tag code =>
            rw [CoreCaseTable] at table
            rcases List.mem_cons.mp mem with equal | tail
            · cases equal
              exact decide_eq_true table.1
            · exact ih table.2 _ _ tail
          | default code =>
            rw [CoreCaseTable] at table
            subst rest
            simp at mem
          | alt _ _ _ impossible => nomatch impossible
      have allArms := arms .objectTag _ table (tags _ table) accepted
      simp [supportedCodeWithJoins, annotation, abiTypeKnown, abiValueKind?, abiKind?_tobject,
        resultKindCompatible, coreObjectCompatible (rfl : AbiKind.tobject.isObjectLike = true) result,
        normalizedCaseTable table, found, mode, allArms]

private theorem uniqueParams (unique : ((declBinders decl).map (·.name)).Nodup) :
    ((paramIds decl.params).map (·.name)).Nodup := by
  cases value : decl.value with
  | extern _ => simpa [declBinders, value] using unique
  | code body =>
    simp only [declBinders, value, List.map_append, List.nodup_append] at unique
    exact unique.1

private theorem uniqueParamIds (unique : ((declBinders decl).map (·.name)).Nodup) :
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
  simp [go _ (uniqueParams unique) id member]

private theorem supportedDeclaration (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) (member : decl ∈ program.decls.toList) :
    supportedDecl program decl = true := by
  have valid := source.declarations decl member
  have typed := canonical decl member
  let params := paramIds decl.params
  have inserted : applyLocalKindInsertions [] (objectRows params) = objectRows params.reverse := by
    exact insertObjectRows [] params (by simpa [params] using uniqueParams valid.2.1)
  have rows := (parameterRows (parameterABI source canonical member)).1
  change addSupportedDeclarationParams? program decl [] = some (applyLocalKindInsertions [] (objectRows params)) at rows
  rw [inserted] at rows
  have head : abiTypeKnown decl.type = true := by
    cases body : decl.value with
    | code _ =>
      have annotations := typed.2
      rw [body] at annotations
      rw [annotations.1]; rfl
    | extern _ =>
      obtain ⟨op, _, t⟩ := externalType typed body
      rw [t]
      cases op <;> rfl
  have existsLocal : StableLocals (objectRows params.reverse) { vars := params.map (·.name) } [] := by
    have lookup (id : FVarId) (mem : id.name ∈ params.map (·.name)) :
        findLocalKind? (objectRows params.reverse) id = some .tobject :=
      findObjectRow (by simpa [List.map_reverse] using mem)
    exact ⟨by simp, fun id member _ => ⟨.tobject, lookup id member, rfl⟩, fun id member _ _ => lookup id member⟩
  simp only [supportedDecl, declarationHygiene valid typed, uniqueParamIds valid.2.1,
    head, rows, Bool.true_and]
  cases value : decl.value with
  | extern _ => rfl
  | code body =>
    have bodyValid : CoreCode program { vars := params.map (·.name) } body :=
      by simpa only [value] using valid.2.2
    have annotated : decl.type = LCNF.ImpureType.tobject ∧
        checkArithAnnotations program [] body = true := by simpa only [value] using typed.2
    obtain ⟨kind, selected, object⟩ := objectResultKind annotated.1
    simp only [supportedCode, selected]
    exact supportedBody source canonical bodyValid annotated.2 object existsLocal [] []

theorem arithWasmSupported (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) : WasmSupported program := by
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

theorem arithValidateSupported (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) : validateSupported program = .ok () := by
  apply arrayForM_ok
  intro decl member
  have supported := supportedDeclaration source canonical (Array.mem_toList_iff.mpr member)
  have valid := (source.declarations decl (Array.mem_toList_iff.mpr member)).2.2
  cases value : decl.value with
  | extern _ => simp [validateSupportedDecl, value, supported, pure, Except.pure]
  | code body =>
    have reuse := (codeStaticSafety (by simpa only [value] using valid)).2 []
    simp [validateSupportedDecl, value, supported, reuse, pure, Except.pure]


def ArithCallResult (program : ImpureProgram) (target : CallTarget) (result : AbiKind) : Prop :=
  match target with
  | .runtime op => op.signature.results = #[result]
  | .declaration name => ∃ target, program.findDecl? name = some target ∧
      effectiveDeclarationResultKind? target = some result

/-- The arithmetic fragment adds a scalar case test and allows a decision
import to store its value in a UInt8 local. -/
inductive ArithBody (program : ImpureProgram) (locals : LocalKinds)
    (available : RuntimeOp → Prop) : List Instruction → Prop where
  | ret {row : FVarId × AbiKind} (read : ObjectLocal locals row) :
      ArithBody program locals available [.localGet row.1, .ret]
  | letCall {inputs : LocalKinds} {target : CallTarget} {result : FVarId × AbiKind}
      {tail : List Instruction} (reads : ∀ row ∈ inputs, ObjectLocal locals row)
      (call : CoreValueCall program target inputs.length)
      (linked : CallAvailable available target)
      (store : findLocalKind? locals result.1 = some result.2)
      (signature : ArithCallResult program target result.2)
      (next : ArithBody program locals available tail) :
      ArithBody program locals available (readInstructions inputs ++ [.call target, .localSet result.1] ++ tail)
  | objectBranch {row : FVarId × AbiKind} (read : ObjectLocal locals row)
      (tag : UInt64) (linked : available .getTag) {yes no : List Instruction}
      (onTag : ArithBody program locals available yes) (otherwise : ArithBody program locals available no) :
      ArithBody program locals available [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag,
        .i64Eq, .ifElse yes no]
  | scalarBranch {id : FVarId} (read : findLocalKind? locals id = some .uint8)
      (tag : UInt32) (fits : tag.toNat < UInt8.size) {yes no : List Instruction}
      (onTag : ArithBody program locals available yes) (otherwise : ArithBody program locals available no) :
      ArithBody program locals available
        [.localGet id, .i32Const .uint8 tag, .i32Eq, .ifElse yes no]
  | unreachable : ArithBody program locals available [.unreachable]

private theorem namedLetLane {binder : LCNF.LetDecl .impure} {name : Name}
    {args : Array (LCNF.Arg .impure)} {kind : AbiKind}
    (value : binder.value = .fap name args)
    (lane : abiValueKind? binder.type = some kind) :
    letValueKind binder = .ok kind := by
  rw [letValueKind, value]
  unfold abiValueKind? at lane
  cases abi : abiKind? binder.type with
  | error _ => simp [abi] at lane
  | ok actual =>
    cases actual with
    | none => simp [abi] at lane
    | some actual =>
      simp [abi] at lane
      subst actual
      simp [checkedAbiKind, abiKind, abi, Bind.bind, Except.bind, pure, Except.pure]

/-- Every hygienic variant binds the exact result lane selected for the let. -/
private theorem effectiveKind (canonical : CanonicalArithProgram program)
    {binder : LCNF.LetDecl .impure} (valid : CoreLet program scope binder.value)
    (typed : binder.type = letResultType program binder.value) :
    ∃ raw kind, letValueKind binder = .ok raw ∧ effectiveLetValueKind program binder = .ok kind ∧
      (binder.type = LCNF.ImpureType.uint8 → kind = .uint8) ∧
      (binder.type ≠ LCNF.ImpureType.uint8 → kind.isObjectLike = true) ∧
      (binder.type ≠ LCNF.ImpureType.uint8 →
        binder.fvarId.name ∉ (scope.bind program binder).internalResults → kind = .tobject) := by
  generalize equation : binder.value = value at valid
  cases valid with
  | @call callName args called _ =>
    obtain ⟨target, found, _, _⟩ := callTarget called
    have h : (target.name == callName) = true := Array.find?_some (p := fun (d : LCNF.Decl .impure) => d.name == callName) found
    have name := beq_iff_eq.mp h
    obtain ⟨raw, kind, abi, selected, refines, scalar, object, stable⟩ :=
      callResult (scope := scope) canonical found name equation typed
    have lane := namedLetLane equation abi
    have compatible : kind.leanCompatible raw = true := by
      simp [AbiKind.leanCompatible, refines]
    exact ⟨raw, kind, lane, by simp [effectiveLetValueKind, lane, equation, found, selected,
      compatible, Bind.bind, Except.bind, pure, Except.pure], scalar, object, stable⟩
  | literal | ctor | proj =>
      have type : binder.type = LCNF.ImpureType.tobject := by rw [typed, equation]; rfl
      have lane : letValueKind binder = .ok .tobject := by rw [letValueKind, equation, type]; rfl
      exact ⟨.tobject, .tobject, lane, by simp [effectiveLetValueKind, lane, equation,
        Bind.bind, Except.bind, pure, Except.pure],
        fun h => (objectType_ne_uint8 (type.symm.trans h)).elim, fun _ => rfl, fun _ _ => rfl⟩

private theorem collectedRows (canonical : CanonicalArithProgram program)
    {scalars : List Name} (valid : CoreCode program scope code)
    (typed : checkArithAnnotations program scalars code = true) :
    ∃ raw updates, collectLocalKindInsertions code = .ok raw ∧
      collectEffectiveLocalKindUpdates program code = .ok updates ∧
      raw.map Prod.fst = codeBinders code ∧ updates.map Prod.fst = codeBinders code ∧
      ∀ row ∈ updates, FirTalos.abiKind row.2 = .i32 := by
  induction valid generalizing scalars with
  | ret => exact ⟨[], [], by simp [collectLocalKindInsertions], by simp [collectEffectiveLocalKindUpdates], by simp [codeBinders], by simp [codeBinders], by simp⟩
  | @letBind scope binder tail value _ ih =>
    obtain ⟨ann, _, next⟩ := arithAnnotations_let typed
    obtain ⟨raw, updates, rawEq, updatesEq, rawNames, names, lanes⟩ := ih next
    obtain ⟨rawKind, kind, lane, effective, scalar, object, _⟩ := effectiveKind canonical value ann
    refine ⟨(binder.fvarId, rawKind) :: raw, (binder.fvarId, kind) :: updates,
      by simp [collectLocalKindInsertions, lane, rawEq, Bind.bind, Except.bind, pure, Except.pure],
      by simp [collectEffectiveLocalKindUpdates, effective, updatesEq, Bind.bind, Except.bind, pure, Except.pure],
      by simp [codeBinders, rawNames], by simp [codeBinders, names], ?_⟩
    intro row mem
    rcases List.mem_cons.mp mem with rfl | tailMem
    · by_cases isScalar : binder.type = LCNF.ImpureType.uint8
      · change FirTalos.abiKind kind = .i32
        rw [scalar isScalar]
        rfl
      · exact (objectKindFacts (object isScalar)).2.2
    · exact lanes row tailMem
  | @cases scope cases _ _ _ ih =>
    have arms (alts : List (LCNF.Alt .impure))
        (rows : ∀ alt ∈ alts, ∃ raw updates, collectLocalKindInsertions alt.getCode = .ok raw ∧
          collectEffectiveLocalKindUpdates program alt.getCode = .ok updates ∧
          raw.map Prod.fst = codeBinders alt.getCode ∧ updates.map Prod.fst = codeBinders alt.getCode ∧
          ∀ row ∈ updates, FirTalos.abiKind row.2 = .i32) :
        ∃ raw updates, collectLocalKindInsertionsAlts alts = .ok raw ∧
          collectEffectiveLocalKindUpdatesAlts program alts = .ok updates ∧
          raw.map Prod.fst = altsBinders alts ∧ updates.map Prod.fst = altsBinders alts ∧
          ∀ row ∈ updates, FirTalos.abiKind row.2 = .i32 := by
      induction alts with
      | nil => exact ⟨[], [], by simp [collectLocalKindInsertionsAlts], by simp [collectEffectiveLocalKindUpdatesAlts], by simp [altsBinders], by simp [altsBinders], by simp⟩
      | cons alt rest ih =>
        obtain ⟨raw, updates, rawEq, updatesEq, rawNames, names, lanes⟩ := rows alt (by simp)
        obtain ⟨restRaw, restUpdates, restRawEq, restUpdatesEq, restRawNames, restNames, restLanes⟩ :=
          ih (fun other mem => rows other (List.mem_cons_of_mem _ mem))
        refine ⟨raw ++ restRaw, updates ++ restUpdates,
          by simp [collectLocalKindInsertionsAlts, rawEq, restRawEq, Bind.bind, Except.bind, pure, Except.pure],
          by simp [collectEffectiveLocalKindUpdatesAlts, updatesEq, restUpdatesEq, Bind.bind, Except.bind, pure, Except.pure],
          by simp [altsBinders, rawNames, restRawNames], by simp [altsBinders, names, restNames], ?_⟩
        intro row member
        exact (List.mem_append.mp member).elim (lanes row) (restLanes row)
    obtain ⟨_, _, annotations⟩ := arithAnnotations_cases typed
    simpa only [collectLocalKindInsertions, collectEffectiveLocalKindUpdates, codeBinders] using
      arms cases.alts.toList (fun alt mem => ih alt mem (annotations alt mem))

/-- The compiler reads exactly the named source operands and invokes the
corresponding literal, constructor, projection, or declaration. -/
inductive ValueCallShape : LCNF.LetValue .impure → LocalKinds → CallTarget → Prop where
  | literal (n : Nat) : ValueCallShape (.lit (.nat n)) [] (.runtime (.literal (.nat n) .tobject))
  | ctor (args : Array (LCNF.Arg .impure)) (rows : LocalKinds)
      (operands : args.toList = rows.map (fun row => .fvar row.1))
      (layout : ObjectConstructor info args.size) :
      ValueCallShape (.ctor info args) rows (.runtime (.allocCtor info (rows.map Prod.snd).toArray .tobject))
  | proj (index : Nat) (id : FVarId) :
      ValueCallShape (.oproj index id) [(id, .tobject)] (.runtime (.objectProj index .tobject))
  | call (args : Array (LCNF.Arg .impure)) (rows : LocalKinds)
      (operands : args.toList = rows.map (fun row => .fvar row.1)) :
      ValueCallShape (.fap name args) rows (.declaration name)

private theorem compiledValue (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) {locals : LocalKinds}
    {binder : LCNF.LetDecl .impure} {scalars : List Name} {result : AbiKind}
    (valid : CoreLet program scope binder.value)
    (typed : binder.type = letResultType program binder.value)
    (operands : objectOperands scalars binder.value = true)
    (covers : StableLocals locals scope scalars)
    (effective : effectiveLetValueKind program binder = .ok result) :
    ∃ (inputs : LocalKinds) (target : CallTarget),
      (∀ row ∈ inputs, ObjectLocal locals row) ∧ CoreValueCall program target inputs.length ∧
      ArithCallResult program target result ∧ ValueCallShape binder.value inputs target ∧
      compileLetValue { program, localKinds := locals } binder =
        .ok (readInstructions inputs ++ [.call target]) := by
  have obj {v : LCNF.LetValue .impure} (value : binder.value = v)
      (type : letResultType program v = LCNF.ImpureType.tobject) :
      binder.type = LCNF.ImpureType.tobject := typed.trans (value ▸ type)
  cases value : binder.value with
  | lit literal =>
    rw [value] at valid
    cases valid with
    | literal n =>
      have type := obj value rfl
      have selected : effectiveLetValueKind program binder = .ok .tobject := by
        simp [effectiveLetValueKind, letValueKind, value, type, Bind.bind, Except.bind, pure, Except.pure,
          show checkedAbiKind LCNF.ImpureType.tobject = .ok .tobject from rfl]
      cases selected.symm.trans effective
      exact ⟨[], _, by simp, .runtime (.literal n) rfl rfl, rfl, .literal n, compileCoreLiteral _ type value⟩
  | ctor info args =>
    rw [value] at valid
    cases valid with
    | ctor layout fields =>
      have type := obj value rfl
      have selected : effectiveLetValueKind program binder = .ok .tobject := by
        simp [effectiveLetValueKind, letValueKind, value, type, Bind.bind, Except.bind, pure, Except.pure,
          show checkedAbiKind LCNF.ImpureType.tobject = .ok .tobject from rfl]
      cases selected.symm.trans effective
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows fields (by simpa [value, objectOperands] using operands) covers
      have sizes : args.size = rows.length := by simpa using congrArg List.length argLayout
      have fieldSize : ((rows.map Prod.snd).toArray).size = rows.length := by simp
      have objectFields : ((rows.map Prod.snd).toArray).all AbiKind.isObjectLike = true := by
        simp only [← Array.all_toList, List.all_map, List.all_eq_true]
        exact fun row member => (reads row member).2
      have runtime : CoreRuntimeOp (.allocCtor info (rows.map Prod.snd).toArray .tobject) :=
        .ctor (by simpa only [fieldSize, ← sizes] using layout) objectFields
      have call := CoreValueCall.runtime (program := program) runtime
        (by simpa only [RuntimeOp.signature] using fieldSize) rfl
      exact ⟨rows, _, reads, call, rfl, .ctor args rows argLayout layout, compileCoreCtor type value layout (compileArgsFromRows argLayout reads)⟩
  | oproj index id =>
    rw [value] at valid
    cases valid with
    | proj _ occurs stable =>
      have type := obj value rfl
      have selected : effectiveLetValueKind program binder = .ok .tobject := by
        simp [effectiveLetValueKind, letValueKind, value, type, Bind.bind, Except.bind, pure, Except.pure,
          show checkedAbiKind LCNF.ImpureType.tobject = .ok .tobject from rfl]
      cases selected.symm.trans effective
      have read := covers.2.2 id occurs (by simpa [value, objectOperands] using operands) stable
      exact ⟨[(id, .tobject)], _, by simpa [ObjectLocal, AbiKind.isObjectLike] using read, .runtime (.proj index) rfl rfl, rfl, .proj index id,
        compileCoreProj type value read⟩
  | fap name args =>
    rw [value] at valid
    cases valid with
    | call called actualArgs =>
      obtain ⟨target, found, nonempty, arity⟩ := callTarget called
      have h : (target.name == name) = true := Array.find?_some (p := fun (d : LCNF.Decl .impure) => d.name == name) found
      have nameEq := beq_iff_eq.mp h
      obtain ⟨raw, kind, abi, selected, refines, _⟩ := callResult (scope := scope) canonical found nameEq value typed
      have lane := namedLetLane value abi
      have compatible : kind.leanCompatible raw = true := by simp [AbiKind.leanCompatible, refines]
      have chosen : effectiveLetValueKind program binder = .ok kind := by
        simp [effectiveLetValueKind, lane, value, found, selected, compatible,
          Bind.bind, Except.bind, pure, Except.pure]
      cases chosen.symm.trans effective
      obtain ⟨rows, argLayout, reads⟩ :=
        objectArgRows actualArgs (by simpa [value, objectOperands] using operands) covers
      have sizes : args.size = rows.length := by simpa using congrArg List.length argLayout
      have arguments := compileNamedArgs (context := { program, localKinds := locals }) (parameterABI source canonical (targetMember found)) argLayout reads arity
      have notEmpty : args.isEmpty = false := by
        have notNil : args ≠ #[] := by intro nil; simp [nil] at nonempty
        simpa using notNil
      exact ⟨rows, _, reads, .named (sizes ▸ called), ⟨target, found, selected⟩, .call args rows argLayout,
        by simp [compileLetValue, lane, value, found, notEmpty, arguments, Bind.bind, Except.bind, pure, Except.pure]⟩
  | _ => rw [value] at valid; cases valid

private theorem compileCaseArm {context : Context} {id : FVarId} {info : LCNF.CtorInfo}
    {arm : LCNF.Code .impure} {rest : List (LCNF.Alt .impure)} {fallback yes no : List Instruction}
    {mode : CaseDiscriminatorMode} (modeEq : caseDiscriminatorMode context id = mode)
    (tag : caseConstructorTagFits mode info = true)
    (selected : compileCode context arm = .ok yes)
    (other : compileCaseChain context id rest fallback = .ok no) :
    compileCaseChain context id (.ctorAlt info arm :: rest) fallback =
      .ok (caseTagTest mode id info ++ [caseTagEq mode, .ifElse yes no]) := by
  unfold compileCaseChain compileCaseChainWith at other ⊢
  rw [modeEq] at other ⊢
  simp [compileCaseChainWithM, tag, selected, other, Bind.bind, Except.bind, pure, Except.pure]

private theorem compileCaseTable {context : Context} {id : FVarId}
    {mode : CaseDiscriminatorMode} (modeEq : caseDiscriminatorMode context id = mode)
    (discr : match mode with
      | .objectTag => ∃ kind, ObjectLocal context.localKinds (id, kind)
      | .scalarUInt8 => findLocalKind? context.localKinds id = some .uint8)
    {alts : List (LCNF.Alt .impure)} (table : CoreCaseTable alts)
    (tags : ∀ info body, .ctorAlt info body ∈ alts → caseConstructorTagFits mode info = true)
    (compiled : ∀ alt ∈ alts, ∃ body, compileCode context alt.getCode = .ok body ∧
      ArithBody context.program context.localKinds (fun _ => True) body) :
    ∃ fallback body, compileCaseFallback context alts = .ok fallback ∧
      compileCaseChain context id alts fallback = .ok body ∧
      ArithBody context.program context.localKinds (fun _ => True) body := by
  induction alts with
  | nil =>
    exact ⟨[.unreachable], [.unreachable], rfl,
      by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure],
      .unreachable⟩
  | cons alt rest ih =>
    have compiledArm := compiled alt (by simp)
    cases alt with
    | ctorAlt info arm =>
      rw [CoreCaseTable] at table
      obtain ⟨yes, compiledYes, yesBody⟩ := compiledArm
      obtain ⟨fallback, no, compiledFallback, compiledNo, noBody⟩ :=
        ih table.2 (fun info body member => tags info body (List.mem_cons_of_mem _ member))
          (fun other mem => compiled other (List.mem_cons_of_mem _ mem))
      have fits := tags info arm (by simp)
      refine ⟨fallback, _, ?_, compileCaseArm modeEq fits compiledYes compiledNo, ?_⟩
      · simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using compiledFallback
      · cases mode with
        | objectTag =>
          obtain ⟨kind, read⟩ := discr
          exact .objectBranch read _ trivial yesBody noBody
        | scalarUInt8 =>
          have indexFits : info.cidx < UInt8.size := of_decide_eq_true fits
          have tagFits : (UInt32.ofNat info.cidx).toNat < UInt8.size :=
            Nat.lt_of_le_of_lt UInt32.toNat_ofNat_le indexFits
          exact .scalarBranch discr _ tagFits yesBody noBody
    | default arm =>
      rw [CoreCaseTable] at table
      subst rest
      obtain ⟨body, compiledArm, valid⟩ := compiledArm
      exact ⟨body, body,
        by simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode] using compiledArm,
        by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure], valid⟩
    | alt _ _ _ impossible => nomatch impossible

private theorem updatesOfArm {alts : List (LCNF.Alt .impure)} {updates : LocalKinds}
    (collected : collectEffectiveLocalKindUpdatesAlts program alts = .ok updates)
    {alt : LCNF.Alt .impure} (member : alt ∈ alts) :
    ∃ armRows, collectEffectiveLocalKindUpdates program alt.getCode = .ok armRows ∧
      ∀ row ∈ armRows, row ∈ updates := by
  induction alts generalizing updates with
  | nil => simp at member
  | cons head rest ih =>
    cases headEq : collectEffectiveLocalKindUpdates program head.getCode with
    | error err => simp [collectEffectiveLocalKindUpdatesAlts, headEq, Bind.bind, Except.bind] at collected
    | ok headRows =>
      cases tailEq : collectEffectiveLocalKindUpdatesAlts program rest with
      | error err => simp [collectEffectiveLocalKindUpdatesAlts, headEq, tailEq,
          Bind.bind, Except.bind] at collected
      | ok tailRows =>
        have same : headRows ++ tailRows = updates := by
          simpa [collectEffectiveLocalKindUpdatesAlts, headEq, tailEq, Bind.bind, Except.bind,
            pure, Except.pure] using collected
        subst updates
        rcases List.mem_cons.mp member with rfl | inTail
        · exact ⟨headRows, headEq, fun row mem => List.mem_append_left _ mem⟩
        · obtain ⟨rows, eq, sub⟩ := ih tailEq inTail
          exact ⟨rows, eq, fun row mem => List.mem_append_right _ (sub row mem)⟩

private theorem compileArithCode (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program)
    {locals updates : LocalKinds} {scalars : List Name}
    (valid : CoreCode program scope code) (typed : checkArithAnnotations program scalars code = true)
    (rows : StableLocals locals scope scalars)
    (collected : collectEffectiveLocalKindUpdates program code = .ok updates)
    (locate : ∀ row ∈ updates, findLocalKind? locals row.1 = some row.2) :
    ∃ body, compileCode { program, localKinds := locals } code = .ok body ∧
      ArithBody program locals (fun _ => True) body := by
  induction valid generalizing updates scalars with
  | ret inScope =>
    have notScalar := of_decide_eq_true (by simpa only [checkArithAnnotations] using typed)
    obtain ⟨kind, read⟩ := rows.2.1 _ inScope notScalar
    exact ⟨_, compileCoreReturn read.1, .ret read⟩
  | @letBind scope binder tail value validNext ih =>
    obtain ⟨type, operands, nextType⟩ := arithAnnotations_let typed
    obtain ⟨_, kind, _, effective, scalar, object, stable⟩ := effectiveKind canonical value type
    obtain ⟨_, tailRows, _, tailCollected, _⟩ := collectedRows canonical validNext nextType
    have same : (binder.fvarId, kind) :: tailRows = updates := by
      simpa [collectEffectiveLocalKindUpdates, effective, tailCollected, Bind.bind,
        Except.bind, pure, Except.pure] using collected
    subst updates
    have store := locate (binder.fvarId, kind) (by simp)
    have extended := extendLocals rows scalar object stable
    have lookupUnchanged (id : FVarId) :
        findLocalKind? (insertLocal locals binder.fvarId kind) id = findLocalKind? locals id := by
      rw [findLocalKind?_insertLocal]
      split
      · rename_i same
        have equal : binder.fvarId = id := congrArg FVarId.mk same
        simpa [← equal] using store.symm
      · rfl
    have inherited : StableLocals locals (scope.bind program binder) (bindScalars scalars binder) := by
      simpa only [StableLocals, ObjectLocal, lookupUnchanged] using extended
    obtain ⟨reads, target, readsObject, call, signature, _, head⟩ :=
      compiledValue source canonical value type operands rows effective
    obtain ⟨body, compiled, valid⟩ := ih nextType inherited tailCollected
      (fun row mem => locate row (List.mem_cons_of_mem _ mem))
    refine ⟨_, ?_, .letCall readsObject call (by cases target <;> trivial) store signature valid⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using compileCode_let head compiled
  | @cases scope cases inScope table _ ih =>
    obtain ⟨_, scalarTags, nextType⟩ := arithAnnotations_cases typed
    have branches (alt : LCNF.Alt .impure) (mem : alt ∈ cases.alts.toList) :
        ∃ body, compileCode { program, localKinds := locals } alt.getCode = .ok body ∧
          ArithBody program locals (fun _ => True) body := by
      obtain ⟨armRows, armCollected, sub⟩ := updatesOfArm
        (by simpa only [collectEffectiveLocalKindUpdates] using collected) mem
      exact ih alt mem (nextType alt mem) rows armCollected (fun row mem => locate row (sub row mem))
    have tags (alts : List (LCNF.Alt .impure)) (table : CoreCaseTable alts) :
        ∀ info body, .ctorAlt info body ∈ alts → caseConstructorTagFits .objectTag info = true := by
      induction alts with
      | nil => simp
      | cons alt rest ih =>
        intro info body mem
        cases alt with
        | ctorAlt tag code =>
          rw [CoreCaseTable] at table
          rcases List.mem_cons.mp mem with equal | tail
          · cases equal
            exact decide_eq_true table.1
          · exact ih table.2 _ _ tail
        | default code =>
          rw [CoreCaseTable] at table
          subst rest
          simp at mem
        | alt _ _ _ impossible => nomatch impossible
    by_cases scalar : cases.discr.name ∈ scalars
    · have found := rows.1 _ inScope scalar
      have mode : caseDiscriminatorMode { program, localKinds := locals } cases.discr = .scalarUInt8 := by
        simp [caseDiscriminatorMode, found]
      have fits (info : LCNF.CtorInfo) (body : LCNF.Code .impure)
          (mem : LCNF.Alt.ctorAlt info body ∈ cases.alts.toList) :
          caseConstructorTagFits .scalarUInt8 info = true :=
        by
          have bound := Array.all_eq_true'.mp (scalarTags scalar) _ (Array.mem_toList_iff.mp mem)
          change decide (info.cidx < UInt8.size) = true at bound
          exact decide_eq_true (of_decide_eq_true bound)
      obtain ⟨_, body, fallback, chain, valid⟩ := compileCaseTable mode found table fits branches
      exact ⟨body, compileCode_cases fallback chain, valid⟩
    · obtain ⟨kind, read⟩ := rows.2.1 _ inScope scalar
      obtain ⟨_, body, fallback, chain, valid⟩ :=
        compileCaseTable (compilerCaseMode read) ⟨kind, read⟩ table (tags _ table) branches
      exact ⟨body, compileCode_cases fallback chain, valid⟩


private theorem lookupMember (locals : LocalKinds) (id : FVarId) (kind : AbiKind)
    (found : findLocalKind? locals id = some kind) : (id, kind) ∈ locals := by
  induction locals with
  | nil => simp [findLocalKind?] at found
  | cons row rest ih =>
    obtain ⟨prior, lane⟩ := row
    by_cases same : prior.name = id.name
    · have eq : prior = id := by cases prior; cases id; cases same; rfl
      have kindEq : lane = kind := by simpa [findLocalKind?, same] using found
      simp [eq, kindEq]
    · exact List.mem_cons_of_mem _ (ih (by simpa [findLocalKind?, same] using found))

private theorem lookupOfMember (locals : LocalKinds) (id : FVarId) (kind : AbiKind)
    (unique : (locals.map (·.fst.name)).Nodup) (member : (id, kind) ∈ locals) :
    findLocalKind? locals id = some kind := by
  induction locals with
  | nil => simp at member
  | cons row rest ih =>
    rcases List.mem_cons.mp member with rfl | inRest
    · simp [findLocalKind?]
    · have uniq := List.nodup_cons.mp unique
      have different : row.1.name ≠ id.name := fun same =>
        uniq.1 (List.mem_map.mpr ⟨(id, kind), inRest, same.symm⟩)
      simp [findLocalKind?, different, ih uniq.2 inRest]

private theorem applyInsertions_no_shadowing (locals insertions : LocalKinds)
    (unique : ((locals ++ insertions).map (·.fst.name)).Nodup) :
    applyLocalKindInsertions locals insertions = insertions.reverse ++ locals := by
  induction insertions generalizing locals with
  | nil => simp [applyLocalKindInsertions]
  | cons row rest ih =>
    obtain ⟨id, kind⟩ := row
    have uniq : ((id, kind).1.name :: (locals ++ rest).map (·.fst.name)).Nodup := by
      have same := List.perm_middle (a := (id, kind)) (l₁ := locals) (l₂ := rest)
      simpa using (same.map (·.fst.name)).nodup_iff.mp unique
    have filtered : (locals.filter fun row => row.1.name != id.name) = locals := by
      apply List.filter_eq_self.mpr
      intro row mem
      apply bne_iff_ne.mpr
      intro eq
      exact (List.nodup_cons.mp uniq).1
        (List.mem_map.mpr ⟨row, List.mem_append_left _ mem, eq⟩)
    have remaining : ((((id, kind) :: locals) ++ rest).map (·.fst.name)).Nodup := by
      simpa using uniq
    simpa [applyLocalKindInsertions, insertLocal, filtered, List.append_assoc] using
      ih ((id, kind) :: locals) remaining

/-- Scope and local-lane evidence for the actual compiler frame. The
collected updates identify the lane of each let destination in this body. -/
structure ArithPrepared (program : ImpureProgram) (locals : LocalKinds)
    (scope : Scope) (scalars : List Name) (code : LCNF.Code .impure) : Prop where
  valid : CoreCode program scope code
  typed : checkArithAnnotations program scalars code = true
  stable : StableLocals locals scope scalars
  updates : ∃ updates, collectEffectiveLocalKindUpdates program code = .ok updates ∧
    ∀ row ∈ updates, findLocalKind? locals row.1 = some row.2

structure ArithFunction (program : ImpureProgram) (decl : LCNF.Decl .impure) (fn : Function) : Prop where
  name : fn.name = decl.name
  params : fn.params = (objectRows (paramIds decl.params)).toArray
  locals : (fn.locals.toList.map (·.fst.name)) =
    match decl.value with
    | .code body => (codeBinders body).map (·.name)
    | .extern _ => []
  distinctLocals : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup
  lanes : ∀ row ∈ (fn.params ++ fn.locals).toList, FirTalos.abiKind row.2 = .i32
  result : ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ fn.results = #[kind] ∧
    kind.isObjectLike = true
  prepared : match decl.value with
    | .code code => ArithPrepared program (fn.params ++ fn.locals).toList
        { vars := (paramIds decl.params).map (·.name) } [] code
    | .extern _ => True
  instructions : ArithBody program (fn.params ++ fn.locals).toList (fun _ => True) fn.body

private theorem lowerArithDeclaration (source : ArithProgram program entryName)
    (canonical : CanonicalArithProgram program) (member : decl ∈ program.decls.toList)
    {body : LCNF.Code .impure} (value : decl.value = .code body) :
    ∃ fn, lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn) ∧ ArithFunction program decl fn := by
  have valid := source.declarations decl member
  have typed := (canonical decl member).2
  rw [value] at typed
  let params := paramIds decl.params
  let binders := codeBinders body
  have unique : ((params ++ binders).map (·.name)).Nodup := by
    simpa only [declBinders, value] using valid.2.1
  have uniqueBody : Fir.LeanIR.ImpureHygiene.BinderNamesUnique binders := by
    have names : (binders.map (·.name)).Nodup := by
      rw [List.map_append, List.nodup_append] at unique
      exact unique.2.1
    simpa [Fir.LeanIR.ImpureHygiene.BinderNamesUnique, List.nodup_iff_pairwise_ne, List.pairwise_map] using names
  have paramsInserted := (parameterRows (parameterABI source canonical member)).2
  have paramRows : addDeclarationParams program decl = .ok (objectRows params.reverse) :=
    paramsInserted.trans (congrArg Except.ok (insertObjectRows [] params (uniqueParams valid.2.1)))
  have bodyValid : CoreCode program { vars := params.map (·.name) } body := by
    simpa only [value] using valid.2.2
  obtain ⟨raw, updates, rawEq, updatesEq, rawBinders, updateBinders, lanes⟩ := collectedRows canonical bodyValid typed.2
  let rawLocals := applyLocalKindInsertions [] raw
  have rawLocalEq : collectLocals [] body = .ok rawLocals := by
    simp [collectLocals, rawEq, rawLocals, Bind.bind, Except.bind, pure, Except.pure]
  let refined := applyEffectiveLocalKindUpdates rawLocals updates
  have refinedEq : refineNamedCallLocalKinds program rawLocals body = .ok refined := by
    simp [refineNamedCallLocalKinds, updatesEq, refined, Bind.bind, Except.bind, pure, Except.pure]
  let locals := objectRows params ++ refined.reverse
  have rawMap : raw.map (·.fst.name) = binders.map (·.name) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map FVarId.name) rawBinders
  have rawUnique : (raw.map (·.fst.name)).Nodup := by
    rw [rawMap]
    simpa [Fir.LeanIR.ImpureHygiene.BinderNamesUnique, List.nodup_iff_pairwise_ne, List.pairwise_map] using uniqueBody
  have rawNames : rawLocals.map (·.fst.name) = binders.reverse.map (·.name) := by
    have reversedRows := applyInsertions_no_shadowing [] raw (by simpa using rawUnique)
    simp [rawLocals, reversedRows, List.map_reverse, rawMap]
  have bodyNames : refined.reverse.map (·.fst.name) = binders.map (·.name) := by
    rw [List.map_reverse, applyEffectiveLocalKindUpdates_names, rawNames]
    simp
  have names : locals.map (·.fst.name) = (params ++ binders).map (·.name) := by
    simp [locals, List.map_append, bodyNames, objectRows, List.map_map, Function.comp_def]
  have localUnique : (locals.map (·.fst.name)).Nodup := names ▸ unique
  have paramLookup (id : FVarId) (mem : id.name ∈ params.map (·.name)) :
      findLocalKind? locals id = some .tobject := by
    have inParams := lookupMember _ _ _ (findObjectRow mem)
    exact lookupOfMember locals id .tobject localUnique (List.mem_append_left _ inParams)
  have stable : StableLocals locals { vars := params.map (·.name) } [] :=
    ⟨by simp, fun id mem _ => ⟨.tobject, paramLookup id mem, rfl⟩, fun id mem _ _ => paramLookup id mem⟩
  have updateLookup (row : FVarId × AbiKind) (mem : row ∈ updates) :
      findLocalKind? locals row.1 = some row.2 := by
    have onRefined := findLocalKind?_of_collected_effective_mem program body [] raw updates
      rawEq updatesEq uniqueBody row.1 row.2 (by simpa using mem)
    have inRefined := lookupMember refined row.1 row.2 onRefined
    obtain ⟨id, kind⟩ := row
    exact lookupOfMember locals id kind localUnique
      (List.mem_append_right _ (List.mem_reverse.mpr inRefined))
  have localLanes : ∀ row ∈ locals, FirTalos.abiKind row.2 = .i32 := by
    intro row mem
    rcases List.mem_append.mp mem with param | binder
    · obtain ⟨id, _, rfl⟩ := List.mem_map.mp param
      rfl
    · have belongs : row.1.name ∈ binders.map (·.name) := by
        rw [← bodyNames]
        exact List.mem_map.mpr ⟨row, binder, rfl⟩
      obtain ⟨id, idMem, idName⟩ := List.mem_map.mp belongs
      have idMem : id ∈ updates.map Prod.fst := updateBinders.symm ▸ idMem
      obtain ⟨update, updateMem, updateId⟩ := List.mem_map.mp idMem
      have equal : update.1 = row.1 := congrArg FVarId.mk ((congrArg FVarId.name updateId).trans idName)
      have found := lookupOfMember locals row.1 row.2 localUnique (by simpa using mem)
      have selected := updateLookup update updateMem
      rw [equal, found] at selected
      rw [Option.some.inj selected]
      exact lanes update updateMem
  obtain ⟨instructions, compiled, arithBody⟩ :=
    compileArithCode source canonical bodyValid typed.2 stable updatesEq updateLookup
  obtain ⟨result, selected, objectResult⟩ := objectResultKind typed.1
  let fn : Function := {
    name := decl.name
    params := (objectRows params).toArray
    locals := refined.reverse.toArray
    results := #[result]
    body := instructions }
  have fnLocals : (fn.params ++ fn.locals).toList = locals := by simp [fn, locals]
  refine ⟨fn, ?_, ⟨rfl, rfl, ?_, fnLocals ▸ localUnique, fnLocals ▸ localLanes, ⟨result, selected, rfl, objectResult⟩, ?_, ?_⟩⟩
  · have reversed : (objectRows params.reverse).reverse = objectRows params := by
      simp [objectRows, List.map_reverse]
    simp only [lowerDeclWithClosureCandidates, value, paramRows, rawLocalEq, refinedEq,
      reversed, selected, Bind.bind, Except.bind, pure, Except.pure]
    have emitted : compileCode { program, localKinds := objectRows params ++ refined.reverse } body =
        .ok instructions := compiled
    rw [emitted]
  · simpa only [fn, value, List.toList_toArray] using bodyNames
  · rw [value, fnLocals]
    exact ⟨bodyValid, typed.2, stable, updates, updatesEq, updateLookup⟩
  · simpa only [fnLocals] using arithBody

/-- Exact source metadata and signature for a selected natural import. -/
def arithImport (op : NatOperation) : Fir.Wasm.Import :=
  { key := .external op.name, moduleName := "lean.extern", itemName := op.name.toString
    signature := ⟨#[.tobject, .tobject], #[op.resultKind]⟩
    externalTypes? := some ⟨#[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject], op.resultType⟩ }

private theorem externalImportArith (valid : ArithDecl program decl) (typed : CanonicalArithDecl program decl)
    {data : Lean.ExternAttrData} (value : decl.value = .extern data) :
    externalImport decl = .ok (arithImport ((NatOperation.ofName decl.name).getD .add)) := by
  have shape : (NatOperation.ofName decl.name).isSome = true ∧ decl.params.size = 2 := by
    simpa only [value] using valid.2.2
  obtain ⟨op, opFound, type⟩ := externalType typed value
  have name := NatOperation.name_of_ofName opFound
  have types : decl.params.map (·.type) = #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject] := by
    apply Array.ext
    · simp [shape.2]
    · intro i hi hj
      simp only [Array.getElem_map]
      have inParams : i < decl.params.size := by simpa using hi
      have origin : decl.params[i].type = LCNF.ImpureType.tobject :=
        typed.1 _ (Array.mem_toList_iff.mpr (Array.getElem_mem (by simpa using hi)))
      rw [origin]
      have bound : i < 2 := hj
      interval_cases i <;> rfl
  rw [opFound]
  change externalImport decl = .ok (arithImport op)
  cases op <;> simp [externalImport, ← name, type, types, arithImport, ExternalTypes.signature,
    resultKinds, abiKind?_tobject, abiKind?_uint8, Bind.bind, Except.bind, pure, Except.pure,
    NatOperation.resultType, NatOperation.resultKind]

def arithExternalImports (program : ImpureProgram) : Array Fir.Wasm.Import :=
  (program.decls.filter (fun decl => !isCodeDecl decl)).map
    (fun decl => arithImport ((NatOperation.ofName decl.name).getD .add))

/-- Module layout selected by production lowering, with no lazy-cache globals. -/
def arithSymbolicModule (program : ImpureProgram) (functions : Array Function) : Fir.Wasm.Module :=
  let ops := collectRuntimeOps functions
  { imports := ops.mapIdx runtimeImport ++ arithExternalImports program
    functions
    exports := functions.map (·.name)
    initializers := #[]
    runtimeOperations := ops }

private theorem arithBodyMono {locals : LocalKinds} {instructions : List Instruction} {haveOp haveMore : RuntimeOp → Prop}
    (valid : ArithBody program locals haveOp instructions) (sub : ∀ op, haveOp op → haveMore op) :
    ArithBody program locals haveMore instructions := by
  induction valid with
  | ret read => exact .ret read
  | letCall reads call linked store signature _ ih =>
    refine .letCall reads call ?_ store signature ih
    cases call with
    | runtime _ _ _ => exact sub _ linked
    | named _ => trivial
  | objectBranch read tag linked _ _ yes no => exact .objectBranch read tag (sub _ linked) yes no
  | scalarBranch read tag fits _ _ yes no => exact .scalarBranch read tag fits yes no
  | unreachable => exact .unreachable

private theorem collectArithBody {locals : LocalKinds} {instructions : List Instruction}
    (valid : ArithBody program locals (fun _ => True) instructions)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : RuntimeIndexGood state) :
    let next := instructions.foldl collectInstruction state
    RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧ ArithBody program locals (· ∈ next.1) instructions := by
  induction valid generalizing state with
  | ret read =>
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .ret read⟩
  | unreachable =>
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .unreachable⟩
  | @letCall inputs target result tail reads call _ store signature _ ih =>
    simp only [List.foldl_append, collectReads, List.foldl_cons, List.foldl_nil]
    let next := collectInstruction state (.call target)
    have added : RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧
        CallAvailable (· ∈ next.1) target := by
      cases call with
      | runtime valid _ _ => exact collectRuntimeStep state ok valid
      | named _ => exact ⟨by simpa [next, collectInstruction] using ok,
          fun op member => by simpa [next, collectInstruction] using member, trivial⟩
    obtain ⟨good, grows, verified⟩ := ih next added.1
    have linked : CallAvailable (· ∈ (tail.foldl collectInstruction next).1) target := by
      cases target with
      | runtime op => exact grows op added.2.2
      | declaration name => trivial
    have noOp : collectInstruction next (.localSet result.1) = next := by simp [collectInstruction]
    rw [noOp]
    exact ⟨good, fun op member => grows op (added.2.1 op member), .letCall reads call linked store signature verified⟩
  | @objectBranch row read tag _ yes no _ _ ihYes ihNo =>
    let next := collectInstruction state (.call (.runtime .getTag))
    obtain ⟨tagValid, retains, tagPresent⟩ := collectRuntimeStep state ok .tag
    obtain ⟨yesOk, keepsTag, yesBody⟩ := ihYes next tagValid
    obtain ⟨noOk, keepsYes, noBody⟩ := ihNo (yes.foldl collectInstruction next) yesOk
    have out : RuntimeIndexGood (no.foldl collectInstruction (yes.foldl collectInstruction next)) ∧
        (∀ op ∈ state.1, op ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1) ∧
        ArithBody program locals (· ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1)
          [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag, .i64Eq, .ifElse yes no] :=
      ⟨noOk, fun op mem => keepsYes op (keepsTag op (retains op mem)),
        .objectBranch read tag (keepsYes _ (keepsTag _ tagPresent)) (arithBodyMono yesBody keepsYes) noBody⟩
    simpa only [next, List.foldl_cons, List.foldl_nil, collectInstruction] using out

  | @scalarBranch id read tag fits yes no _ _ ihYes ihNo =>
    obtain ⟨yesOk, keeps, yesBody⟩ := ihYes state ok
    obtain ⟨noOk, keepsYes, noBody⟩ := ihNo (yes.foldl collectInstruction state) yesOk
    simpa only [List.foldl_cons, List.foldl_nil, collectInstruction] using
      (show RuntimeIndexGood (no.foldl collectInstruction (yes.foldl collectInstruction state)) ∧
        (∀ op ∈ state.1, op ∈ (no.foldl collectInstruction (yes.foldl collectInstruction state)).1) ∧
        ArithBody program locals (· ∈ (no.foldl collectInstruction (yes.foldl collectInstruction state)).1)
          [.localGet id, .i32Const .uint8 tag, .i32Eq, .ifElse yes no] from
        ⟨noOk, fun op mem => keepsYes op (keeps op mem),
          .scalarBranch read tag fits (arithBodyMono yesBody keepsYes) noBody⟩)

private theorem collectArithFunctions {functions : Array Function}
    (valid : ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, ArithFunction program d fn) :
    (collectRuntimeOps functions).toList.Nodup ∧
      (∀ op ∈ collectRuntimeOps functions, CoreRuntimeOp op) ∧
      ∀ fn ∈ functions, ArithBody program (fn.params ++ fn.locals).toList (· ∈ collectRuntimeOps functions) fn.body := by
  have go (fns : List Function) (facts : ∀ fn ∈ fns,
      ArithBody program (fn.params ++ fn.locals).toList (fun _ => True) fn.body)
      (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : RuntimeIndexGood state) :
      let out := fns.foldl (fun s fn => fn.body.foldl collectInstruction s) state
      RuntimeIndexGood out ∧ (∀ op ∈ state.1, op ∈ out.1) ∧
        ∀ fn ∈ fns, ArithBody program (fn.params ++ fn.locals).toList (· ∈ out.1) fn.body := by
    induction fns generalizing state with
    | nil => exact ⟨ok, fun _ mem => mem, by simp⟩
    | cons fn rest ih =>
      obtain ⟨good, keeps, head⟩ := collectArithBody (facts fn (by simp)) state ok
      obtain ⟨restGood, restKeeps, tail⟩ := ih
        (fun f mem => facts f (List.mem_cons_of_mem _ mem)) _ good
      refine ⟨restGood, fun op mem => restKeeps op (keeps op mem), ?_⟩
      intro f member
      rcases List.mem_cons.mp member with rfl | mem
      · exact arithBodyMono head restKeeps
      · exact tail f mem
  have result := go functions.toList (fun fn mem =>
    ((valid fn (Array.mem_toList_iff.mp mem)).choose_spec.2).instructions)
    (#[], Std.HashSet.emptyWithCapacity functions.size) (by simp [RuntimeIndexGood])
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, Array.size_empty, Nat.zero_add]
  exact ⟨result.1.1, result.1.2.1, fun fn member => result.2.2 fn (Array.mem_toList_iff.mpr member)⟩

private theorem loweredExternals (source : ArithProgram program entryName) (canonical : CanonicalArithProgram program) :
    (program.decls.filterMapM fun decl => match decl.value with
      | .extern _ => do
        match externalImport decl with
        | .ok import_ => return some import_
        | .error error => throw (.abi error)
      | .code _ => pure none) = (.ok (arithExternalImports program) : Except CompileError _) := by
  let emit (decl : LCNF.Decl .impure) : Except CompileError (Option Fir.Wasm.Import) :=
    match decl.value with
    | .extern _ => do
      match externalImport decl with
      | .ok import_ => return some import_
      | .error error => throw (.abi error)
    | .code _ => pure none
  have go (decls : List (LCNF.Decl .impure)) (members : ∀ decl ∈ decls, decl ∈ program.decls.toList) :
      decls.filterMapM emit = .ok ((decls.filter (fun decl => !isCodeDecl decl)).map (fun decl => arithImport ((NatOperation.ofName decl.name).getD .add))) := by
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
        have imp := externalImportArith (source.declarations hd mem) (canonical hd mem) value
        have head : emit hd = .ok (some (arithImport ((NatOperation.ofName hd.name).getD .add))) := by simp [emit, value, imp, pure, Except.pure]
        simp [List.filterMapM_cons, head, next, isCodeDecl, value, Bind.bind, Except.bind, pure, Except.pure]
  change program.decls.filterMapM emit = _
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, go _ (fun _ h => h)]
  apply congrArg Except.ok
  apply Array.toList_inj.mp
  simp [arithExternalImports]

private theorem loweredFunctions (source : ArithProgram program entryName) (canonical : CanonicalArithProgram program) :
    ∃ functions,
      program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok functions ∧
      functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name) ∧
      ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ ArithFunction program d fn := by
  have go (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ (fns : List Function), ds.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok fns ∧
        fns.map (·.name) = (ds.filter isCodeDecl).map (·.name) ∧
        ∀ fn ∈ fns, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ ArithFunction program d fn := by
    induction ds with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons d rest ih =>
      obtain ⟨fns, lowered, names, facts⟩ := ih (fun item mem => members item (List.mem_cons_of_mem _ mem))
      cases value : d.value with
      | extern _ => exact ⟨fns, by simp [lowerDeclWithClosureCandidates, value, lowered,
          Bind.bind, Except.bind, pure, Except.pure], by simpa [isCodeDecl, value] using names, facts⟩
      | code _ =>
        have present := members d (by simp)
        obtain ⟨fn, compiled, profile⟩ := lowerArithDeclaration source canonical present value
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
structure ArithModule (program : ImpureProgram) (symbolic : Fir.Wasm.Module) : Prop where
  shape : symbolic = arithSymbolicModule program symbolic.functions
  names : symbolic.functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name)
  functions : ∀ fn ∈ symbolic.functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ ArithFunction program d fn
  operationsUnique : symbolic.runtimeOperations.toList.Nodup
  operations : ∀ op ∈ symbolic.runtimeOperations, CoreRuntimeOp op
  bodies : ∀ fn ∈ symbolic.functions,
    ArithBody program (fn.params ++ fn.locals).toList (· ∈ symbolic.runtimeOperations) fn.body

/-- Exact, cache-free symbolic lowering, including the compiler's declaration
and first-use runtime import order. -/
theorem arithFragmentLowering (source : ArithProgram program entryName) (canonical : CanonicalArithProgram program) :
    ∃ symbolic, lowerSupported program = .ok symbolic ∧ ArithModule program symbolic := by
  obtain ⟨fns, functions, names, facts⟩ := loweredFunctions source canonical
  obtain ⟨unique, operations, bodies⟩ := collectArithFunctions
    (fun f mem => let ⟨d, member, _, info⟩ := facts f mem; ⟨d, member, info⟩)
  let ops := collectRuntimeOps fns
  have wellFormed : ops.all RuntimeOp.abiWellFormed = true :=
    Array.all_eq_true'.mpr fun op member => (operations op member).wellFormed
  have noTargets : collectClosureDispatch ops = #[] := by
    unfold collectClosureDispatch
    rw [← Array.foldl_toList]
    exact foldPreserves _ _ _ fun op member => by
      simp [(operations op (Array.mem_toList_iff.mp member)).noClosureTarget]
  have noDescriptors : collectClosureDescriptors ops = #[] := by
    unfold collectClosureDescriptors
    rw [← Array.foldl_toList]
    exact foldPreserves _ _ _ fun op member => by
      simp [(operations op (Array.mem_toList_iff.mp member)).noClosureDescriptor]
  have imported := loweredExternals source canonical
  simp only [pure, Except.pure] at imported
  dsimp only [ops] at wellFormed noTargets noDescriptors
  refine ⟨arithSymbolicModule program fns, ?_, ⟨rfl, names, facts, unique, operations, bodies⟩⟩
  simp only [lowerSupported, arithValidateSupported source canonical, lower, lowerWithClosureTargetFilter,
    arithCacheEmpty source, functions, show (none : Option (Array Name)).map
      (fun names => program.decls.filter fun d => names.contains d.name) = none from rfl,
    wellFormed, noTargets, noDescriptors, arithSymbolicModule,
    ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern Array.filterMapM _ program.decls
    tactic =>
      apply Eq.trans ?_ imported
      congr 1

end FirBlueprint.Targets.ArithFragment
