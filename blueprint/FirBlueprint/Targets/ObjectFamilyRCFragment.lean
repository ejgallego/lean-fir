import FirBlueprint.Targets.ObjectFamilyCoreFragment

/-!
# Object-family reference counts

The structural checks admit ordinary checked increments and decrements.
The compiler and adapter proofs follow the same object-family calling convention
as the core fragment, extended with unary imports that return no values.
-/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds codeBinders altsBinders declBinders)
open FirTalos.Concrete FirTalos.Correctness
open FirTalos (AdaptedModule LabelContext findFVar? instructions callIndex? abiKind instruction
  findImportTarget? findFunctionTarget? functionTerminal adapt)
open FirBlueprint.Targets.CoreFragment (CoreReads CoreCasePath coreLocalSlot
  literalHostStep constructorHostStep objectProjectionHostStep)
open private filterMapM_member adaptRows chooseAlt_ctor from FirBlueprint.Targets.CoreFragmentUniversalLayout
open private CoreLocals CoreLocals.read CoreReads.evaluate CoreState CoreState.mk CoreFrame CoreFrame.mk
  CoreFrame.write CoreFrame.state CoreFrame.related CoreFrame.slots CoreFrame.empty
  CoreState.related CoreState.objects CoreState.installed CoreState.clear CoreState.budget
  physical ObjectWords ObjectWords.objects
  AllObjectFields.literal AllObjectFields.constructor AllObjectFields.addition AllObjectFields.projection
  wpDirectLet clearFailure_eq from FirBlueprint.Targets.CoreFragmentUniversal
open private bindParams_arity from FirBlueprint.Targets.CoreFragmentExecution
open private relatedWord resolvedContracts wpHostLet wpTagReturn from FirBlueprint.Targets.CoreFragmentPreservation
open private FirTalos.Concrete.lookup_eq_some_mem FirTalos.Concrete.bindParamPairsFold_eq
  FirTalos.Concrete.findFVar?_append_eq_some_of_getElem?
  from FirTalos.ConcreteReuseCapacityCacheCorrectness
open FirBlueprint.Contracts.CoreFragment
open FirBlueprint.Targets.CoreFragment (coreExternalImports coreSymbolicModule ObjectLocal
  readInstructions CallAvailable coreObjectCompatible coreWasmSupported
  compileCoreReturn compileCoreCaseArm PreservesWellFormedCoreExecution AllObjectFields CoreExecutionBudget)
open private caseBodySmaller from FirBlueprint.Contracts.CoreFragment
open private bindersUniqueOfNames from FirBlueprint.Targets.NatFragmentLowering
open private collectReads externalImportCore Covers targetMember callTarget objectArgRows compileArgsFromRows supportedArgRows
  ctorTagFits ctorRefines parameterRetained objectKindFacts arrayForM_ok altBindersSublist compilerCaseMode
  lookupObjectRow allObjectUpdates foldPreserves
  from FirBlueprint.Targets.CoreFragmentLowering
open private firstDuplicateIndexed? hashSetOfArray insertDeclarationCall
  validateModuleShapeWithIndex validateLazyCacheInitializers validateFunctionWithIndex
  checkBinaryPhysical representativeKind from Fir.Wasm.Validate
open private resolveImports from FirTalos.ConcreteResolver
open private noDuplicate foldRuntimeIndex foldLocalIndex importKeysNodup
  from FirBlueprint.Targets.NatFragmentAcceptance
open private runtimeKeyMember
  checkedImportPrefix forIn_ok foldNamedIndex indexDeclarationLookup declNameOfLookup
  ObjectSignature objectStackMatches popObjectStack symbolicStep symbolicReadPrefix
  objectSingleton indexedObjectLocal physicalSignature physicalSignatureAt indexOfFound
  numericNamedSlot objectPhysicalSignature physicalLocalSlot explicitTerminal
  adaptObjectReads numericReads applyObjectCall emptyResultTypes
  numericTape depthOfReads terminalMarker physicalModule
  from FirBlueprint.Targets.CoreFragmentAcceptance

open private checkCoreLet checkCoreLet_iff from FirBlueprint.Contracts.CoreFragment
open private annotationKind? annotationKind_sound checkLetAnnotation letAnnotation_kind
  annotation_isSome tobjectAnnotation_type paramKind parameterRows parameterRows_names
  insertDistinctRows validateCoreSupported coreLetValueKind
  compileFamilyLiteral compileFamilyCtor compileFamilyProj compileFamilyCall
  from FirBlueprint.Targets.ObjectFamilyCoreFragment

open private ParameterABI compileNamedArgs compiledValue CollectedRows lowerFamilyDeclaration
  FamilyBody FamilyBody.letCall FamilyBody.ret FamilyBody.effect FamilyRuntimeOp.inc FamilyRuntimeOp.dec
  FamilySource FamilySource.mk FamilyModule FamilyDeclarationLayout FamilyDeclarationLayout.profile
  FamilyDeclarationLayout.adapted FamilyDeclarationLayout.compiled FamilyDeclarationLayout.called
  FamilyDeclarationLayout.exported FamilyFunction.params FamilyFunction.locals FamilyFunction.objectLocals
  compileFamilyCases compileFamilyCaseTable objectFamilyLowering objectFamilyAdapted
  objectFamilyValidated objectFamilyResolved coreDeclarationLayout coreAdditionImport
  coreEntryFrame coreFunctionReturns from FirBlueprint.Targets.ObjectFamilyCoreFragment

namespace FirBlueprint.Targets.ObjectFamilyRCFragment

open NatFragment (additionImport)

variable {program : ImpureProgram} {entryName : Name} {scope : Scope}
variable {code : LCNF.Code .impure} {decl : LCNF.Decl .impure} {symbolic : Fir.Wasm.Module}

/-- Branch bodies inherit the discriminator's scope. Each alternative extends
that scope only with its own lets. Declaration-wide binder uniqueness is
checked at `CoreDecl`, which also covers distinct names across branches. -/
private inductive CoreCode (program : ImpureProgram) : Scope → LCNF.Code .impure → Prop where
  | ret {scope : Scope} {id : FVarId} (inScope : id.name ∈ scope.vars) :
      CoreCode program scope (.return id)
  | letBind {scope : Scope} {decl : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
      (value : CoreLet program scope decl.value)
      (next : CoreCode program (scope.bind program decl) tail) :
      CoreCode program scope (.let decl tail)
  | cases {scope : Scope} {cases : LCNF.Cases .impure}
      (inScope : cases.discr.name ∈ scope.vars) (table : CoreCaseTable cases.alts.toList)
      (branches : ∀ alt ∈ cases.alts.toList, CoreCode program scope alt.getCode) :
      CoreCode program scope (.cases cases)
  | inc {scope : Scope} {id : FVarId} {amount : Nat} {tail : LCNF.Code .impure}
      (inScope : id.name ∈ scope.vars) (next : CoreCode program scope tail) :
      CoreCode program scope (.inc id amount true false tail)
  | dec {scope : Scope} {id : FVarId} {amount : Nat} {fields : Option Nat}
      {tail : LCNF.Code .impure}
      (inScope : id.name ∈ scope.vars) (next : CoreCode program scope tail) :
      CoreCode program scope (.dec id amount true false fields tail)

private def checkCoreCode (program : ImpureProgram) (scope : Scope) : LCNF.Code .impure → Bool
  | .return id => decide (id.name ∈ scope.vars)
  | .let decl tail =>
      checkCoreLet program scope decl.value && checkCoreCode program (scope.bind program decl) tail
  | .cases cases =>
      decide (cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList) &&
        cases.alts.attach.all (fun alt => checkCoreCode program scope alt.val.getCode)
  | .inc id _ checked persistent tail | .dec id _ checked persistent _ tail =>
      checked && !persistent && decide (id.name ∈ scope.vars) && checkCoreCode program scope tail
  | _ => false
termination_by code => sizeOf code
decreasing_by
  all_goals first | exact caseBodySmaller _ _ alt.property | simp_wf

private theorem checkCoreCode_sound (program : ImpureProgram) (scope : Scope)
    (code : LCNF.Code .impure) (accepted : checkCoreCode program scope code = true) :
    CoreCode program scope code := by
  cases equation : code <;> rw [equation] at accepted
  case «return» id =>
    rw [checkCoreCode] at accepted
    exact .ret (of_decide_eq_true accepted)
  case «let» decl tail =>
    rw [checkCoreCode, Bool.and_eq_true] at accepted
    exact .letBind ((checkCoreLet_iff _ _ _).mp accepted.1)
      (checkCoreCode_sound program _ tail accepted.2)
  case cases cases =>
    rw [checkCoreCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true'] at accepted
    refine .cases accepted.1.1 accepted.1.2 fun alt member => ?_
    have member' : alt ∈ cases.alts := by simpa using member
    exact checkCoreCode_sound program scope alt.getCode
      (accepted.2 ⟨alt, member'⟩ (by simp))
  case inc id amount checked persistent tail _ =>
    cases checked <;> cases persistent <;>
      simp only [checkCoreCode, Bool.and_eq_true, Bool.not_false, Bool.not_true, Bool.false_and,
        Bool.true_and, Bool.and_false, Bool.false_eq_true, decide_eq_true_eq] at accepted
    exact .inc accepted.1 (checkCoreCode_sound program scope tail accepted.2)
  case dec id amount checked persistent fields tail _ =>
    cases checked <;> cases persistent <;>
      simp only [checkCoreCode, Bool.and_eq_true, Bool.not_false, Bool.not_true, Bool.false_and,
        Bool.true_and, Bool.and_false, Bool.false_eq_true, decide_eq_true_eq] at accepted
    exact .dec accepted.1 (checkCoreCode_sound program scope tail accepted.2)
  all_goals simp [checkCoreCode] at accepted
termination_by sizeOf code
decreasing_by
  all_goals
    first
    | rw [equation]; exact caseBodySmaller _ _ member'
    | subst code; simp_wf

private theorem checkCoreCode_iff (program : ImpureProgram) (scope : Scope)
    (code : LCNF.Code .impure) : checkCoreCode program scope code = true ↔ CoreCode program scope code := by
  refine ⟨checkCoreCode_sound program scope code, ?_⟩
  intro valid
  induction valid with
  | ret inScope => simp [checkCoreCode, inScope]
  | letBind value _ ih => simp [checkCoreCode, (checkCoreLet_iff _ _ _).mpr value, ih]
  | cases inScope table _ ih =>
    rw [checkCoreCode, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true']
    exact ⟨⟨inScope, table⟩, fun alt _ => ih alt.val (by simpa using alt.property)⟩
  | inc occurs _ ih => simp [checkCoreCode, occurs, ih]
  | dec occurs _ ih => simp [checkCoreCode, occurs, ih]

instance (program : ImpureProgram) (scope : Scope) (code : LCNF.Code .impure) :
    Decidable (CoreCode program scope code) :=
  decidable_of_iff _ (checkCoreCode_iff program scope code)

/-- The parameter list is nonempty for both code and extern declarations.
The only allowed external symbol is the binary `Nat.add`. -/
private def CoreDecl (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  0 < decl.params.size ∧ ((declBinders decl).map (·.name)).Nodup ∧
    match decl.value with
    | .code body => CoreCode program { vars := (paramIds decl.params).map (·.name) } body
    | .extern _ => decl.name = ``Nat.add ∧ decl.params.size = 2

instance (program : ImpureProgram) (decl : LCNF.Decl .impure) :
    Decidable (CoreDecl program decl) := by
  unfold CoreDecl
  split <;> infer_instance

/-- Talos exports use rendered names, so their strings must be distinct as
well as the underlying Lean declaration names. -/
private structure CoreProgram (program : ImpureProgram) (entryName : Name) : Prop where
  namesUnique : program.NamesUnique
  exportsUnique : ((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup
  entry : (program.findDecl? entryName).any isCodeDecl = true
  declarations : ∀ decl ∈ program.decls.toList, CoreDecl program decl

/-- A structural check on the stored declaration group and its lexically scoped code. -/
private def checkCoreProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  decide (program.decls.toList.Pairwise fun left right => left.name ≠ right.name) &&
    decide (((program.decls.toList.filter isCodeDecl).map (·.name.toString)).Nodup) &&
    (program.findDecl? entryName).any isCodeDecl &&
    program.decls.toList.all (fun decl => decide (CoreDecl program decl))

private theorem checkCoreProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkCoreProgram program entryName = true ↔ CoreProgram program entryName := by
  simp only [checkCoreProgram, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨unique, exports⟩, entry⟩, decls⟩
    exact ⟨unique, exports, entry, decls⟩
  · intro source
    exact ⟨⟨⟨source.namesUnique, source.exportsUnique⟩, source.entry⟩,
      source.declarations⟩


private def checkAnnotations : LCNF.Code .impure → Bool
  | .let decl tail => checkLetAnnotation decl && checkAnnotations tail
  | .cases cases => (annotationKind? cases.resultType).isSome &&
      cases.alts.attach.all (fun alt => checkAnnotations alt.val.getCode)
  | .inc _ _ _ _ tail | .dec _ _ _ _ _ tail => checkAnnotations tail
  | _ => true
termination_by code => sizeOf code
decreasing_by
  · simp_wf
  · exact caseBodySmaller _ _ alt.property
  · simp_wf
  · simp_wf

private theorem annotationsLet {binder : LCNF.LetDecl .impure} {tail : LCNF.Code .impure}
    (typed : checkAnnotations (.let binder tail) = true) :
    checkLetAnnotation binder = true ∧ checkAnnotations tail = true := by
  simpa only [checkAnnotations, Bool.and_eq_true] using typed

private theorem annotationsCases {cases : LCNF.Cases .impure}
    (typed : checkAnnotations (.cases cases) = true) :
    ∀ alt ∈ cases.alts.toList, checkAnnotations alt.getCode = true := by
  rw [checkAnnotations, Bool.and_eq_true, Array.all_eq_true'] at typed
  exact fun alt member => typed.2 ⟨alt, by simpa using member⟩ (by simp)

private def checkDeclaration (program : ImpureProgram) (decl : LCNF.Decl .impure) : Bool :=
  match decl.value with
  | .code code => (annotationKind? decl.type).isSome &&
      decl.params.all (fun p => (annotationKind? p.type).isSome &&
        !erasedOnlyParameter program decl p) && checkAnnotations code
  | .extern _ => annotationKind? decl.type == some .tobject &&
      decl.params.all (fun p => annotationKind? p.type == some .tobject)

/-- Object-family annotations on a structurally admissible program.
The production support check accounts for lexical operand kinds, including
the non-tagged projection operand and the effective result of a named call. -/
private def ObjectFamilyRCAnnotations (program : ImpureProgram) : Prop :=
  (∀ decl ∈ program.decls.toList, checkDeclaration program decl = true) ∧ WasmSupported program

private def checkObjectFamilyRCAnnotations (program : ImpureProgram) : Bool :=
  program.decls.all (checkDeclaration program) && supportedProgram program

private theorem checkObjectFamilyRCAnnotations_iff (program : ImpureProgram) :
    checkObjectFamilyRCAnnotations program = true ↔ ObjectFamilyRCAnnotations program := by
  simp only [checkObjectFamilyRCAnnotations, ObjectFamilyRCAnnotations, WasmSupported, Bool.and_eq_true,
    Array.all_eq_true', Array.mem_toList_iff]

instance (program : ImpureProgram) : Decidable (ObjectFamilyRCAnnotations program) :=
  decidable_of_iff _ (checkObjectFamilyRCAnnotations_iff program)

private theorem checkedCode (canonical : ObjectFamilyRCAnnotations program)
    (member : decl ∈ program.decls.toList) {body : LCNF.Code .impure}
    (value : decl.value = .code body) :
    checkAnnotations body = true := by
  have checked := canonical.1 decl member
  simp only [checkDeclaration, value, Bool.and_eq_true] at checked
  exact checked.2



/-- The structural fragment, object-family ABI annotations, and the production
support check on the original final LCNF declarations. -/
def ObjectFamilyRCProgram (program : ImpureProgram) (entryName : Name) : Prop :=
  CoreProgram program entryName ∧ ObjectFamilyRCAnnotations program

def checkObjectFamilyRCProgram (program : ImpureProgram) (entryName : Name) : Bool :=
  checkCoreProgram program entryName && checkObjectFamilyRCAnnotations program

theorem checkObjectFamilyRCProgram_iff (program : ImpureProgram) (entryName : Name) :
    checkObjectFamilyRCProgram program entryName = true ↔ ObjectFamilyRCProgram program entryName := by
  simp only [checkObjectFamilyRCProgram, Bool.and_eq_true, checkCoreProgram_iff,
    checkObjectFamilyRCAnnotations_iff, ObjectFamilyRCProgram]

instance (program : ImpureProgram) (entryName : Name) :
    Decidable (ObjectFamilyRCProgram program entryName) :=
  decidable_of_iff _ (checkObjectFamilyRCProgram_iff program entryName)

private theorem declAnnotations (canonical : ObjectFamilyRCAnnotations program)
    (member : decl ∈ program.decls.toList) :
    (∃ kind, annotationKind? decl.type = some kind) ∧
    ∀ param ∈ decl.params.toList, ∃ kind, annotationKind? param.type = some kind := by
  have h := canonical.1 decl member
  cases value : decl.value with
  | code code =>
    simp only [checkDeclaration, value, Bool.and_eq_true, Array.all_eq_true'] at h
    exact ⟨annotation_isSome h.1.1, fun p m => annotation_isSome (h.1.2 p (by simpa using m)).1⟩
  | extern ext =>
    simp only [checkDeclaration, value, Bool.and_eq_true, Array.all_eq_true', beq_iff_eq] at h
    exact ⟨⟨_, h.1⟩, fun p m => ⟨_, h.2 p (by simpa using m)⟩⟩

private theorem externAnnotations (canonical : ObjectFamilyRCAnnotations program)
    (member : decl ∈ program.decls.toList) {data : Lean.ExternAttrData}
    (value : decl.value = .extern data) : CanonicalCoreDecl decl := by
  have h := canonical.1 decl member
  simp only [checkDeclaration, value, Bool.and_eq_true, Array.all_eq_true', beq_iff_eq] at h
  exact ⟨tobjectAnnotation_type h.1, fun p m => tobjectAnnotation_type (h.2 p (by simpa using m)),
    by simp [value]⟩

private theorem coreResultKind (canonical : ObjectFamilyRCAnnotations program)
    (member : decl ∈ program.decls.toList) :
    ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ kind.isObjectLike = true := by
  obtain ⟨kind, annotated⟩ := (declAnnotations canonical member).1
  obtain ⟨abi, object⟩ := annotationKind_sound annotated
  by_cases wide : kind = .tobject
  · subst kind
    exact (by
      have compatible := FirBlueprint.Targets.tobjectResultCompatible decl abi
      cases selected : effectiveDeclarationResultKind? decl with
      | none => simp [selected, resultKindCompatible] at compatible
      | some kind =>
        refine ⟨kind, rfl, ?_⟩
        cases kind <;> first | rfl | simp [selected, resultKindCompatible, AbiKind.leanCompatible,
          AbiKind.refines, AbiKind.isObjectLike] at compatible)
  · refine ⟨kind, ?_, object⟩
    simp [effectiveDeclarationResultKind?, abi, wide,
      Bind.bind, Option.bind, pure, Pure.pure]
private theorem checkedParamRetained (canonical : ObjectFamilyRCAnnotations program)
    (member : decl ∈ program.decls.toList) {param : LCNF.Param .impure}
    (occurs : param ∈ decl.params.toList) : erasedOnlyParameter program decl param = false := by
  cases value : decl.value with
  | extern _ => simp [erasedOnlyParameter, value]
  | code _ =>
    have h := canonical.1 decl member
    simp only [checkDeclaration, value, Bool.and_eq_true, Array.all_eq_true', Bool.not_eq_true'] at h
    exact (h.1.2 param (by simpa using occurs)).2

/-! ## Lowering with precise object lanes -/

private theorem parameterFacts (canonical : ObjectFamilyRCAnnotations program) : ParameterABI program := by
  intro decl member param occurs
  obtain ⟨kind, k⟩ := (declAnnotations canonical member).2 param occurs
  obtain ⟨abi, obj⟩ := annotationKind_sound k
  have kept := checkedParamRetained canonical member occurs
  simp [paramKind, k, abi, obj, checkedDeclarationParamKind, checkedAbiKind?, kept,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem codeCache (valid : CoreCode program scope code) (acc : Array Name) :
    collectCachedCallsCode acc code = acc := by
  induction valid with
  | ret => apply collectCachedCallsCode_return
  | @letBind scope decl tail value _ ih =>
    cases valueEq : decl.value with
    | fap name args =>
      rw [valueEq] at value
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

private theorem coreCacheEmpty (source : CoreProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply foldPreserves
  intro decl member
  have valid := (source.declarations decl member).2.2
  cases value : decl.value with
  | extern _ => rfl
  | code code => exact codeCache (by simpa only [value] using valid) #[]

/-- The exact body and call structure, relative to a compiler local table that
covers parameters and all let binders. -/
private theorem compileFamilyBody (canonical : ObjectFamilyRCAnnotations program)
    {context : Context} (ctx : context.program = program) (valid : CoreCode program scope code)
    (typed : checkAnnotations code = true)
    (covers : ∀ id, id.name ∈ scope.vars ++ (codeBinders code).map (·.name) →
      ∃ kind, ObjectLocal context.localKinds (id, kind)) :
    ∃ body, compileCode context code = .ok body ∧ FamilyBody true context.program context.localKinds (fun _ => True) body := by
  induction valid with
  | ret member =>
    obtain ⟨kind, read⟩ := covers _ (List.mem_append_left _ member)
    exact ⟨_, compileCoreReturn read.1, FamilyBody.ret read⟩
  | @letBind scope binder tail value _ ih =>
    obtain ⟨annotation, next⟩ := annotationsLet typed
    obtain ⟨inputs, target, reads, call, head⟩ := compiledValue (rc := true) (parameterFacts canonical) ctx value annotation
      (fun id member => covers id (List.mem_append_left _ member))
    obtain ⟨kind, store⟩ := covers binder.fvarId (by simp [codeBinders])
    obtain ⟨body, compiled, valid⟩ := ih next (fun id member =>
      covers id (by simpa [Scope.bind, codeBinders, or_comm, or_left_comm] using member))
    have combined := compileCode_let head compiled
    refine ⟨_, ?_, FamilyBody.letCall reads (ctx ▸ call) (by cases target <;> trivial) store valid⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using combined
  | @cases scope cases occurs table _ ih =>
    obtain ⟨kind, discr⟩ := covers _ (List.mem_append_left _ occurs)
    have annotated := annotationsCases typed
    apply compileFamilyCases discr table
    intro alt member
    apply ih alt member (annotated alt member)
    intro id occurs
    apply covers
    rw [codeBinders]
    rcases List.mem_append.mp occurs with old | new
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (((altBindersSublist member).map FVarId.name).subset new)

  | @inc scope id amount tail occurs _ ih =>
    obtain ⟨kind, read⟩ := covers id (List.mem_append_left _ occurs)
    obtain ⟨body, compiled, valid⟩ := ih (by simpa [checkAnnotations] using typed)
      (by simpa [codeBinders] using covers)
    exact ⟨_, compileCode_inc (objectKind := kind) (by simp [getLocal, read.1]) compiled,
      FamilyBody.effect read (FamilyRuntimeOp.inc amount rfl) rfl trivial valid⟩
  | @dec scope id amount fields tail occurs _ ih =>
    obtain ⟨kind, read⟩ := covers id (List.mem_append_left _ occurs)
    obtain ⟨body, compiled, valid⟩ := ih (by simpa [checkAnnotations] using typed)
      (by simpa [codeBinders] using covers)
    exact ⟨_, compileCode_dec (objectKind := kind) (by simp [getLocal, read.1]) compiled,
      FamilyBody.effect read (FamilyRuntimeOp.dec amount fields rfl) rfl trivial valid⟩

private theorem collectedRows (canonical : ObjectFamilyRCAnnotations program)
    (valid : CoreCode program scope code) (typed : checkAnnotations code = true) :
    CollectedRows program code := by
  unfold CollectedRows
  induction valid with
  | ret => refine ⟨[], [], ?_⟩; simp [collectLocalKindInsertions, collectEffectiveLocalKindUpdates, codeBinders]
  | @letBind scope binder tail value _ ih =>
    obtain ⟨ann, next⟩ := annotationsLet typed
    obtain ⟨raw, updates, rawEq, refined, names, rawObjects, objects⟩ := ih next
    obtain ⟨declared, annotation⟩ := letAnnotation_kind ann
    have declaredObject := (annotationKind_sound annotation).2
    have lane := coreLetValueKind value annotation
    have effective : ∃ kind, effectiveLetValueKind program binder = .ok kind ∧ kind.isObjectLike = true := by
      cases eq : binder.value with
      | fap name args =>
        rw [eq] at value
        cases value with
        | call called _ =>
          obtain ⟨target, found, _, _⟩ := callTarget called
          obtain ⟨kind, selected, object⟩ := coreResultKind canonical (targetMember found)
          exact ⟨kind, by simp [effectiveLetValueKind, lane, eq, found, selected,
            coreObjectCompatible object declaredObject, Bind.bind, Except.bind, pure, Except.pure], object⟩
      | _ => exact ⟨declared, by simp [effectiveLetValueKind, lane, eq,
          Bind.bind, Except.bind, pure, Except.pure], declaredObject⟩
    obtain ⟨kind, eff, object⟩ := effective
    refine ⟨(binder.fvarId, declared) :: raw, (binder.fvarId, kind) :: updates, ?_, ?_, ?_, ?_, ?_⟩
    · simp [collectLocalKindInsertions, lane, rawEq, Bind.bind, Except.bind, pure, Except.pure]
    · simp [collectEffectiveLocalKindUpdates, eff, refined, Bind.bind, Except.bind, pure, Except.pure]
    · simp [codeBinders, names]
    · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro declaredObject rawObjects
    · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro object objects
  | @cases scope cases _ _ _ ih =>
    have arms (alts : List (LCNF.Alt .impure))
        (rows : ∀ alt ∈ alts, ∃ raw updates,
          collectLocalKindInsertions alt.getCode = .ok raw ∧
          collectEffectiveLocalKindUpdates program alt.getCode = .ok updates ∧
          raw.map (·.1.name) = (codeBinders alt.getCode).map (·.name) ∧
          (∀ row ∈ raw, row.2.isObjectLike = true) ∧ ∀ row ∈ updates, row.2.isObjectLike = true) :
        ∃ raw updates, collectLocalKindInsertionsAlts alts = .ok raw ∧
          collectEffectiveLocalKindUpdatesAlts program alts = .ok updates ∧
          raw.map (·.1.name) = (altsBinders alts).map (·.name) ∧
          (∀ row ∈ raw, row.2.isObjectLike = true) ∧ ∀ row ∈ updates, row.2.isObjectLike = true := by
      induction alts with
      | nil => refine ⟨[], [], ?_⟩; simp [collectLocalKindInsertionsAlts, collectEffectiveLocalKindUpdatesAlts, altsBinders]
      | cons alt rest ih =>
        obtain ⟨raw, updates, rawEq, effective, rawNames, rawObjects, typed⟩ := rows alt (by simp)
        obtain ⟨restRaw, restRows, restEq, effectiveRest, restNames, restObjects, typedRest⟩ :=
          ih (fun other member => rows other (List.mem_cons_of_mem _ member))
        refine ⟨raw ++ restRaw, updates ++ restRows, ?_, ?_, ?_, ?_, ?_⟩
        · simp [collectLocalKindInsertionsAlts, rawEq, restEq, Bind.bind, Except.bind, pure, Except.pure]
        · simp [collectEffectiveLocalKindUpdatesAlts, effective, effectiveRest, Bind.bind, Except.bind, pure, Except.pure]
        · simp [altsBinders, rawNames, restNames]
        · intro row member
          exact (List.mem_append.mp member).elim (rawObjects row) (restObjects row)
        · intro row member
          exact (List.mem_append.mp member).elim (typed row) (typedRest row)
    simpa only [collectLocalKindInsertions, collectEffectiveLocalKindUpdates, codeBinders] using
      arms cases.alts.toList (fun alt mem => ih alt mem (annotationsCases typed alt mem))

  | inc _ _ ih =>
    simpa [checkAnnotations, collectLocalKindInsertions, collectEffectiveLocalKindUpdates, codeBinders]
      using ih (by simpa [checkAnnotations] using typed)
  | dec _ _ ih =>
    simpa [checkAnnotations, collectLocalKindInsertions, collectEffectiveLocalKindUpdates, codeBinders]
      using ih (by simpa [checkAnnotations] using typed)

private theorem uniqueParams (valid : CoreDecl program decl) :
    ((paramIds decl.params).map (·.name)).Nodup := by
  have unique := valid.2.1
  cases value : decl.value <;> simp only [declBinders, value, List.map_append] at unique
  · exact (List.nodup_append.mp unique).1
  · exact unique

private theorem familySource (source : CoreProgram program entryName)
    (canonical : ObjectFamilyRCAnnotations program) : FamilySource true program := by
  refine FamilySource.mk source.namesUnique source.exportsUnique canonical.2 (coreCacheEmpty source)
    ?_ ?_
  · intro d member data value
    exact ⟨by simpa [CoreDecl, FirBlueprint.Contracts.CoreFragment.CoreDecl, value]
      using source.declarations d member, externAnnotations canonical member value⟩
  · intro d member body value
    have valid := source.declarations d member
    have code : CoreCode program { vars := (paramIds d.params).map (·.name) } body :=
      by simpa only [value] using valid.2.2
    have typed := checkedCode canonical member value
    apply lowerFamilyDeclaration (parameterFacts canonical) member value valid.2.1
      (coreResultKind canonical member) (collectedRows canonical code typed)
    intro locals covers
    exact compileFamilyBody canonical rfl code typed (by simpa only [List.map_append, Covers] using covers)

theorem objectFamilyRCCompilerAcceptance
    (accepted : ObjectFamilyRCProgram program entryName) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
    cachedDeclarationNames program = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  obtain ⟨source, canonical⟩ := accepted
  have supported := canonical.2
  obtain ⟨symbolic, lowered, profile⟩ := objectFamilyLowering (familySource source canonical)
  obtain ⟨target, adapted⟩ := objectFamilyAdapted profile
  obtain ⟨hosts, resolved⟩ := objectFamilyResolved profile
  exact ⟨source.namesUnique, supported.impureHygienic, supported, coreCacheEmpty source,
    symbolic, target, hosts, lowered, objectFamilyValidated profile, adapted, resolved⟩


variable {target : FirTalos.AdaptedModule} {entry : Name}

/-- Static information needed to expose the next instruction sequence in the
production compiler, including the compiler's assignment of local kinds. -/
private structure FamilyPrepared (program : Fir.LeanIR.ImpureProgram) (fn : Function)
    (scope : Scope) (code : LCNF.Code .impure) : Prop where
  valid : CoreCode program scope code
  typed : checkAnnotations code = true
  covers : ∀ id, id.name ∈ scope.vars ++ (codeBinders code).map (·.name) →
    ∃ kind, ObjectLocal (functionBindings fn) (id, kind)

private theorem prepareDeclaration {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : FamilyDeclarationLayout true program symbolic target name decl code fn wasm index)
    (source : CoreProgram program entry) (canonical : ObjectFamilyRCAnnotations program)
    (found : program.findDecl? name = some decl) (bodyEq : decl.value = .code code) :
    FamilyPrepared program fn { vars := (paramIds decl.params).map (·.name) } code := by
  have member := targetMember found
  have valid := (source.declarations decl member).2.2
  have typed := checkedCode canonical member bodyEq
  have names : (functionBindings fn).map (·.fst.name) =
      (paramIds decl.params).map (·.name) ++ (codeBinders code).map (·.name) := by
    simp [functionBindings, FamilyFunction.params (FamilyDeclarationLayout.profile layout), parameterRows_names,
      show (fn.locals.toList.map (·.fst.name)) = (codeBinders code).map (·.name) by
        simpa [bodyEq] using FamilyFunction.locals (FamilyDeclarationLayout.profile layout)]
  refine ⟨by simpa [bodyEq] using valid, typed, ?_⟩
  intro id mem
  apply lookupObjectRow
  · simpa only [functionBindings, Array.toList_append] using FamilyFunction.objectLocals (FamilyDeclarationLayout.profile layout)
  · rwa [names]

private theorem FamilyPrepared.compiles {scope : Scope} {code : LCNF.Code .impure} {fn : Function}
    (prepared : FamilyPrepared program fn scope code)
    (canonical : ObjectFamilyRCAnnotations program) :
    ∃ body, compileCode { program, localKinds := functionBindings fn } code = .ok body ∧
      FamilyBody true program (functionBindings fn) (fun _ => True) body :=
  compileFamilyBody canonical rfl prepared.valid prepared.typed prepared.covers

private theorem FamilyPrepared.letParts {scope : Scope} {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} (prepared : FamilyPrepared program fn scope (.let binder tail)) :
    CoreLet program scope binder.value ∧ checkLetAnnotation binder = true ∧
    FamilyPrepared program fn (scope.bind program binder) tail := by
  obtain ⟨typed, annotated⟩ := annotationsLet prepared.typed
  cases prepared.valid with
  | letBind val next =>
    exact ⟨val, typed, next, annotated, fun id mem =>
      prepared.covers id (by simpa [Scope.bind, codeBinders, or_comm, or_left_comm] using mem)⟩

private theorem FamilyPrepared.caseArms {scope : Scope} {fn : Function} {cases : LCNF.Cases .impure}
    (prepared : FamilyPrepared program fn scope (.cases cases)) :
    cases.discr.name ∈ scope.vars ∧ CoreCaseTable cases.alts.toList ∧
      ∀ alt ∈ cases.alts.toList, FamilyPrepared program fn scope alt.getCode := by
  have annotated := annotationsCases prepared.typed
  cases prepared.valid with
  | cases discr table branches =>
    refine ⟨discr, table, fun alt mem => ⟨branches alt mem, annotated alt mem, ?_⟩⟩
    intro id occurs
    apply prepared.covers id
    rw [codeBinders]
    rcases List.mem_append.mp occurs with old | new
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (((altBindersSublist mem).map FVarId.name).subset new)

/-- A let prefix uses the named operands and the same call target and result
local as its symbolic instructions. Successful adaptation resolves the
call index and the numeric destination before exposing the continuation. -/
private theorem coreLetNumeric {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program} {targetCall : CallTarget}
    {args : List (LCNF.Arg .impure)} {rows : LocalKinds}
    (prepared : FamilyPrepared program fn scope (.let binder tail))
    (canonical : ObjectFamilyRCAnnotations program)
    (argRows : args = rows.map (fun row => .fvar row.1))
    (reads : ∀ row ∈ rows, ObjectLocal (functionBindings fn) row)
    (head : compileLetValue { program, localKinds := functionBindings fn } binder =
      .ok (readInstructions rows ++ [.call targetCall]))
    (compiled : compileCode { program, localKinds := functionBindings fn } (.let binder tail) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ slots callee dest tailTape tailBody,
      CoreReads fn args slots ∧ callIndex? symbolic targetCall = some callee ∧
      findFVar? (functionBindings fn) binder.fvarId = some dest ∧
      compileCode { program, localKinds := functionBindings fn } tail = .ok tailTape ∧
      instructions symbolic fn labels tailTape = .ok tailBody ∧
      body = slots.map Wasm.Instruction.localGet ++ .call callee :: .localSet dest :: tailBody := by
  obtain ⟨tailTape, compiledTail, _⟩ := prepared.letParts.2.2.compiles canonical
  have same := Except.ok.inj (compiled.symm.trans (compileCode_let head compiledTail))
  have expression : tape = readInstructions rows ++ .call targetCall :: .localSet binder.fvarId :: tailTape := by
    simpa [List.append_assoc] using same
  rw [expression, instructions_append] at adapted
  obtain ⟨slots, linked, numeric⟩ := adaptRows (symbolic := symbolic) rows labels reads
  rw [numeric] at adapted
  obtain ⟨kind, read⟩ := prepared.covers binder.fvarId (by simp [codeBinders])
  obtain ⟨dest, setSlot⟩ := coreLocalSlot read
  have localSet : instruction symbolic fn labels (.localSet binder.fvarId) = .ok (.localSet dest) :=
    instruction_localSet setSlot
  cases called : callIndex? symbolic targetCall with
  | none => simp [instructions, instruction, called, Bind.bind, Except.bind] at adapted
  | some callee =>
    cases adaptedTail : instructions symbolic fn labels tailTape with
    | error err =>
      simp [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
        pure, Except.pure] at adapted
    | ok tailBody =>
      refine ⟨slots, callee, dest, tailTape, tailBody, argRows ▸ linked, rfl, setSlot, compiledTail,
        adaptedTail, ?_⟩
      simpa [instructions, instruction, called, localSet, adaptedTail, Bind.bind, Except.bind,
        pure, Except.pure] using adapted.symm

private theorem coreConstructorRows {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)}
    (prepared : FamilyPrepared program fn scope (.let binder tail)) (eq : binder.value = .ctor info args) :
    ∃ (rows : LocalKinds) (resultKind : AbiKind), args.toList = rows.map (fun row => .fvar row.1) ∧
      (∀ row ∈ rows, ObjectLocal (functionBindings fn) row) ∧ ObjectConstructor info args.size ∧
      compileLetValue { program, localKinds := functionBindings fn } binder =
        .ok (readInstructions rows ++ [.call (.runtime (.allocCtor info (rows.map Prod.snd).toArray resultKind))]) := by
  obtain ⟨valid, typed, _⟩ := prepared.letParts
  rw [eq] at valid
  cases valid with
  | ctor layout operands =>
    obtain ⟨rows, argRows, reads⟩ := objectArgRows operands
      (fun id mem => prepared.covers id (List.mem_append_left _ mem))
    obtain ⟨kind, annotation⟩ := letAnnotation_kind typed
    have valid : CoreLet program scope binder.value := eq.symm ▸ .ctor layout operands
    have lane := coreLetValueKind valid annotation
    exact ⟨rows, kind, argRows, reads, layout, compileFamilyCtor lane eq layout
      (compileArgsFromRows argRows reads)⟩

private theorem coreCallRows {fn : Function} {binder : LCNF.LetDecl .impure}
    {tail : LCNF.Code .impure} {scope : Scope} {name : Name} {args : Array (LCNF.Arg .impure)}
    (prepared : FamilyPrepared program fn scope (.let binder tail))
    (canonical : ObjectFamilyRCAnnotations program) (eq : binder.value = .fap name args)
    {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl) :
    ∃ rows : LocalKinds, args.toList = rows.map (fun row => .fvar row.1) ∧
      (∀ row ∈ rows, ObjectLocal (functionBindings fn) row) ∧
      compileLetValue { program, localKinds := functionBindings fn } binder =
        .ok (readInstructions rows ++ [.call (.declaration name)]) := by
  obtain ⟨valid, typed, _⟩ := prepared.letParts
  rw [eq] at valid
  cases valid with
  | call call operands =>
    have arity : 0 < args.size ∧ args.size = decl.params.size := by simpa [CoreCall, found] using call
    obtain ⟨rows, argRows, reads⟩ := objectArgRows operands
      (fun id mem => prepared.covers id (List.mem_append_left _ mem))
    obtain ⟨kind, annotation⟩ := letAnnotation_kind typed
    have valid : CoreLet program scope binder.value := eq.symm ▸ .call call operands
    exact ⟨rows, argRows, reads, compileFamilyCall (coreLetValueKind valid annotation) eq found arity.1
      (compileNamedArgs (parameterFacts canonical) (targetMember found) argRows reads arity.2)⟩

private theorem coreCaseNumeric {fn : Function} {scope : Scope} {cases : LCNF.Cases .impure}
    {arm : LCNF.Code .impure} {tag : Nat} {labels : LabelContext}
    {tape : List Instruction} {body : Wasm.Program}
    (prepared : FamilyPrepared program fn scope (.cases cases))
    (canonical : ObjectFamilyRCAnnotations program)
    (chosen : chooseAlt tag cases.alts.toList = some arm)
    (compiled : compileCode { program, localKinds := functionBindings fn } (.cases cases) = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    FamilyPrepared program fn scope arm ∧
      CoreCasePath program symbolic fn cases.discr tag arm labels body := by
  obtain ⟨discr, table, branches⟩ := prepared.caseArms
  obtain ⟨kind, read⟩ := prepared.covers cases.discr (List.mem_append_left _ discr)
  let context : Context := { program, localKinds := functionBindings fn }
  have compileArms (alts : List (LCNF.Alt .impure))
      (ready : ∀ alt ∈ alts, FamilyPrepared program fn scope alt.getCode) :
      ∀ alt ∈ alts, ∃ code, compileCode context alt.getCode = .ok code ∧
        FamilyBody true program (functionBindings fn) (fun _ => True) code :=
    fun alt mem => (ready alt mem).compiles canonical
  obtain ⟨fallback, code, fallbackEq, chainEq, _⟩ :=
    compileFamilyCaseTable (context := context) read table
      (compileArms _ branches)
  have actual := Except.ok.inj (compiled.symm.trans (compileCode_cases fallbackEq chainEq))
  subst tape
  suffices path : ∀ (alts : List (LCNF.Alt .impure)), CoreCaseTable alts →
      (∀ alt ∈ alts, FamilyPrepared program fn scope alt.getCode) →
      ∀ {fallback code : List Instruction} {labels : LabelContext} {body : Wasm.Program},
      compileCaseFallback context alts = .ok fallback →
      compileCaseChain context cases.discr alts fallback = .ok code →
      instructions symbolic fn labels code = .ok body →
      chooseAlt tag alts = some arm →
      FamilyPrepared program fn scope arm ∧ CoreCasePath program symbolic fn cases.discr tag arm labels body by
    exact path _ table branches fallbackEq chainEq adapted chosen
  clear fallbackEq chainEq adapted chosen compiled
  intro alts table ready fallback code labels body fallbackEq chainEq adapted chosen
  induction alts generalizing labels code body fallback with
  | nil => simp [chooseAlt, findCtorAlt, findDefaultAlt] at chosen
  | cons alt rest ih =>
    have head := ready alt (by simp)
    cases alt with
    | default defaultArm =>
      simp only [CoreCaseTable] at table
      subst rest
      have selection : defaultArm = arm := Option.some.inj chosen
      subst defaultArm
      have result : code = fallback := by
        simpa [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure]
          using chainEq.symm
      subst code
      exact ⟨head, .arm (by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode]
          using fallbackEq) adapted⟩
    | ctorAlt info armCode =>
      obtain ⟨fits, tailTable⟩ := table
      have restReady : ∀ alt ∈ rest, FamilyPrepared program fn scope alt.getCode :=
        fun other mem => ready other (List.mem_cons_of_mem _ mem)
      have restFallback : compileCaseFallback context rest = .ok fallback := by
        simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using fallbackEq
      obtain ⟨newFallback, noTape, newFallbackEq, noChain, _⟩ :=
        compileFamilyCaseTable (context := context) read tailTable
          (compileArms rest restReady)
      have sameFallback := Except.ok.inj (newFallbackEq.symm.trans restFallback)
      subst newFallback
      obtain ⟨yesTape, yesCode, _⟩ := head.compiles canonical
      have expectedCode := compileCoreCaseArm (compilerCaseMode
        (context := context) read) fits yesCode noChain
      have expression := Except.ok.inj (chainEq.symm.trans expectedCode)
      subst code
      obtain ⟨slot, indexed⟩ := coreLocalSlot read
      have get : instruction symbolic fn labels (.localGet cases.discr) = .ok (.localGet slot) :=
        instruction_localGet indexed
      cases called : callIndex? symbolic (.runtime .getTag) with
      | none => simp [instructions, get, instruction, called, Bind.bind, Except.bind] at adapted
      | some callee =>
        cases yesAdapted : instructions symbolic fn (none :: labels) yesTape <;>
          cases noAdapted : instructions symbolic fn (none :: labels) noTape <;>
          simp [instructions, get, instruction, called, yesAdapted, noAdapted,
            Bind.bind, Except.bind, pure, Except.pure] at adapted
        rename_i yes no
        subst body
        rw [chooseAlt_ctor] at chosen
        by_cases hit : tag = info.cidx
        · rw [ite_eq_left hit] at chosen
          have selected := Option.some.inj chosen
          subst armCode
          refine ⟨head, .test indexed called fits ?_⟩
          rw [ite_eq_left hit]
          exact .arm yesCode yesAdapted
        · rw [ite_eq_right hit] at chosen
          obtain ⟨armReady, path⟩ := ih tailTable restReady restFallback noChain noAdapted chosen
          refine ⟨armReady, .test indexed called fits ?_⟩
          rwa [ite_eq_right hit]
    | alt _ _ _ impossible => nomatch impossible

/-! ## Execution on related object words -/

set_option maxHeartbeats 800000 in
/-- The exact frontier reservation of a successful path through a core body.
The call rule charges the callee and the continuation separately, so the
finite derivation can contain any number of recursive calls. An increment
carries the wasm32 count bound at the step that actually uses it. -/
inductive RCExecutionBudget (program : Fir.LeanIR.ImpureProgram) :
    RuntimeState → Env → LCNF.Code .impure → RuntimeState → Value → Nat → Prop where
  | ret {id : FVarId} (found : lookup env id = some value) :
      RCExecutionBudget program runtime env (.return id) runtime value 0
  | literal (source : binder.value = .lit (.nat n))
      (next : RCExecutionBudget program (literal runtime (.nat n)).1
        (bind env binder.fvarId (literal runtime (.nat n)).2) tail final result bytes) :
      RCExecutionBudget program runtime env (.let binder tail) final result
        (naturalAllocationBytes n + bytes)
  | ctor (source : binder.value = .ctor info args)
      (operands : evalArgs env args = .ok fields)
      (allocated : allocCtor runtime info fields = .ok (middle, value))
      (next : RCExecutionBudget program middle (bind env binder.fvarId value)
        tail final result bytes) :
      RCExecutionBudget program runtime env (.let binder tail) final result
        (constructorAllocationBytes info + bytes)
  | proj {id : FVarId} (source : binder.value = .oproj index id)
      (found : lookup env id = some object)
      (projected : getObjectField runtime object index = .ok value)
      (next : RCExecutionBudget program runtime (bind env binder.fvarId value)
        tail final result bytes) :
      RCExecutionBudget program runtime env (.let binder tail) final result bytes
  | caseOf (selected : SourceCaseResult runtime env cases arm)
      (next : RCExecutionBudget program runtime env arm final value bytes) :
      RCExecutionBudget program runtime env (.cases cases) final value bytes
  | call {target : LCNF.Decl .impure} (source : binder.value = .fap name args)
      (operands : evalArgs env args = .ok values)
      (found : program.findDecl? name = some target)
      (code : target.value = .code body)
      (nonempty : 0 < target.params.size)
      (bound : bindParams target.params values = .ok calleeEnv)
      (callee : RCExecutionBudget program runtime calleeEnv body middle value calleeBytes)
      (next : RCExecutionBudget program middle (bind env binder.fvarId value)
        tail final result bytes) :
      RCExecutionBudget program runtime env (.let binder tail) final result (calleeBytes + bytes)
  | add {target : LCNF.Decl .impure} (source : binder.value = .fap ``Nat.add args)
      (operands : evalArgs env args = .ok #[leftValue, rightValue])
      (found : program.findDecl? ``Nat.add = some target)
      (external : target.value = .extern metadata)
      (bound : bindParams target.params #[leftValue, rightValue] = .ok calleeEnv)
      (leftArg : NatArgument runtime leftValue left)
      (rightArg : NatArgument runtime rightValue right)
      (next : RCExecutionBudget program
        (NatFragment.additionRuntime runtime leftValue rightValue (left + right))
        (bind env binder.fvarId (literal runtime (.nat (left + right))).2)
        tail final result bytes) :
      RCExecutionBudget program runtime env (.let binder tail) final result
        (naturalAllocationBytes (left + right) + bytes)

  | inc {id : FVarId} (found : lookup env id = some object)
      (updated : incValue runtime object amount true = .ok middle)
      (fits : ∀ location cell, object = .object (.heap location) →
        findCell? runtime.heap location = some cell → cell.rc + amount < UInt32.size)
      (next : RCExecutionBudget program middle env tail final result bytes) :
      RCExecutionBudget program runtime env (.inc id amount true false tail) final result bytes
  | dec {id : FVarId} (found : lookup env id = some object)
      (updated : decValue runtime object amount true = .ok middle)
      (next : RCExecutionBudget program middle env tail final result bytes) :
      RCExecutionBudget program runtime env (.dec id amount true false fields tail) final result bytes

private def RCRun (module : Wasm.Module) (hosts : ResolvedHosts) (code : Wasm.Program)
    (initial : Wasm.Store Host) (locals : Wasm.Locals) (witness : RefinementWitness)
    (final : RuntimeState) (value : Value) (reserve : Nat) : Prop :=
  ∃ after word nextWitness, witness.Extends nextWitness ∧
    CoreState final after nextWitness reserve ∧
    after.host.closureDescriptors = nextWitness.closureDescriptors ∧ ValueRel nextWitness .tobject (.word32 word) value ∧
    Wasm.wp module code (ExactReturnControlPost after (physical word)) initial locals hosts.env

private theorem rcHostLet {module : Wasm.Module} {hosts : ResolvedHosts}
    {fn : Function} {runtime middle final : RuntimeState}
    {initial after : Wasm.Store Host} {witness nextWitness : RefinementWitness}
    {bytes pending reserve dest index : Nat} {env : Env} {locals : Wasm.Locals}
    {id : FVarId} {boundValue finalValue : Value} {word : Word32} {words : List Word32}
    {slots : List Nat} {rest : Wasm.Program} {imp : Wasm.ImportDecl}
    {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (satisfies : hosts.env.Satisfies module hosts.spec)
    (frame : CoreFrame fn runtime initial witness bytes env locals)
    (storedAt : findFVar? (functionBindings fn) id = some dest)
    (extension : witness.Extends nextWitness)
    (state : CoreState middle after nextWitness pending)
    (descriptors : after.host.closureDescriptors = nextWitness.closureDescriptors)
    (represented : ValueRel nextWitness .tobject (.word32 word) boundValue)
    (imported : module.imports[index]? = some imp)
    (contract : hosts.spec.contracts[index]? = some (fun s a r => r = step s a))
    (paramCount : imp.params.length = words.length) (resultCount : imp.results.length = 1)
    (loaded : List.Forall₂ (fun i v => locals.get i = some v) slots (words.map physical))
    (invoked : step initial (words.map physical) = .Return [physical word] after)
    (next : ∀ updated, CoreFrame fn middle after nextWitness pending (bind env id boundValue) updated →
      after.host.closureDescriptors = nextWitness.closureDescriptors →
      RCRun module hosts rest after updated nextWitness final finalValue reserve) :
    RCRun module hosts (slots.map Wasm.Instruction.localGet ++ .call index :: .localSet dest :: rest)
      initial locals witness final finalValue reserve := by
  obtain ⟨updated, stored, nextFrame⟩ := CoreFrame.write frame storedAt extension state represented
  obtain ⟨lastStore, result, lastWitness, growth, lastState, lastDescriptors, lastValue, continued⟩ := next updated nextFrame descriptors
  exact ⟨lastStore, result, lastWitness, extension.trans growth, lastState, lastDescriptors, lastValue,
    wpHostLet imported satisfies contract
      (by simpa using paramCount) resultCount loaded (CoreFrame.empty frame) (CoreFrame.empty nextFrame) invoked stored continued⟩

private theorem rcCaseRun {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {hosts : ResolvedHosts} {fn : Function} {id : FVarId}
    {tag : Nat} {arm : LCNF.Code .impure} {labels : LabelContext} {body suffix : Wasm.Program}
    (path : CoreCasePath program symbolic fn id tag arm labels body)
    (aligned : ConcreteRuntimeCallsAligned symbolic target hosts)
    (satisfies : hosts.env.Satisfies target.wasmModule hosts.spec)
    {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {env : Env} {locals : Wasm.Locals} {bytes reserve : Nat} {value discr : Value}
    (frame : CoreFrame fn runtime initial witness bytes env locals)
    (found : lookup env id = some discr)
    (tagged : getTag runtime discr = .ok tag)
    (onArm : ∀ {labels tape code} (suffix : Wasm.Program),
      compileCode { program, localKinds := functionBindings fn } arm = .ok tape →
      instructions symbolic fn labels tape = .ok code →
      RCRun target.wasmModule hosts (code ++ suffix) initial locals witness final value reserve) :
    RCRun target.wasmModule hosts (body ++ suffix) initial locals witness final value reserve := by
  induction path generalizing suffix with
  | arm compiled adapted => exact onArm suffix compiled adapted
  | @test labels slot callee expected yes no read called fits _ ih =>
    obtain ⟨word, loaded, operand⟩ := CoreLocals.read (CoreFrame.related frame) found read
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨after, result, nextWitness, extension, state, descriptors, repr, ran⟩ := ih (suffix := [])
    refine ⟨after, result, nextWitness, extension, state, descriptors, repr, ?_⟩
    simp only [List.cons_append, List.nil_append]
    apply wpTagReturn imported satisfies contract parameters results
      loaded (CoreState.related (CoreFrame.state frame)) operand tagged fits
    simpa only [List.append_nil, clearFailure_eq (CoreState.clear (CoreFrame.state frame))] using ran

private theorem literalDescriptors {initial after : Wasm.Store Host} {n : Nat}
    {values : List Wasm.Value} (invoked : naturalLiteralStep n initial [] = .Return values after) :
    after.host.closureDescriptors = initial.host.closureDescriptors := by
  change (match allocateNatural initial.host.runtime.heap n with
    | .ok (heap, word) => Wasm.HostResult.Return [.i32 (UInt32.ofNat word.value)] (replaceHeap (clearFailure initial) heap)
    | .error failure => trap (clearFailure initial) (.runtime failure.toTrap)) = _ at invoked
  split at invoked
  · cases invoked
    rfl
  · simp [trap] at invoked

private theorem constructorDescriptors {initial after : Wasm.Store Host} {info : LCNF.CtorInfo}
    {kinds : Array AbiKind} {kind : AbiKind} {args values : List Wasm.Value}
    (invoked : (allocCtorFn info kinds kind).invoke initial args = .Return values after) :
    after.host.closureDescriptors = initial.host.closureDescriptors := by
  change allocCtorStep info kinds kind initial args = .Return values after at invoked
  unfold allocCtorStep at invoked
  dsimp only at invoked
  split at invoked
  · split at invoked
    · split at invoked
      · cases invoked
        rfl
      · simp [trap] at invoked
    · simp [trap] at invoked
  · simp [trap] at invoked

private theorem externalDescriptors {initial after : Wasm.Store Host} {op : FirTalos.ExternalOperation}
    {kind : AbiKind} {args values : List Wasm.Value}
    (invoked : (externalFn op kind).invoke initial args = .Return values after) :
    after.host.closureDescriptors = initial.host.closureDescriptors := by
  change externalStep op kind initial args = .Return values after at invoked
  unfold externalStep at invoked
  dsimp only at invoked
  split at invoked
  · simp [trap] at invoked
  · split at invoked
    · simp [trap] at invoked
    · split at invoked
      · cases invoked
        rfl
      · simp [trap] at invoked

private theorem cellObjectFrame {heap post : Heap} {id : Location} {old cell : HeapCell}
    (found : findCell? heap id = some old) (same : cell.object = old.object)
    (replaced : replaceCell heap id cell = some post) :
    ∀ location newCell, (location, newCell) ∈ post →
      ∃ oldCell, (location, oldCell) ∈ heap ∧ newCell.object = oldCell.object := by
  induction heap generalizing post with
  | nil => simp [findCell?] at found
  | cons row rest ih =>
    obtain ⟨index, head⟩ := row
    by_cases atHead : index = id
    · subst index
      simp [findCell?] at found
      subst old
      simp [replaceCell] at replaced
      subst post
      intro loc newCell member
      rcases List.mem_cons.mp member with hit | other
      · cases hit
        exact ⟨head, by simp, same⟩
      · exact ⟨newCell, List.mem_cons_of_mem _ other, rfl⟩
    · have tailFound : findCell? rest id = some old := by simpa [findCell?, atHead] using found
      cases replacedTail : replaceCell rest id cell with
      | none => simp [replaceCell, atHead, replacedTail] at replaced
      | some newTail =>
        simp [replaceCell, atHead, replacedTail] at replaced
        subst post
        intro loc newCell member
        rcases List.mem_cons.mp member with hit | other
        · cases hit
          exact ⟨head, by simp, rfl⟩
        · obtain ⟨prior, present, object⟩ := ih tailFound replacedTail loc newCell other
          exact ⟨prior, List.mem_cons_of_mem _ present, object⟩

private theorem fieldsAfterSet {before after : RuntimeState} {location : Location}
    {old newCell : HeapCell} (fields : AllObjectFields before)
    (found : findCell? before.heap location = some old) (same : newCell.object = old.object)
    (updated : setCell before location newCell = .ok after) : AllObjectFields after := by
  unfold setCell at updated
  split at updated
  · rename_i post replaced
    cases updated
    intro id cell ctor member kind
    obtain ⟨prior, present, object⟩ := cellObjectFrame found same replaced id cell member
    exact fields id prior ctor present (object.symm.trans kind)
  · contradiction

private theorem fieldsAfterIncrement {before after : RuntimeState} {object : Value} {amount : Nat}
    (fields : AllObjectFields before) (updated : incValue before object amount true = .ok after) :
    AllObjectFields after := by
  cases object with
  | object ref =>
    cases ref with
    | tagged _ => cases updated; exact fields
    | heap location =>
      change incLocation before location amount = .ok after at updated
      unfold incLocation at updated
      cases hit : getLiveCell before location with
      | error _ => simp [hit, Bind.bind, Except.bind] at updated
      | ok cell =>
        have found := (Fir.LeanIR.Passes.ElimDead.getLiveCell_spec hit).1
        simp only [hit, Bind.bind, Except.bind] at updated
        split at updated
        · cases updated; exact fields
        · refine fieldsAfterSet fields found ?_ updated; rfl
  | _ => cases updated

private theorem fieldsAfterFold {α : Type} {step : RuntimeState → α → Except RuntimeFault RuntimeState}
    (preserves : ∀ {before after item}, AllObjectFields before →
      step before item = .ok after → AllObjectFields after)
    {items : List α} {before after : RuntimeState} (fields : AllObjectFields before)
    (updated : items.foldlM step before = .ok after) : AllObjectFields after := by
  induction items generalizing before with
  | nil => cases updated; exact fields
  | cons item rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at updated
    cases hit : step before item with
    | error _ => simp [hit] at updated
    | ok middle =>
      rw [hit] at updated
      exact ih (preserves fields hit) updated

private theorem fieldsAfterRelease {fuel location : Nat} {before after : RuntimeState}
    (fields : AllObjectFields before) (updated : decLocationFuel fuel before location = .ok after) :
    AllObjectFields after := by
  induction fuel generalizing before after location with
  | zero => cases updated
  | succ fuel ih =>
    simp only [decLocationFuel] at updated
    cases hit : getLiveCell before location with
    | error _ => simp [hit, Bind.bind, Except.bind] at updated
    | ok cell =>
      have found := (Fir.LeanIR.Passes.ElimDead.getLiveCell_spec hit).1
      simp only [hit, Bind.bind, Except.bind] at updated
      split at updated
      · cases updated; exact fields
      split at updated
      · cases updated
      split at updated
      · refine fieldsAfterSet fields found ?_ updated; rfl
      · cases set : setCell before location {cell with rc := 0, live := false} with
        | error _ => rw [set] at updated; contradiction
        | ok middle =>
          rw [set] at updated
          dsimp only at updated
          rw [← Array.foldlM_toList] at updated
          have kept : AllObjectFields middle := fieldsAfterSet fields found (by rfl) set
          refine fieldsAfterFold ?_ kept updated
          · intro start stop value objects release
            cases value with
            | object ref =>
              cases ref with
              | heap child => exact ih objects release
              | tagged _ => cases release; exact objects
            | _ => cases release; exact objects

private theorem fieldsAfterDecrement {before after : RuntimeState} {object : Value} {amount : Nat}
    (fields : AllObjectFields before) (updated : decValue before object amount true = .ok after) :
    AllObjectFields after := by
  apply fieldsAfterFold (fun {start stop value} objects release => ?_) fields updated
  cases value with
  | object ref =>
    cases ref with
    | tagged _ => cases release; exact objects
    | heap _ => exact fieldsAfterRelease objects release
  | _ => cases release

private theorem getObjectLocal {fn : Function} {id : FVarId} {kind : AbiKind}
    (read : ObjectLocal (functionBindings fn) (id, kind)) :
    getLocal {program, localKinds := functionBindings fn} id = .ok (.localGet id, kind) := by
  simp [getLocal, read.1]

private theorem effectNumeric {fn : Function} {tail : LCNF.Code .impure} {scope : Scope}
    {labels : LabelContext} {tape : List Instruction} {body : Wasm.Program}
    {id : FVarId} {op : RuntimeOp} {kind : AbiKind} {current : LCNF.Code .impure}
    (tailReady : FamilyPrepared program fn scope tail) (canonical : ObjectFamilyRCAnnotations program)
    (read : ObjectLocal (functionBindings fn) (id, kind))
    (compiledPrefix : ∀ {rest}, compileCode {program, localKinds := functionBindings fn} tail = .ok rest →
      compileCode {program, localKinds := functionBindings fn} current =
        .ok (.localGet id :: .call (.runtime op) :: rest))
    (compiled : compileCode {program, localKinds := functionBindings fn} current = .ok tape)
    (adapted : instructions symbolic fn labels tape = .ok body) :
    ∃ slot index restTape restBody,
      findFVar? (functionBindings fn) id = some slot ∧
      callIndex? symbolic (.runtime op) = some index ∧
      compileCode {program, localKinds := functionBindings fn} tail = .ok restTape ∧
      instructions symbolic fn labels restTape = .ok restBody ∧
      body = .localGet slot :: .call index :: restBody := by
  obtain ⟨restTape, restCompiled, _⟩ := tailReady.compiles canonical
  have eq := Except.ok.inj (compiled.symm.trans (compiledPrefix restCompiled))
  subst tape
  obtain ⟨slot, indexed, _⟩ := physicalLocalSlot read.1
  have get : instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
    instruction_localGet indexed
  cases called : callIndex? symbolic (.runtime op) with
  | none =>
    simp [instructions, get, instruction, called, Bind.bind, Except.bind, pure, Except.pure] at adapted
  | some index =>
    have call : instruction symbolic fn labels (.call (.runtime op)) = .ok (.call index) :=
      instruction_call called
    cases rest : instructions symbolic fn labels restTape with
    | error _ => simp [instructions, get, call, rest, Bind.bind, Except.bind] at adapted
    | ok restBody =>
      refine ⟨slot, index, restTape, restBody, indexed, rfl, restCompiled, rest, ?_⟩
      simpa [instructions, get, call, rest, Bind.bind, Except.bind, pure, Except.pure] using adapted.symm

private theorem rcHostEffect {module : Wasm.Module} {hosts : ResolvedHosts}
    {fn : Function} {runtime middle final : RuntimeState} {initial after : Wasm.Store Host}
    {witness : RefinementWitness} {bytes reserve slot index : Nat} {env : Env} {locals : Wasm.Locals}
    {word : Word32} {finalValue : Value} {rest : Wasm.Program} {imp : Wasm.ImportDecl}
    {step : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (satisfies : hosts.env.Satisfies module hosts.spec)
    (frame : CoreFrame fn runtime initial witness bytes env locals)
    (state : CoreState middle after witness bytes)
    (imported : module.imports[index]? = some imp) (bounded : index < module.imports.length)
    (contract : hosts.spec.contracts[index]? = some (fun s a r => r = step s a))
    (paramCount : imp.params.length = 1) (resultCount : imp.results.length = 0)
    (loaded : locals.get slot = some (physical word))
    (invoked : step initial [physical word] = .Return [] after)
    (next : CoreFrame fn middle after witness bytes env locals →
      RCRun module hosts rest after locals witness final finalValue reserve) :
    RCRun module hosts (.localGet slot :: .call index :: rest) initial locals witness final finalValue reserve := by
  obtain ⟨store, result, post, extension, state, descriptors, repr, ran⟩ :=
    next (CoreFrame.mk state (CoreFrame.related frame) (CoreFrame.slots frame) (CoreFrame.empty frame))
  refine ⟨store, result, post, extension, state, descriptors, repr, ?_⟩
  rw [Wasm.wp_localGet_cons, loaded]
  apply wp_exact_host_call_of_return (physicalArgs := [physical word]) imported satisfies bounded contract
  · simp [paramCount]
  · exact invoked
  · have reset : { locals with values := [] } = locals := by
      cases locals
      simp at *
      exact CoreFrame.empty frame
    simpa only [paramCount, resultCount, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.nil_append, CoreFrame.empty frame, reset] using ran

private theorem FamilyPrepared.incParts {fn : Function} {id : FVarId} {amount : Nat}
    {tail : LCNF.Code .impure} (prepared : FamilyPrepared program fn scope (.inc id amount true false tail)) :
    id.name ∈ scope.vars ∧ FamilyPrepared program fn scope tail := by
  cases prepared.valid with
  | inc found tailValid =>
    exact ⟨found, tailValid, by simpa [checkAnnotations] using prepared.typed,
      by simpa [codeBinders] using prepared.covers⟩

private theorem FamilyPrepared.decParts {fn : Function} {id : FVarId} {amount : Nat} {fields : Option Nat}
    {tail : LCNF.Code .impure}
    (prepared : FamilyPrepared program fn scope (.dec id amount true false fields tail)) :
    id.name ∈ scope.vars ∧ FamilyPrepared program fn scope tail := by
  cases prepared.valid with
  | dec found tailValid =>
    exact ⟨found, tailValid, by simpa [checkAnnotations] using prepared.typed,
      by simpa [codeBinders] using prepared.covers⟩

private theorem preserveFamilyBody {program : Fir.LeanIR.ImpureProgram} {entry : Name}
    {symbolic : Fir.Wasm.Module} {target : AdaptedModule} {hosts : ResolvedHosts}
    (source : CoreProgram program entry) (canonical : ObjectFamilyRCAnnotations program)
    (profile : FamilyModule true program symbolic)
    (adaptedModule : FirTalos.adapt symbolic = .ok target)
    (resolved : resolveHosts symbolic = .ok hosts)
    {runtime final : RuntimeState} {env : Env} {code : LCNF.Code .impure} {value : Value}
    {bytes : Nat} (execution : RCExecutionBudget program runtime env code final value bytes) :
    ∀ {fn : Function} {scope : Scope} {labels : LabelContext} {tape : List Instruction}
      {body suffix : Wasm.Program} {initial : Wasm.Store Host} {locals : Wasm.Locals}
      {witness : RefinementWitness} {reserve : Nat},
      FamilyPrepared program fn scope code →
      compileCode { program, localKinds := functionBindings fn } code = .ok tape →
      instructions symbolic fn labels tape = .ok body →
      CoreFrame fn runtime initial witness (bytes + reserve) env locals →
      initial.host.closureDescriptors = witness.closureDescriptors →
      RCRun target.wasmModule hosts (body ++ suffix) initial locals witness final value reserve := by
  have satisfies := resolvedContracts adaptedModule resolved
  have aligned : ConcreteRuntimeCallsAligned symbolic target hosts :=
    concreteRuntimeCallsAligned_ofPipeline adaptedModule resolved
  induction execution with
  | @ret env value runtime id found =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨slot, word, indexed, loaded, repr⟩ := (CoreFrame.related frame) found
    have inScope : id.name ∈ scope.vars := by cases prepared.valid; assumption
    obtain ⟨kind, read⟩ := prepared.covers id (List.mem_append_left _ inScope)
    have expression := Except.ok.inj (compiled.symm.trans (compileCoreReturn read.1))
    subst tape
    have get : FirTalos.instruction symbolic fn labels (.localGet id) = .ok (.localGet slot) :=
      instruction_localGet indexed
    have numeric : [.localGet slot, Wasm.Instruction.ret] = body := by
      simpa [instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure] using adapted
    subst body
    refine ⟨initial, word, witness, .refl _, ?_, descriptors, repr, ?_⟩
    · simpa using (CoreFrame.state frame)
    · simp only [List.cons_append, List.nil_append, Wasm.wp_localGet_cons, loaded]
      rw [Wasm.wp_ret_cons]
      simp [(CoreFrame.empty frame), ExactReturnControlPost]
  | @literal decl n runtime env tail final sourceValue stepBytes valueEq next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨kind, annotation⟩ := letAnnotation_kind prepared.letParts.2.1
    have accepts : kind.acceptsLiteralInvariant (.nat n) = true := by
      simpa [checkLetAnnotation, annotation, valueEq] using prepared.letParts.2.1
    have head := compileFamilyLiteral (context := { program, localKinds := functionBindings fn })
      (coreLetValueKind prepared.letParts.1 annotation) accepts valueEq
    obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      coreLetNumeric (rows := []) prepared canonical (args := []) rfl (by simp) head compiled adapted
    cases reads
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    obtain ⟨after, word, nextWitness, invoked, post, represented, extension, installed, clear, budget⟩ :=
      literalHostStep (n := n) (CoreState.related (CoreFrame.state frame)) (CoreState.budget (CoreFrame.state frame)) (by omega)
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
    simp only [List.map_nil, List.nil_append, List.cons_append]
    apply rcHostLet (slots := []) (words := []) (step := (naturalLiteralFn _).invoke)
      satisfies frame storedAt extension
      (CoreState.mk post (AllObjectFields.literal (CoreState.objects (CoreFrame.state frame)) _)
        (installed.trans (CoreState.installed (CoreFrame.state frame))) clear budget)
      ((literalDescriptors invoked).trans (descriptors.trans extension.closureDescriptors.symm))
      (relatedWord represented) imported contract parameters results .nil invoked
    intro updated nextFrame nextDescriptors
    exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame nextDescriptors
  | ctor valueEq operands allocated next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨rows, resultKind, argRows, objects, layout, head⟩ := coreConstructorRows prepared valueEq
    obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      coreLetNumeric prepared canonical argRows objects head compiled adapted
    obtain ⟨words, loaded, reprs⟩ := CoreReads.evaluate reads (CoreFrame.related frame) operands
    let fieldKinds := (rows.map Prod.snd).toArray
    have fieldSize : fieldKinds.size = words.length := by
      have argsSize := congrArg List.length argRows
      have len := reprs.length_eq
      have readsSize : slots.length = rows.length := by
        rw [argRows] at reads
        have eq : ∀ {as ss}, CoreReads fn as ss → ss.length = as.length := by
          intro as ss linked
          induction linked <;> simp_all
        simpa using eq reads
      have loadedSize := loaded.length_eq
      simp only [List.length_map] at loadedSize
      simpa [fieldKinds, readsSize] using loadedSize
    have fieldsSize := reprs.length_eq
    simp only [Array.length_toList] at fieldsSize
    have argsSize : _ = _ := congrArg List.length argRows
    simp only [Array.length_toList, List.length_map] at argsSize
    have fieldCount := fieldSize.trans fieldsSize
    have constructorLayout : ObjectConstructor _ _ :=
      ⟨layout.1, layout.2.1.trans (argsSize.trans (by simpa [fieldKinds] using fieldCount)),
        layout.2.2⟩
    obtain ⟨after, word, nextWitness, middle, boundValue, sourceStep, invoked, post, represented,
      extension, installed, clear, budget⟩ :=
      constructorHostStep (CoreState.related (CoreFrame.state frame)) constructorLayout fieldCount reprs (CoreState.budget (CoreFrame.state frame)) (by omega)
    rw [allocated] at sourceStep
    cases sourceStep
    rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
    obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
    simp only [List.append_assoc, List.cons_append]
    apply rcHostLet (step := (allocCtorFn _ fieldKinds resultKind).invoke)
      satisfies frame storedAt extension
      (CoreState.mk post (AllObjectFields.constructor (CoreState.objects (CoreFrame.state frame))
        (fun value mem => ObjectWords.objects reprs value (Array.mem_toList_iff.mpr mem)) allocated)
        (installed.trans (CoreState.installed (CoreFrame.state frame))) clear budget)
      ((constructorDescriptors (kind := .tobject) invoked).trans (descriptors.trans extension.closureDescriptors.symm))
      (relatedWord represented) imported contract
      (parameters.trans fieldSize) results loaded (by exact invoked)
    intro updated nextFrame nextDescriptors
    exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame nextDescriptors
  | proj valueEq found projected next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨valid, typed, tailReady⟩ := prepared.letParts
    have projectedValid := valueEq ▸ valid
    cases projectedValid with
    | proj _ occurs _ =>
      obtain ⟨kind, read⟩ := prepared.covers _ (List.mem_append_left _ occurs)
      obtain ⟨resultKind, annotation⟩ := letAnnotation_kind typed
      have head := compileFamilyProj (context := { program, localKinds := functionBindings fn })
        (coreLetValueKind valid annotation) valueEq read.1
      obtain ⟨slots, callee, dest, tailTape, tailBody, reads, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
        coreLetNumeric (rows := [(_, kind)]) prepared canonical rfl
          (by simpa using read) head compiled adapted
      cases reads with
      | cons indexed tail =>
        cases tail
        obtain ⟨word, loaded, related⟩ := CoreLocals.read (CoreFrame.related frame) found indexed
        obtain ⟨ref, rfl⟩ := AllObjectFields.projection (CoreState.objects (CoreFrame.state frame)) projected
        obtain ⟨result, invoked, represented⟩ := objectProjectionHostStep (CoreState.related (CoreFrame.state frame)) related projected
        rw [clearFailure_eq (CoreState.clear (CoreFrame.state frame))] at invoked
        obtain ⟨imp, imported, _, contract, parameters, results⟩ := aligned called
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
        apply rcHostLet (slots := [_]) (words := [word]) (step := (objectProjFn _).invoke)
          satisfies frame storedAt (.refl _) (CoreFrame.state frame) descriptors represented imported contract parameters results
          (.cons loaded .nil) invoked
        intro updated nextFrame nextDescriptors
        exact ih tailReady compiledTail adaptedTail nextFrame nextDescriptors
  | @caseOf runtime env cases arm final value bytes selected next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨discr, tag, lookedUp, tagged, chosen⟩ := selected
    have found : lookup env cases.discr = some discr := by
      unfold lookupValue at lookedUp
      split at lookedUp <;> simp_all
    obtain ⟨armReady, path⟩ := coreCaseNumeric prepared canonical chosen compiled adapted
    exact rcCaseRun path aligned satisfies frame found tagged
      (fun _ compiled adapted => ih armReady compiled adapted frame descriptors)
  | call valueEq operands found code nonempty bound callee next calleeIH nextIH =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨rows, argRows, reads, head⟩ := coreCallRows prepared canonical valueEq found
    obtain ⟨slots, index, dest, tailTape, tailBody, inputs, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      coreLetNumeric prepared canonical argRows reads head compiled adapted
    obtain ⟨words, loaded, represented⟩ := CoreReads.evaluate inputs (CoreFrame.related frame) operands
    obtain ⟨calleeFn, wasm, targetIndex, layout⟩ :=
      coreDeclarationLayout profile adaptedModule found code
    have same := Option.some.inj (called.symm.trans (FamilyDeclarationLayout.called layout))
    subst targetIndex
    obtain ⟨calleeBody, adaptedCallee, bodyEq⟩ := (FamilyDeclarationLayout.adapted layout)
    have calleeFrame := coreEntryFrame layout (CoreFrame.state frame) bound represented
    rw [Nat.add_assoc] at calleeFrame
    obtain ⟨after, word, nextWitness, extension, state, nextDescriptors, result, ran⟩ :=
      calleeIH (suffix := FirTalos.functionTerminal symbolic calleeFn)
        (prepareDeclaration layout source canonical found code) (FamilyDeclarationLayout.compiled layout) adaptedCallee calleeFrame descriptors
    have wordCount := represented.length_eq.trans (Array.length_toList.trans
      (bindParams_arity bound).symm)
    have returned := coreFunctionReturns layout (initial := initial) (args := words.map physical)
      (by simpa using wordCount) (bodyEq.symm ▸ ran)
    obtain ⟨updated, stored, nextFrame⟩ := CoreFrame.write frame storedAt extension state result
    obtain ⟨lastStore, finalWord, lastWitness, growth, lastState, lastDescriptors, lastValue, continued⟩ :=
      nextIH prepared.letParts.2.2 compiledTail adaptedTail nextFrame nextDescriptors
    refine ⟨lastStore, finalWord, lastWitness, extension.trans growth, lastState, lastDescriptors, lastValue, ?_⟩
    simpa only [List.append_assoc, List.cons_append] using
      wpDirectLet loaded (CoreFrame.empty frame) (CoreFrame.empty nextFrame) returned stored continued
  | add valueEq operands found external bound leftArg rightArg next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨rows, argRows, reads, head⟩ := coreCallRows prepared canonical valueEq found
    obtain ⟨slots, index, dest, tailTape, tailBody, inputs, called, storedAt, compiledTail, adaptedTail, rfl⟩ :=
      coreLetNumeric prepared canonical argRows reads head compiled adapted
    obtain ⟨words, loaded, represented⟩ := CoreReads.evaluate inputs (CoreFrame.related frame) operands
    cases represented with
    | cons left rest =>
      cases rest with
      | cons right rest =>
        cases rest
        obtain ⟨imp, imported, contract, parameters, results⟩ :=
          coreAdditionImport profile adaptedModule resolved called found external
        obtain ⟨after, word, nextWitness, extension, invoked, post, result, clear, installed, budget⟩ :=
          NatFragment.additionHostStep (CoreState.related (CoreFrame.state frame)) (CoreState.installed (CoreFrame.state frame)) left right leftArg rightArg
            (CoreState.budget (CoreFrame.state frame)) (by omega)
        rw [Nat.add_assoc, Nat.add_sub_cancel_left] at budget
        simp only [List.append_assoc, List.cons_append]
        apply rcHostLet (words := [_, _]) (step := (externalFn natAddExternalOperation .tobject).invoke)
          satisfies frame storedAt extension
          (CoreState.mk post (AllObjectFields.addition (CoreState.objects (CoreFrame.state frame)) _ _ _)
            installed clear budget)
          ((externalDescriptors invoked).trans (descriptors.trans extension.closureDescriptors.symm))
          (relatedWord result) imported contract parameters results loaded invoked
        intro updated nextFrame nextDescriptors
        exact ih prepared.letParts.2.2 compiledTail adaptedTail nextFrame nextDescriptors
  | inc found updated fits next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨occurs, tailReady⟩ := FamilyPrepared.incParts prepared
    obtain ⟨kind, read⟩ := prepared.covers _ (List.mem_append_left _ occurs)
    have operandEq := getObjectLocal (program := program) read
    obtain ⟨slot, index, restTape, restBody, indexed, called, restCompiled, restAdapted, rfl⟩ :=
      effectNumeric tailReady canonical read (compileCode_inc operandEq) compiled adapted
    obtain ⟨word, loaded, operand⟩ := CoreLocals.read (CoreFrame.related frame) found indexed
    obtain ⟨imp, imported, bounded, contract, parameters, results⟩ := aligned called
    obtain ⟨heap, invoked, post, cursor, _⟩ :=
      incrementStep_of_refines_with_capacity (CoreState.related (CoreFrame.state frame))
        operand updated fits
    have keepsBudget {n} (prior : initial.host.runtime.heap.AddressSpaceBudget n) :
        heap.AddressSpaceBudget n :=
      ⟨by simpa only [cursor] using prior.cursorPositive,
        by simpa only [cursor] using prior.endWithinAddressSpace⟩
    have budget := keepsBudget (CoreState.budget (CoreFrame.state frame))
    have installed := CoreState.installed (CoreFrame.state frame)
    simp only [List.cons_append]
    apply rcHostEffect (step := incrementStep _ _) satisfies frame
      (CoreState.mk post (fieldsAfterIncrement (CoreState.objects (CoreFrame.state frame)) updated)
        installed rfl budget)
      imported bounded contract parameters results loaded invoked
    intro nextFrame
    exact ih tailReady restCompiled restAdapted nextFrame descriptors
  | @dec _ _ _ _ _ _ _ _ _ fields _ found updated next ih =>
    intro fn scope labels tape body suffix initial locals witness reserve prepared compiled adapted frame descriptors
    obtain ⟨occurs, tailReady⟩ := FamilyPrepared.decParts prepared
    obtain ⟨kind, read⟩ := prepared.covers _ (List.mem_append_left _ occurs)
    have operandEq := getObjectLocal (program := program) read
    obtain ⟨slot, index, restTape, restBody, indexed, called, restCompiled, restAdapted, rfl⟩ :=
      effectNumeric tailReady canonical read (compileCode_dec operandEq) compiled adapted
    obtain ⟨word, loaded, operand⟩ := CoreLocals.read (CoreFrame.related frame) found indexed
    obtain ⟨imp, imported, bounded, contract, parameters, results⟩ := aligned called
    obtain ⟨heap, invoked, post, cursor, _⟩ :=
      decrementStep_of_refines_with_capacity (objectFields? := fields) (CoreState.related (CoreFrame.state frame))
        operand descriptors updated
    have keepsBudget {n} (prior : initial.host.runtime.heap.AddressSpaceBudget n) :
        heap.AddressSpaceBudget n :=
      ⟨by simpa only [cursor] using prior.cursorPositive,
        by simpa only [cursor] using prior.endWithinAddressSpace⟩
    have budget := keepsBudget (CoreState.budget (CoreFrame.state frame))
    have installed := CoreState.installed (CoreFrame.state frame)
    simp only [List.cons_append]
    apply rcHostEffect (step := decrementStep _ _ _) satisfies frame
      (CoreState.mk post (fieldsAfterDecrement (CoreState.objects (CoreFrame.state frame)) updated)
        installed rfl budget)
      imported bounded contract parameters results loaded invoked
    intro nextFrame
    exact ih tailReady restCompiled restAdapted nextFrame descriptors

def PreservesWellFormedRCExecution (program : Fir.LeanIR.ImpureProgram) (entryName : Name)
    (target : FirTalos.AdaptedModule) (hosts : ResolvedHosts) : Prop :=
  ∀ {runtime final : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {args : Array Value} {argWords : List Word32} {bytes : Nat} {value : Value}
    {decl : LCNF.Decl .impure} {code : LCNF.Code .impure} {env : Env},
    ConcreteRuntimeRel initial.host.runtime witness runtime →
    AllObjectFields runtime →
    initial.host.closureDescriptors = witness.closureDescriptors →
    initial.host.externals = natAddProvider →
    initial.host.failure? = none →
    List.Forall₂ (fun word arg => ValueRel witness .tobject (.word32 word) arg)
      argWords args.toList →
    initial.host.runtime.heap.AddressSpaceBudget bytes →
    program.findDecl? entryName = some decl →
    decl.value = .code code →
    bindParams decl.params args = .ok env →
    RCExecutionBudget program runtime env code final value bytes →
    ConcreteExportTerminatesWith hosts.env target.wasmModule entryName.toString initial
      (argWords.map (fun word => physicalOfLane (.word32 word))).reverse
      (RefinedReturnPost final value .tobject [])

/-- The production Tier 2 pipeline preserves every charged, successful
execution from related object inputs and an object-field heap. -/
theorem objectFamilyRCUniversalPreservation
    {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (accepted : ObjectFamilyRCProgram program entryName) :
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      PreservesWellFormedRCExecution program entryName target hosts := by
  obtain ⟨source, canonical⟩ := accepted
  obtain ⟨symbolic, lowered, profile⟩ := objectFamilyLowering (familySource source canonical)
  obtain ⟨target, adapted⟩ := objectFamilyAdapted profile
  obtain ⟨hosts, resolved⟩ := objectFamilyResolved profile
  refine ⟨symbolic, target, hosts, lowered, objectFamilyValidated profile, adapted, resolved, ?_⟩
  intro runtime final initial witness args words bytes value decl code env related objects descriptors installed clear
    operands budget found codeEq bound execution
  obtain ⟨fn, wasm, index, layout⟩ :=
    coreDeclarationLayout profile adapted found codeEq
  obtain ⟨body, numeric, wasmBody⟩ := (FamilyDeclarationLayout.adapted layout)
  have initialState : CoreState runtime initial witness bytes := CoreState.mk related objects installed clear budget
  have frame := coreEntryFrame layout initialState bound operands
  obtain ⟨after, word, nextWitness, _, state, _, result, ran⟩ :=
    preserveFamilyBody source canonical profile adapted resolved execution
      (reserve := 0) (suffix := FirTalos.functionTerminal symbolic fn)
      (prepareDeclaration layout source canonical found codeEq) (FamilyDeclarationLayout.compiled layout) numeric (by simpa using frame) descriptors
  have size := operands.length_eq.trans (Array.length_toList.trans
    (bindParams_arity bound).symm)
  obtain ⟨fuelBound, terminates⟩ := coreFunctionReturns layout (initial := initial)
    (args := words.map physical) (by simpa using size) (wasmBody.symm ▸ ran)
  refine ⟨index, (FamilyDeclarationLayout.exported layout), fuelBound, ?_⟩
  intro fuel enough
  obtain ⟨values, store, ran, rfl, rfl⟩ := terminates fuel enough
  exact ⟨_, _, ran, nextWitness, physical word, (CoreState.related state), (CoreState.clear state),
    physicalOfLane_related result, rfl⟩

end FirBlueprint.Targets.ObjectFamilyRCFragment
