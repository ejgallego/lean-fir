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

private theorem parameterFacts
    (canonical : ObjectFamilyRCAnnotations program) (member : decl ∈ program.decls.toList)
    {param : LCNF.Param .impure} (occurs : param ∈ decl.params.toList) :
    abiKind? param.type = .ok (some (paramKind param)) ∧
      (paramKind param).isObjectLike = true ∧
      checkedDeclarationParamKind program decl param = .ok (paramKind param) := by
  obtain ⟨kind, k⟩ := (declAnnotations canonical member).2 param occurs
  obtain ⟨abi, obj⟩ := annotationKind_sound k
  have kept := checkedParamRetained canonical member occurs
  simp [paramKind, k, abi, obj, checkedDeclarationParamKind, checkedAbiKind?, kept,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem parameterRowsExact
    (canonical : ObjectFamilyRCAnnotations program) (member : decl ∈ program.decls.toList) :
    addDeclarationParams program decl = .ok (applyLocalKindInsertions [] (parameterRows decl.params)) := by
  have go (ps : List (LCNF.Param .impure)) (mem : ∀ p ∈ ps, p ∈ decl.params.toList) (acc : LocalKinds) :
      ps.foldlM (fun acc p => do
        let kind ← checkedDeclarationParamKind program decl p
        pure (insertLocal acc p.fvarId kind)) acc =
      .ok (applyLocalKindInsertions acc (ps.map (fun p => (p.fvarId, paramKind p)))) := by
    induction ps generalizing acc with
    | nil => rfl
    | cons p rest ih =>
      simpa [List.foldlM_cons, (parameterFacts canonical member (mem p (by simp))).2.2,
        applyLocalKindInsertions, Bind.bind, Except.bind, pure, Except.pure] using
        ih (fun q occurs => mem q (List.mem_cons_of_mem _ occurs)) (insertLocal acc p.fvarId (paramKind p))
  simpa [addDeclarationParams, parameterRows] using go decl.params.toList (fun _ h => h) []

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

private inductive FamilyRuntimeOp : RuntimeOp → Prop where
  | literal (n : Nat) {kind : AbiKind} (object : kind.isObjectLike = true)
      (accepted : kind.acceptsLiteralInvariant (.nat n) = true) :
      FamilyRuntimeOp (.literal (.nat n) kind)
  | ctor {info : LCNF.CtorInfo} {fields : Array AbiKind} {kind : AbiKind}
      (layout : ObjectConstructor info fields.size) (objectFields : fields.all AbiKind.isObjectLike = true)
      (object : kind.isObjectLike = true) (accepted : (constructorKind info).refines kind = true) :
      FamilyRuntimeOp (.allocCtor info fields kind)
  | proj (index : Nat) {kind : AbiKind} (object : kind.isObjectLike = true) :
      FamilyRuntimeOp (.objectProj index kind)
  | tag : FamilyRuntimeOp .getTag
  | inc (amount : Nat) : FamilyRuntimeOp (.inc amount true)
  | dec (amount : Nat) (fields : Option Nat) : FamilyRuntimeOp (.dec amount true fields)

private theorem FamilyRuntimeOp.wellFormed {op : RuntimeOp} (valid : FamilyRuntimeOp op) :
    op.abiWellFormed = true := by
  cases valid with
  | literal _ _ accepts => exact AbiKind.acceptsLiteral_of_acceptsLiteralInvariant accepts
  | @ctor info fields kind layout objects _ refines =>
    have allFields := Array.all_eq_true'.mpr fun k member =>
      (objectKindFacts (Array.all_eq_true'.mp objects k member)).1
    simp [RuntimeOp.abiWellFormed, layout.2.1, allFields, refines]
  | proj _ object => exact (objectKindFacts object).1
  | tag | inc | dec => rfl

private inductive FamilyValueCall (program : ImpureProgram) : CallTarget → Nat → Prop where
  | runtime {op : RuntimeOp} {arity : Nat} {kind : AbiKind} (valid : FamilyRuntimeOp op)
      (params : op.signature.params.size = arity) (result : op.signature.results = #[kind])
      (object : kind.isObjectLike = true) : FamilyValueCall program (.runtime op) arity
  | named {name : Name} {arity : Nat} (valid : CoreCall program name arity) :
      FamilyValueCall program (.declaration name) arity

/-- The exact symbolic instruction forms selected by the production compiler.
`ifElse` has two terminating arms. An omitted default lowers to `unreachable`. -/
private inductive FamilyBody (program : ImpureProgram) (locals : LocalKinds)
    (available : RuntimeOp → Prop) : List Instruction → Prop where
  | ret {row : FVarId × AbiKind} (read : ObjectLocal locals row) :
      FamilyBody program locals available [.localGet row.1, .ret]
  | letCall {inputs : LocalKinds} {target : CallTarget} {result : FVarId × AbiKind}
      {tail : List Instruction} (reads : ∀ row ∈ inputs, ObjectLocal locals row)
      (call : FamilyValueCall program target inputs.length)
      (linked : CallAvailable available target)
      (store : ObjectLocal locals result)
      (next : FamilyBody program locals available tail) :
      FamilyBody program locals available (readInstructions inputs ++ [.call target, .localSet result.1] ++ tail)
  | branch {row : FVarId × AbiKind} (read : ObjectLocal locals row) (tag : UInt64) (linked : available .getTag)
      {yes no : List Instruction} (onTag : FamilyBody program locals available yes) (otherwise : FamilyBody program locals available no) :
      FamilyBody program locals available [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag,
        .i64Eq, .ifElse yes no]
  | effect {row : FVarId × AbiKind} {op : RuntimeOp} {tail : List Instruction}
      (read : ObjectLocal locals row) (valid : FamilyRuntimeOp op)
      (signature : op.signature = { params := #[.tobject], results := #[] })
      (linked : available op) (next : FamilyBody program locals available tail) :
      FamilyBody program locals available (.localGet row.1 :: .call (.runtime op) :: tail)
  | unreachable : FamilyBody program locals available [.unreachable]

private theorem compileNamedArgs {context : Context} {target : LCNF.Decl .impure}
    (canonical : ObjectFamilyRCAnnotations context.program) (member : target ∈ context.program.decls.toList) {args : Array (LCNF.Arg .impure)} {rows : LocalKinds}
    (layout : args.toList = rows.map (fun row => .fvar row.1))
    (reads : ∀ row ∈ rows, ObjectLocal context.localKinds row) (arity : args.size = target.params.size) :
    compileDeclarationArguments context target args = .ok (readInstructions rows, (rows.map Prod.snd).toArray) := by
  let step (acc : List Instruction × Array AbiKind) (pair : LCNF.Param .impure × LCNF.Arg .impure) :
      Except CompileError (List Instruction × Array AbiKind) := do
    let expected ← checkedDeclarationParamKind context.program target pair.1
    let (argument, actual) ← compileDeclarationArgument context pair.1 pair.2
    unless actual.leanCompatible expected do
      throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
    return (acc.1 ++ argument, acc.2.push actual)
  have go (ps : List (LCNF.Param .impure)) (rows : LocalKinds) (sizes : ps.length = rows.length)
      (params : ∀ p ∈ ps, p ∈ target.params.toList) (refs : ∀ row ∈ rows, ObjectLocal context.localKinds row)
      (acc : List Instruction × Array AbiKind) :
      (ps.zip (rows.map (fun row => LCNF.Arg.fvar (pu := .impure) row.1))).foldlM step acc =
        .ok (acc.1 ++ readInstructions rows, acc.2 ++ (rows.map Prod.snd).toArray) := by
    induction ps generalizing rows acc with
    | nil => cases rows <;> simp_all [readInstructions, pure, Except.pure]
    | cons p ps ih =>
      cases rows with
      | nil => simp at sizes
      | cons row rest =>
        have read := refs row (by simp)
        have facts := parameterFacts canonical member (params p (by simp))
        have compatible := coreObjectCompatible read.2 facts.2.1
        have next := ih rest (by simpa using sizes) (fun q occurs => params q (List.mem_cons_of_mem _ occurs))
          (fun other occurs => refs other (List.mem_cons_of_mem _ occurs))
          (acc.1 ++ [.localGet row.1], acc.2.push row.2)
        have arrayCons : acc.2.push row.2 ++ (rest.map Prod.snd).toArray =
            acc.2 ++ ((row :: rest).map Prod.snd).toArray := by
          apply Array.toList_inj.mp
          simp
        have head : step acc (p, .fvar row.1) = .ok (acc.1 ++ [.localGet row.1], acc.2.push row.2) := by
          simp [step, compileDeclarationArgument, compileArg, read.1, checkedAbiKind?,
            facts.1, facts.2.2, compatible,
            Bind.bind, Except.bind, pure, Except.pure]
        simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons, head, Bind.bind, Except.bind]
        rw [next, arrayCons]
        simp [readInstructions, List.append_assoc]
  have sizes : target.params.toList.length = rows.length := by simpa [arity] using congrArg List.length layout
  have next := go target.params.toList rows sizes (fun _ h => h) reads ([], #[])
  unfold compileDeclarationArguments
  rw [arity]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ← Array.foldlM_toList, Array.toList_zip, layout]
  simpa only [List.nil_append, Array.empty_append] using next

private theorem compiledValue (canonical : ObjectFamilyRCAnnotations program)
    {context : Context} (ctx : context.program = program) {binder : LCNF.LetDecl .impure}
    (valid : CoreLet program scope binder.value) (typed : checkLetAnnotation binder = true)
    (covers : Covers context.localKinds scope.vars) :
    ∃ (inputs : LocalKinds) (target : CallTarget),
      (∀ row ∈ inputs, ObjectLocal context.localKinds row) ∧
      FamilyValueCall program target inputs.length ∧
      compileLetValue context binder = .ok (readInstructions inputs ++ [.call target]) := by
  obtain ⟨kind, h⟩ := letAnnotation_kind typed
  have obj := (annotationKind_sound h).2
  have lane := coreLetValueKind valid h
  cases value : binder.value with
  | lit literal =>
    rw [value] at valid
    cases valid with
    | literal n =>
      have accepts : kind.acceptsLiteralInvariant (.nat n) = true := by simpa [checkLetAnnotation, h, value] using typed
      exact ⟨[], _, by simp, .runtime (.literal n obj accepts) rfl rfl obj, compileFamilyLiteral lane accepts value⟩
  | ctor info args =>
    rw [value] at valid
    cases valid with
    | ctor layout fields =>
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows fields covers
      have sizes : args.size = rows.length := by simpa using congrArg List.length argLayout
      have fieldSize : ((rows.map Prod.snd).toArray).size = rows.length := by simp
      have objectFields : ((rows.map Prod.snd).toArray).all AbiKind.isObjectLike = true := by
        simp only [← Array.all_toList, List.all_map, List.all_eq_true]
        exact fun row member => (reads row member).2
      have accepts : (constructorKind info).refines kind = true := by simpa [checkLetAnnotation, h, value] using typed
      have runtime : FamilyRuntimeOp (.allocCtor info (rows.map Prod.snd).toArray kind) :=
        .ctor (by simpa only [fieldSize, ← sizes] using layout) objectFields obj accepts
      have call := FamilyValueCall.runtime (program := program) runtime
        (by simpa only [RuntimeOp.signature] using fieldSize) rfl obj
      exact ⟨rows, _, reads, call,
        compileFamilyCtor lane value layout (compileArgsFromRows argLayout reads)⟩
  | oproj index id =>
    rw [value] at valid
    cases valid with
    | proj _ occurs _ =>
      obtain ⟨operandKind, read⟩ := covers id occurs
      exact ⟨[(id, operandKind)], _, by simpa using read, .runtime (.proj index obj) rfl rfl obj,
        compileFamilyProj lane value read.1⟩
  | fap name args =>
    rw [value] at valid
    cases valid with
    | call called operands =>
      obtain ⟨target, found, nonempty, arity⟩ := callTarget called
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows operands covers
      have sizes : args.size = rows.length := by simpa using congrArg List.length argLayout
      have ctxAnnotations : ObjectFamilyRCAnnotations context.program := ctx ▸ canonical
      have ctxMember : target ∈ context.program.decls.toList := ctx ▸ targetMember found
      exact ⟨rows, _, reads, .named (sizes ▸ called), compileFamilyCall lane value (ctx ▸ found) nonempty
        (compileNamedArgs ctxAnnotations ctxMember argLayout reads arity)⟩
  | _ => rw [value] at valid; cases valid

private theorem compileFamilyCaseTable {context : Context} {id : FVarId} {kind : AbiKind}
    (discr : ObjectLocal context.localKinds (id, kind)) {alts : List (LCNF.Alt .impure)}
    (table : CoreCaseTable alts)
    (compiled : ∀ alt ∈ alts, ∃ body, compileCode context alt.getCode = .ok body ∧
      FamilyBody context.program context.localKinds (fun _ => True) body) :
    ∃ fallback body, compileCaseFallback context alts = .ok fallback ∧
      compileCaseChain context id alts fallback = .ok body ∧ FamilyBody context.program context.localKinds (fun _ => True) body := by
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
        ih table.2 fun other mem => compiled other (List.mem_cons_of_mem _ mem)
      refine ⟨fallback, _, ?_, compileCoreCaseArm (compilerCaseMode discr) table.1 compiledYes compiledNo,
        .branch discr _ trivial yesBody noBody⟩
      simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using compiledFallback
    | default arm =>
      rw [CoreCaseTable] at table
      subst rest
      obtain ⟨body, compiledArm, valid⟩ := compiledArm
      exact ⟨body, body,
        by simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode] using compiledArm,
        by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure], valid⟩
    | alt _ _ _ impossible => nomatch impossible

/-- Compile a case table once its branches have compiled in the same context. -/
private theorem compileFamilyCases {context : Context} {cases : LCNF.Cases .impure} {kind : AbiKind}
    (discr : ObjectLocal context.localKinds (cases.discr, kind)) (table : CoreCaseTable cases.alts.toList)
    (branches : ∀ alt ∈ cases.alts.toList, ∃ body, compileCode context alt.getCode = .ok body ∧
      FamilyBody context.program context.localKinds (fun _ => True) body) :
    ∃ body, compileCode context (.cases cases) = .ok body ∧ FamilyBody context.program context.localKinds (fun _ => True) body := by
  obtain ⟨_, body, fallback, chain, valid⟩ := compileFamilyCaseTable discr table branches
  exact ⟨body, compileCode_cases fallback chain, valid⟩

/-- The exact body and call structure, relative to a compiler local table that
covers parameters and all let binders. -/
private theorem compileFamilyBody (canonical : ObjectFamilyRCAnnotations program)
    {context : Context} (ctx : context.program = program) (valid : CoreCode program scope code)
    (typed : checkAnnotations code = true)
    (covers : ∀ id, id.name ∈ scope.vars ++ (codeBinders code).map (·.name) →
      ∃ kind, ObjectLocal context.localKinds (id, kind)) :
    ∃ body, compileCode context code = .ok body ∧ FamilyBody context.program context.localKinds (fun _ => True) body := by
  induction valid with
  | ret member =>
    obtain ⟨kind, read⟩ := covers _ (List.mem_append_left _ member)
    exact ⟨_, compileCoreReturn read.1, .ret read⟩
  | @letBind scope binder tail value _ ih =>
    obtain ⟨annotation, next⟩ := annotationsLet typed
    obtain ⟨inputs, target, reads, call, head⟩ := compiledValue canonical ctx value annotation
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
      .effect read (.inc amount) rfl trivial valid⟩
  | @dec scope id amount fields tail occurs _ ih =>
    obtain ⟨kind, read⟩ := covers id (List.mem_append_left _ occurs)
    obtain ⟨body, compiled, valid⟩ := ih (by simpa [checkAnnotations] using typed)
      (by simpa [codeBinders] using covers)
    exact ⟨_, compileCode_dec (objectKind := kind) (by simp [getLocal, read.1]) compiled,
      .effect read (.dec amount fields) rfl trivial valid⟩

private theorem collectedRows (canonical : ObjectFamilyRCAnnotations program)
    (valid : CoreCode program scope code) (typed : checkAnnotations code = true) :
    ∃ raw updates, collectLocalKindInsertions code = .ok raw ∧
      collectEffectiveLocalKindUpdates program code = .ok updates ∧
      raw.map (·.1.name) = (codeBinders code).map (·.name) ∧
      (∀ row ∈ raw, row.2.isObjectLike = true) ∧ ∀ row ∈ updates, row.2.isObjectLike = true := by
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

private theorem parameterRows_objects (canonical : ObjectFamilyRCAnnotations program)
    (member : decl ∈ program.decls.toList) :
    ∀ row ∈ parameterRows decl.params, row.2.isObjectLike = true := by
  intro row mem
  obtain ⟨p, present, rfl⟩ := List.mem_map.mp mem
  obtain ⟨kind, hk⟩ := (declAnnotations canonical member).2 p present
  simp [paramKind, hk, (annotationKind_sound hk).2]

/-- The selected declaration ABI and its exact symbolic body. The compiler may
refine result/local lanes within the object family while retaining binders. -/
private structure FamilyFunction (program : ImpureProgram) (decl : LCNF.Decl .impure) (fn : Function) : Prop where
  name : fn.name = decl.name
  params : fn.params = (parameterRows decl.params).toArray
  locals : (fn.locals.toList.map (·.fst.name)) =
    match decl.value with
    | .code body => (codeBinders body).map (·.name)
    | .extern _ => []
  distinctLocals : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup
  objectLocals : ∀ row ∈ (fn.params ++ fn.locals).toList, row.2.isObjectLike = true
  result : ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ fn.results = #[kind] ∧
    kind.isObjectLike = true
  instructions : FamilyBody program (fn.params ++ fn.locals).toList (fun _ => True) fn.body

private theorem lowerFamilyDeclaration (source : CoreProgram program entryName)
    (canonical : ObjectFamilyRCAnnotations program) (member : decl ∈ program.decls.toList)
    {body : LCNF.Code .impure} (value : decl.value = .code body) :
    ∃ fn, lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn) ∧ FamilyFunction program decl fn := by
  have valid := source.declarations decl member
  let params := parameterRows decl.params
  let binders := codeBinders body
  have unique : ((paramIds decl.params ++ binders).map (·.name)).Nodup := by
    simpa only [declBinders, value] using valid.2.1
  have uniqueBody : (binders.map (·.name)).Nodup := by
    rw [List.map_append, List.nodup_append] at unique
    exact unique.2.1
  have paramRows : addDeclarationParams program decl = .ok params.reverse := by
    rw [parameterRowsExact canonical member, insertDistinctRows params]
    simpa [params, parameterRows_names] using uniqueParams valid
  have bodyValid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
    by simpa only [value] using valid.2.2
  obtain ⟨raw, updates, rawEq, effective, rawNames, rawObjects, objects⟩ :=
    collectedRows canonical bodyValid (checkedCode canonical member value)
  have rawLocals : collectLocals [] body = .ok raw.reverse := by
    simp [collectLocals, rawEq, insertDistinctRows raw (rawNames ▸ uniqueBody),
      Bind.bind, Except.bind, pure, Except.pure]
  let refined := applyEffectiveLocalKindUpdates raw.reverse updates
  have refinedLocals : refineNamedCallLocalKinds program raw.reverse body = .ok refined := by
    simp [refineNamedCallLocalKinds, effective, refined, Bind.bind, Except.bind, pure, Except.pure]
  let locals := params ++ refined.reverse
  have allObjects : ∀ row ∈ locals, row.2.isObjectLike = true := by
    intro row present
    rcases List.mem_append.mp present with param | bodyMember
    · exact parameterRows_objects canonical member row param
    · exact allObjectUpdates _ _ (fun row mem => rawObjects row (List.mem_reverse.mp mem))
        objects row (List.mem_reverse.mp bodyMember)
  have bodyNames : refined.reverse.map (·.fst.name) = binders.map (·.name) := by
    rw [List.map_reverse, applyEffectiveLocalKindUpdates_names, List.map_reverse, List.reverse_reverse]
    exact rawNames
  have names : locals.map (·.fst.name) = (paramIds decl.params ++ binders).map (·.name) := by
    simp [locals, params, List.map_append, bodyNames, parameterRows_names]
  let context : Context := { program, localKinds := locals, cachedDeclarations := #[] }
  obtain ⟨instructions, compiled, coreBody⟩ := compileFamilyBody canonical (context := context) rfl
    bodyValid (checkedCode canonical member value)
    (fun id mem => lookupObjectRow locals allObjects id (by simpa [names] using mem))
  obtain ⟨result, selected, objectResult⟩ := coreResultKind canonical member
  let fn : Function := {
    name := decl.name
    params := params.toArray
    locals := refined.reverse.toArray
    results := #[result]
    body := instructions }
  have fnLocals : (fn.params ++ fn.locals).toList = locals := by simp [fn, locals]
  refine ⟨fn, ?_, ⟨rfl, rfl, ?_, ?_, ?_, ⟨result, selected, rfl, objectResult⟩, ?_⟩⟩
  · simp only [lowerDeclWithClosureCandidates, value, paramRows, rawLocals, refinedLocals,
      List.reverse_reverse, selected, Bind.bind, Except.bind, pure, Except.pure]
    have emitted : compileCode { program, localKinds := locals } body = .ok instructions := compiled
    rw [emitted]
  · simpa only [fn, value, List.toList_toArray] using bodyNames
  · simpa only [fnLocals, names] using unique
  · simpa only [fnLocals] using allObjects
  · simpa only [fnLocals] using coreBody

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

private def RuntimeIndexGood (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  state.1.toList.Nodup ∧ (∀ op ∈ state.1, FamilyRuntimeOp op) ∧
    (∀ op, state.2.contains op = true ↔ op ∈ state.1)

private theorem collectRuntimeStep (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : RuntimeIndexGood state)
    {op : RuntimeOp} (valid : FamilyRuntimeOp op) :
    let next := collectInstruction state (.call (.runtime op))
    RuntimeIndexGood next ∧ (∀ other ∈ state.1, other ∈ next.1) ∧ op ∈ next.1 := by
  rw [collectInstruction]
  split
  · rename_i present
    exact ⟨ok, fun _ h => h, (ok.2.2 op).mp present⟩
  · rename_i missing
    have fresh : op ∉ state.1 := fun mem => missing ((ok.2.2 op).mpr mem)
    refine ⟨⟨?_, ?_, ?_⟩, fun other member => Array.mem_push.mpr (Or.inl member),
      Array.mem_push.mpr (Or.inr rfl)⟩
    · rw [Array.toList_push, List.nodup_append]
      refine ⟨ok.1, by simp, ?_⟩
      intro other member last lastMem equal
      have lastEq : last = op := by simpa using lastMem
      exact fresh (Array.mem_toList_iff.mp ((equal.trans lastEq) ▸ member))
    · intro other member
      rcases Array.mem_push.mp member with prev | rfl
      · exact ok.2.1 other prev
      · exact valid
    · intro other
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, ok.2.2, Array.mem_push]
      simp only [beq_iff_eq]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)

private theorem coreBodyMono {locals : LocalKinds} {instructions : List Instruction} {haveOp haveMore : RuntimeOp → Prop}
    (valid : FamilyBody program locals haveOp instructions) (sub : ∀ op, haveOp op → haveMore op) :
    FamilyBody program locals haveMore instructions := by
  induction valid with
  | ret read => exact .ret read
  | letCall reads call linked store _ ih =>
    refine .letCall reads call ?_ store ih
    cases call with
    | runtime _ _ _ => exact sub _ linked
    | named _ => trivial
  | branch read tag linked _ _ yes no => exact .branch read tag (sub _ linked) yes no
  | effect read valid sig linked _ ih => exact .effect read valid sig (sub _ linked) ih
  | unreachable => exact .unreachable

private theorem collectFamilyBody {locals : LocalKinds} {instructions : List Instruction}
    (valid : FamilyBody program locals (fun _ => True) instructions)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : RuntimeIndexGood state) :
    let next := instructions.foldl collectInstruction state
    RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧ FamilyBody program locals (· ∈ next.1) instructions := by
  induction valid generalizing state with
  | ret read =>
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .ret read⟩
  | unreachable =>
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .unreachable⟩
  | @letCall inputs target result tail reads call _ store _ ih =>
    simp only [List.foldl_append, collectReads, List.foldl_cons, List.foldl_nil]
    let next := collectInstruction state (.call target)
    have added : RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧
        CallAvailable (· ∈ next.1) target := by
      cases call with
      | runtime valid _ _ _ => exact collectRuntimeStep state ok valid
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
  | @branch row read tag _ yes no _ _ ihYes ihNo =>
    let next := collectInstruction state (.call (.runtime .getTag))
    obtain ⟨tagValid, retains, tagPresent⟩ := collectRuntimeStep state ok .tag
    obtain ⟨yesOk, keepsTag, yesBody⟩ := ihYes next tagValid
    obtain ⟨noOk, keepsYes, noBody⟩ := ihNo (yes.foldl collectInstruction next) yesOk
    have out : RuntimeIndexGood (no.foldl collectInstruction (yes.foldl collectInstruction next)) ∧
        (∀ op ∈ state.1, op ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1) ∧
        FamilyBody program locals (· ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1)
          [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag, .i64Eq, .ifElse yes no] :=
      ⟨noOk, fun op mem => keepsYes op (keepsTag op (retains op mem)),
        .branch read tag (keepsYes _ (keepsTag _ tagPresent)) (coreBodyMono yesBody keepsYes) noBody⟩
    simpa only [next, List.foldl_cons, List.foldl_nil, collectInstruction] using out

  | @effect row op tail read valid sig _ _ ih =>
    let next := collectInstruction state (.call (.runtime op))
    obtain ⟨good, retains, present⟩ := collectRuntimeStep state ok valid
    obtain ⟨done, grows, rest⟩ := ih next good
    have skip : collectInstruction state (.localGet row.1) = state := by simp [collectInstruction]
    simp only [List.foldl_cons, skip]
    exact
      (show RuntimeIndexGood (tail.foldl collectInstruction next) ∧
        (∀ op ∈ state.1, op ∈ (tail.foldl collectInstruction next).1) ∧
        FamilyBody program locals (· ∈ (tail.foldl collectInstruction next).1)
          (.localGet row.1 :: .call (.runtime op) :: tail) from
        ⟨done, fun op mem => grows op (retains op mem),
          .effect read valid sig (grows op present) rest⟩)

private theorem collectFamilyFunctions {functions : Array Function}
    (valid : ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, FamilyFunction program d fn) :
    (collectRuntimeOps functions).toList.Nodup ∧
      (∀ op ∈ collectRuntimeOps functions, FamilyRuntimeOp op) ∧
      ∀ fn ∈ functions, FamilyBody program (fn.params ++ fn.locals).toList (· ∈ collectRuntimeOps functions) fn.body := by
  have go (fns : List Function) (facts : ∀ fn ∈ fns,
      FamilyBody program (fn.params ++ fn.locals).toList (fun _ => True) fn.body)
      (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : RuntimeIndexGood state) :
      let out := fns.foldl (fun s fn => fn.body.foldl collectInstruction s) state
      RuntimeIndexGood out ∧ (∀ op ∈ state.1, op ∈ out.1) ∧
        ∀ fn ∈ fns, FamilyBody program (fn.params ++ fn.locals).toList (· ∈ out.1) fn.body := by
    induction fns generalizing state with
    | nil => exact ⟨ok, fun _ mem => mem, by simp⟩
    | cons fn rest ih =>
      obtain ⟨good, keeps, head⟩ := collectFamilyBody (facts fn (by simp)) state ok
      obtain ⟨restGood, restKeeps, tail⟩ := ih
        (fun f mem => facts f (List.mem_cons_of_mem _ mem)) _ good
      refine ⟨restGood, fun op mem => restKeeps op (keeps op mem), ?_⟩
      intro f member
      rcases List.mem_cons.mp member with rfl | mem
      · exact coreBodyMono head restKeeps
      · exact tail f mem
  have result := go functions.toList (fun fn mem =>
    ((valid fn (Array.mem_toList_iff.mp mem)).choose_spec.2).instructions)
    (#[], Std.HashSet.emptyWithCapacity functions.size) (by simp [RuntimeIndexGood])
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, Array.size_empty, Nat.zero_add]
  exact ⟨result.1.1, result.1.2.1, fun fn member => result.2.2 fn (Array.mem_toList_iff.mpr member)⟩

private theorem FamilyRuntimeOp.noClosureTarget {op : RuntimeOp} (valid : FamilyRuntimeOp op) :
    op.closureTarget? = none := by cases valid <;> rfl

private theorem FamilyRuntimeOp.noClosureDescriptor {op : RuntimeOp} (valid : FamilyRuntimeOp op) :
    op.closureDescriptor? = none := by cases valid <;> rfl

private theorem loweredExternals (source : CoreProgram program entryName) (canonical : ObjectFamilyRCAnnotations program) :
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
        have imp := externalImportCore (show FirBlueprint.Contracts.CoreFragment.CoreDecl program hd from
          by simpa [CoreDecl, FirBlueprint.Contracts.CoreFragment.CoreDecl, value] using source.declarations hd mem) (externAnnotations canonical mem value) value
        have head : emit hd = .ok (some additionImport) := by simp [emit, value, imp, pure, Except.pure]
        simp [List.filterMapM_cons, head, next, isCodeDecl, value, Bind.bind, Except.bind, pure, Except.pure]
  change program.decls.filterMapM emit = _
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, go _ (fun _ h => h)]
  apply congrArg Except.ok
  apply Array.toList_inj.mp
  simp [coreExternalImports]

private theorem loweredFunctions (source : CoreProgram program entryName) (canonical : ObjectFamilyRCAnnotations program) :
    ∃ functions,
      program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok functions ∧
      functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name) ∧
      ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ FamilyFunction program d fn := by
  have go (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ (fns : List Function), ds.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok fns ∧
        fns.map (·.name) = (ds.filter isCodeDecl).map (·.name) ∧
        ∀ fn ∈ fns, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ FamilyFunction program d fn := by
    induction ds with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons d rest ih =>
      obtain ⟨fns, lowered, names, facts⟩ := ih (fun item mem => members item (List.mem_cons_of_mem _ mem))
      cases value : d.value with
      | extern _ => exact ⟨fns, by simp [lowerDeclWithClosureCandidates, value, lowered,
          Bind.bind, Except.bind, pure, Except.pure], by simpa [isCodeDecl, value] using names, facts⟩
      | code _ =>
        have present := members d (by simp)
        obtain ⟨fn, compiled, profile⟩ := lowerFamilyDeclaration source canonical present value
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
private structure FamilyModule (program : ImpureProgram) (symbolic : Fir.Wasm.Module) : Prop where
  shape : symbolic = coreSymbolicModule program symbolic.functions
  names : symbolic.functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name)
  functions : ∀ fn ∈ symbolic.functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ FamilyFunction program d fn
  operationsUnique : symbolic.runtimeOperations.toList.Nodup
  operations : ∀ op ∈ symbolic.runtimeOperations, FamilyRuntimeOp op
  bodies : ∀ fn ∈ symbolic.functions,
    FamilyBody program (fn.params ++ fn.locals).toList (· ∈ symbolic.runtimeOperations) fn.body

/-- Exact, cache-free symbolic lowering, including the compiler's declaration
and first-use runtime import order. -/
private theorem objectFamilyLowering (source : CoreProgram program entryName) (canonical : ObjectFamilyRCAnnotations program) :
    ∃ symbolic, lowerSupported program = .ok symbolic ∧ FamilyModule program symbolic := by
  obtain ⟨fns, functions, names, facts⟩ := loweredFunctions source canonical
  obtain ⟨unique, operations, bodies⟩ := collectFamilyFunctions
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
  refine ⟨coreSymbolicModule program fns, ?_, ⟨rfl, names, facts, unique, operations, bodies⟩⟩
  simp only [lowerSupported, validateCoreSupported canonical.2, lower, lowerWithClosureTargetFilter,
    coreCacheEmpty source, functions, show (none : Option (Array Name)).map
      (fun names => program.decls.filter fun d => names.contains d.name) = none from rfl,
    wellFormed, noTargets, noDescriptors, coreSymbolicModule,
    ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern Array.filterMapM _ program.decls
    tactic =>
      apply Eq.trans ?_ imported
      congr 1

/-! ## Symbolic validation and the concrete host interface -/

private theorem layoutImports (profile : FamilyModule program symbolic) :
    symbolic.imports = symbolic.runtimeOperations.mapIdx runtimeImport ++ coreExternalImports program := by
  have ops := congrArg Fir.Wasm.Module.runtimeOperations profile.shape
  have imports := congrArg Fir.Wasm.Module.imports profile.shape
  rw [ops]
  exact imports

private theorem layoutExports (profile : FamilyModule program symbolic) :
    symbolic.exports = symbolic.functions.map (·.name) :=
  congrArg Fir.Wasm.Module.exports profile.shape

private theorem importedRuntime (profile : FamilyModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, symbolic.imports[i]? = some (runtimeImport i op) := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  refine ⟨i, ?_⟩
  simp [layoutImports profile, Array.getElem?_append_left, hi]

private theorem runtimeImportName (a b : RuntimeOp) (ha : FamilyRuntimeOp a) (hb : FamilyRuntimeOp b)
    {i j : Nat} (name : (runtimeImport i a).itemName = (runtimeImport j b).itemName) : i = j := by
  cases ha <;> cases hb <;>
    first
    | simpa [runtimeImport, RuntimeOp.stem, String.append_assoc, Nat.toString_eq_repr, Nat.repr_inj] using name
    | solve
      | have secondChar := congrArg (fun s : String => s.toList[1]?) name
        simp [runtimeImport, RuntimeOp.stem, String.toList_append, toString] at secondChar
    | solve
      | have firstChar := congrArg (fun s : String => s.toList.head?) name
        simp [runtimeImport, RuntimeOp.stem, String.toList_append, toString] at firstChar

private theorem runtimeNamesNodup (ops : Array RuntimeOp) (valid : ∀ op ∈ ops, FamilyRuntimeOp op) :
    ((ops.mapIdx runtimeImport).toList.map (fun imp => (imp.moduleName, imp.itemName))).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj same
  have hi' : i < ops.size := by simpa using hi
  have hj' : j < ops.size := by simpa using hj
  apply runtimeImportName ops[i] ops[j] (valid _ (Array.getElem_mem hi')) (valid _ (Array.getElem_mem hj'))
  simpa only [List.getElem_map, Array.getElem_toList, Array.getElem_mapIdx] using congrArg Prod.snd same

private theorem coreNamesNodup (source : CoreProgram program entryName) :
    (program.decls.toList.map (·.name)).Nodup := by
  simpa only [List.nodup_iff_pairwise_ne, List.pairwise_map, Fir.LeanIR.Program.NamesUnique] using source.namesUnique

private theorem sameDeclaration (source : CoreProgram program entryName)
    {left right : LCNF.Decl .impure} (leftMem : left ∈ program.decls.toList)
    (rightMem : right ∈ program.decls.toList) (nameEq : left.name = right.name) : left = right := by
  have go (decls : List (LCNF.Decl .impure)) (unique : (decls.map (·.name)).Nodup)
      (leftMem : left ∈ decls) (rightMem : right ∈ decls) : left = right := by
    induction decls with
    | nil => simp at leftMem
    | cons h t ih =>
      rw [List.map_cons, List.nodup_cons] at unique
      rcases List.mem_cons.mp leftMem with rfl | l <;> rcases List.mem_cons.mp rightMem with rfl | r
      · rfl
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨right, r, nameEq.symm⟩))
      · exact False.elim (unique.1 (List.mem_map.mpr ⟨left, l, nameEq⟩))
      · exact ih unique.2 l r
  exact go _ (coreNamesNodup source) leftMem rightMem

private theorem externalName (source : CoreProgram program entryName) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (ext : isCodeDecl d = false) :
    d.name = ``Nat.add ∧ d.params.size = 2 := by
  cases val : d.value with
  | code _ => simp [isCodeDecl, val] at ext
  | extern _ => simpa only [val] using (source.declarations d member).2.2

private theorem externalRows (source : CoreProgram program entryName) :
    coreExternalImports program = #[] ∨ coreExternalImports program = #[additionImport] := by
  let ds := program.decls.toList.filter (fun d => !isCodeDecl d)
  have names : ∀ d ∈ ds, (d : LCNF.Decl .impure).name = ``Nat.add := by
    intro d mem
    simp only [ds, List.mem_filter] at mem
    exact (externalName source mem.1 (by simpa using mem.2)).1
  have nodup : (ds.map (·.name)).Nodup :=
    ((List.filter_sublist ..).map _).nodup (coreNamesNodup source)
  have entries : (coreExternalImports program).toList = ds.map (fun _ => additionImport) := by
    simp [coreExternalImports, ds]
  cases eq : ds with
  | nil => exact Or.inl (Array.toList_inj.mp (by simpa [eq] using entries))
  | cons d rest =>
    cases rest with
    | nil => exact Or.inr (Array.toList_inj.mp (by simpa [eq] using entries))
    | cons e rest =>
      rw [eq, List.map_cons, List.nodup_cons] at nodup
      have dName := names d (by simp [eq])
      have eName := names e (by simp [eq])
      exact False.elim (nodup.1 (by simp [dName, eName]))

private theorem shapeDeclNames (source : CoreProgram program entryName) (profile : FamilyModule program symbolic) :
    ((symbolic.imports.filterMap (·.declaration?)) ++ symbolic.functions.map (·.name)).toList.Nodup := by
  have names : (coreExternalImports program).toList.filterMap (·.declaration?) =
      (program.decls.toList.filter (fun d => !isCodeDecl d)).map (·.name) := by
    simp only [coreExternalImports, Array.toList_map, Array.toList_filter,
      List.filterMap_map, Function.comp_def]
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr rfl
    intro d member
    have ext := List.mem_filter.mp member
    rw [(externalName source ext.1 (by simpa using ext.2)).1]
    rfl
  have runtime : (symbolic.runtimeOperations.mapIdx runtimeImport).toList.filterMap (·.declaration?) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro imp member
    obtain ⟨i, _, rfl⟩ := runtimeKeyMember (Array.mem_toList_iff.mp member)
    rfl
  simp only [layoutImports profile, Array.toList_append, Array.toList_filterMap,
    List.filterMap_append, Array.toList_map, runtime, List.nil_append, names, profile.names]
  rw [List.nodup_append]
  have unique := coreNamesNodup source
  refine ⟨((List.filter_sublist ..).map _).nodup unique, ((List.filter_sublist ..).map _).nodup unique, ?_⟩
  intro x hx y hy eq
  obtain ⟨d, md, dx⟩ := List.mem_map.mp hx
  obtain ⟨e, me, ey⟩ := List.mem_map.mp hy
  have head := List.mem_filter.mp md
  have tail := List.mem_filter.mp me
  have same := sameDeclaration source head.1 tail.1 (dx.trans (eq.trans ey.symm))
  simp [same, tail.2] at head

private theorem validateCoreOperations (ops : List RuntimeOp) (typed : ∀ op ∈ ops, FamilyRuntimeOp op)
    (offset : Nat) : validateOperations ops offset = .ok () := by
  induction ops generalizing offset with
  | nil => rfl
  | cons op rest ih =>
    have noClosure : op.isClosure = false := by cases typed op (by simp) <;> rfl
    simp only [validateOperations, (typed op (by simp)).wellFormed, noClosure,
      Bool.false_eq_true, ↓reduceIte]
    exact ih (fun op mem => typed op (List.mem_cons_of_mem _ mem)) _

private theorem coreShape (source : CoreProgram program entryName) (profile : FamilyModule program symbolic) :
    validateModuleShapeWithIndex symbolic.checkIndex symbolic = .ok () := by
  let ops := symbolic.runtimeOperations
  let funcs := symbolic.functions
  have ext := externalRows source
  have keys : (symbolic.imports.map (·.key)).toList.Nodup := by
    rw [layoutImports profile]
    rcases ext with ext | ext
    · rw [ext, Array.append_empty]
      have extended := importKeysNodup ops profile.operationsUnique
      simpa only [Array.map_append, Array.toList_append, List.nodup_append] using
        (List.nodup_append.mp (by simpa only [Array.map_append, Array.toList_append] using extended)).1
    · rw [ext]
      exact importKeysNodup ops profile.operationsUnique
  have names : (symbolic.imports.map (fun imp => (imp.moduleName, imp.itemName))).toList.Nodup := by
    rw [layoutImports profile]
    rcases ext with ext | ext
    · rw [ext, Array.append_empty, Array.toList_map]
      exact runtimeNamesNodup ops profile.operations
    · rw [ext]
      simp only [Array.map_append, Array.toList_append, Array.toList_map, List.nodup_append]
      refine ⟨runtimeNamesNodup ops profile.operations, by simp, ?_⟩
      intro name member other otherMem eq
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp member
      obtain ⟨i, _, rfl⟩ := runtimeKeyMember (Array.mem_toList_iff.mp rowMem)
      have extName : other = (additionImport.moduleName, additionImport.itemName) := by simpa using otherMem
      have impossible : "fir" = "lean.extern" := congrArg Prod.fst (eq.trans extName)
      exact (by decide : "fir" ≠ "lean.extern") impossible
  have functionsUnique : (funcs.map Function.name).toList.Nodup := by
    rw [Array.toList_map, profile.names]
    exact ((List.filter_sublist ..).map _).nodup (coreNamesNodup source)
  have moduleDecls := noDuplicate _ (shapeDeclNames source profile)
  have importsUnique := noDuplicate _ keys
  have importNames := noDuplicate _ names
  have fnUnique := noDuplicate _ functionsUnique
  have prefixCheck : validateImportPrefix (ops.mapIdx runtimeImport).toList symbolic.imports.toList 0 = .ok () := by
    have eq : (ops.mapIdx runtimeImport).toList =
        ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
      apply List.ext_getElem <;> simp [List.getElem_zipIdx]
    rw [layoutImports profile, Array.toList_append, eq]
    exact checkedImportPrefix _ _ (ext.imp (congrArg Array.toList) (congrArg Array.toList)) 0 0
  have opChecks := validateCoreOperations ops.toList (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) 0
  have collected : symbolic.runtimeOperations = collectRuntimeOps symbolic.functions :=
    congrArg Fir.Wasm.Module.runtimeOperations profile.shape
  have dispatch : symbolic.closureDispatch = #[] := congrArg Fir.Wasm.Module.closureDispatch profile.shape
  have descriptors : symbolic.closureDescriptors = #[] := congrArg Fir.Wasm.Module.closureDescriptors profile.shape
  have memory : symbolic.memory = none := congrArg Fir.Wasm.Module.memory profile.shape
  have segments : symbolic.dataSegments = #[] := congrArg Fir.Wasm.Module.dataSegments profile.shape
  have globals : symbolic.globals = #[] := congrArg Fir.Wasm.Module.globals profile.shape
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have ownExports : ∀ name ∈ funcs.map Function.name, (hashSetOfArray (funcs.map Function.name)).contains name = true := by
    intro name mem
    unfold hashSetOfArray
    rw [← Array.foldl_toList]
    have go (xs : List Name) (seen : Std.HashSet Name)
        (found : name ∈ xs ∨ seen.contains name = true) :
        (xs.foldl (fun seen name => seen.insert name) seen).contains name = true := by
      induction xs generalizing seen with
      | nil => simpa using found
      | cons hd tail ih =>
        apply ih
        rcases found with member | present
        · rcases List.mem_cons.mp member with rfl | tailMember
          · exact Or.inr (by simp)
          · exact Or.inl tailMember
        · exact Or.inr (by simp [Std.HashSet.contains_insert, present])
    exact go _ _ (Or.inl (Array.mem_toList_iff.mpr mem))
  have ordered : (symbolic.runtimeOperations == collectRuntimeOps symbolic.functions) = true := by rw [← collected]; simp
  dsimp only [ops, funcs] at fnUnique opChecks prefixCheck
  simp only [validateModuleShapeWithIndex, dispatch, descriptors, memory, segments, globals, init,
    layoutExports profile, fnUnique, moduleDecls, importsUnique, importNames, ordered, opChecks, prefixCheck,
    show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    show firstDuplicateIndexed? (#[] : Array (Array AbiKind)) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn symbolic.runtimeOperations PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply forIn_ok
      intro op mem
      have valid := profile.operations op (Array.mem_toList_iff.mp mem)
      simp only [valid.noClosureTarget, valid.noClosureDescriptor]
  simp only []
  conv_lhs =>
    pattern (forIn (symbolic.functions.map Function.name) PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply forIn_ok
      intro name mem
      have known := ownExports name (Array.mem_toList_iff.mp mem)
      exact ite_eq_left known
  rfl

private theorem importOfExtern (profile : FamilyModule program symbolic) {d : LCNF.Decl .impure}
    (member : d ∈ program.decls.toList) (isExtern : isCodeDecl d = false) :
    additionImport ∈ symbolic.imports := by
  rw [layoutImports profile]
  apply Array.mem_append.mpr
  right
  apply Array.mem_map.mpr
  exact ⟨d, Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp member, by simp [isExtern]⟩, rfl⟩

private theorem importedDecl (profile : FamilyModule program symbolic) {row : Fir.Wasm.Import} {name : Name}
    (member : row ∈ symbolic.imports) (named : row.declaration? = some name) :
    row = additionImport ∧ name = ``Nat.add ∧
      ∃ d ∈ program.decls.toList, !isCodeDecl d = true := by
  rw [layoutImports profile, Array.mem_append] at member
  rcases member with rowMem | external
  · obtain ⟨i, _, rfl⟩ := runtimeKeyMember rowMem
    cases named
  · obtain ⟨d, member, rfl⟩ := Array.mem_map.mp external
    obtain ⟨member, ext⟩ := Array.mem_filter.mp member
    exact ⟨rfl, (Option.some.inj named).symm, d, Array.mem_toList_iff.mpr member, ext⟩

private theorem objectParams {d : LCNF.Decl .impure} {fn : Function} (info : FamilyFunction program d fn) :
    fn.signature.params.size = d.params.size ∧ fn.signature.params.all AbiKind.isObjectLike = true := by
  constructor
  · rw [Function.signature, info.params]
    simp [parameterRows]
  · apply Array.all_eq_true'.mpr
    intro k member
    obtain ⟨row, present, rfl⟩ := Array.mem_map.mp member
    exact info.objectLocals row (by simp [Array.toList_append, present])

private theorem executableFunction (profile : FamilyModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    ∃ fn ∈ symbolic.functions, fn.name = d.name := by
  have memberName : d.name ∈ symbolic.functions.toList.map Function.name := by
    rw [profile.names]
    exact List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨member, hasCode⟩, rfl⟩
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp memberName
  exact ⟨fn, Array.mem_toList_iff.mp mem, named⟩

private theorem noImportForCode (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    {d : LCNF.Decl .impure} (member : d ∈ program.decls.toList) (hasCode : isCodeDecl d = true) :
    symbolic.imports.find? (·.declaration? == some d.name) = none := by
  apply Array.find?_eq_none.mpr
  intro row occurs hit
  obtain ⟨_, name, ext, extMem, isExt⟩ := importedDecl profile occurs (beq_iff_eq.mp hit)
  have extName := (externalName source extMem (by simpa using isExt)).1
  have eq := sameDeclaration source member extMem (name.trans extName.symm)
  simp [← eq, hasCode] at isExt

private theorem linkedNamedSignature (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    {name : Name} {arity : Nat} (valid : CoreCall program name arity) :
    ∃ signature, symbolic.callSignature? (.declaration name) = some signature ∧ ObjectSignature signature arity := by
  obtain ⟨d, found, _, sized⟩ := callTarget valid
  have member := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)
  have named := declNameOfLookup found
  subst name
  cases hasCode : isCodeDecl d with
  | false =>
    have natAdd := externalName source member hasCode
    have imported := importOfExtern profile member hasCode
    let pred := fun row : Fir.Wasm.Import => row.declaration? == some d.name
    have present : (symbolic.imports.find? pred).isSome = true := by
      apply Array.find?_isSome.mpr
      exact ⟨additionImport, imported, by simp [pred, natAdd.1, additionImport, Import.declaration?]⟩
    cases rowEq : symbolic.imports.find? pred with
    | none => simp [rowEq] at present
    | some row =>
      have occurs := Array.mem_of_find?_eq_some rowEq
      have hit : row.declaration? = some d.name := beq_iff_eq.mp (Array.find?_some (p := pred) rowEq)
      obtain ⟨rfl, _, _⟩ := importedDecl profile occurs hit
      have bound : symbolic.imports.find? (fun row => row.declaration? == some d.name) = some additionImport := rowEq
      exact ⟨additionImport.signature, by simp only [Module.callSignature?, bound],
        by simpa only [sized, natAdd.2] using
          (show ObjectSignature additionImport.signature 2 from ⟨rfl, by simp [additionImport, AbiKind.isObjectLike], .tobject, rfl, rfl⟩)⟩
  | true =>
    have absent := noImportForCode source profile member hasCode
    obtain ⟨fn, fnMem, fnName⟩ := executableFunction profile member hasCode
    have present : (symbolic.functions.find? (·.name == d.name)).isSome = true := by
      exact Array.find?_isSome.mpr ⟨fn, fnMem, by simp [fnName]⟩
    cases fnEq : symbolic.functions.find? (·.name == d.name) with
    | none => simp [fnEq] at present
    | some selected =>
      have selectedName : selected.name = d.name := beq_iff_eq.mp (Array.find?_some (p := fun (fn : Function) => fn.name == d.name) fnEq)
      obtain ⟨src, srcMem, _, info⟩ := profile.functions selected (Array.mem_of_find?_eq_some fnEq)
      have eq := sameDeclaration source srcMem member (info.name.symm.trans selectedName)
      subst src
      obtain ⟨result, _, kinds, object⟩ := info.result
      exact ⟨selected.signature, by simp [Module.callSignature?, absent, fnEq],
        (objectParams info).1.trans sized.symm, (objectParams info).2, result, kinds, object⟩

private theorem linkedRuntimeSignature (profile : FamilyModule program symbolic) {op : RuntimeOp}
    (available : op ∈ symbolic.runtimeOperations) :
    symbolic.checkIndex.callSignature? (.runtime op) = some op.signature := by
  obtain ⟨i, found⟩ := importedRuntime profile available
  have member := Array.mem_of_getElem? found
  have indexed := foldRuntimeIndex symbolic.imports.toList
    (Std.HashSet.emptyWithCapacity symbolic.runtimeOperations.size) op
    (Or.inr ⟨_, Array.mem_toList_iff.mpr member, rfl⟩)
  simp only [CheckIndex.callSignature?, Module.checkIndex, ← Array.foldl_toList]
  exact ite_eq_left indexed

private theorem runtimeObjectParams {op : RuntimeOp} (valid : FamilyRuntimeOp op) :
    op.signature.params.all AbiKind.isObjectLike = true := by
  cases valid with
  | ctor _ kinds _ _ => exact kinds
  | _ => simp [RuntimeOp.signature, AbiKind.isObjectLike]

private theorem linkedValueSignature (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    {target : CallTarget} {arity : Nat} (call : FamilyValueCall program target arity)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ sig, symbolic.checkIndex.callSignature? target = some sig ∧ ObjectSignature sig arity := by
  cases call with
  | runtime op sized result object => exact ⟨_, linkedRuntimeSignature profile available,
      sized, runtimeObjectParams op, _, result, object⟩
  | named called =>
    rw [indexDeclarationLookup]
    exact linkedNamedSignature source profile called

private theorem coreBodyChecked (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    {locals : LocalKinds} {body : List Instruction}
    (valid : FamilyBody program locals (· ∈ symbolic.runtimeOperations) body)
    (ctx : CheckContext) (localKind : ∀ row, ObjectLocal locals row → ctx.localKind? row.1 = some row.2)
    (calls : ∀ target, CallAvailable (· ∈ symbolic.runtimeOperations) target →
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target)
    {resultKind : AbiKind} (result : resultKind.isObjectLike = true)
    (results : ctx.function.results = #[resultKind]) :
    checkInstructions ctx (some []) body = .ok { fallthrough := none } := by
  induction valid with
  | @ret row read =>
    have found := localKind row read
    have rel := coreObjectCompatible read.2 result
    simp [checkInstructions_cons, checkInstructions_nil, FirBlueprint.Targets.symbolicValidatorLocalGet,
      FirBlueprint.Targets.symbolicValidatorReturn, found, results, stackMatches, rel,
      Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => simp [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      Bind.bind, Except.bind, pure, Except.pure]
  | @letCall inputs target storeRow tail reads call available store _ ih =>
    obtain ⟨sig, found, size, kinds, out, outKind, outObject⟩ := linkedValueSignature source profile call available
    have aObj : ∀ k ∈ inputs.map Prod.snd, k.isObjectLike = true := by
      intro kind mem
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp mem
      exact (reads row member).2
    have eObj : ∀ k ∈ sig.params.toList, k.isObjectLike = true :=
      fun k mem => Array.all_eq_true'.mp kinds k (Array.mem_toList_iff.mp mem)
    have pop := popObjectStack ctx.function.name (inputs.map Prod.snd) sig.params.toList
      (by simp [size]) aObj eObj
    have setPop := popObjectStack ctx.function.name [out] [storeRow.2] rfl
      (objectSingleton _ outObject) (objectSingleton _ store.2)
    have called : checkInstruction ctx (some (inputs.map Prod.snd)) (.call target) =
        .ok { fallthrough := some [out] } := by
      rw [FirBlueprint.Targets.symbolicValidatorCall, calls target available, found]
      simp only [Option.mapM_some, pop, outKind, List.nil_append, Bind.bind, Except.bind,
        pure, Except.pure]
      rfl
    have stored : checkInstruction ctx (some [out]) (.localSet storeRow.1) =
        .ok { fallthrough := some [] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalSet, localKind storeRow store]
      simp only [Option.mapM_some, setPop, Bind.bind, Except.bind, pure, Except.pure]
      rfl
    rw [List.append_assoc, symbolicReadPrefix ctx inputs (fun row mem => localKind row (reads row mem))]
    simp only [List.nil_append, List.cons_append, symbolicStep called, symbolicStep stored, ih]
  | @branch row read tag linked yes no _ _ ihYes ihNo =>
    have tagSig : ctx.callSignature? (.runtime .getTag) = some (RuntimeOp.getTag.signature) :=
      (calls (.runtime .getTag) linked).trans (linkedRuntimeSignature profile linked)
    have readOne : checkInstruction ctx (some []) (.localGet row.1) =
        .ok { fallthrough := some [row.2] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, localKind row read]
      rfl
    have pop := popObjectStack ctx.function.name [row.2] [.tobject] rfl
      (objectSingleton _ read.2) (objectSingleton _ rfl)
    have readTag : checkInstruction ctx (some [row.2]) (.call (.runtime .getTag)) =
        .ok { fallthrough := some [.uint64] } := by
      rw [FirBlueprint.Targets.symbolicValidatorCall, tagSig]
      simp only [Option.mapM_some, RuntimeOp.signature, pop, Bind.bind, Except.bind, pure, Except.pure]
      rfl
    have comparison : checkInstruction ctx (some [.uint64, .uint64]) .i64Eq =
        .ok { fallthrough := some [.uint32] } := by
      simp only [checkInstruction, checkBinaryPhysical, representativeKind]
      rfl
    have constant : checkInstruction ctx (some [.uint64]) (.i64Const .uint64 tag) =
        .ok { fallthrough := some [.uint64, .uint64] } := by rw [checkInstruction]; rfl
    have branch : checkInstruction ctx (some [.uint32]) (.ifElse yes no) =
        .ok { fallthrough := none } := by
      rw [checkInstruction]
      have popCondition : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
      simp only [Option.mapM_some, popCondition, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
        ihYes, ihNo, mergeFallthrough]
      rfl
    simp only [symbolicStep readOne, symbolicStep readTag, symbolicStep constant,
      symbolicStep comparison, symbolicStep branch, checkInstructions_nil]

  | @effect row op tail read _ sig linked _ ih =>
    have callSig := (calls (.runtime op) linked).trans (linkedRuntimeSignature profile linked)
    have readOne : checkInstruction ctx (some []) (.localGet row.1) =
        .ok { fallthrough := some [row.2] } := by
      rw [FirBlueprint.Targets.symbolicValidatorLocalGet, localKind row read]
      rfl
    have pop := popObjectStack ctx.function.name [row.2] [.tobject] rfl
      (objectSingleton _ read.2) (objectSingleton _ rfl)
    have effect : checkInstruction ctx (some [row.2]) (.call (.runtime op)) =
        .ok { fallthrough := some [] } := by
      rw [FirBlueprint.Targets.symbolicValidatorCall, callSig, sig]
      simp only [Option.mapM_some, pop, Bind.bind, Except.bind, pure, Except.pure]
      rfl
    simp only [symbolicStep readOne, symbolicStep effect, ih]

private theorem coreBodyNoLabels {locals : LocalKinds} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : FamilyBody program locals available body) : collectLabels body = [] := by
  have reads (rows : LocalKinds) : (readInstructions rows).flatMap collectLabelsInstruction = [] := by
    induction rows with
    | nil => rfl
    | cons _ rest ih => simpa [readInstructions, collectLabelsInstruction] using ih
  induction valid with
  | ret => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | unreachable => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | letCall read call linked store next ih =>
    simp only [collectLabels_eq_flatMap] at ih ⊢
    simp [List.flatMap_append, reads, collectLabelsInstruction, ih]
  | branch read tag linked _ _ hy hn =>
    rw [collectLabels_eq_flatMap]
    simp [collectLabelsInstruction, hy, hn]

  | effect _ _ _ _ _ ih =>
    simp only [collectLabels_eq_flatMap] at ih ⊢
    simpa [collectLabelsInstruction] using ih

private theorem coreValidatedFunction (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    validateFunctionWithIndex symbolic.checkIndex symbolic fn = .ok () := by
  obtain ⟨d, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  let rows := fn.params ++ fn.locals
  let idx := rows.toList.foldl (fun map (id, kind) => map.insert id.name kind)
    (Std.HashMap.emptyWithCapacity rows.size)
  let ctx : CheckContext := {
    module := symbolic, function := fn, locals := rows.toList, localIndex? := some idx, index? := some symbolic.checkIndex }
  have indexed : ∀ row, ObjectLocal rows.toList row → ctx.localKind? row.1 = some row.2 := by
    intro row read
    exact indexedObjectLocal _ info.distinctLocals read _
  have checked := coreBodyChecked source profile (profile.bodies fn member) ctx indexed (fun _ _ => rfl) object result
  have unique : (rows.map (·.fst)).toList.Nodup := by
    exact (by simpa only [Array.toList_map, List.map_map, Function.comp_def] using info.distinctLocals :
      ((rows.map (·.fst)).toList.map FVarId.name).Nodup).of_map _
  have labels := coreBodyNoLabels (profile.bodies fn member)
  dsimp only [ctx, rows, idx] at checked unique
  simp only [validateFunctionWithIndex, noDuplicate _ unique, labels,
    show firstDuplicateIndexed? (([] : List FVarId).toArray) = none from rfl,
    ← Array.foldl_toList, pure, Except.pure, Bind.bind, Except.bind]
  erw [checked]
  rfl

private theorem objectFamilyValidated (source : CoreProgram program entryName) (profile : FamilyModule program symbolic) :
    validateModule symbolic = .ok () := by
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have lazy : validateLazyCacheInitializers symbolic = .ok () := by
    simp [validateLazyCacheInitializers, Fir.Wasm.Module.lazyCacheInitializersValid, init, listAllUnique,
      pure, Except.pure]
  simp only [validateModule, coreShape source profile, lazy, Bind.bind, Except.bind]
  exact arrayForM_ok _ _ (coreValidatedFunction source profile)

private theorem numericRuntimeSlot (profile : FamilyModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, FirTalos.callIndex? symbolic (.runtime op) = some i ∧
      physicalSignatureAt symbolic i = some (physicalSignature op.signature) := by
  obtain ⟨i, imp⟩ := importedRuntime profile member
  let pred := fun row : Fir.Wasm.Import => row.operation? == some op
  have found := Array.findIdx?_eq_some_of_exists (p := pred)
    ⟨_, Array.mem_of_getElem? imp, by simp [pred, runtimeImport, Import.operation?]⟩
  let slot := symbolic.imports.findIdx pred
  have tested := Array.of_findIdx?_eq_some found
  cases eq : symbolic.imports[slot]? with
  | none =>
    have absent : symbolic.imports[symbolic.imports.findIdx pred]? = none := eq
    rw [absent] at tested
    cases tested
  | some row =>
    have selects : row.operation? = some op := by
      have hit : symbolic.imports[symbolic.imports.findIdx pred]? = some row := eq
      rw [hit] at tested
      have h : pred row = true := tested
      exact beq_iff_eq.mp h
    have good : row.signature = op.signature := by
      have rowMem := Array.mem_of_getElem? eq
      rw [layoutImports profile, Array.mem_append] at rowMem
      rcases rowMem with runtime | external
      · obtain ⟨j, _, rfl⟩ := runtimeKeyMember runtime
        simp [runtimeImport, Import.operation?] at selects
        simp [runtimeImport, selects]
      · obtain ⟨_, _, rfl⟩ := Array.mem_map.mp external
        cases selects
    exact ⟨slot, by simpa [FirTalos.callIndex?, FirTalos.findImportTarget?, pred, slot] using found,
      by simp [physicalSignatureAt, eq, good]⟩

private theorem physicalValueCall (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    {target : CallTarget} {arity : Nat} (call : FamilyValueCall program target arity)
    (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ i, FirTalos.callIndex? symbolic target = some i ∧
      physicalSignatureAt symbolic i = some { params := List.replicate arity .i32, results := [.i32] } := by
  cases call with
  | runtime op n result object =>
    obtain ⟨i, index, sig⟩ := numericRuntimeSlot profile available
    exact ⟨i, index, sig.trans (congrArg some (objectPhysicalSignature
      ⟨n, runtimeObjectParams op, _, result, object⟩))⟩
  | named called =>
    obtain ⟨sig, found, object⟩ := linkedNamedSignature source profile called
    obtain ⟨i, index, eq⟩ := numericNamedSlot found
    exact ⟨i, index, eq.trans (congrArg some (objectPhysicalSignature object))⟩

private theorem coreBodyNonempty {locals : LocalKinds} {available : RuntimeOp → Prop} {body : List Instruction}
    (valid : FamilyBody program locals available body) : body ≠ [] := by cases valid <;> simp

/-- The adapted bodies use positional locals and the same unified function
indices as Talos. The Boolean records a physical terminal instruction. -/
private inductive PhysicalBody (signatureAt : Nat → Option Wasm.FuncType) (locals : Nat) :
    Wasm.Program → Bool → Prop where
  | ret {slot : Nat} (inBounds : slot < locals) : PhysicalBody signatureAt locals [.localGet slot, .ret] true
  | letCall {inputs : List Nat} {callee output : Nat} {tail : Wasm.Program} {ends : Bool}
      (reads : ∀ i ∈ inputs, i < locals)
      (call : signatureAt callee = some { params := List.replicate inputs.length .i32, results := [.i32] })
      (store : output < locals) (next : PhysicalBody signatureAt locals tail ends) :
      PhysicalBody signatureAt locals (inputs.map Wasm.Instruction.localGet ++ [.call callee, .localSet output] ++ tail) ends
  | branch {discr callee : Nat} {tag : UInt64} {yes no : Wasm.Program} {yEnds nEnds : Bool}
      (read : discr < locals) (call : signatureAt callee = some { params := [.i32], results := [.i64] })
      (onTag : PhysicalBody signatureAt locals yes yEnds) (otherwise : PhysicalBody signatureAt locals no nEnds) :
      PhysicalBody signatureAt locals [.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 yes no] false
  | effect {slot callee : Nat} {tail : Wasm.Program} {ends : Bool}
      (read : slot < locals) (call : signatureAt callee = some { params := [.i32], results := [] })
      (next : PhysicalBody signatureAt locals tail ends) :
      PhysicalBody signatureAt locals (.localGet slot :: .call callee :: tail) ends
  | unreachable : PhysicalBody signatureAt locals [.unreachable] true

private theorem physicalTypes {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool}
    (valid : PhysicalBody m.funcSig? locals body ends) (labels : List Wasm.LabelType)
    (initialized transfers : List Nat) :
    ∃ final : Wasm.CheckState, final.stack = [] ∧ final.unreachable = ends ∧ ∀ rest,
      Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels (body ++ rest)
        { stack := [], initialized, transfers } =
      Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] labels rest final := by
  induction valid generalizing labels initialized transfers with
  | @ret idx bound =>
    have hit : (List.replicate locals Wasm.ValueType.i32)[idx]? = some .i32 := by simp [bound]
    refine ⟨{ stack := [], initialized, transfers := 0 :: transfers, unreachable := true }, rfl, rfl, ?_⟩
    intro rest
    simp [Wasm.Program.checkTypes, hit, Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig,
      Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat,
      Bind.bind, Except.bind, pure, Except.pure]
  | unreachable =>
    refine ⟨{ stack := [], initialized, transfers, unreachable := true }, rfl, rfl, ?_⟩
    intro rest
    rw [List.cons_append, List.nil_append, Wasm.Program.checkTypes]
    rfl
  | @letCall inputs callee output tail ends reads call store _ ih =>
    let next : Wasm.CheckState := ({ stack := [], initialized, transfers } : Wasm.CheckState).initialize output
    obtain ⟨final, empty, terminal, checked⟩ := ih labels next.initialized transfers
    refine ⟨final, empty, terminal, ?_⟩
    intro rest
    have hit : (List.replicate locals Wasm.ValueType.i32)[output]? = some .i32 := by simp [store]
    simp only [List.append_assoc, numericReads m locals inputs reads, List.append_nil, List.cons_append, List.nil_append]
    rw [Wasm.Program.checkTypes.eq_def]
    let start : Wasm.CheckState := { stack := [], initialized, transfers }
    have applied := applyObjectCall m inputs.length start
    dsimp only [start] at applied
    simp only [Wasm.Instruction.straightSig, call, Option.map_some, List.reverse_replicate,
      applied, Functor.map, Except.map, Bind.bind, Except.bind]
    rw [Wasm.Program.checkTypes.eq_def]
    simp only [hit, Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      Wasm.Module.vtCompat, List.forIn_cons, List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure,
      ↓reduceIte]
    by_cases wasInitialized : output ∈ initialized <;>
      simpa [next, Wasm.CheckState.initialize, wasInitialized] using checked rest
  | @branch discr callee tag yes no yEnds nEnds read call _ _ ihYes ihNo =>
    obtain ⟨y, yEmpty, _, yChecked⟩ := ihYes ((0, some []) :: labels) initialized []
    obtain ⟨n, nEmpty, _, nChecked⟩ := ihNo ((0, some []) :: labels) initialized []
    have yBody : Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] ((0, some []) :: labels)
        yes { stack := [], initialized } = .ok (some y) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using yChecked []
    have nBody : Wasm.Program.checkTypes m (List.replicate locals .i32) [.i32] ((0, some []) :: labels)
        no { stack := [], initialized } = .ok (some n) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using nChecked []
    refine ⟨{ stack := [], initialized, transfers := Wasm.lowerTransfers y.transfers ++
      Wasm.lowerTransfers n.transfers ++ transfers }, rfl, rfl, ?_⟩
    intro rest
    have hit : (List.replicate locals Wasm.ValueType.i32)[discr]? = some .i32 := by simp [read]
    simp [Wasm.Program.checkTypes, Wasm.Instruction.straightSig, hit, call, Wasm.ValueType.isDefaultable,
      Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat, Wasm.Module.vtCompat,
      Wasm.declaredTypes?, yBody, nBody, emptyResultTypes _ _ yEmpty, emptyResultTypes _ _ nEmpty,
      Bind.bind, Except.bind, pure, Except.pure]
  | @effect slot callee tail ends read call _ ih =>
    obtain ⟨final, empty, terminal, checked⟩ := ih labels initialized transfers
    refine ⟨final, empty, terminal, ?_⟩
    intro rest
    have hit : (List.replicate locals Wasm.ValueType.i32)[slot]? = some .i32 := by simp [read]
    simpa [Wasm.Program.checkTypes, Wasm.Instruction.straightSig, hit, call,
      Wasm.ValueType.isDefaultable, Wasm.CheckState.applySig, Wasm.CheckState.popExpected,
      Wasm.checkedCompat, Wasm.Module.vtCompat, Bind.bind, Except.bind, pure, Except.pure]
      using checked rest

private inductive PhysicalRef (m : Wasm.Module) (locals : Nat) : Wasm.Instruction → Prop where
  | get {i : Nat} (ok : i < locals) : PhysicalRef m locals (.localGet i)
  | set {i : Nat} (ok : i < locals) : PhysicalRef m locals (.localSet i)
  | call {i : Nat} {sig : Wasm.FuncType} (ok : m.funcSig? i = some sig) : PhysicalRef m locals (.call i)
  | const (n : UInt64) : PhysicalRef m locals (.constI64 n)
  | eq : PhysicalRef m locals .eqI64
  | iff (yes no : Wasm.Program) : PhysicalRef m locals (.iff 0 0 yes no)
  | ret : PhysicalRef m locals .ret
  | unreachable : PhysicalRef m locals .unreachable

private theorem physicalRefs {m : Wasm.Module} {locals : Nat} {body : Wasm.Program} {ends : Bool}
    (valid : PhysicalBody m.funcSig? locals body ends) : ∀ i ∈ body.allInstrs, PhysicalRef m locals i := by
  induction valid with
  | ret inBounds =>
    rw [numericTape]
    intro i member
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .get inBounds
    · exact .ret
  | unreachable =>
    rw [numericTape]
    have only : ∀ i ∈ ([.unreachable] : Wasm.Program), PhysicalRef m locals i := by
      intro i member
      have eq : i = Wasm.Instruction.unreachable := by simpa using member
      rw [eq]
      exact .unreachable
    exact only
  | @letCall inputs callee output tail ends reads call store _ ih =>
    rw [numericTape, List.flatMap_append, List.flatMap_append, ← numericTape (body := tail),
      ← numericTape (body := inputs.map Wasm.Instruction.localGet)]
    have head : ∀ i ∈ (Wasm.Program.allInstrs (inputs.map Wasm.Instruction.localGet)), PhysicalRef m locals i := by
      rw [numericTape, List.flatMap_map]
      intro i member
      obtain ⟨idx, mem, one⟩ := List.mem_flatMap.mp member
      have equal : i = Wasm.Instruction.localGet idx := by simpa using one
      rw [equal]
      exact .get (reads idx mem)
    intro i member
    simp only [List.mem_append, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (args | (rfl | rfl)) | tailMem
    · exact head i args
    · exact .call call
    · exact .set store
    · exact ih i tailMem
  | @branch discr callee tag yes no _ _ read call _ _ ihYes ihNo =>
    rw [numericTape]
    intro i member
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.mem_append] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | onTag | otherwise
    · exact .get read
    · exact .call call
    · exact .const tag
    · exact .eq
    · exact .iff yes no
    · exact ihYes i onTag
    · exact ihNo i otherwise

  | @effect slot callee tail ends read call _ ih =>
    rw [numericTape]
    intro i member
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, ← numericTape (body := tail)] at member
    rcases member with rfl | rfl | member
    · exact .get read
    · exact .call call
    · exact ih i member

private theorem physicalDepth {signatureAt : Nat → Option Wasm.FuncType} {locals : Nat} {body : Wasm.Program}
    {ends : Bool} (valid : PhysicalBody signatureAt locals body ends) (depth : Nat) (extra : Wasm.Program)
    (rest : extra.checkBranchDepth depth = .ok ()) : Wasm.Program.checkBranchDepth depth (body ++ extra) = .ok () := by
  induction valid generalizing depth extra with
  | ret _ =>
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, Bind.bind, Except.bind,
      pure, Except.pure] using rest
  | unreachable =>
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, Bind.bind, Except.bind,
      pure, Except.pure] using rest
  | @letCall args callee output tail ends _ _ _ _ ih =>
    have checked := ih depth extra rest
    rw [List.append_assoc, List.append_assoc]
    apply depthOfReads
    rw [Wasm.Program.checkBranchDepth.eq_def] at checked
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, Bind.bind, Except.bind,
      pure, Except.pure] using checked
  | @branch discr callee tag yes no _ _ _ _ _ _ yCheck nCheck =>
    have hy : Wasm.Program.checkBranchDepth (depth + 1) yes = .ok () := by
      simpa only [List.append_nil] using yCheck (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    have hn : Wasm.Program.checkBranchDepth (depth + 1) no = .ok () := by
      simpa only [List.append_nil] using nCheck (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    rw [Wasm.Program.checkBranchDepth.eq_def] at rest
    rw [Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.cons_append, List.nil_append, List.forIn'_cons, hy, hn, Bind.bind,
      Except.bind, pure, Except.pure] using rest
  | @effect slot callee tail ends _ _ _ ih =>
    have checked := ih depth extra rest
    rw [Wasm.Program.checkBranchDepth.eq_def] at checked ⊢
    simpa only [List.cons_append, List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure]
      using checked

private theorem adaptFamilyBody (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    {fn : Function} {body : List Instruction} (valid : FamilyBody program (fn.params ++ fn.locals).toList
      (· ∈ symbolic.runtimeOperations) body) (labels : FirTalos.LabelContext) :
    ∃ out, FirTalos.instructions symbolic fn labels body = .ok out ∧
      PhysicalBody (physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) out (explicitTerminal body) := by
  induction valid generalizing labels with
  | @ret row read =>
    obtain ⟨idx, slot, bound⟩ := physicalLocalSlot read.1
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    refine ⟨[.localGet idx, .ret], ?_, PhysicalBody.ret (by simpa using bound)⟩
    simp only [FirTalos.instructions, get, FirTalos.instruction, Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => exact ⟨_, by simp [FirTalos.instructions, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure], PhysicalBody.unreachable⟩
  | @letCall inputs target output tail reads call available store next ih =>
    obtain ⟨slots, size, bounds, args⟩ := adaptObjectReads inputs labels reads
    obtain ⟨callee, linked, signature⟩ := physicalValueCall source profile call available
    obtain ⟨dst, storeSlot, storeBound⟩ := physicalLocalSlot store.1
    obtain ⟨body, adapted, valid⟩ := ih labels
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) linked
    have encodedSet := FirTalos.Correctness.instruction_localSet
      (sourceModule := symbolic) (source := fn) (labels := labels) (by simpa only [Array.toList_append] using storeSlot)
    have head : FirTalos.instructions symbolic fn labels ([.call target, .localSet output.1] ++ tail) =
        .ok ([.call callee, .localSet dst] ++ body) := by
      simp only [List.cons_append, List.nil_append, FirTalos.instructions, encodedCall, encodedSet, adapted,
        Bind.bind, Except.bind, pure, Except.pure]
    have same : explicitTerminal (readInstructions inputs ++ [.call target, .localSet output.1] ++ tail) =
        explicitTerminal tail := by
      cases last : tail.getLast? with
      | none => exact False.elim (coreBodyNonempty next (List.getLast?_eq_none_iff.mp last))
      | some i =>
        have endOfTail : (Instruction.localSet output.1 :: tail).getLast? = some i := by
          rw [show Instruction.localSet output.1 :: tail = [Instruction.localSet output.1] ++ tail from rfl, List.getLast?_append, last]
          rfl
        simp [explicitTerminal, List.getLast?_append, List.append_assoc, last, endOfTail]
    refine ⟨slots.map Wasm.Instruction.localGet ++ [.call callee, .localSet dst] ++ body, ?_, ?_⟩
    · rw [List.append_assoc, List.append_assoc]
      exact FirTalos.Correctness.instructions_append_of_success args head
    · rw [same]
      exact PhysicalBody.letCall bounds (by simpa [size] using signature) (by simpa using storeBound) valid
  | @branch row read tag linked yes no _ _ ihYes ihNo =>
    obtain ⟨discr, slot, bound⟩ := physicalLocalSlot read.1
    obtain ⟨callee, call, sig⟩ := numericRuntimeSlot profile linked
    obtain ⟨y, thenAdapt, thenBody⟩ := ihYes (none :: labels)
    obtain ⟨n, elseAdapt, elseBody⟩ := ihNo (none :: labels)
    have get := FirTalos.Correctness.instruction_localGet
      (sourceModule := symbolic) (labels := labels) (source := fn) (by simpa only [Array.toList_append] using slot)
    have encodedCall := FirTalos.Correctness.instruction_call (source := fn) (labels := labels) call
    have arms := FirTalos.Correctness.instruction_ifElse thenAdapt elseAdapt
    refine ⟨[.localGet discr, .call callee, .constI64 tag, .eqI64, .iff 0 0 y n], ?_,
      PhysicalBody.branch (by simpa using bound) (by simpa [physicalSignature, RuntimeOp.signature,
        FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using sig) thenBody elseBody⟩
    simp only [FirTalos.instructions, get, encodedCall, arms, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure]

  | @effect row op tail read valid sig linked next ih =>
    obtain ⟨slot, indexed, bound⟩ := physicalLocalSlot read.1
    obtain ⟨callee, called, signature⟩ := numericRuntimeSlot profile linked
    obtain ⟨body, adapted, checked⟩ := ih labels
    have get := instruction_localGet (sourceModule := symbolic) (labels := labels) (source := fn)
      (by simpa only [Array.toList_append] using indexed)
    have invoke := instruction_call (source := fn) (labels := labels) called
    have terminal : explicitTerminal (.localGet row.1 :: .call (.runtime op) :: tail) =
        explicitTerminal tail := by
      have ne := coreBodyNonempty next
      cases tail with
      | nil => exact False.elim (ne rfl)
      | cons hd tl => simp [explicitTerminal]
    refine ⟨.localGet slot :: .call callee :: body, ?_, ?_⟩
    · simp [FirTalos.instructions, get, invoke, adapted, Bind.bind, Except.bind, pure, Except.pure]
    · rw [terminal]
      exact .effect (by simpa using bound) (by simpa [sig, physicalSignature, FirTalos.abiKind, FirTalos.valueType, AbiKind.valueType] using signature) checked

private structure AdaptedCoreFunction (symbolic : Fir.Wasm.Module) (fn : Function) (target : Wasm.Function) : Prop where
  signature : { params := target.params, results := target.results : Wasm.FuncType } = physicalSignature fn.signature
  params : target.params = List.replicate fn.params.size .i32
  locals : target.locals = List.replicate fn.locals.size .i32
  results : target.results = [.i32]
  body : ∃ code ends, PhysicalBody (physicalSignatureAt symbolic) (fn.params.size + fn.locals.size) code ends ∧
    target.body = code ++ terminalMarker ends

private theorem alignedSignatures {fns : List Wasm.Function}
    (aligned : List.Forall₂ (AdaptedCoreFunction symbolic) symbolic.functions.toList fns) :
    (physicalModule symbolic fns).funcSig? = physicalSignatureAt symbolic := by
  have sigs : fns.map (fun f => { params := f.params, results := f.results : Wasm.FuncType }) =
      symbolic.functions.toList.map (physicalSignature ∘ Function.signature) := by
    generalize symbolic.functions.toList = fs at aligned ⊢
    induction aligned with
    | nil => rfl
    | cons row _ ih => simp only [List.map_cons, row.signature, Function.comp_apply, ih]
  funext i
  unfold Wasm.Module.funcSig? physicalSignatureAt
  simp only [physicalModule, List.getElem?_map, List.length_map, Array.length_toList, Array.getElem?_toList]
  cases imported : symbolic.imports[i]? with
  | some row => rfl
  | none =>
    have eq := congrArg (fun rows : List Wasm.FuncType => rows[i - symbolic.imports.size]?) sigs
    simp only [List.getElem?_map, Array.getElem?_toList] at eq
    cases bound : fns[i - symbolic.imports.size]? <;> simpa only [imported, Option.map, bound] using eq

private theorem checkCoreFunctionTypes {symbolic : Fir.Wasm.Module} {fn : Function} {f : Wasm.Function}
    {m : Wasm.Module} (expected : m.funcSig? = physicalSignatureAt symbolic)
    (info : AdaptedCoreFunction symbolic fn f) : m.checkFuncStraight f = .ok () := by
  obtain ⟨body, ends, valid, terminal⟩ := info.body
  have typed : PhysicalBody m.funcSig? (fn.params.size + fn.locals.size) body ends := expected ▸ valid
  have localTypes : f.params ++ f.locals = List.replicate (fn.params.size + fn.locals.size) .i32 := by
    rw [info.params, info.locals]
    exact (List.replicate_add ..).symm
  obtain ⟨last, empty, unreach, checked⟩ := physicalTypes typed [(1, some [.i32])] (List.range f.params.length) []
  have evaluation : ∃ final,
      Wasm.Program.checkTypes m (f.params ++ f.locals) f.results [(1, some [.i32])] f.body
        { stack := [], initialized := List.range f.params.length } = .ok (some final) ∧
      final.stack = [] ∧ final.unreachable = true := by
    rw [localTypes, info.results, terminal, checked]
    cases ends with
    | true => exact ⟨last, by simp [terminalMarker, Wasm.Program.checkTypes, pure, Except.pure], empty, unreach⟩
    | false => exact ⟨{ last with stack := [], unreachable := true },
        by simp [terminalMarker, Wasm.Program.checkTypes, Bind.bind, Except.bind, pure, Except.pure], rfl, rfl⟩
  obtain ⟨final, checked, empty, noFallthrough⟩ := evaluation
  unfold Wasm.Module.checkFuncStraight
  rw [info.results]
  simp only [List.length_singleton, info.results] at checked ⊢
  rw [checked]
  simp [Wasm.CheckState.requireArity, noFallthrough, empty, Wasm.checkedCompat,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem coreAdaptedFunction (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    ∃ target, FirTalos.function symbolic fn = .ok target ∧ AdaptedCoreFunction symbolic fn target := by
  obtain ⟨declaration, _, _, info⟩ := profile.functions fn member
  obtain ⟨kind, _, result, object⟩ := info.result
  obtain ⟨body, adapted, coreBody⟩ := adaptFamilyBody source profile (profile.bodies fn member) []
  let ctx : CheckContext := { module := symbolic, function := fn, locals := (fn.params ++ fn.locals).toList }
  have callLookup (target : CallTarget) (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target := by
    cases target with
    | declaration name => exact (indexDeclarationLookup symbolic name).symm
    | runtime op =>
      obtain ⟨index, imported⟩ := importedRuntime profile available
      rw [linkedRuntimeSignature profile available]
      have hit : symbolic.imports.any (·.key == .runtime op) = true := Array.any_eq_true'.mpr
        ⟨_, Array.mem_of_getElem? imported, by simp [runtimeImport]⟩
      change symbolic.callSignature? (.runtime op) = _
      simp only [Module.callSignature?, hit, ↓reduceIte]
  have checked := coreBodyChecked source profile (profile.bodies fn member) ctx (fun row h => h.1)
    callLookup object result
  have terminal : FirTalos.functionTerminal symbolic fn = terminalMarker (explicitTerminal fn.body) := by
    unfold FirTalos.functionTerminal
    dsimp only
    dsimp only [ctx] at checked
    rw [checked]
    unfold terminalMarker explicitTerminal
    cases h : fn.body.getLast? with
    | none => rfl
    | some i => cases i <;> rfl
  let target : Wasm.Function := {
    params := fn.params.toList.map fun row => FirTalos.abiKind row.2
    locals := fn.locals.toList.map fun row => FirTalos.abiKind row.2
    results := fn.results.toList.map FirTalos.abiKind
    body := body ++ terminalMarker (explicitTerminal fn.body) }
  have signature : { params := target.params, results := target.results : Wasm.FuncType } =
      physicalSignature fn.signature := by
    simp [target, physicalSignature, Function.signature, List.map_map, Function.comp_def]
  have paramTypes : target.params = List.replicate fn.params.size .i32 := by
    apply List.map_eq_replicate_iff.mpr
    intro row mem
    exact (objectKindFacts (info.objectLocals row (by simp [Array.toList_append, List.mem_append_left _ mem]))).2.2
  have localTypes : target.locals = List.replicate fn.locals.size .i32 := by
    apply List.map_eq_replicate_iff.mpr
    intro row mem
    exact (objectKindFacts (info.objectLocals row (by simp [Array.toList_append, List.mem_append_right _ mem]))).2.2
  exact ⟨target, by simp [FirTalos.function, adapted, terminal, target, Bind.bind, Except.bind,
      pure, Except.pure],
    AdaptedCoreFunction.mk signature paramTypes localTypes (by simp [target, result, (objectKindFacts object).2.2]) ⟨_, _, coreBody, rfl⟩⟩

private theorem coreAdaptedFunctions (source : CoreProgram program entryName) (profile : FamilyModule program symbolic) :
    ∃ fns, symbolic.functions.toList.mapM (FirTalos.function symbolic) = .ok fns ∧
      List.Forall₂ (AdaptedCoreFunction symbolic) symbolic.functions.toList fns := by
  have go (fns : List Function) (mem : ∀ fn ∈ fns, fn ∈ symbolic.functions) :
      ∃ target, fns.mapM (FirTalos.function symbolic) = .ok target ∧
        List.Forall₂ (AdaptedCoreFunction symbolic) fns target := by
    induction fns with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hd tl ih =>
      obtain ⟨f, adapted, verified⟩ := coreAdaptedFunction source profile hd (mem hd (by simp))
      obtain ⟨fs, rest, others⟩ := ih fun f member => mem f (List.mem_cons_of_mem _ member)
      exact ⟨f :: fs, by simp [adapted, rest, Bind.bind, Except.bind, pure, Except.pure], .cons verified others⟩
  exact go _ fun fn h => Array.mem_toList_iff.mp h

private theorem exportIndex (profile : FamilyModule program symbolic) {name : Name}
    (member : name ∈ symbolic.exports.toList) :
    ∃ i, symbolic.functions.findIdx? (·.name == name) = some i ∧ i < symbolic.functions.size := by
  rw [layoutExports profile, Array.toList_map] at member
  obtain ⟨fn, mem, named⟩ := List.mem_map.mp member
  have existsFn := Array.findIdx?_eq_some_of_exists (p := fun (f : Function) => f.name == name)
    ⟨fn, Array.mem_toList_iff.mp mem, by simp [named]⟩
  exact ⟨_, existsFn, (Array.findIdx?_eq_some_iff_getElem.mp existsFn).choose⟩

private theorem physicalInterface (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    {fns : List Wasm.Function}
    (sig : (physicalModule symbolic fns).funcSig? = physicalSignatureAt symbolic) :
    (physicalModule symbolic fns).checkInterface = .ok () := by
  let target := physicalModule symbolic fns
  have names : (target.exports.map (·.name)) = symbolic.exports.toList.map Name.toString := by
    simp only [target, physicalModule, List.map_filterMap]
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr rfl
    intro name mem
    obtain ⟨i, idx, _⟩ := exportIndex profile mem
    simp [idx]
  have unique : (target.exports.map (·.name)).Nodup := by
    rw [names, layoutExports profile, Array.toList_map, List.map_map]
    rw [← List.map_map, profile.names, List.map_map]
    exact source.exportsUnique
  have exported : ∀ exp ∈ target.exports, ∃ s, target.funcSig? exp.funcIdx = some s := by
    intro exp mem
    obtain ⟨name, _, exported⟩ := List.mem_filterMap.mp mem
    cases eq : symbolic.functions.findIdx? (·.name == name) with
    | none => simp [eq] at exported
    | some i =>
      simp only [eq, Option.map_some, Option.some.injEq] at exported
      have bound := (Array.findIdx?_eq_some_iff_getElem.mp eq).choose
      have noImp : symbolic.imports[symbolic.imports.size + i]? = none := Array.getElem?_eq_none (by omega)
      rw [← exported, sig, physicalSignatureAt, noImp, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem bound]
      exact ⟨_, rfl⟩
  change target.checkInterface = _
  have checks : (forIn target.exports PUnit.unit fun exp _ => do
      if (target.funcSig? exp.funcIdx).isNone then throw "unknown function"
      pure (.yield PUnit.unit) : Except String PUnit) = .ok PUnit.unit := by
    apply forIn_ok
    intro exp mem
    obtain ⟨s, found⟩ := exported exp mem
    simp [found, pure, Except.pure]
  simp only [Wasm.Module.checkInterface, show target.globalExports = [] from rfl,
    show target.tableExports = [] from rfl, show target.memoryExports = [] from rfl,
    List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
  simp only [Bind.bind, Except.bind, pure, Except.pure] at checks
  erw [checks]
  simp [unique, show target.startFunc = none from rfl, Wasm.Module.checkStart]

private theorem corePhysicalValidated (source : CoreProgram program entryName) (profile : FamilyModule program symbolic)
    {fns : List Wasm.Function} (aligned : List.Forall₂ (AdaptedCoreFunction symbolic) symbolic.functions.toList fns) :
    (physicalModule symbolic fns).validate = .ok () := by
  have memberInfo (f : Wasm.Function) (member : f ∈ fns) : ∃ fn, AdaptedCoreFunction symbolic fn f := by
    generalize symbolic.functions.toList = fs at aligned
    induction aligned with
    | nil => simp at member
    | @cons hd f' tl ts info _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨hd, info⟩
      · exact ih member
  let target := physicalModule symbolic fns
  have signatureEq : target.funcSig? = physicalSignatureAt symbolic := alignedSignatures aligned
  have interface : target.checkInterface = .ok () := physicalInterface source profile signatureEq
  have bound {fn : Function} {f : Wasm.Function} (info : AdaptedCoreFunction symbolic fn f) :
      f.params.length + f.locals.length = fn.params.size + fn.locals.size := by
    simp [(AdaptedCoreFunction.params info), (AdaptedCoreFunction.locals info)]
  have refs (f : Wasm.Function) (member : f ∈ fns) :
      ∀ i ∈ f.body.allInstrs, PhysicalRef target (f.params.length + f.locals.length) i := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨body, ends, valid, eq⟩ := (AdaptedCoreFunction.body info)
    have known : PhysicalBody target.funcSig? _ _ _ := signatureEq ▸ valid
    rw [bound info, eq, numericTape, List.flatMap_append, ← numericTape (body := body)]
    intro i mem
    rcases List.mem_append.mp mem with earlier | marker
    · exact physicalRefs known i earlier
    · cases ends <;> simp [terminalMarker] at marker
      subst i
      exact PhysicalRef.unreachable
  have control (f : Wasm.Function) (member : f ∈ fns) : f.body.checkBranchDepth 0 = .ok () := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨body, ends, valid, eq⟩ := (AdaptedCoreFunction.body info)
    rw [eq]
    apply physicalDepth valid
    cases ends <;> rw [terminalMarker, Wasm.Program.checkBranchDepth.eq_def] <;> rfl
  have typecheck (f : Wasm.Function) (member : f ∈ fns) : target.checkFuncStraight f = .ok () := by
    obtain ⟨_, info⟩ := memberInfo f member
    exact checkCoreFunctionTypes signatureEq info
  change target.validate = _
  simp only [Wasm.Module.validate, interface, show target.tables = [] from rfl,
    show target.memory = none from rfl, show target.elements = [] from rfl,
    show target.globals = [] from rfl, show target.gcTypes = [] from rfl,
    show target.dataWithoutMemory = false from rfl, show target.funcs = fns from rfl,
    List.zipIdx_nil, List.forIn_nil, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern (forIn fns PUnit.unit _ : Except String PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      apply forIn_ok
      intro f member
      conv_lhs =>
        pattern (forIn f.body.allInstrs PUnit.unit _ : Except String PUnit)
        tactic =>
          refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
          apply forIn_ok
          intro i mem
          have admissible := refs f member i mem
          cases admissible
          all_goals
            try have outside := Nat.not_le.mpr (‹_ < _› : _ < f.params.length + f.locals.length)
          all_goals
            simp [Wasm.Instruction.gcTypeRefs, Wasm.Instruction.checkBulkMemoryRefs,
              Wasm.Instruction.checkTableSegmentRefs, Wasm.Instruction.checkGlobalRefs,
              Wasm.Instruction.checkLocalRefs, Wasm.Instruction.checkFunctionRefs,
              Wasm.Instruction.checkSimdImmediates, Wasm.Instruction.checkSelectAnnotation,
              Wasm.Instruction.isScalarMemoryAccess, Wasm.Instruction.isSimdMemoryAccess,
              pure, Except.pure, *]
  conv_lhs =>
    pattern (forIn fns PUnit.unit _ : Except String PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      apply forIn_ok
      intro f member
      simp [control f member, typecheck f member]

private theorem objectFamilyAdapted (source : CoreProgram program entryName) (profile : FamilyModule program symbolic) :
    ∃ target, FirTalos.adapt symbolic = .ok target := by
  obtain ⟨functions, adapted, aligned⟩ := coreAdaptedFunctions source profile
  have targetValid := corePhysicalValidated source profile aligned
  have memory : symbolic.memory = none := congrArg Fir.Wasm.Module.memory profile.shape
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have globals : symbolic.globals = #[] := congrArg Fir.Wasm.Module.globals profile.shape
  have noGlobals : FirTalos.globalDecls symbolic = [] := by
    simp [FirTalos.globalDecls, Module.cacheGlobalKinds, init, globals]
  let target : FirTalos.AdaptedModule := {
    wasmModule := physicalModule symbolic functions
    sourceMap := { functionOrigins := symbolic.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      symbolic.functions.map (FirTalos.FunctionOrigin.definition ·.name) } }
  refine ⟨target, ?_⟩
  simp only [FirTalos.adapt, objectFamilyValidated source profile, adapted, memory, noGlobals,
    Option.map_none, Option.toList_none, List.filterMap_nil, pure, Except.pure, Bind.bind, Except.bind]
  change (match (physicalModule symbolic functions).validate with
    | .ok _ => _
    | .error error => throw (FirTalos.AdapterError.targetValidation error)) = _
  rw [targetValid]
  rfl

private theorem resolveCoreImports (ops : List RuntimeOp) (typed : ∀ op ∈ ops, FamilyRuntimeOp op)
    (exts : List Fir.Wasm.Import) (ext : exts = [] ∨ exts = [additionImport]) (start index : Nat) :
    ∃ hosts, resolveImports index ((ops.zipIdx start).map (fun (op, i) => runtimeImport i op) ++ exts) = .ok hosts := by
  induction ops generalizing index start with
  | nil => rcases ext with rfl | rfl <;> exact ⟨_, rfl⟩
  | cons op rest ih =>
    obtain ⟨hosts, resolved⟩ := ih (fun op mem => typed op (List.mem_cons_of_mem _ mem)) (start + 1) (index + 1)
    have checked := typed op (by simp)
    have good := checked.wellFormed
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append, resolveImports]
    have resolveHead : ∃ hostFn,
        hostFn? op = some hostFn ∧ hostFn.params = op.signature.params.toList.map FirTalos.abiKind ∧
          hostFn.results = op.signature.results.toList.map FirTalos.abiKind := by
      cases checked with
      | literal _ object _ => exact ⟨_, rfl, rfl, by simp [naturalLiteralFn, RuntimeOp.signature, (objectKindFacts object).2.2]⟩
      | proj _ object => exact ⟨_, rfl, rfl, by simp [objectProjFn, RuntimeOp.signature, (objectKindFacts object).2.2]⟩
      | ctor _ _ _ _ => exact ⟨_, rfl, rfl, rfl⟩
      | tag | inc | dec => exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨hostFn, host, params, results⟩ := resolveHead
    have mapped : (op.signature.params.toList.map FirTalos.abiKind) =
        List.replicate op.signature.params.toList.length .i32 :=
      List.map_eq_replicate_iff.mpr fun k mem =>
        (objectKindFacts (Array.all_eq_true'.mp (runtimeObjectParams checked) k (Array.mem_toList_iff.mp mem))).2.2
    have laneList (n : Nat) : ((List.replicate n Wasm.ValueType.i32) == (List.replicate n .i32)) = true := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]
        change ((Wasm.ValueType.i32 == .i32) && (List.replicate n Wasm.ValueType.i32 == List.replicate n Wasm.ValueType.i32)) = true
        rw [ih]
        rfl
    have resultBEq : ((op.signature.results.toList.map FirTalos.abiKind) ==
        (op.signature.results.toList.map FirTalos.abiKind)) = true := by
      cases checked with
      | literal _ object _ | proj _ object | ctor _ _ object _ =>
        simp only [RuntimeOp.signature, List.map_cons, List.map_nil,
          (objectKindFacts object).2.2]
        rfl
      | tag | inc | dec => rfl
    have paramBEq : ((op.signature.params.toList.map FirTalos.abiKind) ==
        (op.signature.params.toList.map FirTalos.abiKind)) = true := by rw [mapped]; exact laneList _
    simp only [runtimeImport, good, host, params, results, beq_self_eq_true,
      bne, paramBEq, resultBEq, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]
    refine ⟨{ key := .runtime op, function := hostFn } :: hosts, ?_⟩
    erw [resolved]

private theorem objectFamilyResolved (source : CoreProgram program entryName) (profile : FamilyModule program symbolic) :
    ∃ hosts, resolveHosts symbolic = .ok hosts := by
  let ops := symbolic.runtimeOperations
  have ordering : (ops.mapIdx runtimeImport).toList = ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  obtain ⟨hosts, resolved⟩ := resolveCoreImports ops.toList
    (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) (coreExternalImports program).toList
    ((externalRows source).imp (congrArg Array.toList) (congrArg Array.toList)) 0 0
  dsimp only [ops] at ordering resolved
  refine ⟨{ hosts }, ?_⟩
  simp only [resolveHosts, objectFamilyValidated source profile, layoutImports profile,
    Array.toList_append, ordering, resolved, Bind.bind, Except.bind, pure, Except.pure]

theorem objectFamilyRCCompilerAcceptance
    (accepted : ObjectFamilyRCProgram program entryName) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
    cachedDeclarationNames program = #[] ∧
    ∃ symbolic target hosts,
      lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  obtain ⟨source, canonical⟩ := accepted
  have supported := canonical.2
  obtain ⟨symbolic, lowered, profile⟩ := objectFamilyLowering source canonical
  obtain ⟨target, adapted⟩ := objectFamilyAdapted source profile
  obtain ⟨hosts, resolved⟩ := objectFamilyResolved source profile
  exact ⟨source.namesUnique, supported.impureHygienic, supported, coreCacheEmpty source,
    symbolic, target, hosts, lowered, objectFamilyValidated source profile, adapted, resolved⟩


/-! ## Compiled declarations and concrete call indices -/

variable {target : FirTalos.AdaptedModule} {entry : Name}

private theorem functionNamesUnique (source : CoreProgram program entry)
    (profile : FamilyModule program symbolic) :
    (symbolic.functions.toList.map (·.name)).Nodup := by
  rw [profile.names]
  exact ((List.filter_sublist ..).map _).nodup (coreNamesNodup source)

private theorem findFunction_exact (source : CoreProgram program entry)
    (profile : FamilyModule program symbolic) {fn : Function} (member : fn ∈ symbolic.functions) :
    ∃ i, symbolic.functions.findIdx? (·.name == fn.name) = some i ∧
      symbolic.functions[i]? = some fn := by
  obtain ⟨index, inBounds, atIndex⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr member)
  have bound : index < symbolic.functions.size := by simpa using inBounds
  have atIndex' : symbolic.functions[index] = fn := atIndex
  have idx : symbolic.functions.findIdx? (·.name == fn.name) = some index := by
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨bound, by simp [atIndex'], ?_⟩
    intro j lt
    have inRange : j < symbolic.functions.size := Nat.lt_trans lt bound
    have names := functionNamesUnique source profile
    by_contra same
    have eq : symbolic.functions[j].name = fn.name := by simpa using same
    have sameIndex : j = index := List.nodup_iff_eq_of_getElem_eq.mp names j index
      (by simpa using inRange) (by simpa using bound) (by simpa [atIndex'] using eq)
    exact (Nat.ne_of_lt lt) sameIndex
  exact ⟨index, idx, (Array.getElem?_eq_getElem bound).trans (congrArg some atIndex')⟩

private theorem codeImportAbsent (source : CoreProgram program entry)
    (profile : FamilyModule program symbolic) {name : Name} {decl : LCNF.Decl .impure}
    (found : program.findDecl? name = some decl) {body : LCNF.Code .impure}
    (code : decl.value = .code body) :
    findImportTarget? symbolic (.declaration name) = none := by
  have absent := noImportForCode source profile (targetMember found) (by simp [isCodeDecl, code])
  rw [declNameOfLookup found] at absent
  exact Array.findIdx?_eq_none_iff.mpr fun imp mem =>
    Bool.eq_false_iff.mpr (Array.find?_eq_none.mp absent imp mem)

/-- The compiler and adapter equations at one internal declaration, including
the numeric index used for direct calls and for its public export. -/
private structure FamilyDeclarationLayout (program : Fir.LeanIR.ImpureProgram)
    (symbolic : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (name : Name) (decl : LCNF.Decl .impure) (code : LCNF.Code .impure)
    (fn : Function) (wasm : Wasm.Function) (index : Nat) : Prop where
  profile : FamilyFunction program decl fn
  compiled : compileCode { program, localKinds := functionBindings fn } code = .ok fn.body
  adapted : ∃ body, instructions symbolic fn [] fn.body = .ok body ∧
    wasm.body = body ++ functionTerminal symbolic fn
  params : wasm.params = List.replicate fn.params.size .i32
  locals : wasm.locals = List.replicate fn.locals.size .i32
  results : wasm.results = [.i32]
  called : callIndex? symbolic (.declaration name) = some index
  defined : target.wasmModule.imports[index]? = none
  found : target.wasmModule.funcs[index - target.wasmModule.imports.length]? = some wasm
  exported : target.wasmModule.findExport name.toString = some index

private theorem lowerFunctions (source : CoreProgram program entry)
    (lowered : lowerSupported program = .ok symbolic) :
    program.decls.filterMapM (lowerDecl program #[]) = .ok symbolic.functions := by
  have lowering : lower program = .ok symbolic := by
    cases checked : validateSupported program <;> cases ran : lower program <;>
      simp_all [lowerSupported, Bind.bind, Except.bind, pure, Except.pure]
  unfold lower lowerWithClosureTargetFilter at lowering
  simp only [coreCacheEmpty source, Option.map_none, ← show
    lowerDecl program #[] = lowerDeclWithClosureCandidates program #[] none from rfl,
    Bind.bind, Except.bind, pure, Except.pure] at lowering
  split at lowering <;> try contradiction
  rename_i fns collected
  split at lowering <;> try contradiction
  split at lowering <;> try contradiction
  cases lowering
  exact collected


private theorem loweredMember (source : CoreProgram program entry)
    (lowered : lowerSupported program = .ok symbolic)
    {decl : LCNF.Decl .impure} {fn : Function}
    (member : decl ∈ program.decls.toList)
    (emitted : lowerDecl program #[] decl = .ok (some fn)) :
    fn ∈ symbolic.functions := by
  have ran := lowerFunctions source lowered
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray] at ran
  cases eq : program.decls.toList.filterMapM (lowerDecl program #[]) with
  | error e => simp [eq] at ran
  | ok fns =>
    simp [eq] at ran
    rw [← ran]
    simpa using filterMapM_member eq member emitted

private theorem coreDeclarationLayout (source : CoreProgram program entry)
    (canonical : ObjectFamilyRCAnnotations program) (profile : FamilyModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic) (adapted : adapt symbolic = .ok target)
    {name : Name} {decl : LCNF.Decl .impure} (found : program.findDecl? name = some decl)
    {code : LCNF.Code .impure} (bodyEq : decl.value = .code code) :
    ∃ fn wasm index, FamilyDeclarationLayout program symbolic target name decl code fn wasm index := by
  have member := targetMember found
  obtain ⟨fn, loweredDecl, fnProfile⟩ :=
    lowerFamilyDeclaration source canonical member bodyEq
  have present := loweredMember source lowered member loweredDecl
  obtain ⟨i, idx, atIndex⟩ := findFunction_exact source profile present
  obtain ⟨row⟩ := LoweredInternalDeclaration.exists_of_lowerDecl bodyEq loweredDecl
  have compiled : compileCode { program, localKinds := functionBindings fn } code = .ok fn.body := by
    have eq := row.bodyCompiled
    change compileCode row.context code = .ok row.symbolicBody at eq
    rw [show row.symbolicBody = fn.body from (congrArg Function.body row.sourceFunctionEq).symm] at eq
    change compileCode { program, localKinds := row.localKinds } code = .ok fn.body at eq
    rwa [show row.localKinds = functionBindings fn from row.localKindsExact] at eq
  have named : fn.name = name := fnProfile.name.trans (declNameOfLookup found)
  rw [named] at idx
  obtain ⟨fns, adaptedFns, targetEq⟩ := adapt_preserves_module_layout adapted
  obtain ⟨fs, selected, aligned⟩ := coreAdaptedFunctions source profile
  have sameFns := Except.ok.inj (selected.symm.trans adaptedFns)
  subst fs
  have bound : i < symbolic.functions.toList.length := by
    simpa using (Array.getElem?_eq_some_iff.mp atIndex).choose
  have wasmBound : i < fns.length := by rwa [← aligned.length_eq]
  let wasm := fns[i]
  obtain ⟨tape, success, _⟩ := adaptFamilyBody source profile
    (profile.bodies fn present) []
  have actualFn : FirTalos.function symbolic fn = .ok wasm := by
    have mapAt : ∀ {xs : List Function} {ys : List Wasm.Function} {n : Nat} {f : Function} {g : Wasm.Function},
        xs.mapM (FirTalos.function symbolic) = .ok ys →
        xs[n]? = some f → ys[n]? = some g → FirTalos.function symbolic f = .ok g := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ eq; simp at eq
      | cons hd tl ih =>
        intro ys n f g eq atF atG
        cases step : FirTalos.function symbolic hd <;> cases next : tl.mapM (FirTalos.function symbolic) <;>
          simp [List.mapM_cons, step, next, Bind.bind, Except.bind, pure, Except.pure] at eq
        subst ys
        cases n with
        | zero => simpa [Option.some.inj (by simpa using atF : some hd = some f),
            Option.some.inj (by simpa using atG : some _ = some g)] using step
        | succ n => exact ih next (by simpa using atF) (by simpa using atG)
    apply mapAt (n := i) adaptedFns
    · simpa using atIndex
    · exact List.getElem?_eq_getElem wasmBound
  simp [FirTalos.function, success, Bind.bind, Except.bind, pure, Except.pure] at actualFn
  have lane (row : FVarId × AbiKind) (member : row ∈ (fn.params ++ fn.locals).toList) :
      abiKind row.2 = .i32 := by
    have obj := fnProfile.objectLocals row member
    rcases row with ⟨id, kind⟩
    cases kind <;> first | rfl | cases obj
  have params : wasm.params = List.replicate fn.params.size .i32 := by
    rw [← actualFn]
    apply List.map_eq_replicate_iff.mpr
    intro row member
    exact lane row (by simp [Array.toList_append, member])
  have locals : wasm.locals = List.replicate fn.locals.size .i32 := by
    rw [← actualFn]
    apply List.map_eq_replicate_iff.mpr
    intro row member
    exact lane row (by simp [Array.toList_append, member])
  have results : wasm.results = [.i32] := by
    obtain ⟨kind, _, resultEq, object⟩ := fnProfile.result
    have lane : abiKind kind = .i32 := by cases kind <;> first | rfl | cases object
    rw [← actualFn]
    simp [resultEq, lane]
  have body : wasm.body = tape ++ functionTerminal symbolic fn :=
    (congrArg Wasm.Function.body actualFn).symm
  let index := symbolic.imports.size + i
  have lengthImp := adapt_preserves_import_count adapted
  refine ⟨fn, wasm, index, fnProfile, compiled, ⟨tape, success, body⟩,
    params, locals, results, ?_, ?_, ?_, ?_⟩
  · simp [callIndex?, findFunctionTarget?, codeImportAbsent source profile found bodyEq, idx, index]
  · apply List.getElem?_eq_none
    simp [index, lengthImp]
  · rw [lengthImp, show index - symbolic.imports.size = i by simp [index], targetEq]
    exact List.getElem?_eq_getElem wasmBound
  · apply adapt_findExport_of_sourceExport adapted _ idx
    rw [layoutExports profile]
    exact Array.mem_map.mpr ⟨fn, present, named⟩

private theorem coreAdditionImport (profile : FamilyModule program symbolic)
    {hosts : FirTalos.Concrete.ResolvedHosts} (adapted : adapt symbolic = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts symbolic = .ok hosts) {index : Nat}
    (called : callIndex? symbolic (.declaration ``Nat.add) = some index)
    {decl : LCNF.Decl .impure} (found : program.findDecl? ``Nat.add = some decl)
    {data : Lean.ExternAttrData} (external : decl.value = .extern data) :
    ∃ imp, target.wasmModule.imports[index]? = some imp ∧
      hosts.spec.contracts[index]? = some
        (fun s a r => r = (externalFn natAddExternalOperation .tobject).invoke s a) ∧
      imp.params.length = 2 ∧ imp.results.length = 1 := by
  have mem := targetMember found
  have ext := importOfExtern profile mem (by simp [isCodeDecl, external])
  let pred := fun row : Fir.Wasm.Import => row.declaration? == some ``Nat.add
  let i := symbolic.imports.findIdx pred
  have hi : symbolic.imports.findIdx? pred = some i :=
    Array.findIdx?_eq_some_of_exists ⟨additionImport, ext, rfl⟩
  have callEq : callIndex? symbolic (.declaration ``Nat.add) = some i := by
    change (symbolic.imports.findIdx? pred <|> findFunctionTarget? symbolic ``Nat.add) = some i
    rw [hi]
    rfl
  have iEq := Option.some.inj (called.symm.trans callEq)
  rw [← iEq] at hi
  obtain ⟨inRange, matching, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
  obtain ⟨rowEq, _, _⟩ := importedDecl profile
    (Array.getElem_mem inRange) (beq_iff_eq.mp matching)
  have impAt : symbolic.imports[index]? = some additionImport :=
    (Array.getElem?_eq_getElem inRange).trans (congrArg some rowEq)
  obtain ⟨types, kind, host, typesEq, resultEq, _, hostAt, functionEq⟩ :=
    resolveHosts_external_at resolved impAt (show additionImport.key = .external ``Nat.add from rfl)
  have typesMatch : types = (⟨#[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject],
      LCNF.ImpureType.tobject⟩ : ExternalTypes) := (Option.some.inj typesEq).symm
  have kindMatch : kind = .tobject := by simpa [additionImport] using resultEq.symm
  subst types kind
  refine ⟨_, adaptedImport_at adapted impAt, ?_, rfl, rfl⟩
  simp only [FirTalos.Concrete.ResolvedHosts.spec, List.getElem?_map, hostAt, Option.map_some,
    Option.some.injEq]
  change (fun s a r => r = host.function.invoke s a) = _
  rw [functionEq]
  rfl

/-- Static information needed to expose the next instruction sequence in the
production compiler, including the compiler's assignment of local kinds. -/
private structure FamilyPrepared (program : Fir.LeanIR.ImpureProgram) (fn : Function)
    (scope : Scope) (code : LCNF.Code .impure) : Prop where
  valid : CoreCode program scope code
  typed : checkAnnotations code = true
  covers : ∀ id, id.name ∈ scope.vars ++ (codeBinders code).map (·.name) →
    ∃ kind, ObjectLocal (functionBindings fn) (id, kind)

private theorem FamilyDeclarationLayout.prepared {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : FamilyDeclarationLayout program symbolic target name decl code fn wasm index)
    (source : CoreProgram program entry) (canonical : ObjectFamilyRCAnnotations program)
    (found : program.findDecl? name = some decl) (bodyEq : decl.value = .code code) :
    FamilyPrepared program fn { vars := (paramIds decl.params).map (·.name) } code := by
  have member := targetMember found
  have valid := (source.declarations decl member).2.2
  have typed := checkedCode canonical member bodyEq
  have names : (functionBindings fn).map (·.fst.name) =
      (paramIds decl.params).map (·.name) ++ (codeBinders code).map (·.name) := by
    simp [functionBindings, layout.profile.params, parameterRows_names,
      show (fn.locals.toList.map (·.fst.name)) = (codeBinders code).map (·.name) by
        simpa [bodyEq] using layout.profile.locals]
  refine ⟨by simpa [bodyEq] using valid, typed, ?_⟩
  intro id mem
  apply lookupObjectRow
  · simpa only [functionBindings, Array.toList_append] using layout.profile.objectLocals
  · rwa [names]

private theorem FamilyPrepared.compiles {scope : Scope} {code : LCNF.Code .impure} {fn : Function}
    (prepared : FamilyPrepared program fn scope code)
    (canonical : ObjectFamilyRCAnnotations program) :
    ∃ body, compileCode { program, localKinds := functionBindings fn } code = .ok body ∧
      FamilyBody program (functionBindings fn) (fun _ => True) body :=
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
      (compileNamedArgs canonical (targetMember found) argRows reads arity.2)⟩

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
        FamilyBody program (functionBindings fn) (fun _ => True) code :=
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

private theorem coreEntryFrame {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : FamilyDeclarationLayout program symbolic target name decl code fn wasm index)
    {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
    {bytes : Nat} {args : Array Value} {words : List Word32} {env : Env}
    (state : CoreState runtime initial witness bytes)
    (bound : bindParams decl.params args = .ok env)
    (related : ObjectWords witness words args.toList) :
    CoreFrame fn runtime initial witness bytes env (wasm.toLocals (words.map physical)) := by
  have arity := bindParams_arity bound
  have wordsSize : words.length = args.size := by simpa using related.length_eq
  have paramsSize : fn.params.size = decl.params.size := by simp [layout.profile.params, parameterRows]
  have envEq : env = ((decl.params.toList.zip args.toList).map
      (fun pair => (pair.fst.fvarId, pair.snd))).reverse := by
    simp only [bindParams, arity, beq_self_eq_true, ↓reduceIte,
      FirTalos.Concrete.bindParamPairsFold_eq, List.append_nil, Except.ok.injEq] at bound
    exact bound.symm
  refine CoreFrame.mk state ?_ (by simp [Wasm.Function.toLocals, functionBindings, layout.locals,
    paramsSize, wordsSize, arity]) rfl
  intro id value found
  rw [envEq] at found
  obtain ⟨candidate, mem, named⟩ := FirTalos.Concrete.lookup_eq_some_mem found
  rw [List.mem_reverse] at mem
  obtain ⟨i, inBounds, atRow⟩ := List.mem_iff_getElem.mp mem
  have zipBound : i < min decl.params.toList.length args.toList.length := by
    simpa only [List.length_map, List.length_zip] using inBounds
  have paramBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_left ..)
  have semanticBound := Nat.lt_of_lt_of_le zipBound (Nat.min_le_right ..)
  have wordBound : i < words.length := by simpa [wordsSize] using semanticBound
  rw [List.getElem_map, List.getElem_zip] at atRow
  have candidateEq : decl.params.toList[i].fvarId = candidate := congrArg Prod.fst atRow
  have valueEq : args.toList[i] = value := congrArg Prod.snd atRow
  have bindingBound : i < fn.params.toList.length := by simpa [paramsSize] using paramBound
  have binding : fn.params.toList[i]? = some (candidate, paramKind decl.params.toList[i]) := by
    rw [List.getElem?_eq_getElem bindingBound]
    simpa [layout.profile.params, parameterRows] using candidateEq
  have unique : (fn.params.toList.map (·.fst.name)).Nodup := by
    simpa [Array.toList_append] using (List.nodup_append.mp
      (by simpa [Array.toList_append, List.map_append] using layout.profile.distinctLocals :
        ((fn.params.toList.map (·.fst.name)) ++ fn.locals.toList.map (·.fst.name)).Nodup)).1
  refine ⟨i, words[i], FirTalos.Concrete.findFVar?_append_eq_some_of_getElem? unique binding named, ?_, ?_⟩
  · simp [Wasm.Function.toLocals, Wasm.Locals.get, wordBound]
  · rw [← valueEq]
    exact related.get wordBound semanticBound

private theorem coreFunctionReturns {program : Fir.LeanIR.ImpureProgram} {symbolic : Fir.Wasm.Module}
    {target : AdaptedModule} {name : Name} {decl : LCNF.Decl .impure}
    {code : LCNF.Code .impure} {fn : Function} {wasm : Wasm.Function} {index : Nat}
    (layout : FamilyDeclarationLayout program symbolic target name decl code fn wasm index)
    {env : Wasm.HostEnv Host} {initial final : Wasm.Store Host}
    {args : List Wasm.Value} {result : Wasm.Value}
    (arity : args.length = decl.params.size)
    (body : Wasm.wp target.wasmModule wasm.body (ExactReturnControlPost final result)
      initial (wasm.toLocals args) env) :
    Wasm.TerminatesWith env target.wasmModule index initial args.reverse
      (ExactReturnPost final result []) := by
  have arityEq : wasm.numParams = args.reverse.length := by
    simp [Wasm.Function.numParams, layout.params, layout.profile.params, parameterRows, arity]
  apply terminatesWith_of_wp_body_at layout.defined layout.found
  rw [arityEq, List.take_length, List.reverse_reverse]
  apply Wasm.wp.conseq _ body
  intro continuation returned
  change continuation = .Return final [result] at returned
  subst continuation
  simp [FunctionBodyPost, layout.results, ExactReturnPost, arityEq]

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
    (profile : FamilyModule program symbolic)
    (lowered : lowerSupported program = .ok symbolic)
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
      coreDeclarationLayout source canonical profile lowered adaptedModule found code
    have same := Option.some.inj (called.symm.trans layout.called)
    subst targetIndex
    obtain ⟨calleeBody, adaptedCallee, bodyEq⟩ := layout.adapted
    have calleeFrame := coreEntryFrame layout (CoreFrame.state frame) bound represented
    rw [Nat.add_assoc] at calleeFrame
    obtain ⟨after, word, nextWitness, extension, state, nextDescriptors, result, ran⟩ :=
      calleeIH (suffix := FirTalos.functionTerminal symbolic calleeFn)
        (layout.prepared source canonical found code) layout.compiled adaptedCallee calleeFrame descriptors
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
  obtain ⟨symbolic, lowered, profile⟩ := objectFamilyLowering source canonical
  obtain ⟨target, adapted⟩ := objectFamilyAdapted source profile
  obtain ⟨hosts, resolved⟩ := objectFamilyResolved source profile
  refine ⟨symbolic, target, hosts, lowered, objectFamilyValidated source profile, adapted, resolved, ?_⟩
  intro runtime final initial witness args words bytes value decl code env related objects descriptors installed clear
    operands budget found codeEq bound execution
  obtain ⟨fn, wasm, index, layout⟩ :=
    coreDeclarationLayout source canonical profile lowered adapted found codeEq
  obtain ⟨body, numeric, wasmBody⟩ := layout.adapted
  have initialState : CoreState runtime initial witness bytes := CoreState.mk related objects installed clear budget
  have frame := coreEntryFrame layout initialState bound operands
  obtain ⟨after, word, nextWitness, _, state, _, result, ran⟩ :=
    preserveFamilyBody source canonical profile lowered adapted resolved execution
      (reserve := 0) (suffix := FirTalos.functionTerminal symbolic fn)
      (layout.prepared source canonical found codeEq) layout.compiled numeric (by simpa using frame) descriptors
  have size := operands.length_eq.trans (Array.length_toList.trans
    (bindParams_arity bound).symm)
  obtain ⟨fuelBound, terminates⟩ := coreFunctionReturns layout (initial := initial)
    (args := words.map physical) (by simpa using size) (wasmBody.symm ▸ ran)
  refine ⟨index, layout.exported, fuelBound, ?_⟩
  intro fuel enough
  obtain ⟨values, store, ran, rfl, rfl⟩ := terminates fuel enough
  exact ⟨_, _, ran, nextWitness, physical word, (CoreState.related state), (CoreState.clear state),
    physicalOfLane_related result, rfl⟩

end FirBlueprint.Targets.ObjectFamilyRCFragment
