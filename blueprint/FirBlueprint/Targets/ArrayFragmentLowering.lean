import FirBlueprint.Contracts.ArrayFragment
import FirBlueprint.Targets.CoreFragmentLowering
import FirBlueprint.Targets.NatFragmentLowering

/-! Static admission and exact symbolic lowering for object code with array imports. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds codeBinders altsBinders declBinders)
open FirBlueprint.Contracts.CoreFragment
open private bindersUniqueOfNames insertObjectRows findObjectRow
  from FirBlueprint.Targets.NatFragmentLowering
open private erasedOnlyParameterAux parameterAcceptsErasedForwardingAux
  erasedParameterTraversalFuel namedArgsForwardToErasedParameterAux
  letValueForwardsToErasedParameterAux fvarForwardedToErasedParameterAux
  fvarForwardedToErasedParameterAltAux replaceLocalKind from Fir.Wasm.Lower

open FirBlueprint.Contracts.ArrayFragment
open FirBlueprint.Targets.CoreFragment (ObjectLocal CoreRuntimeOp CallAvailable coreObjectCompatible
  readInstructions compileCoreLiteral compileCoreCtor compileCoreProj compileCoreCall
  compileCoreReturn compileCoreCaseArm compileCoreCases)
open private FirBlueprint.Targets.CoreFragment.targetMember
  FirBlueprint.Targets.CoreFragment.callTarget
  FirBlueprint.Targets.CoreFragment.alt_all
  FirBlueprint.Targets.CoreFragment.foldPreserves
  FirBlueprint.Targets.CoreFragment.objectKindFacts
  FirBlueprint.Targets.CoreFragment.ParameterABI
  FirBlueprint.Targets.CoreFragment.parameterRows
  FirBlueprint.Targets.CoreFragment.checkedParameterKind
  FirBlueprint.Targets.CoreFragment.parameterKinds
  FirBlueprint.Targets.CoreFragment.parameterKind
  FirBlueprint.Targets.CoreFragment.Covers
  FirBlueprint.Targets.CoreFragment.objectArgRows
  FirBlueprint.Targets.CoreFragment.supportedArgRows
  FirBlueprint.Targets.CoreFragment.StableLocals
  FirBlueprint.Targets.CoreFragment.extendLocals
  FirBlueprint.Targets.CoreFragment.ctorTagFits
  FirBlueprint.Targets.CoreFragment.ctorRefines
  FirBlueprint.Targets.CoreFragment.normalizedCaseTable
  FirBlueprint.Targets.CoreFragment.arrayForM_ok
  FirBlueprint.Targets.CoreFragment.compileArgsFromRows
  FirBlueprint.Targets.CoreFragment.compilerCaseMode
  FirBlueprint.Targets.CoreFragment.altBindersSublist
  FirBlueprint.Targets.CoreFragment.allObjectUpdates
  FirBlueprint.Targets.CoreFragment.lookupObjectRow
  FirBlueprint.Targets.CoreFragment.RuntimeIndexGood
  FirBlueprint.Targets.CoreFragment.collectRuntimeStep
  from FirBlueprint.Targets.CoreFragmentLowering

open FirBlueprint.Targets.CoreFragment

namespace FirBlueprint.Targets.ArrayFragment

open NatFragment (objectRows)

variable {program : ImpureProgram} {entryName : Name} {scope : Scope}
variable {code : LCNF.Code .impure} {decl : LCNF.Decl .impure}


theorem codeDeclShape (valid : ArrayDecl program decl) {body : LCNF.Code .impure}
    (value : decl.value = .code body) :
    arrayArity? decl.name = none ∧ ArrayCode program { vars := (paramIds decl.params).map (·.name) } body := by
  simpa only [value] using valid.2.2

theorem codeCanonical (valid : ArrayDecl program decl) (typed : CanonicalArrayDecl decl)
    {body : LCNF.Code .impure} (value : decl.value = .code body) : CanonicalCoreDecl decl := by
  simpa [CanonicalArrayDecl, (codeDeclShape valid value).1] using typed

private theorem resultType (typed : CanonicalArrayDecl decl) : decl.type = LCNF.ImpureType.tobject := by
  unfold CanonicalArrayDecl at typed
  split at typed <;> exact typed.1

theorem parameterTypes (typed : CanonicalArrayDecl decl) :
    ∀ p ∈ decl.params.toList, p.type = LCNF.ImpureType.tobject ∨ p.type = LCNF.ImpureType.erased := by
  unfold CanonicalArrayDecl at typed
  split at typed
  · intro p present
    have profile := typed.2
    cases params : decl.params.toList with
    | nil => simp [params] at present
    | cons hd rest =>
      rw [params, arrayParamTypes] at profile
      rw [params] at present
      rcases List.mem_cons.mp present with rfl | present
      · exact Or.inr profile.1
      · exact Or.inl (profile.2 _ present)
  · exact fun p member => Or.inl (typed.2.1 p member)

theorem lookupOperands {name : Name} {target : LCNF.Decl .impure}
    {args : Array (LCNF.Arg .impure)}
    (found : program.findDecl? name = some target)
    (operands : CallOperands program scope name args) :
    List.Forall₂ (Operand scope) target.params.toList args.toList := by
  unfold CallOperands at operands
  rw [found] at operands
  exact List.forall₂_iff_zip.mpr ⟨operands.1, fun h => operands.2.1 _ h⟩

private theorem operandMember {name : Name} {args : Array (LCNF.Arg .impure)}
    (operands : CallOperands program scope name args) {arg : LCNF.Arg .impure}
    (member : arg ∈ args.toList) : ∃ p, Operand scope p arg := by
  cases found : program.findDecl? name with
  | none => simp [CallOperands, found] at operands
  | some target =>
    have paired := lookupOperands found operands
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp member
    have length := paired.length_eq
    exact ⟨_, paired.get (by omega) index.isLt⟩

private theorem codeScope (valid : ArrayCode program scope code)
    (typed : checkCoreAnnotations code = true) (vars : List FVarId)
    (ids : vars.map (·.name) = scope.vars) :
    Fir.LeanIR.ImpureHygiene.codeScoped { vars } code = true := by
  have contains (vars : List FVarId) (id : FVarId) (member : id.name ∈ vars.map (·.name)) :
      vars.contains id = true := by
    obtain ⟨old, present, same⟩ := List.mem_map.mp member
    have equal : old = id := by cases old; cases id; cases same; rfl
    simpa [equal] using present
  induction valid generalizing vars with
  | ret inScope => simpa [Fir.LeanIR.ImpureHygiene.codeScoped] using contains vars _ (ids ▸ inScope)
  | @letBind scope decl tail valid _ ih =>
    obtain ⟨annotation, next⟩ := coreAnnotations_let typed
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
      | call _ args =>
        apply Array.all_eq_true'.mpr
        intro arg member
        obtain ⟨p, related⟩ := operandMember args (Array.mem_toList_iff.mpr member)
        cases arg with
        | fvar id => exact contains vars id (ids ▸ related.2)
        | erased => rfl
        | type _ impossible => nomatch impossible
    have nextIds : (decl.fvarId :: vars).map (·.name) = (scope.bind program decl).vars :=
      congrArg (decl.fvarId.name :: ·) ids
    simpa [Fir.LeanIR.ImpureHygiene.codeScoped, annotation, LCNF.ImpureType.tobject,
      scopedValue] using ih next (decl.fvarId :: vars) nextIds
  | @cases scope cases inScope table _ ih =>
    obtain ⟨annotation, typedBranches⟩ := coreAnnotations_cases typed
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

private theorem declarationHygiene (valid : ArrayDecl program decl) (typed : CanonicalArrayDecl decl) :
    Fir.LeanIR.ImpureHygiene.declHygienic decl = true := by
  have signature : decl.params.all (fun param =>
      Fir.LeanIR.ImpureHygiene.exprScoped (paramIds decl.params) param.type) = true := by
    apply Array.all_eq_true'.mpr
    intro param member
    rcases parameterTypes typed param (Array.mem_toList_iff.mpr member) with lane | lane <;>
      simp [lane, LCNF.ImpureType.tobject, LCNF.ImpureType.erased]
  have distinct := bindersUniqueOfNames valid.2.1
  cases value : decl.value with
  | extern _ => simpa [Fir.LeanIR.ImpureHygiene.declHygienic, declBinders, value,
      signature, resultType typed, LCNF.ImpureType.tobject] using distinct
  | code body =>
    have bodyValid : ArrayCode program { vars := (paramIds decl.params).map (·.name) } body :=
      (codeDeclShape valid value).2
    have annotations : checkCoreAnnotations body = true := by simpa only [value] using (codeCanonical valid typed value).2.2
    have bodyScoped := codeScope bodyValid annotations (paramIds decl.params) rfl
    simpa [Fir.LeanIR.ImpureHygiene.declHygienic, declBinders, value,
      signature, resultType typed, LCNF.ImpureType.tobject, bodyScoped] using distinct

private theorem codeCache (valid : ArrayCode program scope code) (acc : Array Name) :
    collectCachedCallsCode acc code = acc := by
  induction valid with
  | ret => apply collectCachedCallsCode_return
  | @letBind scope decl tail value _ ih =>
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
  | @cases scope cases _ _ _ ih =>
    rw [collectCachedCallsCode, ← Array.foldl_toList]
    apply FirBlueprint.Targets.CoreFragment.foldPreserves
    intro alt _
    have valid := ih alt.val (Array.mem_toList_iff.mpr alt.property)
    obtain ⟨alt, member⟩ := alt
    cases alt with
    | ctorAlt info body => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using valid
    | default body => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using valid
    | alt _ _ _ impossible => nomatch impossible

theorem arrayCacheEmpty (source : ArrayProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply FirBlueprint.Targets.CoreFragment.foldPreserves
  intro decl member
  have valid := source.declarations decl member
  cases value : decl.value with
  | extern _ => rfl
  | code code => exact codeCache (codeDeclShape valid value).2 #[]

private theorem codeStaticSafety (valid : ArrayCode program scope code) :
    (∀ shapes, closureFlowSafeCode program shapes code = true) ∧
      (∀ facts, reuseCapacitySafeCode facts code = true) := by
  induction valid with
  | ret => simp [reuseCapacitySafeCode]
  | @letBind scope decl tail value _ ih =>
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
  | @cases scope cases _ _ _ ih =>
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

/-- With no erased sink, a finite forwarding path cannot arise, even in a
recursive component of the declaration graph. -/
private theorem noForwarding (valid : ArrayCode program scope code) (fuel : Nat)
    (visited : List (Name × Name)) (id : FVarId)
    (noSink : ∀ target ∈ program.decls.toList, ∀ param ∈ target.params.toList,
      param.type = LCNF.ImpureType.tobject →
      parameterAcceptsErasedForwardingAux program fuel visited target param = false) :
    fvarForwardedToErasedParameterAux program fuel visited id code = false := by
  induction valid with
  | ret => simp [fvarForwardedToErasedParameterAux]
  | @letBind scope decl tail value _ ih =>
    rw [fvarForwardedToErasedParameterAux, ih, Bool.or_false]
    cases valueEq : decl.value
    case fap callee args _ =>
      rw [valueEq] at value
      cases value with
      | call called operands =>
        obtain ⟨target, found, _, arity⟩ := FirBlueprint.Targets.CoreFragment.callTarget called
        have paired := lookupOperands found operands
        rw [letValueForwardsToErasedParameterAux, namedArgsForwardToErasedParameterAux, found]
        change (decide (_ ≤ _) && _) = false
        rw [Array.extract_eq_self_of_le arity.ge]
        apply Bool.and_eq_false_iff.mpr
        right
        apply Array.any_eq_false'.mpr
        intro pair _
        have inZip : pair.val ∈ target.params.toList.zip args.toList := by
          simpa only [← Array.toList_zip] using Array.mem_toList_iff.mpr pair.property
        have validArg := List.forall₂_zip paired inZip
        cases arg : pair.val.snd with
        | fvar id =>
          have member : pair.val.fst ∈ target.params.toList := (List.of_mem_zip (by simpa only [Prod.mk.eta] using inZip)).1
          have paramType : pair.val.fst.type = LCNF.ImpureType.tobject := (arg ▸ validArg).1
          simp [noSink target (FirBlueprint.Targets.CoreFragment.targetMember found) pair.val.fst member paramType]
        | erased => simp
        | type _ impossible => nomatch impossible
    all_goals try (rw [valueEq] at value; cases value)
    all_goals simp [letValueForwardsToErasedParameterAux]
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

private theorem noErasedSink (source : ArrayProgram program entryName)
    (fuel : Nat) (visited : List (Name × Name))
    (decl : LCNF.Decl .impure) (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) (_ : param ∈ decl.params.toList)
    (type : param.type = LCNF.ImpureType.tobject) :
    parameterAcceptsErasedForwardingAux program fuel visited decl param = false := by
  induction fuel generalizing visited decl param with
  | zero =>
    rw [parameterAcceptsErasedForwardingAux, type]
    simp [erasedParameterSinkType_tobject, erasedParameterCarrierType, erasedOnlyParameterAux]
  | succ fuel ih =>
    have noPath : erasedOnlyParameterAux program (fuel + 1) visited decl param = false := by
      cases value : decl.value with
      | extern _ => simp [erasedOnlyParameterAux, value]
      | code body =>
        have valid := (codeDeclShape (source.declarations decl member) value).2
        have absent := noForwarding valid fuel ((decl.name, param.fvarId.name) :: visited)
          param.fvarId (fun target found p pFound ty => ih _ target found p pFound ty)
        simp [erasedOnlyParameterAux, value, absent]
    rw [parameterAcceptsErasedForwardingAux, type]
    simp [erasedParameterSinkType_tobject, noPath]

private theorem parameterRetained (source : ArrayProgram program entryName)
    (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) : erasedOnlyParameter program decl param = false := by
  cases value : decl.value with
  | extern data => simp [erasedOnlyParameter, value]
  | code body =>
    have valid : ArrayCode program { vars := (paramIds decl.params).map (·.name) } body :=
      (codeDeclShape (source.declarations decl member) value).2
    simp [erasedOnlyParameter, value, fvarForwardedToErasedParameter,
      noForwarding valid _ [] param.fvarId (noErasedSink source _ [])]

private theorem coreResultKind (typed : CanonicalArrayDecl decl) :
    ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ kind.isObjectLike = true := by
  have compatible := FirBlueprint.Targets.tobjectResultCompatible decl
    (by rw [resultType typed, abiKind?_tobject])
  cases selected : effectiveDeclarationResultKind? decl with
  | none => simp [selected, resultKindCompatible] at compatible
  | some kind =>
    refine ⟨kind, rfl, ?_⟩
    cases kind <;> first | rfl | simp [selected, resultKindCompatible, AbiKind.leanCompatible,
      AbiKind.refines, AbiKind.isObjectLike] at compatible

private theorem externalResultKind (typed : CanonicalArrayDecl decl) {data : Lean.ExternAttrData}
    (value : decl.value = .extern data) : effectiveDeclarationResultKind? decl = some .tobject := by
  simp [effectiveDeclarationResultKind?, resultType typed, value, abiKind?_tobject,
    Bind.bind, Option.bind, pure, Pure.pure]


theorem codeParameterABI (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (member : decl ∈ program.decls.toList)
    {body : LCNF.Code .impure} (value : decl.value = .code body) :
    FirBlueprint.Targets.CoreFragment.ParameterABI program decl :=
  fun p occurs => ⟨(codeCanonical (source.declarations decl member) (canonical decl member) value).2.1 p occurs,
    parameterRetained source member p⟩

private theorem parameterKindOfType (source : ArrayProgram program entryName)
    {p : LCNF.Param .impure} (member : decl ∈ program.decls.toList)
    (type : p.type = LCNF.ImpureType.tobject ∨ p.type = LCNF.ImpureType.erased) :
    ∃ kind, declarationParamKind? program decl p = some kind ∧
      checkedDeclarationParamKind program decl p = .ok kind ∧ abiTypeKnown p.type = true := by
  rcases type with obj | erased
  · exact ⟨.tobject, by simp [declarationParamKind?, obj, abiKind?_tobject, parameterRetained source member],
      by simp [checkedDeclarationParamKind, checkedAbiKind?, obj, abiKind?_tobject,
        parameterRetained source member, Bind.bind, Except.bind, pure, Except.pure], by rw [obj]; rfl⟩
  · have retained : erasedOnlyParameter program decl p = false := by
      exact parameterRetained source member p
    exact ⟨.erased, by simp [declarationParamKind?, erased, abiKind?_erased, retained],
      by simp [checkedDeclarationParamKind, checkedAbiKind?, erased, abiKind?_erased,
        retained, Bind.bind, Except.bind, pure, Except.pure], by rw [erased]; rfl⟩

/-- An operand read is either an object local or the canonical erased word. -/
inductive OperandRead where
  | object (row : FVarId × AbiKind)
  | erased

def OperandRead.kind : OperandRead → AbiKind
  | .object row => row.2
  | .erased => .erased

def OperandRead.instruction : OperandRead → Instruction
  | .object row => .localGet row.1
  | .erased => .i32Const .erased 0

def OperandRead.sourceArg : OperandRead → LCNF.Arg .impure
  | .object row => .fvar row.1
  | .erased => .erased

def OperandRead.parameterKind : OperandRead → AbiKind
  | .object _ => .tobject
  | .erased => .erased

def OperandRead.Valid (locals : LocalKinds) : OperandRead → Prop
  | .object row => ObjectLocal locals row
  | .erased => True

def readOperands (reads : List OperandRead) : List Instruction :=
  reads.map OperandRead.instruction

/-- The expected lane refines the raw type of each argument directly. -/
def OperandRead.Matches (actual : OperandRead) (expected : AbiKind) : Prop :=
  actual.kind.leanCompatible expected = true

theorem supportedCompiledArgs (source : ArrayProgram program entryName)
    {context : Context} (ctx : context.program = program)
    {target : LCNF.Decl .impure} (member : target ∈ program.decls.toList)
    {args : Array (LCNF.Arg .impure)}
    (operands : List.Forall₂ (Operand scope) target.params.toList args.toList)
    (covers : FirBlueprint.Targets.CoreFragment.Covers context.localKinds scope.vars) :
    ∃ input : List OperandRead, ∃ expected : List AbiKind,
      (∀ read ∈ input, read.Valid context.localKinds) ∧
      input.map OperandRead.sourceArg = args.toList ∧
      input.map OperandRead.parameterKind = expected ∧
      List.Forall₂ OperandRead.Matches input expected ∧
      declarationParameterKinds? program target = some expected.toArray ∧
      supportedDeclarationArgumentKinds? program context.localKinds target args =
        some (input.map OperandRead.kind).toArray ∧
      compileDeclarationArguments context target args =
        .ok (readOperands input, (input.map OperandRead.kind).toArray) := by
  subst program
  let support : (LCNF.Param .impure × LCNF.Arg .impure) × AbiKind → Option AbiKind := fun ((p, a), k) => do
    let actual ← supportedArgKind? context.localKinds a
    match abiValueKind? p.type with
    | none => some .erased
    | some _ => if actual.leanCompatible k then some actual else none
  let compile (acc : List Instruction × Array AbiKind) (pair : LCNF.Param .impure × LCNF.Arg .impure) :
      Except CompileError (List Instruction × Array AbiKind) := do
    let expected ← checkedDeclarationParamKind context.program target pair.1
    let (argument, actual) ← compileDeclarationArgument context pair.1 pair.2
    unless actual.leanCompatible expected do
      throw (.malformed "named-call argument is not Lean-compatible with its parameter ABI")
    return (acc.1 ++ argument, acc.2.push actual)
  have go {ps as} (paired : List.Forall₂ (Operand scope) ps as) :
      ∃ (input : List OperandRead) (expected : List AbiKind),
        (∀ read ∈ input, read.Valid context.localKinds) ∧
        input.map OperandRead.sourceArg = as ∧
        input.map OperandRead.parameterKind = expected ∧
        List.Forall₂ OperandRead.Matches input expected ∧
        ps.mapM (declarationParamKind? context.program target) = some expected ∧
        ((ps.zip as).zip expected).mapM support = some (input.map OperandRead.kind) ∧
        ∀ acc, (ps.zip as).foldlM compile acc =
          .ok (acc.1 ++ readOperands input, acc.2 ++ (input.map OperandRead.kind).toArray) := by
    induction paired with
    | nil => exact ⟨[], [], by simp, rfl, rfl, .nil, rfl, rfl, fun acc => by simp [readOperands, pure, Except.pure]⟩
    | @cons p a ps as pair _ ih =>
      obtain ⟨input, expected, reads, argEq, kindListEq, agreement, kinds, supported, compiled⟩ := ih
      have step (arg : OperandRead) (kind : AbiKind) (read : arg.Valid context.localKinds)
          (compatible : arg.Matches kind) (sourceArg : arg.sourceArg = a)
          (parameterKind : arg.parameterKind = kind)
          (kindEq : declarationParamKind? context.program target p = some kind)
          (supportedHead : support ((p, a), kind) = some arg.kind)
          (compiledHead : ∀ acc, compile acc (p, a) =
            .ok (acc.1 ++ [arg.instruction], acc.2.push arg.kind)) :
          ∃ (input : List OperandRead) (expected : List AbiKind),
            (∀ read ∈ input, read.Valid context.localKinds) ∧
            input.map OperandRead.sourceArg = a :: as ∧
            input.map OperandRead.parameterKind = expected ∧
            List.Forall₂ OperandRead.Matches input expected ∧
            (p :: ps).mapM (declarationParamKind? context.program target) = some expected ∧
            (((p :: ps).zip (a :: as)).zip expected).mapM support = some (input.map OperandRead.kind) ∧
            ∀ acc, ((p :: ps).zip (a :: as)).foldlM compile acc =
              .ok (acc.1 ++ readOperands input, acc.2 ++ (input.map OperandRead.kind).toArray) := by
        refine ⟨arg :: input, kind :: expected, ?_, by simp [sourceArg, argEq],
          by simp [parameterKind, kindListEq], .cons compatible agreement, ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | mem
          · exact read
          · exact reads r mem
        · simp [List.mapM_cons, kindEq, kinds]
        · simp [List.mapM_cons, supportedHead, supported]
        · intro acc
          simp only [List.zip_cons_cons, List.foldlM_cons, compiledHead, Bind.bind, Except.bind, compiled]
          apply congrArg Except.ok
          congr 1
          · simp [readOperands, List.append_assoc]
          · apply Array.toList_inj.mp
            simp
      cases a with
      | erased =>
        obtain ⟨k, kEq, checked, _⟩ := parameterKindOfType source member (Or.inr pair)
        have kType : k = .erased := by
          have retained : erasedOnlyParameter context.program target p = false := by
            exact parameterRetained source member p
          simpa [declarationParamKind?, show p.type = LCNF.ImpureType.erased from pair, abiKind?_erased, retained] using kEq.symm
        subst k
        exact step .erased .erased trivial rfl rfl rfl kEq
          (by simp [support, supportedArgKind?, abiValueKind?, show p.type = LCNF.ImpureType.erased from pair, abiKind?_erased, OperandRead.kind, show AbiKind.erased.leanCompatible .erased = true from rfl])
          (fun acc => by simp [compile, checked, compileDeclarationArgument, compileArg,
            checkedAbiKind?, show p.type = LCNF.ImpureType.erased from pair, abiKind?_erased,
            OperandRead.kind, OperandRead.instruction, show AbiKind.erased.leanCompatible .erased = true from rfl,
            Bind.bind, Except.bind, pure, Except.pure])
      | fvar id =>
        obtain ⟨k, read⟩ := covers id pair.2
        have retained := parameterRetained source member p
        have abi : declarationParamKind? context.program target p = some .tobject := by
          simp [declarationParamKind?, pair.1, abiKind?_tobject, retained]
        have checked : checkedDeclarationParamKind context.program target p = .ok .tobject := by
          simp [checkedDeclarationParamKind, checkedAbiKind?, pair.1, abiKind?_tobject,
            retained, Bind.bind, Except.bind, pure, Except.pure]
        have compatible := coreObjectCompatible read.2 (rfl : AbiKind.tobject.isObjectLike = true)
        exact step (.object (id, k)) .tobject read compatible rfl rfl abi
          (by simp [support, supportedArgKind?, read.1, abiValueKind?, pair.1, abiKind?_tobject,
            compatible, OperandRead.kind])
          (fun acc => by simp [compile, checked, compileDeclarationArgument, compileArg, read.1,
            checkedAbiKind?, pair.1, abiKind?_tobject, compatible, OperandRead.kind,
            OperandRead.instruction, Bind.bind, Except.bind, pure, Except.pure])
      | type _ impossible => nomatch impossible
  obtain ⟨input, expected, reads, argEq, kindEq, agreement, kinds, supported, compiled⟩ := go operands
  have arity : args.size = target.params.size := by simpa using operands.length_eq.symm
  have selected : declarationParameterKinds? context.program target = some expected.toArray := by
    simp [declarationParameterKinds?, Array.mapM_eq_mapM_toList, kinds]
  refine ⟨input, expected, reads, argEq, kindEq, agreement, selected, ?_, ?_⟩
  · simp only [supportedDeclarationArgumentKinds?, arity, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, selected, Bind.bind, Option.bind_some, Array.mapM_eq_mapM_toList,
      Array.toList_zip, List.toList_toArray]
    exact congrArg (Option.map List.toArray) supported
  · unfold compileDeclarationArguments
    rw [arity]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ← Array.foldlM_toList, Array.toList_zip]
    simpa only [List.nil_append, Array.empty_append] using compiled ([], #[])

private theorem supportedValue (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) {locals : LocalKinds} {binder : LCNF.LetDecl .impure}
    (valid : ArrayLet program scope binder.value) (typed : binder.type = LCNF.ImpureType.tobject)
    (localKinds : FirBlueprint.Targets.CoreFragment.StableLocals locals scope) :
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
    | proj _ occurs stable => exact ⟨.tobject, by simp [supportedLetDeclKind?, abi, value,
        localKinds.2 id occurs stable, AbiKind.isObjectField], rfl, fun _ => rfl⟩
  | fap name args =>
    rw [value] at valid
    cases valid with
    | call called operands =>
      obtain ⟨target, found, _, arity⟩ := FirBlueprint.Targets.CoreFragment.callTarget called
      have targetTyped := canonical target (FirBlueprint.Targets.CoreFragment.targetMember found)
      obtain ⟨result, selected, object⟩ := coreResultKind targetTyped
      obtain ⟨_, _, _, _, _, _, _, arguments, _⟩ :=
        supportedCompiledArgs source (context := { program, localKinds := locals }) rfl
          (FirBlueprint.Targets.CoreFragment.targetMember found) (lookupOperands found operands) localKinds.1
      have supported : supportedNamedCall program locals .tobject name args = true := by
        cases body : target.value <;>
          simp [supportedNamedCall, found, body, selected, arguments, (FirBlueprint.Targets.CoreFragment.objectKindFacts object).2.1]
      refine ⟨result, by simp [supportedLetDeclKind?, abi, value, supported, found, selected], object, ?_⟩
      intro stable
      cases body : target.value with
      | extern data => exact Option.some.inj (selected.symm.trans (externalResultKind targetTyped body))
      | code body => exact False.elim (stable (by simp [Scope.bind, value, found, body]))
  | _ => rw [value] at valid; cases valid

private theorem supportedBody (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (valid : ArrayCode program scope code)
    (typed : checkCoreAnnotations code = true) {expected : AbiKind}
    (result : expected.isObjectLike = true) {locals : LocalKinds} (rows : FirBlueprint.Targets.CoreFragment.StableLocals locals scope)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    supportedCodeWithJoins program [] locals (some expected) facts sharing code = true := by
  induction valid generalizing locals facts sharing with
  | ret occurs =>
    obtain ⟨_, found, object⟩ := rows.1 _ occurs
    simp [supportedCodeWithJoins, found, coreObjectCompatible object result]
  | @letBind scope binder tail value _ ih =>
    obtain ⟨annotation, next⟩ := coreAnnotations_let typed
    obtain ⟨kind, found, object, stable⟩ := supportedValue source canonical value annotation rows
    have nextSupported := ih next (FirBlueprint.Targets.CoreFragment.extendLocals rows object stable) facts
      (eraseSupportedSharingFact sharing binder.fvarId)
    cases valueEq : binder.value <;>
      first | simpa only [supportedCodeWithJoins, found, valueEq] using nextSupported
            | (rw [valueEq] at value; cases value)
  | @cases scope cases occurs table _ ih =>
    obtain ⟨kind, found, object⟩ := rows.1 _ occurs
    have mode : supportedCaseDiscriminatorMode? kind = some .objectTag := by
      cases kind <;> first | rfl | cases object
    obtain ⟨annotation, next⟩ := coreAnnotations_cases typed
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
    have allArms := arms _ table fun alt member branchFacts => ih alt member (next alt member) rows branchFacts sharing
    simp [supportedCodeWithJoins, annotation, abiTypeKnown, abiValueKind?, abiKind?_tobject,
      resultKindCompatible, coreObjectCompatible (rfl : AbiKind.tobject.isObjectLike = true) result,
      FirBlueprint.Targets.CoreFragment.normalizedCaseTable table, found, mode, allArms]

private theorem uniqueParams (distinct : ((declBinders decl).map (·.name)).Nodup) :
    ((paramIds decl.params).map (·.name)).Nodup := by
  have unique := distinct
  cases value : decl.value with
  | extern _ => simpa [declBinders, value] using unique
  | code body =>
    simp only [declBinders, value, List.map_append, List.nodup_append] at unique
    exact unique.1

private theorem uniqueParamIds (distinct : ((declBinders decl).map (·.name)).Nodup) :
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
  simp [go _ (uniqueParams distinct) id member]

private theorem supportedDeclaration (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (member : decl ∈ program.decls.toList) :
    supportedDecl program decl = true := by
  have valid := source.declarations decl member
  have typed := canonical decl member
  have head : abiTypeKnown decl.type = true := by rw [resultType typed]; rfl
  simp only [supportedDecl, declarationHygiene valid typed, uniqueParamIds valid.2.1, head, Bool.true_and]
  cases value : decl.value with
  | extern _ =>
    rw [addSupportedDeclarationParams?, ← Array.foldlM_toList]
    have accepts (ps : List (LCNF.Param .impure))
        (known : ∀ p ∈ ps, p.type = LCNF.ImpureType.tobject ∨ p.type = LCNF.ImpureType.erased)
        (locals : LocalKinds) :
        ∃ rows, ps.foldlM (fun acc p => do
          if !abiTypeKnown p.type then none
          let kind ← declarationParamKind? program decl p
          some (insertLocal acc p.fvarId kind)) locals = some rows := by
      induction ps generalizing locals with
      | nil => exact ⟨locals, rfl⟩
      | cons p rest ih =>
        obtain ⟨kind, lane, _, knownType⟩ := parameterKindOfType source member (known p (by simp))
        obtain ⟨rows, next⟩ := ih (fun q mem => known q (List.mem_cons_of_mem _ mem)) (insertLocal locals p.fvarId kind)
        exact ⟨rows, by simpa [List.foldlM_cons, knownType, lane] using next⟩
    obtain ⟨rows, accepted⟩ := accepts decl.params.toList (parameterTypes typed) []
    rw [accepted]
  | code body =>
    let params := paramIds decl.params
    have inserted : applyLocalKindInsertions [] (objectRows params) = objectRows params.reverse :=
      insertObjectRows [] params (uniqueParams valid.2.1)
    have rows := (FirBlueprint.Targets.CoreFragment.parameterRows (codeParameterABI source canonical member value)).1
    change addSupportedDeclarationParams? program decl [] = some (applyLocalKindInsertions [] (objectRows params)) at rows
    rw [inserted] at rows
    rw [rows]
    have existsLocal : FirBlueprint.Targets.CoreFragment.StableLocals (objectRows params.reverse) { vars := params.map (·.name) } := by
      have lookup (id : FVarId) (mem : id.name ∈ params.map (·.name)) :
          findLocalKind? (objectRows params.reverse) id = some .tobject :=
        findObjectRow (by simpa [List.map_reverse] using mem)
      exact ⟨fun id member => ⟨.tobject, lookup id member, rfl⟩, fun id member _ => lookup id member⟩
    have annotation : checkCoreAnnotations body = true :=
      by simpa only [value] using (codeCanonical valid typed value).2.2
    obtain ⟨kind, selected, object⟩ := coreResultKind typed
    simp only [supportedCode, selected]
    exact supportedBody source canonical (codeDeclShape valid value).2 annotation object existsLocal [] []

theorem arrayWasmSupported (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) : WasmSupported program := by
  unfold WasmSupported supportedProgram closureFlowSafeProgram reuseCapacitySafeProgram
  simp only [Bool.and_eq_true, Array.all_eq_true']
  refine ⟨⟨fun d member => supportedDeclaration source canonical (Array.mem_toList_iff.mpr member), ?_⟩, ?_⟩
  · intro d member
    have valid := source.declarations d (Array.mem_toList_iff.mpr member)
    cases eq : d.value with
    | extern _ => rfl
    | code body => exact (codeStaticSafety (codeDeclShape valid eq).2).1 []
  · intro d member
    have valid := source.declarations d (Array.mem_toList_iff.mpr member)
    cases eq : d.value with
    | extern _ => rfl
    | code body => exact (codeStaticSafety (codeDeclShape valid eq).2).2 []

private theorem validateArraySupported (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) : validateSupported program = .ok () := by
  apply FirBlueprint.Targets.CoreFragment.arrayForM_ok
  intro decl member
  have supported := supportedDeclaration source canonical (Array.mem_toList_iff.mpr member)
  have valid := source.declarations decl (Array.mem_toList_iff.mpr member)
  cases value : decl.value with
  | extern _ => simp [validateSupportedDecl, value, supported, pure, Except.pure]
  | code body =>
    have reuse := (codeStaticSafety (codeDeclShape valid value).2).2 []
    simp [validateSupportedDecl, value, supported, reuse, pure, Except.pure]



/-- All named calls retain their exact argument kinds through symbolic lowering. -/
inductive ArrayValueCall (program : ImpureProgram) :
    CallTarget → List OperandRead → Prop where
  | runtime {op : RuntimeOp} {inputs : List OperandRead} (valid : CoreRuntimeOp op)
      (parameters : List.Forall₂ OperandRead.Matches inputs op.signature.params.toList)
      (result : op.signature.results = #[.tobject]) :
      ArrayValueCall program (.runtime op) inputs
  | named {name : Name} {target : LCNF.Decl .impure} {inputs : List OperandRead}
      {expected : List AbiKind} (found : program.findDecl? name = some target)
      (parameters : declarationParameterKinds? program target = some expected.toArray)
      (matchesKinds : List.Forall₂ OperandRead.Matches inputs expected) :
      ArrayValueCall program (.declaration name) inputs

/-- Symbolic bodies with local reads and erased argument sentinels. -/
inductive ArrayBody (program : ImpureProgram) (locals : LocalKinds)
    (available : RuntimeOp → Prop) : List Instruction → Prop where
  | ret {row : FVarId × AbiKind} (read : ObjectLocal locals row) :
      ArrayBody program locals available [.localGet row.1, .ret]
  | letCall {inputs : List OperandRead} {target : CallTarget} {result : FVarId × AbiKind}
      {tail : List Instruction} (reads : ∀ read ∈ inputs, read.Valid locals)
      (call : ArrayValueCall program target inputs)
      (linked : CallAvailable available target)
      (store : ObjectLocal locals result)
      (next : ArrayBody program locals available tail) :
      ArrayBody program locals available (readOperands inputs ++ [.call target, .localSet result.1] ++ tail)
  | branch {row : FVarId × AbiKind} (read : ObjectLocal locals row) (tag : UInt64) (linked : available .getTag)
      {yes no : List Instruction} (onTag : ArrayBody program locals available yes) (otherwise : ArrayBody program locals available no) :
      ArrayBody program locals available [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag,
        .i64Eq, .ifElse yes no]
  | unreachable : ArrayBody program locals available [.unreachable]

private theorem coreLetValueKind {binder : LCNF.LetDecl .impure}
    (valid : ArrayLet program scope binder.value) (typed : binder.type = LCNF.ImpureType.tobject) :
    letValueKind binder = .ok .tobject := by
  unfold letValueKind
  generalize binder.value = v at valid ⊢
  cases valid <;> rw [typed] <;> rfl

/-- A natural literal invokes the literal host in the canonical object lane. -/

private theorem objectReads (rows : LocalKinds) :
    readOperands (rows.map OperandRead.object) = readInstructions rows := by
  simp [readOperands, readInstructions, List.map_map, Function.comp_def, OperandRead.instruction]

private theorem validObjectReads {locals : LocalKinds} {rows : LocalKinds}
    (reads : ∀ row ∈ rows, ObjectLocal locals row) :
    ∀ read ∈ rows.map OperandRead.object, read.Valid locals := by
  intro read member
  obtain ⟨row, occurs, rfl⟩ := List.mem_map.mp member
  exact reads row occurs

private theorem matchingObjectReads {locals : LocalKinds} {rows : LocalKinds}
    (reads : ∀ row ∈ rows, ObjectLocal locals row) :
    List.Forall₂ OperandRead.Matches (rows.map OperandRead.object) (rows.map Prod.snd) := by
  induction rows with
  | nil => exact .nil
  | cons row rest ih =>
    exact .cons (coreObjectCompatible (reads row (by simp)).2 (reads row (by simp)).2)
      (ih fun other occurs => reads other (List.mem_cons_of_mem _ occurs))

private theorem compiledValue (source : ArrayProgram program entryName)
    {context : Context} (ctx : context.program = program) {binder : LCNF.LetDecl .impure}
    (valid : ArrayLet program scope binder.value) (typed : binder.type = LCNF.ImpureType.tobject)
    (covers : FirBlueprint.Targets.CoreFragment.Covers context.localKinds scope.vars) :
    ∃ (inputs : List OperandRead) (target : CallTarget),
      (∀ read ∈ inputs, read.Valid context.localKinds) ∧
      ArrayValueCall program target inputs ∧
      compileLetValue context binder = .ok (readOperands inputs ++ [.call target]) := by
  cases value : binder.value with
  | lit literal =>
    rw [value] at valid
    cases valid with
    | literal n =>
      exact ⟨[], _, by simp, .runtime (.literal n) .nil rfl, compileCoreLiteral context typed value⟩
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
      have call := ArrayValueCall.runtime (program := program) runtime
        (by simpa only [RuntimeOp.signature, List.toList_toArray] using matchingObjectReads reads) rfl
      exact ⟨rows.map OperandRead.object, _, validObjectReads reads, call,
        by rw [objectReads]; exact compileCoreCtor typed value layout (FirBlueprint.Targets.CoreFragment.compileArgsFromRows argLayout reads)⟩
  | oproj index id =>
    rw [value] at valid
    cases valid with
    | proj _ occurs _ =>
      obtain ⟨kind, read⟩ := covers id occurs
      exact ⟨[.object (id, kind)], _, by simpa [OperandRead.Valid] using read,
        .runtime (.proj index) (.cons (coreObjectCompatible read.2 (rfl : AbiKind.tobject.isObjectLike = true)) .nil) rfl,
        compileCoreProj typed value read.1⟩
  | fap name args =>
    rw [value] at valid
    cases valid with
    | call called operands =>
      obtain ⟨target, found, nonempty, arity⟩ := FirBlueprint.Targets.CoreFragment.callTarget called
      obtain ⟨inputs, _, reads, _, _, agrees, kinds, _, compiled⟩ :=
        supportedCompiledArgs source ctx (FirBlueprint.Targets.CoreFragment.targetMember found) (lookupOperands found operands) covers
      exact ⟨inputs, _, reads, .named found kinds agrees,
        compileCoreCall typed value (ctx ▸ found) nonempty compiled⟩
  | _ => rw [value] at valid; cases valid

theorem compileArrayCaseTable {context : Context} {id : FVarId} {kind : AbiKind}
    (discr : ObjectLocal context.localKinds (id, kind)) {alts : List (LCNF.Alt .impure)}
    (table : CoreCaseTable alts)
    (compiled : ∀ alt ∈ alts, ∃ body, compileCode context alt.getCode = .ok body ∧
      ArrayBody context.program context.localKinds (fun _ => True) body) :
    ∃ fallback body, compileCaseFallback context alts = .ok fallback ∧
      compileCaseChain context id alts fallback = .ok body ∧ ArrayBody context.program context.localKinds (fun _ => True) body := by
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
      refine ⟨fallback, _, ?_, compileCoreCaseArm (FirBlueprint.Targets.CoreFragment.compilerCaseMode discr) table.1 compiledYes compiledNo,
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
theorem compileArrayCases {context : Context} {cases : LCNF.Cases .impure} {kind : AbiKind}
    (discr : ObjectLocal context.localKinds (cases.discr, kind)) (table : CoreCaseTable cases.alts.toList)
    (branches : ∀ alt ∈ cases.alts.toList, ∃ body, compileCode context alt.getCode = .ok body ∧
      ArrayBody context.program context.localKinds (fun _ => True) body) :
    ∃ body, compileCode context (.cases cases) = .ok body ∧ ArrayBody context.program context.localKinds (fun _ => True) body := by
  obtain ⟨_, body, fallback, chain, valid⟩ := compileArrayCaseTable discr table branches
  exact ⟨body, compileCode_cases fallback chain, valid⟩

theorem compileArrayBody (source : ArrayProgram program entryName)
    {context : Context} (ctx : context.program = program) (valid : ArrayCode program scope code)
    (typed : checkCoreAnnotations code = true)
    (covers : ∀ id, id.name ∈ scope.vars ++ (codeBinders code).map (·.name) →
      ∃ kind, ObjectLocal context.localKinds (id, kind)) :
    ∃ body, compileCode context code = .ok body ∧ ArrayBody context.program context.localKinds (fun _ => True) body := by
  induction valid with
  | ret member =>
    obtain ⟨kind, read⟩ := covers _ (List.mem_append_left _ member)
    exact ⟨_, compileCoreReturn read.1, .ret read⟩
  | @letBind scope binder tail value _ ih =>
    obtain ⟨annotation, next⟩ := coreAnnotations_let typed
    obtain ⟨inputs, target, reads, call, head⟩ := compiledValue source ctx value annotation
      (fun id member => covers id (List.mem_append_left _ member))
    obtain ⟨kind, store⟩ := covers binder.fvarId (by simp [codeBinders])
    obtain ⟨body, compiled, valid⟩ := ih next (fun id member =>
      covers id (by simpa [Scope.bind, codeBinders, or_comm, or_left_comm] using member))
    have combined := compileCode_let head compiled
    refine ⟨_, ?_, ArrayBody.letCall reads (ctx ▸ call) (by cases target <;> trivial) store valid⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using combined
  | @cases scope cases occurs table _ ih =>
    obtain ⟨kind, discr⟩ := covers _ (List.mem_append_left _ occurs)
    obtain ⟨_, annotated⟩ := coreAnnotations_cases typed
    apply compileArrayCases discr table
    intro alt member
    apply ih alt member (annotated alt member)
    intro id occurs
    apply covers
    rw [codeBinders]
    rcases List.mem_append.mp occurs with old | new
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (((FirBlueprint.Targets.CoreFragment.altBindersSublist member).map FVarId.name).subset new)

private theorem collectedRows (canonical : CanonicalArrayProgram program)
    (valid : ArrayCode program scope code) (typed : checkCoreAnnotations code = true) :
    collectLocalKindInsertions code = .ok (objectRows (codeBinders code)) ∧
      ∃ updates, collectEffectiveLocalKindUpdates program code = .ok updates ∧
        ∀ row ∈ updates, row.2.isObjectLike = true := by
  induction valid with
  | ret => simp [collectLocalKindInsertions, collectEffectiveLocalKindUpdates, codeBinders, objectRows]
  | @letBind scope binder tail value _ ih =>
    obtain ⟨ann, next⟩ := coreAnnotations_let typed
    obtain ⟨raw, updates, refined, objects⟩ := ih next
    have lane := coreLetValueKind value ann
    have effective : ∃ kind, effectiveLetValueKind program binder = .ok kind ∧ kind.isObjectLike = true := by
      cases eq : binder.value with
      | fap name args =>
        rw [eq] at value
        cases value with
        | call called _ =>
          obtain ⟨target, found, _, _⟩ := FirBlueprint.Targets.CoreFragment.callTarget called
          obtain ⟨kind, selected, object⟩ := coreResultKind (canonical target (FirBlueprint.Targets.CoreFragment.targetMember found))
          exact ⟨kind, by simp [effectiveLetValueKind, lane, eq, found, selected,
            coreObjectCompatible object (rfl : AbiKind.tobject.isObjectLike = true),
            Bind.bind, Except.bind, pure, Except.pure], object⟩
      | _ => exact ⟨.tobject, by simp [effectiveLetValueKind, lane, eq,
          Bind.bind, Except.bind, pure, Except.pure], rfl⟩
    obtain ⟨kind, eff, object⟩ := effective
    constructor
    · simp [collectLocalKindInsertions, lane, raw, codeBinders, objectRows,
        Bind.bind, Except.bind, pure, Except.pure]
    · refine ⟨(binder.fvarId, kind) :: updates, ?_, ?_⟩
      · simp [collectEffectiveLocalKindUpdates, eff, refined, Bind.bind, Except.bind, pure, Except.pure]
      · intro row member
        rcases List.mem_cons.mp member with rfl | mem
        · exact object
        · exact objects row mem
  | @cases scope cases _ _ _ ih =>
    have arms (alts : List (LCNF.Alt .impure))
        (rows : ∀ alt ∈ alts,
          collectLocalKindInsertions alt.getCode = .ok (objectRows (codeBinders alt.getCode)) ∧
          ∃ updates, collectEffectiveLocalKindUpdates program alt.getCode = .ok updates ∧
            ∀ row ∈ updates, row.2.isObjectLike = true) :
        collectLocalKindInsertionsAlts alts = .ok (objectRows (altsBinders alts)) ∧
          ∃ updates, collectEffectiveLocalKindUpdatesAlts program alts = .ok updates ∧
            ∀ row ∈ updates, row.2.isObjectLike = true := by
      induction alts with
      | nil => simp [collectLocalKindInsertionsAlts, collectEffectiveLocalKindUpdatesAlts,
          altsBinders, objectRows]
      | cons alt rest ih =>
        obtain ⟨raw, updates, effective, typed⟩ := rows alt (by simp)
        obtain ⟨rawRest, restRows, effectiveRest, typedRest⟩ :=
          ih (fun other member => rows other (List.mem_cons_of_mem _ member))
        refine ⟨?_, updates ++ restRows, ?_, ?_⟩
        · simp [collectLocalKindInsertionsAlts, raw, rawRest, altsBinders, objectRows,
            Bind.bind, Except.bind, pure, Except.pure]
        · simp [collectEffectiveLocalKindUpdatesAlts, effective, effectiveRest,
            Bind.bind, Except.bind, pure, Except.pure]
        · intro row member
          exact (List.mem_append.mp member).elim (typed row) (typedRest row)
    obtain ⟨_, annotations⟩ := coreAnnotations_cases typed
    simpa only [collectLocalKindInsertions, collectEffectiveLocalKindUpdates, codeBinders] using
      arms cases.alts.toList (fun alt mem => ih alt mem (annotations alt mem))

structure ArrayFunction (program : ImpureProgram) (decl : LCNF.Decl .impure) (fn : Function) : Prop where
  name : fn.name = decl.name
  params : fn.params = (objectRows (paramIds decl.params)).toArray
  locals : (fn.locals.toList.map (·.fst.name)) =
    match decl.value with
    | .code body => (codeBinders body).map (·.name)
    | .extern _ => []
  distinctLocals : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup
  objectLocals : ∀ row ∈ (fn.params ++ fn.locals).toList, row.2.isObjectLike = true
  result : ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ fn.results = #[kind] ∧
    kind.isObjectLike = true
  instructions : ArrayBody program (fn.params ++ fn.locals).toList (fun _ => True) fn.body

theorem lowerArrayDeclaration (source : ArrayProgram program entryName)
    (canonical : CanonicalArrayProgram program) (member : decl ∈ program.decls.toList)
    {body : LCNF.Code .impure} (value : decl.value = .code body) :
    ∃ fn, lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn) ∧ ArrayFunction program decl fn := by
  have valid := source.declarations decl member
  have typed := canonical decl member
  have paramsInserted := (FirBlueprint.Targets.CoreFragment.parameterRows (codeParameterABI source canonical member value)).2
  let params := paramIds decl.params
  let binders := codeBinders body
  have unique : ((params ++ binders).map (·.name)).Nodup := by
    simpa only [declBinders, value] using valid.2.1
  have uniqueBody : (binders.map (·.name)).Nodup := by
    rw [List.map_append, List.nodup_append] at unique
    exact unique.2.1
  have paramRows : addDeclarationParams program decl = .ok (objectRows params.reverse) :=
    paramsInserted.trans (congrArg Except.ok (insertObjectRows [] params (uniqueParams valid.2.1)))
  have bodyValid : ArrayCode program { vars := params.map (·.name) } body := (codeDeclShape valid value).2
  have annotation : checkCoreAnnotations body = true := by simpa only [value] using (codeCanonical valid typed value).2.2
  obtain ⟨raw, updates, effective, objects⟩ := collectedRows canonical bodyValid annotation
  have rawLocals : collectLocals [] body = .ok (objectRows binders.reverse) := by
    simp only [collectLocals, raw, Bind.bind, Except.bind, pure, Except.pure]
    exact congrArg Except.ok (insertObjectRows [] binders uniqueBody)
  let refined := applyEffectiveLocalKindUpdates (objectRows binders.reverse) updates
  have refinedLocals : refineNamedCallLocalKinds program (objectRows binders.reverse) body = .ok refined := by
    simp [refineNamedCallLocalKinds, effective, refined, Bind.bind, Except.bind, pure, Except.pure]
  let locals := objectRows params ++ refined.reverse
  have objectRowsAll (ids : List FVarId) : ∀ row ∈ objectRows ids, row.2.isObjectLike = true := by
    intro row member
    obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
    rfl
  have allObjects : ∀ row ∈ locals, row.2.isObjectLike = true := by
    intro row member
    rcases List.mem_append.mp member with param | bodyMember
    · exact objectRowsAll params row param
    · exact FirBlueprint.Targets.CoreFragment.allObjectUpdates _ _ (objectRowsAll _) objects row (List.mem_reverse.mp bodyMember)
  have bodyNames : refined.reverse.map (·.fst.name) = binders.map (·.name) := by
    rw [List.map_reverse, applyEffectiveLocalKindUpdates_names]
    simp [objectRows, List.map_reverse, List.map_map, Function.comp_def]
  have names : locals.map (·.fst.name) = (params ++ binders).map (·.name) := by
    simp [locals, List.map_append, bodyNames, objectRows, List.map_map, Function.comp_def]
  let context : Context := { program, localKinds := locals, cachedDeclarations := #[] }
  obtain ⟨instructions, compiled, coreBody⟩ := compileArrayBody source (context := context) rfl
    bodyValid annotation (fun id mem => FirBlueprint.Targets.CoreFragment.lookupObjectRow locals allObjects id (by simpa [names] using mem))
  obtain ⟨result, selected, objectResult⟩ := coreResultKind typed
  let fn : Function := {
    name := decl.name
    params := (objectRows params).toArray
    locals := refined.reverse.toArray
    results := #[result]
    body := instructions }
  have fnLocals : (fn.params ++ fn.locals).toList = locals := by simp [fn, locals]
  refine ⟨fn, ?_, ⟨rfl, rfl, ?_, ?_, ?_, ⟨result, selected, rfl, objectResult⟩, ?_⟩⟩
  · have reversed : (objectRows params.reverse).reverse = objectRows params := by
      simp [objectRows, List.map_reverse]
    simp only [lowerDeclWithClosureCandidates, value, paramRows, rawLocals, refinedLocals,
      reversed, selected, Bind.bind, Except.bind, pure, Except.pure]
    have emitted : compileCode { program, localKinds := objectRows params ++ refined.reverse } body =
        .ok instructions := compiled
    rw [emitted]
  · simpa only [fn, value, List.toList_toArray] using bodyNames
  · simpa only [fnLocals, names] using unique
  · simpa only [fnLocals] using allObjects
  · simpa only [fnLocals] using coreBody


def externalParameterKind (param : LCNF.Param .impure) : AbiKind :=
  (abiValueKind? param.type).getD .erased

private theorem externalParameterKindObject {param : LCNF.Param .impure}
    (type : param.type = LCNF.ImpureType.tobject) :
    externalParameterKind param = .tobject := by simp [externalParameterKind, abiValueKind?, type, abiKind?_tobject]

private theorem externalParameterKindErased {param : LCNF.Param .impure}
    (type : param.type = LCNF.ImpureType.erased) :
    externalParameterKind param = .erased := by simp [externalParameterKind, abiValueKind?, type, abiKind?_erased]

def arrayImport (decl : LCNF.Decl .impure) : Fir.Wasm.Import where
  key := .external decl.name
  moduleName := "lean.extern"
  itemName := decl.name.toString
  signature := { params := decl.params.map externalParameterKind, results := #[.tobject] }
  externalTypes? := some { params := decl.params.map (·.type), result := decl.type }

theorem externalSignature (typed : CanonicalArrayDecl decl) :
    (ExternalTypes.mk (decl.params.map (·.type)) decl.type).signature = .ok (arrayImport decl).signature := by
  let addLane (acc : Array AbiKind) (type : Expr) : Except AbiError (Array AbiKind) := do
    match ← abiKind? type with
    | some kind => return acc.push kind
    | none => return acc.push .erased
  have kinds (ps : List (LCNF.Param .impure)) (members : ∀ p ∈ ps, p ∈ decl.params.toList)
      (acc : Array AbiKind) :
      (ps.map (·.type)).foldlM addLane acc =
        .ok (acc ++ (ps.map externalParameterKind).toArray) := by
    induction ps generalizing acc with
    | nil => simp [pure, Except.pure]
    | cons hd tl ih =>
      have step : abiKind? hd.type = .ok (some (externalParameterKind hd)) := by
        rcases parameterTypes typed hd (members hd (by simp)) with type | type
        · rw [type, abiKind?_tobject, externalParameterKindObject type]
        · rw [type, abiKind?_erased, externalParameterKindErased type]
      have head : addLane acc hd.type = .ok (acc.push (externalParameterKind hd)) := by
        simp [addLane, step, Bind.bind, Except.bind, pure, Except.pure]
      rw [List.map_cons, List.foldlM_cons, head]
      simp only [Bind.bind, Except.bind, ih (fun p h => members p (List.mem_cons_of_mem _ h))]
      congr 1
      apply Array.toList_inj.mp
      simp
  have folded : (decl.params.map (·.type)).foldlM addLane #[] =
      .ok (decl.params.map externalParameterKind) := by
    rw [← Array.foldlM_toList, Array.toList_map, kinds _ (fun _ h => h), Array.empty_append]
    congr 1
    apply Array.toList_inj.mp
    simp
  unfold ExternalTypes.signature
  change (do
    let params ← (decl.params.map fun (p : LCNF.Param .impure) => p.type).foldlM addLane #[]
    let results ← resultKinds decl.type
    pure ({ params, results } : Signature)) = _
  rw [folded, resultType typed]
  rfl

private theorem externalImportArray (typed : CanonicalArrayDecl decl) :
    externalImport decl = .ok (arrayImport decl) := by
  simp [externalImport, externalSignature typed, arrayImport, Bind.bind, Except.bind, pure, Except.pure]

theorem externalParameterKinds {d : LCNF.Decl .impure} {data : ExternAttrData}
    (typed : CanonicalArrayDecl d) (value : d.value = .extern data) :
    declarationParameterKinds? program d = some (arrayImport d).signature.params := by
  have go (ps : List (LCNF.Param .impure)) (members : ∀ p ∈ ps, p ∈ d.params.toList) :
      ps.mapM (declarationParamKind? program d) = some (ps.map externalParameterKind) := by
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      have erasure : erasedOnlyParameter program d p = false := by simp [erasedOnlyParameter, value]
      have tail := ih (fun q mem => members q (List.mem_cons_of_mem _ mem))
      rcases parameterTypes typed p (members p (by simp)) with type | type
      · simp [List.mapM_cons, declarationParamKind?, type, abiKind?_tobject, erasure,
          externalParameterKindObject type, tail]
      · simp [List.mapM_cons, declarationParamKind?, type, abiKind?_erased, erasure,
          externalParameterKindErased type, tail]
  simp only [declarationParameterKinds?, Array.mapM_eq_mapM_toList, go _ (fun _ h => h), arrayImport,
    Option.map_some]
  change some _ = some _
  congr 1
  apply Array.toList_inj.mp
  simp

theorem arrayImportLaneShape (typed : CanonicalArrayDecl decl) :
    (arrayImport decl).signature.params.toList =
      if (arrayArity? decl.name).isSome then
        .erased :: List.replicate (decl.params.size - 1) .tobject
      else List.replicate decl.params.size .tobject := by
  have mapped (ps : List (LCNF.Param .impure))
      (typed : ∀ p ∈ ps, p.type = LCNF.ImpureType.tobject) :
      ps.map externalParameterKind = List.replicate ps.length .tobject :=
    List.map_eq_replicate_iff.mpr fun p mem => externalParameterKindObject (typed p mem)
  change (decl.params.map externalParameterKind).toList = _
  rw [Array.toList_map]
  unfold CanonicalArrayDecl at typed
  by_cases has : (arrayArity? decl.name).isSome = true
  · simp only [has, ↓reduceIte] at typed ⊢
    have profile := typed.2
    cases shape : decl.params.toList with
    | nil => simp [shape, arrayParamTypes] at profile
    | cons hd tail =>
      rw [shape, arrayParamTypes] at profile
      have count : (decl.params.size - 1) = tail.length := by
        have size := congrArg List.length shape
        simp only [Array.length_toList, List.length_cons] at size
        omega
      simp [count, externalParameterKindErased profile.1, mapped tail profile.2]
  · simp only [if_neg has] at typed ⊢
    simpa only [Array.length_toList] using mapped decl.params.toList typed.2.1

def arrayExternalImports (program : ImpureProgram) : Array Fir.Wasm.Import :=
  (program.decls.filter (fun decl => !isCodeDecl decl)).map arrayImport

/-- Module layout selected by production lowering, with no lazy-cache globals. -/
def arraySymbolicModule (program : ImpureProgram) (functions : Array Function) : Fir.Wasm.Module :=
  let ops := collectRuntimeOps functions
  { imports := ops.mapIdx runtimeImport ++ arrayExternalImports program
    functions
    exports := functions.map (·.name)
    initializers := #[]
    runtimeOperations := ops }

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

private theorem arrayBodyMono {locals : LocalKinds} {instructions : List Instruction} {haveOp haveMore : RuntimeOp → Prop}
    (valid : ArrayBody program locals haveOp instructions) (sub : ∀ op, haveOp op → haveMore op) :
    ArrayBody program locals haveMore instructions := by
  induction valid with
  | ret read => exact .ret read
  | letCall reads call linked store _ ih =>
    refine .letCall reads call ?_ store ih
    cases call with
    | runtime _ _ _ => exact sub _ linked
    | named _ _ _ => trivial
  | branch read tag linked _ _ yes no => exact .branch read tag (sub _ linked) yes no
  | unreachable => exact .unreachable

private theorem collectReads (state : Array RuntimeOp × Std.HashSet RuntimeOp) (reads : List OperandRead) :
    (readOperands reads).foldl collectInstruction state = state := by
  induction reads with
  | nil => rfl
  | cons read rest ih => cases read <;> simpa [readOperands, OperandRead.instruction, collectInstruction] using ih

private theorem collectArrayBody {locals : LocalKinds} {instructions : List Instruction}
    (valid : ArrayBody program locals (fun _ => True) instructions)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : FirBlueprint.Targets.CoreFragment.RuntimeIndexGood state) :
    let next := instructions.foldl collectInstruction state
    FirBlueprint.Targets.CoreFragment.RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧ ArrayBody program locals (· ∈ next.1) instructions := by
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
    have added : FirBlueprint.Targets.CoreFragment.RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧
        CallAvailable (· ∈ next.1) target := by
      cases call with
      | runtime valid _ _ => exact FirBlueprint.Targets.CoreFragment.collectRuntimeStep state ok valid
      | named _ _ _ => exact ⟨by simpa [next, collectInstruction] using ok,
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
    obtain ⟨tagValid, retains, tagPresent⟩ := FirBlueprint.Targets.CoreFragment.collectRuntimeStep state ok .tag
    obtain ⟨yesOk, keepsTag, yesBody⟩ := ihYes next tagValid
    obtain ⟨noOk, keepsYes, noBody⟩ := ihNo (yes.foldl collectInstruction next) yesOk
    have out : FirBlueprint.Targets.CoreFragment.RuntimeIndexGood (no.foldl collectInstruction (yes.foldl collectInstruction next)) ∧
        (∀ op ∈ state.1, op ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1) ∧
        ArrayBody program locals (· ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1)
          [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag, .i64Eq, .ifElse yes no] :=
      ⟨noOk, fun op mem => keepsYes op (keepsTag op (retains op mem)),
        .branch read tag (keepsYes _ (keepsTag _ tagPresent)) (arrayBodyMono yesBody keepsYes) noBody⟩
    simpa only [next, List.foldl_cons, List.foldl_nil, collectInstruction] using out

private theorem collectArrayFunctions {functions : Array Function}
    (valid : ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, ArrayFunction program d fn) :
    (collectRuntimeOps functions).toList.Nodup ∧
      (∀ op ∈ collectRuntimeOps functions, CoreRuntimeOp op) ∧
      ∀ fn ∈ functions, ArrayBody program (fn.params ++ fn.locals).toList (· ∈ collectRuntimeOps functions) fn.body := by
  have go (fns : List Function) (facts : ∀ fn ∈ fns,
      ArrayBody program (fn.params ++ fn.locals).toList (fun _ => True) fn.body)
      (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : FirBlueprint.Targets.CoreFragment.RuntimeIndexGood state) :
      let out := fns.foldl (fun s fn => fn.body.foldl collectInstruction s) state
      FirBlueprint.Targets.CoreFragment.RuntimeIndexGood out ∧ (∀ op ∈ state.1, op ∈ out.1) ∧
        ∀ fn ∈ fns, ArrayBody program (fn.params ++ fn.locals).toList (· ∈ out.1) fn.body := by
    induction fns generalizing state with
    | nil => exact ⟨ok, fun _ mem => mem, by simp⟩
    | cons fn rest ih =>
      obtain ⟨good, keeps, head⟩ := collectArrayBody (facts fn (by simp)) state ok
      obtain ⟨restGood, restKeeps, tail⟩ := ih
        (fun f mem => facts f (List.mem_cons_of_mem _ mem)) _ good
      refine ⟨restGood, fun op mem => restKeeps op (keeps op mem), ?_⟩
      intro f member
      rcases List.mem_cons.mp member with rfl | mem
      · exact arrayBodyMono head restKeeps
      · exact tail f mem
  have result := go functions.toList (fun fn mem =>
    ((valid fn (Array.mem_toList_iff.mp mem)).choose_spec.2).instructions)
    (#[], Std.HashSet.emptyWithCapacity functions.size) (by simp [FirBlueprint.Targets.CoreFragment.RuntimeIndexGood])
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, Array.size_empty, Nat.zero_add]
  exact ⟨result.1.1, result.1.2.1, fun fn member => result.2.2 fn (Array.mem_toList_iff.mpr member)⟩

private theorem loweredExternals (canonical : CanonicalArrayProgram program) :
    (program.decls.filterMapM fun decl => match decl.value with
      | .extern _ => do
        match externalImport decl with
        | .ok import_ => return some import_
        | .error error => throw (.abi error)
      | .code _ => pure none) = (.ok (arrayExternalImports program) : Except CompileError _) := by
  let emit (decl : LCNF.Decl .impure) : Except CompileError (Option Fir.Wasm.Import) :=
    match decl.value with
    | .extern _ => do
      match externalImport decl with
      | .ok import_ => return some import_
      | .error error => throw (.abi error)
    | .code _ => pure none
  have go (decls : List (LCNF.Decl .impure)) (members : ∀ decl ∈ decls, decl ∈ program.decls.toList) :
      decls.filterMapM emit = .ok ((decls.filter (fun decl => !isCodeDecl decl)).map arrayImport) := by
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
        have imp := externalImportArray (canonical hd mem)
        have head : emit hd = .ok (some (arrayImport hd)) := by simp [emit, value, imp, pure, Except.pure]
        simp [List.filterMapM_cons, head, next, isCodeDecl, value, Bind.bind, Except.bind, pure, Except.pure]
  change program.decls.filterMapM emit = _
  rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, go _ (fun _ h => h)]
  apply congrArg Except.ok
  apply Array.toList_inj.mp
  simp [arrayExternalImports]

private theorem loweredFunctions (source : ArrayProgram program entryName) (canonical : CanonicalArrayProgram program) :
    ∃ functions,
      program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok functions ∧
      functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name) ∧
      ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ ArrayFunction program d fn := by
  have go (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ (fns : List Function), ds.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok fns ∧
        fns.map (·.name) = (ds.filter isCodeDecl).map (·.name) ∧
        ∀ fn ∈ fns, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ ArrayFunction program d fn := by
    induction ds with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons d rest ih =>
      obtain ⟨fns, lowered, names, facts⟩ := ih (fun item mem => members item (List.mem_cons_of_mem _ mem))
      cases value : d.value with
      | extern _ => exact ⟨fns, by simp [lowerDeclWithClosureCandidates, value, lowered,
          Bind.bind, Except.bind, pure, Except.pure], by simpa [isCodeDecl, value] using names, facts⟩
      | code _ =>
        have present := members d (by simp)
        obtain ⟨fn, compiled, profile⟩ := lowerArrayDeclaration source canonical present value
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
structure ArrayModule (program : ImpureProgram) (symbolic : Fir.Wasm.Module) : Prop where
  shape : symbolic = arraySymbolicModule program symbolic.functions
  names : symbolic.functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name)
  functions : ∀ fn ∈ symbolic.functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ ArrayFunction program d fn
  operationsUnique : symbolic.runtimeOperations.toList.Nodup
  operations : ∀ op ∈ symbolic.runtimeOperations, CoreRuntimeOp op
  bodies : ∀ fn ∈ symbolic.functions,
    ArrayBody program (fn.params ++ fn.locals).toList (· ∈ symbolic.runtimeOperations) fn.body

/-- Exact, cache-free symbolic lowering, including the compiler's declaration
and first-use runtime import order. -/
theorem arrayFragmentLowering (source : ArrayProgram program entryName) (canonical : CanonicalArrayProgram program) :
    ∃ symbolic, lowerSupported program = .ok symbolic ∧ ArrayModule program symbolic := by
  obtain ⟨fns, functions, names, facts⟩ := loweredFunctions source canonical
  obtain ⟨unique, operations, bodies⟩ := collectArrayFunctions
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
  have imported := loweredExternals canonical
  simp only [pure, Except.pure] at imported
  dsimp only [ops] at wellFormed noTargets noDescriptors
  refine ⟨arraySymbolicModule program fns, ?_, ⟨rfl, names, facts, unique, operations, bodies⟩⟩
  simp only [lowerSupported, validateArraySupported source canonical, lower, lowerWithClosureTargetFilter,
    arrayCacheEmpty source, functions, show (none : Option (Array Name)).map
      (fun names => program.decls.filter fun d => names.contains d.name) = none from rfl,
    wellFormed, noTargets, noDescriptors, arraySymbolicModule,
    ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  conv_lhs =>
    pattern Array.filterMapM _ program.decls
    tactic =>
      apply Eq.trans ?_ imported
      congr 1

end FirBlueprint.Targets.ArrayFragment
