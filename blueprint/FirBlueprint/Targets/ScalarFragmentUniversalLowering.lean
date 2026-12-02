import FirBlueprint.Contracts.ScalarFragmentUniversal
import FirBlueprint.Targets.CoreFragmentAcceptance
import FirTalos.ConcreteResidualLocalAlignment

/-! Source-side admission facts for the mixed scalar ABI. -/

open Lean Lean.Compiler Fir.Wasm
open Fir.LeanIR (ImpureProgram)
open Fir.LeanIR.ImpureHygiene (paramIds declBinders)
open FirBlueprint.Contracts.ScalarFragment
open private Fir.LeanIR.ImpureHygiene.exprFVarIds from Fir.LeanIR.Hygiene
open private bindersUniqueOfNames from FirBlueprint.Targets.NatFragmentLowering
open private FirBlueprint.Targets.CoreFragment.foldPreserves
  from FirBlueprint.Targets.CoreFragmentLowering

open private erasedOnlyParameterAux parameterAcceptsErasedForwardingAux
  fvarForwardedToErasedParameterAux fvarForwardedToErasedParameterAltAux
  letValueForwardsToErasedParameterAux namedArgsForwardToErasedParameterAux
  from Fir.Wasm.Lower
open private FirBlueprint.Targets.CoreFragment.targetMember
  FirBlueprint.Targets.CoreFragment.objectKindFacts
  FirBlueprint.Targets.CoreFragment.ctorTagFits
  FirBlueprint.Targets.CoreFragment.ctorRefines
  FirBlueprint.Targets.CoreFragment.arrayForM_ok
  from FirBlueprint.Targets.CoreFragmentLowering

open FirBlueprint.Targets.CoreFragment (CoreRuntimeOp readInstructions CallAvailable)
open FirTalos.Concrete (ConcreteResidualLocalAlignment)
open private FirTalos.Concrete.findLocalKind?_eq_some_mem
  FirTalos.Concrete.findLocalKind?_eq_some_of_mem from FirTalos.ConcreteResidualLocalAlignment

namespace FirBlueprint.Targets.ScalarFragment

variable {program : ImpureProgram} {entryName : Name}
variable {decl : LCNF.Decl .impure} {result : ScalarAbi}
variable {code : LCNF.Code .impure} {scope extended : Scope} {binder : LCNF.LetDecl .impure}

private theorem letScopeParts (bound : letScope? program scope binder = some extended) :
    ∃ abi, scalarAbi? binder.type = some abi ∧ letAbi? program scope abi binder.value = some abi ∧
      extended = (binder.fvarId.name, abi) :: scope := by
  cases type : scalarAbi? binder.type with
  | none => simp [letScope?, type, Bind.bind, Option.bind] at bound
  | some abi =>
    by_cases value : letAbi? program scope abi binder.value = some abi
    · exact ⟨abi, rfl, value, by simpa [letScope?, type, value, Bind.bind, Option.bind] using bound.symm⟩
    · simp [letScope?, type, value, Bind.bind, Option.bind] at bound

private theorem paramScopeList {params : List (LCNF.Param .impure)}
    (found : params.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) = some scope) :
    scope.map Prod.fst = params.map (·.fvarId.name) ∧
      ∀ p ∈ params, ∃ abi, scalarAbi? p.type = some abi := by
  induction params generalizing scope with
  | nil =>
    simp at found
    simp [← found]
  | cons p rest ih =>
    cases type : scalarAbi? p.type with
    | none => simp [List.mapM_cons, type] at found
    | some abi =>
      cases tail : rest.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) with
      | none => simp [List.mapM_cons, type, tail] at found
      | some rows =>
        have eq : (p.fvarId.name, abi) :: rows = scope := by
          simpa [List.mapM_cons, type, tail] using found
        subst scope
        obtain ⟨names, typed⟩ := ih tail
        refine ⟨by simp [names], ?_⟩
        intro q member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact ⟨abi, type⟩
        · exact typed q inTail

private theorem declParts (valid : ScalarDecl program decl) :
    ∃ body scope result,
      decl.value = .code body ∧ paramScope? decl = some scope ∧
      scalarAbi? decl.type = some result ∧ ScalarCode program result scope body := by
  cases typ : scalarAbi? decl.type <;> cases params : paramScope? decl <;>
      cases value : decl.value <;> simp_all [ScalarDecl]

private theorem mapM_some {α β : Type} {f : α → Option β} {elems : List α}
    {values : List β} (mapped : elems.mapM f = some values) :
    elems.length = values.length ∧ ∀ x ∈ elems, (f x).isSome = true := by
  induction elems generalizing values with
  | nil => simp_all
  | cons hd tl ih =>
    cases head : f hd with
    | none => simp [List.mapM_cons, head] at mapped
    | some a =>
      cases tail : tl.mapM f with
      | none => simp [List.mapM_cons, head, tail] at mapped
      | some rest =>
        have eq : a :: rest = values := by simpa [List.mapM_cons, head, tail] using mapped
        subst values
        obtain ⟨size, present⟩ := ih tail
        simp_all

private theorem callParts {name : Name} {args : Array (LCNF.Arg .impure)}
    (found : callAbi? program scope name args = some result) :
    ∃ target params, program.findDecl? name = some target ∧
      paramScope? target = some params ∧ scalarAbi? target.type = some result ∧
      args.toList.mapM (argAbi? scope) = some (params.map Prod.snd) ∧ args.isEmpty = false := by
  cases lookup : program.findDecl? name with
  | none => simp [callAbi?, lookup] at found
  | some target =>
    cases value : target.value with
    | extern => simp [callAbi?, lookup, value] at found
    | code body =>
      cases paramTypes : paramScope? target with
      | none => simp [callAbi?, lookup, value, paramTypes] at found
      | some params =>
        cases actualTypes : args.toList.mapM (argAbi? scope) with
        | none => simp [callAbi?, lookup, value, paramTypes, actualTypes] at found
        | some operands =>
          simp [callAbi?, lookup, value, paramTypes, actualTypes] at found
          obtain ⟨⟨positive, kinds⟩, res⟩ := found
          have size := (mapM_some actualTypes).1
          have nonempty : args.isEmpty = false := by
            rw [Array.isEmpty_eq_false_iff]
            intro empty
            simp [empty, kinds] at size
            exact positive (List.length_eq_zero_iff.mp size.symm)
          exact ⟨target, params, rfl, paramTypes, res, congrArg some kinds, nonempty⟩

private theorem codeCache (valid : ScalarCode program result scope code) (acc : Array Name) :
    collectCachedCallsCode acc code = acc := by
  induction valid with
  | ret => apply collectCachedCallsCode_return
  | @letBind scope extended binder tail bound _ ih =>
    cases value : binder.value with
    | fap name args =>
      obtain ⟨_, _, typed, _⟩ := letScopeParts bound
      rw [value] at typed
      obtain ⟨_, _, _, _, _, _, nonempty⟩ := callParts typed
      rw [collectCachedCallsCode_nonemptyFap _ _ _ _ _ value nonempty, ih]
    | _ => simpa [collectCachedCallsCode, value] using ih
  | @cases scope cases _ _ ih =>
    rw [collectCachedCallsCode, ← Array.foldl_toList]
    apply FirBlueprint.Targets.CoreFragment.foldPreserves
    intro alt _
    have body := ih alt.val (Array.mem_toList_iff.mpr alt.property)
    obtain ⟨alt, member⟩ := alt
    cases alt with
    | ctorAlt info code => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using body
    | default code => simpa [collectCachedCallsAlt, LCNF.Alt.getCode] using body
    | alt _ _ _ impossible => nomatch impossible

theorem scalarCacheEmpty (source : ScalarProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply FirBlueprint.Targets.CoreFragment.foldPreserves
  intro decl member
  obtain ⟨body, _, _, code, _, _, typed⟩ := declParts (source.declarations decl member)
  rw [code]
  exact codeCache typed _

private theorem scopeMem {vars : List FVarId} {id : FVarId}
    (names : vars.map (·.name) = scope.map Prod.fst)
    (found : (scopeAbi? scope id).isSome = true) : vars.contains id = true := by
  have member : id.name ∈ scope.map Prod.fst := by
    cases eq : scopeAbi? scope id with
    | none => simp [eq] at found
    | some lane =>
      obtain ⟨pre, post, split, _⟩ := List.lookup_eq_some_iff.mp eq
      rw [split]
      simp
  rw [← names] at member
  obtain ⟨old, present, same⟩ := List.mem_map.mp member
  have eq : old = id := by cases old; cases id; cases same; rfl
  simpa [eq] using present

open Fir.LeanIR.ImpureHygiene (exprScoped letValueScoped argsScoped argScoped codeScoped altsScoped)

private theorem canonicalExprScoped {type : Expr} {abi : ScalarAbi}
    (canonical : scalarAbi? type = some abi) (vars : List FVarId) :
    exprScoped vars type = true := by
  rw [type_of_scalarAbi? canonical]
  cases abi <;> simp [exprScoped, Fir.LeanIR.ImpureHygiene.exprFVarIds, ScalarAbi.type, LCNF.ImpureType.tobject,
    LCNF.ImpureType.uint64, LCNF.ImpureType.uint32, LCNF.ImpureType.uint8]

private theorem typedArgsScoped {args : Array (LCNF.Arg .impure)} {vars : List FVarId}
    (names : vars.map (·.name) = scope.map Prod.fst)
    (typed : ∀ arg ∈ args, (argAbi? scope arg).isSome = true) :
    argsScoped vars args = true := by
  apply Array.all_eq_true'.mpr
  intro arg member
  have found := typed arg member
  cases arg with
  | fvar id => exact scopeMem names found
  | erased => cases found
  | type _ impossible => nomatch impossible

private theorem typedLetScoped {vars : List FVarId} {value : LCNF.LetValue .impure}
    (names : vars.map (·.name) = scope.map Prod.fst)
    (typed : letAbi? program scope result value = some result) :
    letValueScoped vars value = true := by
  cases value with
  | lit => rfl
  | fap name args =>
    obtain ⟨_, _, _, _, _, mapped, _⟩ := callParts typed
    exact typedArgsScoped names fun arg member => (mapM_some mapped).2 arg (by simpa using member)
  | ctor info args =>
    have fields : args.all (fun arg => argAbi? scope arg == some .tobject) = true := by
      by_contra absent
      simp [letAbi?, absent] at typed
    exact typedArgsScoped names fun arg member => by
      have typedArg := (Array.all_eq_true'.mp fields) arg member
      simp only [beq_iff_eq] at typedArg
      simp [typedArg]
  | oproj index id =>
    have found : scopeAbi? scope id = some .tobject := by
      by_contra absent
      simp [letAbi?, absent] at typed
    exact scopeMem names (by simp [found])
  | unbox id =>
    have found : scopeAbi? scope id = some .tobject := by
      by_contra absent
      simp [letAbi?, absent] at typed
    exact scopeMem names (by simp [found])
  | box type id =>
    cases abi : scalarAbi? type with
    | none => simp [letAbi?, abi] at typed
    | some lane =>
      have found : scopeAbi? scope id = some lane := by
        by_contra absent
        simp [letAbi?, abi, absent] at typed
      rw [letValueScoped, Bool.and_eq_true]
      exact ⟨canonicalExprScoped abi vars, scopeMem names (by simp [found])⟩
  | _ => cases typed

private theorem caseParts {cases : LCNF.Cases .impure}
    (accepted : checkCases scope result cases = true) :
    scalarAbi? cases.resultType = some result ∧
      ∃ discr bound, scopeAbi? scope cases.discr = some discr ∧
        caseTagBound? discr = some bound ∧ checkCaseTable bound cases.alts.toList = true := by
  simp only [checkCases, Bool.and_eq_true, beq_iff_eq] at accepted
  refine ⟨accepted.1, ?_⟩
  cases found : scopeAbi? scope cases.discr with
  | none => simp [found] at accepted
  | some lane =>
    cases limit : caseTagBound? lane with
    | none => simp [found, limit] at accepted
    | some bound => exact ⟨lane, bound, rfl, limit, by simpa [found, limit] using accepted.2⟩

private theorem codeScopedOfScalar (valid : ScalarCode program result scope code)
    (vars : List FVarId) (names : vars.map (·.name) = scope.map Prod.fst) :
    codeScoped { vars } code = true := by
  induction valid generalizing vars with
  | ret localType =>
    simpa [codeScoped] using scopeMem names (by simp [localType])
  | @letBind scope extended binder tail bound _ ih =>
    obtain ⟨abi, type, value, rfl⟩ := letScopeParts bound
    rw [codeScoped, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨canonicalExprScoped type vars, typedLetScoped names value⟩,
      ih (binder.fvarId :: vars) (by simp [names])⟩
  | @cases scope cases table _ ih =>
    obtain ⟨typ, lane, bound, found, _, _⟩ := caseParts table
    have branches (alts : List (LCNF.Alt .impure))
        (verified : ∀ alt ∈ alts, codeScoped { vars } alt.getCode = true) :
        altsScoped { vars } alts = true := by
      induction alts with
      | nil => simp [altsScoped]
      | cons alt rest ih =>
        have head := verified alt (by simp)
        have tail := ih fun other member => verified other (List.mem_cons_of_mem _ member)
        cases alt with
        | ctorAlt info body => simpa [altsScoped, LCNF.Alt.getCode, tail] using head
        | default body => simpa [altsScoped, LCNF.Alt.getCode, tail] using head
        | alt _ _ _ impossible => nomatch impossible
    rw [codeScoped, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨canonicalExprScoped typ vars, scopeMem names (by simp [found])⟩,
      branches _ fun alt member => ih alt member vars names⟩

private theorem declarationHygiene (valid : ScalarDecl program decl) :
    Fir.LeanIR.ImpureHygiene.declHygienic decl = true := by
  obtain ⟨body, rows, abi, code, params, type, typed⟩ := declParts valid
  obtain ⟨names, parameterTypes⟩ := paramScopeList params
  have signature : decl.params.all (fun param => exprScoped (paramIds decl.params) param.type) = true := by
    apply Array.all_eq_true'.mpr
    intro param member
    obtain ⟨lane, kind⟩ := parameterTypes param (by simpa using member)
    exact canonicalExprScoped kind _
  have distinct := bindersUniqueOfNames valid.2.1
  have bodyScoped := codeScopedOfScalar typed (paramIds decl.params) (by simpa [paramIds, Function.comp_def] using names.symm)
  simp [Fir.LeanIR.ImpureHygiene.declHygienic, code, signature, canonicalExprScoped type _, bodyScoped]
  simpa [declBinders, code] using distinct

theorem scalarImpureHygienic (source : ScalarProgram program entryName) :
    program.ImpureHygienic := by
  unfold Fir.LeanIR.Program.ImpureHygienic
  exact Array.all_eq_true'.mpr fun decl member => declarationHygiene
    (source.declarations decl (by simpa using member))

private theorem scalarNoForwarding (valid : ScalarCode program result scope code) (fuel : Nat)
    (visited : List (Name × Name)) (id : FVarId)
    (noSink : ∀ target ∈ program.decls.toList, ∀ param ∈ target.params.toList,
      parameterAcceptsErasedForwardingAux program fuel visited target param = false) :
    fvarForwardedToErasedParameterAux program fuel visited id code = false := by
  induction valid with
  | ret => simp [fvarForwardedToErasedParameterAux]
  | @letBind scope extended binder tail bound _ ih =>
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
    cases value : binder.value <;> simp [letValueForwardsToErasedParameterAux, named]
  | @cases scope cases _ _ ih =>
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

private theorem sinkFalse {type : Expr} {abi : ScalarAbi}
    (typed : scalarAbi? type = some abi) : erasedParameterSinkType type = false := by
  rw [type_of_scalarAbi? typed]
  cases abi <;> rfl

private theorem noErasedScalarSink (source : ScalarProgram program entryName) (fuel : Nat)
    (visited : List (Name × Name)) (d : LCNF.Decl .impure) (member : d ∈ program.decls.toList)
    (param : LCNF.Param .impure) (paramMember : param ∈ d.params.toList) :
    parameterAcceptsErasedForwardingAux program fuel visited d param = false := by
  have noSink : ∀ {d : LCNF.Decl .impure}, d ∈ program.decls.toList →
      ∀ p ∈ d.params.toList, erasedParameterSinkType p.type = false := by
    intro target found p pFound
    obtain ⟨_, _, _, _, params, _, _⟩ := declParts (source.declarations target found)
    obtain ⟨_, canonical⟩ := (paramScopeList params).2 p pFound
    exact sinkFalse canonical
  induction fuel generalizing visited d param with
  | zero =>
    simp [parameterAcceptsErasedForwardingAux, noSink member param paramMember, erasedOnlyParameterAux]
  | succ fuel ih =>
    obtain ⟨body, _, _, code, _, _, valid⟩ := declParts (source.declarations d member)
    have absent := scalarNoForwarding valid fuel ((d.name, param.fvarId.name) :: visited)
      param.fvarId (fun target found p pFound => ih _ target found p pFound)
    simp [parameterAcceptsErasedForwardingAux, noSink member param paramMember,
      erasedOnlyParameterAux, code, absent]

theorem scalarParameterRetained (source : ScalarProgram program entryName)
    (member : decl ∈ program.decls.toList) (param : LCNF.Param .impure) :
    erasedOnlyParameter program decl param = false := by
  obtain ⟨body, _, _, code, _, _, valid⟩ := declParts (source.declarations decl member)
  simp [erasedOnlyParameter, code, fvarForwardedToErasedParameter,
    scalarNoForwarding valid _ [] param.fvarId (noErasedScalarSink source _ [])]

private def scalarKind : ScalarAbi → AbiKind
  | .tobject => .tobject
  | .uint8 => .uint8
  | .uint32 => .uint32
  | .uint64 => .uint64

private theorem scalarKind_classified (abi : ScalarAbi) :
    abiKind? abi.type = .ok (some (scalarKind abi)) := by
  cases abi <;> rfl

/-- Physical refinement allows the three object kinds at an object
annotation. Scalar annotations retain their exact lanes. -/
private abbrev ScalarKindMatches (abi : ScalarAbi)
    (kind : AbiKind) : Prop :=
  kind.refines (scalarKind abi) = true

private theorem matchingScalar {abi : ScalarAbi} {kind : AbiKind}
    (matched : ScalarKindMatches abi kind) (scalar : abi ≠ .tobject) :
    kind = scalarKind abi := by
  cases abi <;> cases kind <;> first | rfl | exact False.elim (scalar rfl) | cases matched

private theorem matchingObject {kind : AbiKind} (matched : ScalarKindMatches .tobject kind) :
    kind.isObjectLike = true := by
  cases kind <;> first | rfl | cases matched

private theorem matchingCompatible {abi : ScalarAbi}
    {left right : AbiKind} (l : ScalarKindMatches abi left) (r : ScalarKindMatches abi right) :
    left.leanCompatible right = true := by
  by_cases obj : abi = .tobject
  · subst abi
    exact FirBlueprint.Targets.CoreFragment.coreObjectCompatible (matchingObject l) (matchingObject r)
  · rw [matchingScalar l obj, matchingScalar r obj]
    cases abi <;> rfl

private theorem matchingSelf (abi : ScalarAbi) :
    ScalarKindMatches abi (scalarKind abi) := by cases abi <;> rfl

private theorem canonicalAbi {type : Expr} {abi : ScalarAbi}
    (typed : scalarAbi? type = some abi) : abiKind? type = .ok (some (scalarKind abi)) :=
  (congrArg abiKind? (type_of_scalarAbi? typed)).trans (scalarKind_classified abi)

private theorem selectedScalarResult {d : LCNF.Decl .impure}
    (typed : scalarAbi? d.type = some result) :
    ∃ kind, effectiveDeclarationResultKind? d = some kind ∧ ScalarKindMatches result kind := by
  have classified := canonicalAbi typed
  cases result with
  | tobject =>
    have compatible := FirBlueprint.Targets.tobjectResultCompatible d classified
    cases selected : effectiveDeclarationResultKind? d with
    | none => simp [selected, resultKindCompatible] at compatible
    | some kind =>
      refine ⟨kind, rfl, ?_⟩
      rw [selected] at compatible
      cases kind <;> first | rfl | cases compatible
  | uint8 | uint32 | uint64 =>
    exact ⟨_, by simp [effectiveDeclarationResultKind?, classified, scalarKind,
      Bind.bind, Option.bind, pure, Pure.pure], matchingSelf _⟩

private def ScalarLocals (locals : LocalKinds) (scope : Scope) (tagged : TaggedBinders) : Prop :=
  ∀ id abi, scopeAbi? scope id = some abi →
    ∃ kind, findLocalKind? locals id = some kind ∧ ScalarKindMatches abi kind ∧
      (kind = .tagged → tagged.contains id.name = true)

private theorem extendScalarLocals {locals : LocalKinds} {tagged : TaggedBinders}
    {lane : ScalarAbi} {kind : AbiKind}
    (prior : ScalarLocals locals scope tagged) (matched : ScalarKindMatches lane kind)
    (classified : letIsTagged program binder = (kind == .tagged)) :
    ScalarLocals (insertLocal locals binder.fvarId kind)
      ((binder.fvarId.name, lane) :: scope) (trackTaggedBinder program tagged binder) := by
  intro id abi found
  rw [scopeAbi?, List.lookup_cons] at found
  by_cases same : binder.fvarId.name = id.name
  · have eq : lane = abi := by simpa [same] using found
    subst abi
    refine ⟨kind, by simp [findLocalKind?_insertLocal, same], matched, ?_⟩
    intro precise
    simp [trackTaggedBinder, classified, precise, same]
  · have old : scopeAbi? scope id = some abi := by simpa [scopeAbi?, beq_eq_false_iff_ne.mpr (Ne.symm same)] using found
    obtain ⟨k, row, compatible, taggedRow⟩ := prior id abi old
    refine ⟨k, by simpa [findLocalKind?_insertLocal, same] using row, compatible, ?_⟩
    intro precise
    have oldMem := taggedRow precise
    have mem : id.name ∈ tagged := by simpa using oldMem
    unfold trackTaggedBinder
    split
    · simp [mem]
    · have kept : id.name ∈ tagged.erase binder.fvarId.name :=
        (List.mem_erase_of_ne (Ne.symm same)).mpr mem
      simpa using kept

private theorem typedArgParts {arg : LCNF.Arg .impure}
    (typed : argAbi? scope arg = some result) :
    ∃ id, arg = .fvar id ∧ scopeAbi? scope id = some result := by
  cases arg with
  | fvar id => exact ⟨id, rfl, typed⟩
  | erased => cases typed
  | type _ impossible => nomatch impossible

private theorem matchArg {locals : LocalKinds} {tagged : TaggedBinders}
    (rows : ScalarLocals locals scope tagged) {arg : LCNF.Arg .impure}
    (typed : argAbi? scope arg = some result) :
    ∃ kind, supportedArgKind? locals arg = some kind ∧ ScalarKindMatches result kind := by
  obtain ⟨id, rfl, ty⟩ := typedArgParts typed
  obtain ⟨kind, found, compatible, _⟩ := rows id result ty
  exact ⟨kind, found, compatible⟩

private theorem typedParamKinds (source : ScalarProgram program entryName)
    (member : decl ∈ program.decls.toList) (params : paramScope? decl = some scope) :
    declarationParameterKinds? program decl = some (scope.map (scalarKind ∘ Prod.snd)).toArray := by
  have retained (p : LCNF.Param .impure) {abi : ScalarAbi}
      (ty : scalarAbi? p.type = some abi) :
      declarationParamKind? program decl p = some (scalarKind abi) := by
    simp [declarationParamKind?, canonicalAbi ty, scalarParameterRetained source member]
  have go (ps : List (LCNF.Param .impure)) (rows : Scope)
      (mapped : ps.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) = some rows) :
      ps.mapM (declarationParamKind? program decl) = some (rows.map (scalarKind ∘ Prod.snd)) := by
    induction ps generalizing rows with
    | nil => simp_all
    | cons p rest ih =>
      cases ty : scalarAbi? p.type with
      | none => simp [List.mapM_cons, ty] at mapped
      | some abi =>
        cases next : rest.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) with
        | none => simp [List.mapM_cons, ty, next] at mapped
        | some tail =>
          have eq : (p.fvarId.name, abi) :: tail = rows := by simpa [List.mapM_cons, ty, next] using mapped
          subst rows
          simp [List.mapM_cons, retained p ty, ih _ next]
  rw [declarationParameterKinds?, Array.mapM_eq_mapM_toList, go _ _ params]
  rfl

private theorem supportedScalarCallArgs {locals : LocalKinds} {tagged : TaggedBinders}
    (rows : ScalarLocals locals scope tagged) (source : ScalarProgram program entryName)
    {target : LCNF.Decl .impure} (member : target ∈ program.decls.toList)
    {paramRows : Scope} (params : paramScope? target = some paramRows)
    {args : Array (LCNF.Arg .impure)} (typed : args.toList.mapM (argAbi? scope) = some (paramRows.map Prod.snd)) :
    (supportedDeclarationArgumentKinds? program locals target args).isSome = true := by
  have size := (mapM_some typed).1
  have arity : args.size = target.params.size := by
    have lengths := congrArg List.length (paramScopeList params).1
    simpa using (by simpa using size : args.size = paramRows.length).trans (by simpa using lengths)
  let accept (pair : (LCNF.Param .impure × LCNF.Arg .impure) × AbiKind) : Option AbiKind := do
    let actual ← supportedArgKind? locals pair.1.2
    match abiValueKind? pair.1.1.type with
    | none => some .erased
    | some _ => if actual.leanCompatible pair.2 then some actual else none
  have go (ps : List (LCNF.Param .impure)) (operands : List (LCNF.Arg .impure)) (entries : Scope)
      (pmap : ps.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) = some entries)
      (amap : operands.mapM (argAbi? scope) = some (entries.map Prod.snd)) :
      (((ps.zip operands).zip (entries.map (scalarKind ∘ Prod.snd))).mapM accept).isSome = true := by
    induction ps generalizing operands entries with
    | nil => rfl
    | cons p ps ih =>
      cases pt : scalarAbi? p.type with
      | none => simp [List.mapM_cons, pt] at pmap
      | some abi =>
        cases tail : ps.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) with
        | none => simp [List.mapM_cons, pt, tail] at pmap
        | some rest =>
          have eq : (p.fvarId.name, abi) :: rest = entries := by
            simpa [List.mapM_cons, pt, tail] using pmap
          subst entries
          cases operands with
          | nil => simp at amap
          | cons a as =>
            cases atype : argAbi? scope a with
            | none => simp [List.mapM_cons, atype] at amap
            | some aAbi =>
              cases asType : as.mapM (argAbi? scope) with
              | none => simp [List.mapM_cons, atype, asType] at amap
              | some ts =>
                have ⟨eqAbi, eqTail⟩ : aAbi = abi ∧ ts = rest.map Prod.snd := by
                  simpa [List.mapM_cons, atype, asType] using amap
                subst aAbi
                subst ts
                obtain ⟨actual, read, matched⟩ := matchArg rows atype
                have tailSupported := ih as rest tail asType
                have head : accept ((p, a), scalarKind abi) = some actual := by
                  simp [accept, read, abiValueKind?, canonicalAbi pt,
                    matchingCompatible matched (matchingSelf abi)]
                simp only [List.map_cons, Function.comp_apply, List.zip_cons_cons, List.mapM_cons, head]
                cases next : List.mapM accept ((ps.zip as).zip (List.map (scalarKind ∘ Prod.snd) rest)) with
                | none => simp [next] at tailSupported
                | some kinds => simp
  have mapped := go target.params.toList args.toList paramRows params typed
  simp only [supportedDeclarationArgumentKinds?, arity, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, typedParamKinds source member params, Bind.bind, Option.bind_some,
    Array.mapM_eq_mapM_toList, Array.toList_zip]
  change (Option.map List.toArray (List.mapM accept
    ((target.params.toList.zip args.toList).zip (paramRows.map (scalarKind ∘ Prod.snd))))).isSome = true
  simpa only [Option.isSome_map] using mapped

private theorem scalarFields {locals : LocalKinds} {tagged : TaggedBinders}
    (rows : ScalarLocals locals scope tagged) {args : Array (LCNF.Arg .impure)}
    (fields : args.all (fun arg => argAbi? scope arg == some .tobject) = true) :
    ∃ kinds, args.mapM (supportedArgKind? locals) = some kinds ∧
      kinds.size = args.size ∧ kinds.all AbiKind.isObjectField = true := by
  have go (as : List (LCNF.Arg .impure))
      (typed : ∀ a ∈ as, argAbi? scope a = some .tobject) :
      ∃ kinds, as.mapM (supportedArgKind? locals) = some kinds ∧
        kinds.length = as.length ∧ kinds.all AbiKind.isObjectField = true := by
    induction as with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | cons hd tl ih =>
      obtain ⟨head, read, matched⟩ := matchArg rows (typed hd (by simp))
      obtain ⟨tail, reads, length, all⟩ := ih fun arg mem => typed arg (List.mem_cons_of_mem _ mem)
      exact ⟨head :: tail, by simp [List.mapM_cons, read, reads], by simp [length],
        by simp [all, (FirBlueprint.Targets.CoreFragment.objectKindFacts (matchingObject matched)).1]⟩
  obtain ⟨kinds, found, length, all⟩ := go args.toList (fun arg member =>
    beq_iff_eq.mp (Array.all_eq_true'.mp fields arg (Array.mem_toList_iff.mp member)))
  exact ⟨kinds.toArray, by simp [Array.mapM_eq_mapM_toList, found], by simpa using length, by simpa using all⟩

private theorem supportedScalarLet {locals : LocalKinds} {tagged : TaggedBinders}
    (source : ScalarProgram program entryName) (rows : ScalarLocals locals scope tagged)
    (typed : scalarAbi? binder.type = some result)
    (valid : letAbi? program scope result binder.value = some result)
    (safe : projectionOperandAllowed tagged binder.value = true) :
    ∃ kind, supportedLetDeclKind? program locals binder = some kind ∧ ScalarKindMatches result kind ∧
      letIsTagged program binder = (kind == .tagged) := by
  have declared : abiValueKind? binder.type = some (scalarKind result) := by
    simp [abiValueKind?, canonicalAbi typed]
  cases value : binder.value <;> rw [value] at valid
  case lit literal =>
    have accepts : (scalarKind result).acceptsLiteralInvariant literal = true := by
      cases literal <;> cases result <;> first | rfl | cases valid
    refine ⟨_, by simp [supportedLetDeclKind?, declared, value, accepts], matchingSelf _, ?_⟩
    cases result <;> simp [letIsTagged, value, scalarKind]
  case ctor info args _ =>
    have checks : (FirBlueprint.Contracts.CoreFragment.ObjectConstructor info args.size ∧
        info.size < UInt32.size) ∧ args.all (fun arg => argAbi? scope arg == some .tobject) = true := by
      have test : (decide (FirBlueprint.Contracts.CoreFragment.ObjectConstructor info args.size ∧
          info.size < UInt32.size) && args.all (fun arg => argAbi? scope arg == some .tobject)) = true := by
        by_contra absent
        simp only [letAbi?, absent, ite_false, reduceCtorEq] at valid
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using test
    have resultEq : result = .tobject := by
      simpa [letAbi?, checks.1, checks.2] using valid.symm
    subst result
    obtain ⟨kinds, found, _, all⟩ := scalarFields rows checks.2
    have size : (info.size == args.size) = true := beq_iff_eq.mpr checks.1.1.2.1
    exact ⟨.tobject, by simp only [supportedLetDeclKind?, declared, scalarKind, value, found,
        FirBlueprint.Targets.CoreFragment.ctorTagFits checks.1.1, size, all,
        FirBlueprint.Targets.CoreFragment.ctorRefines, Bind.bind, Option.bind,
        Bool.and_self, ↓reduceIte],
      rfl, by simp [letIsTagged, value]⟩
  case oproj index id _ =>
    have obj : scopeAbi? scope id = some .tobject := by
      by_contra absent
      simp [letAbi?, absent] at valid
    have resultEq : result = .tobject := by simpa [letAbi?, obj] using valid.symm
    subst result
    obtain ⟨objectKind, found, matched, tracked⟩ := rows id .tobject obj
    have nonTagged : objectKind ≠ .tagged := by
      intro eq
      have mem : id.name ∈ tagged := by simpa using tracked eq
      exact (by simpa [value, projectionOperandAllowed] using safe : id.name ∉ tagged) mem
    have compatible : (objectKind == .object || objectKind == .tobject) = true := by
      cases objectKind <;> first | rfl | exact False.elim (nonTagged rfl) | cases matched
    exact ⟨.tobject, by simp [supportedLetDeclKind?, declared, scalarKind, value, found,
        compatible, AbiKind.isObjectField], rfl, by simp [letIsTagged, value]⟩
  case box type id _ =>
    cases boxType : scalarAbi? type with
    | none => simp [letAbi?, boxType] at valid
    | some lane =>
      have facts : lane ≠ .tobject ∧ scopeAbi? scope id = some lane := by
        have test : (lane != .tobject && scopeAbi? scope id == some lane) = true := by
          by_contra absent
          simp only [letAbi?, boxType, Bind.bind, Option.bind, absent, ite_false, reduceCtorEq] at valid
        simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using test
      have resultEq : result = .tobject := by
        simpa [letAbi?, boxType, Bind.bind, Option.bind, facts.1, facts.2] using valid.symm
      subst result
      obtain ⟨kind, found, matched, _⟩ := rows id lane facts.2
      rw [matchingScalar matched facts.1] at found
      have canon := type_of_scalarAbi? boxType
      have annotation : abiValueKind? type = some (scalarKind lane) := by
        simp [abiValueKind?, canonicalAbi boxType]
      cases lane <;> first
        | exact False.elim (facts.1 rfl)
        | refine ⟨boxResultKind type .tobject, ?_, ?_, ?_⟩
          · simp only [supportedLetDeclKind?, declared, value, found, annotation,
              Bind.bind, Option.bind]
            rw [canon]
            rfl
          · rw [canon]
            rfl
          · rw [letIsTagged, value, canon]
            rfl
  case unbox id _ =>
    have facts : result ≠ .tobject ∧ scopeAbi? scope id = some .tobject := by
      have test : (result != .tobject && scopeAbi? scope id == some .tobject) = true := by
        by_contra absent
        simp only [letAbi?, absent, ite_false, reduceCtorEq] at valid
      simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using test
    obtain ⟨kind, found, matched, _⟩ := rows id .tobject facts.2
    have scalar : supportedBoxScalarKind (scalarKind result) = true := by
      cases result <;> first | rfl | exact False.elim (facts.1 rfl)
    exact ⟨_, by simp [supportedLetDeclKind?, declared, value, found, matchingObject matched, scalar],
      matchingSelf _, by cases result <;> simp [letIsTagged, value, scalarKind]⟩
  case fap name args _ =>
    obtain ⟨target, params, found, paramTypes, resultType, argTypes, _⟩ := callParts valid
    have member := FirBlueprint.Targets.CoreFragment.targetMember found
    obtain ⟨_, _, _, targetBody, _, _, _⟩ := declParts (source.declarations target member)
    obtain ⟨kind, selected, matched⟩ := selectedScalarResult resultType
    have argsOk := supportedScalarCallArgs rows source member paramTypes argTypes
    cases arguments : supportedDeclarationArgumentKinds? program locals target args with
    | none => simp [arguments] at argsOk
    | some kinds =>
      have callOk : supportedNamedCall program locals (scalarKind result) name args = true := by
        simp [supportedNamedCall, found, targetBody, selected, arguments, matched]
      exact ⟨kind, by simp [supportedLetDeclKind?, declared, value, callOk, found, selected],
        matched, by simp [letIsTagged, value, found, selected]⟩
  all_goals cases valid

private theorem normalizedScalarTable {alts : List (LCNF.Alt .impure)} {bound : Nat}
    (valid : checkCaseTable bound alts = true) : caseAltsNormalized alts = true := by
  induction alts with
  | nil => rfl
  | cons alt rest ih =>
    cases alt with
    | ctorAlt info body =>
      simp only [checkCaseTable, Bool.and_eq_true] at valid
      simpa [caseAltsNormalized] using ih valid.2
    | default body => simpa [checkCaseTable, caseAltsNormalized] using valid
    | alt _ _ _ impossible => nomatch impossible

private theorem supportedScalarArms {alts : List (LCNF.Alt .impure)}
    {locals : LocalKinds} {resultKind : AbiKind} {mode : CaseDiscriminatorMode} {id : FVarId}
    {facts : SupportedCaseFacts} {sharing : SupportedSharingFacts}
    (valid : checkCaseTable (match mode with | .objectTag => UInt64.size | .scalarUInt8 => UInt8.size) alts = true)
    (branches : ∀ alt ∈ alts, ∀ facts,
      supportedCodeWithJoins program [] locals (some resultKind) facts sharing alt.getCode = true) :
    supportedAltsWithJoins program [] locals (some resultKind) facts sharing mode id alts = true := by
  rw [supportedAltsWithJoins_eq_all]
  apply List.all_eq_true.mpr
  intro alt member
  have tag : ∀ info body, LCNF.Alt.ctorAlt info body ∈ alts →
      caseConstructorTagFits mode info = true := by
    clear branches member alt
    induction alts with
    | nil => simp
    | cons a rest ih =>
      intro info body mem
      cases a with
      | ctorAlt tag branch =>
        simp only [checkCaseTable, Bool.and_eq_true] at valid
        rcases List.mem_cons.mp mem with eq | later
        · cases eq
          cases mode <;> exact valid.1
        · exact ih valid.2 _ _ later
      | default body =>
        have empty : rest = [] := by simpa [checkCaseTable] using valid
        simp [empty] at mem
      | alt _ _ _ impossible => nomatch impossible
  have accepted := branches alt member
  cases alt with
  | ctorAlt info body =>
    rw [supportedAltWithJoins, tag _ _ member, Bool.true_and]
    exact accepted (insertSupportedCaseFact facts id info.cidx)
  | default body => simpa [supportedAltWithJoins, LCNF.Alt.getCode] using accepted (eraseSupportedCaseFact facts id)
  | alt _ _ _ impossible => nomatch impossible

private theorem scalarDiscriminator {abi : ScalarAbi}
    {bound : Nat} {kind : AbiKind} (boundEq : caseTagBound? abi = some bound)
    (matched : ScalarKindMatches abi kind) :
    ∃ mode, supportedCaseDiscriminatorMode? kind = some mode ∧
      bound = (match mode with | .objectTag => UInt64.size | .scalarUInt8 => UInt8.size) := by
  cases abi with
  | uint32 | uint64 => cases boundEq
  | uint8 =>
    cases boundEq
    rw [matchingScalar matched (by decide)]
    exact ⟨.scalarUInt8, rfl, rfl⟩
  | tobject =>
    cases boundEq
    cases kind <;> first | exact ⟨.objectTag, rfl, rfl⟩ | cases matched

private theorem supportedScalarBody (source : ScalarProgram program entryName)
    (valid : ScalarCode program result scope code) {kind : AbiKind}
    (matched : ScalarKindMatches result kind)
    {locals : LocalKinds} {tagged : TaggedBinders} (rows : ScalarLocals locals scope tagged)
    (safe : ProjectionSafeCode program tagged code)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    supportedCodeWithJoins program [] locals (some kind) facts sharing code = true := by
  induction valid generalizing locals tagged facts sharing with
  | @ret scope id found =>
    obtain ⟨actual, read, abi, _⟩ := rows id result found
    simp [supportedCodeWithJoins, read, matchingCompatible abi matched]
  | @letBind scope extended binder tail bound _ ih =>
    cases safe with
    | letBind allowed next =>
      obtain ⟨abi, type, value, rfl⟩ := letScopeParts bound
      obtain ⟨actual, accepted, matched, tracked⟩ := supportedScalarLet source rows type value allowed
      have rest := ih (extendScalarLocals rows matched tracked) next facts
        (eraseSupportedSharingFact sharing binder.fvarId)
      cases eq : binder.value <;>
        first | simpa only [supportedCodeWithJoins, accepted, eq] using rest
              | (rw [eq] at value; cases value)
  | @cases scope cases table _ ih =>
    cases safe with
    | cases safe =>
      obtain ⟨type, lane, bound, found, limit, normalized⟩ := caseParts table
      obtain ⟨discr, read, discrMatches, _⟩ := rows cases.discr lane found
      obtain ⟨mode, modeEq, rfl⟩ := scalarDiscriminator limit discrMatches
      have branches := supportedScalarArms (facts := facts) (sharing := sharing)
        (id := cases.discr) normalized
        (fun alt member branchFacts => ih alt member rows (safe alt member) branchFacts sharing)
      simp [supportedCodeWithJoins, abiTypeKnown, abiValueKind?, canonicalAbi type, resultKindCompatible,
        matchingCompatible (matchingSelf result) matched, normalizedScalarTable normalized, read, modeEq, branches]

private theorem scalarStartLocals (source : ScalarProgram program entryName)
    (member : decl ∈ program.decls.toList) (valid : ScalarDecl program decl)
    (params : paramScope? decl = some scope) :
    ∃ locals, addSupportedDeclarationParams? program decl [] = some locals ∧
      ScalarLocals locals scope [] := by
  let insertion (row : Name × ScalarAbi) : FVarId × AbiKind :=
    (⟨row.1⟩, scalarKind row.2)
  have fold (ps : List (LCNF.Param .impure)) (entries : Scope)
      (mapped : ps.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) = some entries)
      (locals : LocalKinds) :
      ps.foldlM (fun acc p => do
        if !abiTypeKnown p.type then none
        let kind ← declarationParamKind? program decl p
        some (insertLocal acc p.fvarId kind)) locals =
          some (applyLocalKindInsertions locals (entries.map insertion)) := by
    induction ps generalizing entries locals with
    | nil =>
      change some [] = some entries at mapped
      cases mapped
      rfl
    | cons p rest ih =>
      cases typed : scalarAbi? p.type with
      | none => simp [List.mapM_cons, typed] at mapped
      | some abi =>
        cases next : rest.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) with
        | none => simp [List.mapM_cons, typed, next] at mapped
        | some tail =>
          have eq : (p.fvarId.name, abi) :: tail = entries := by
            simpa [List.mapM_cons, typed, next] using mapped
          subst entries
          have known : abiTypeKnown p.type = true := by simp [abiTypeKnown, canonicalAbi typed]
          have kind : declarationParamKind? program decl p = some (scalarKind abi) := by
            simp [declarationParamKind?, canonicalAbi typed, scalarParameterRetained source member]
          have later := ih tail next (insertLocal locals p.fvarId (scalarKind abi))
          simpa only [List.foldlM_cons, known, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            kind, Bind.bind, Option.bind, List.map_cons, applyLocalKindInsertions, List.foldl_cons]
            using later
  refine ⟨applyLocalKindInsertions [] (scope.map insertion),
    by simpa [addSupportedDeclarationParams?] using fold decl.params.toList scope params [], ?_⟩
  have uniqueNames : (scope.map Prod.fst).Nodup := by
    rw [(paramScopeList params).1]
    cases code : decl.value
    all_goals
      have uniq := valid.2.1
      simp only [declBinders, code, List.map_append, List.nodup_append] at uniq
    · simpa [paramIds, List.map_map, Function.comp_def] using uniq.1
    · simpa [paramIds, List.map_map, Function.comp_def] using uniq
  have unique : ((scope.map insertion).map Prod.fst).Pairwise
      (fun left right => left.name ≠ right.name) := by
    simpa [List.nodup_iff_pairwise_ne, List.pairwise_map, insertion] using uniqueNames
  intro id abi found
  obtain ⟨pre, post, split, _⟩ := List.lookup_eq_some_iff.mp found
  have occurs : (id.name, abi) ∈ scope := by rw [split]; simp
  have present : (id, scalarKind abi) ∈ scope.map insertion := by
    refine List.mem_map.mpr ⟨(id.name, abi), occurs, ?_⟩
    cases id
    rfl
  refine ⟨_, findLocalKind?_applyLocalKindInsertions_of_mem _ _ _ _ unique present,
    matchingSelf _, ?_⟩
  intro invalid
  cases abi <;> cases invalid

private theorem scalarUniqueParameters (valid : ScalarDecl program decl) :
    declarationParameterIdsUnique decl = true := by
  have uniq : ((paramIds decl.params).map (·.name)).Nodup := by
    cases code : decl.value
    all_goals
      have unique := valid.2.1
      simp only [declBinders, code, List.map_append, List.nodup_append] at unique
    · exact unique.1
    · exact unique
  have go (ids : List FVarId) (distinct : (ids.map (·.name)).Nodup) :
      ∀ id ∈ ids, ids.filter (sameFVar id) = [id] := by
    induction ids with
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
  simp [go _ uniq id member]

private theorem scalarCodeSafety (valid : ScalarCode program result scope code) :
    (∀ shapes, closureFlowSafeCode program shapes code = true) ∧
      (∀ facts, reuseCapacitySafeCode facts code = true) := by
  induction valid with
  | ret => simp [reuseCapacitySafeCode]
  | @letBind scope extended binder tail bound _ ih =>
    obtain ⟨_, _, typed, _⟩ := letScopeParts bound
    have closureSafe (shapes : ClosureShapes) : closureApplicationSafe shapes binder.value = true := by
      cases eq : binder.value <;> first | rfl | (rw [eq] at typed; cases typed)
    have reuseFacts (facts : ReuseCapacityFacts) :
        ∃ nextFacts, reuseCapacityLetFacts? facts binder = some nextFacts := by
      cases eq : binder.value
      case reuse | reset => rw [eq] at typed; cases typed
      case ctor info _ _ =>
        exact ⟨insertReuseCapacityFact facts binder.fvarId (constructorReuseCapacityEvidence info),
          by rw [reuseCapacityLetFacts?, eq]⟩
      all_goals exact ⟨eraseReuseCapacityFact facts binder.fvarId, by rw [reuseCapacityLetFacts?, eq]⟩
    refine ⟨fun shapes => by rw [closureFlowSafeCode_let]; simp [closureSafe, ih.1], ?_⟩
    intro facts
    obtain ⟨_, next⟩ := reuseFacts facts
    simp [reuseCapacitySafeCode, next, ih.2]
  | @cases scope cases _ _ ih =>
    constructor
    · intro shapes
      rw [closureFlowSafeCode_cases]
      apply Array.all_eq_true'.mpr
      intro alt member
      have body := (ih alt (Array.mem_toList_iff.mpr member)).1 shapes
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

private theorem supportedScalarDecl (source : WellTypedScalarProgram program entryName)
    (member : decl ∈ program.decls.toList) : supportedDecl program decl = true := by
  have valid := source.declarations decl member
  obtain ⟨body, scope, result, code, params, type, typed⟩ := declParts valid
  obtain ⟨kind, selected, matched⟩ := selectedScalarResult type
  obtain ⟨locals, found, covered⟩ := scalarStartLocals source.toScalarProgram member valid params
  have supported := supportedScalarBody source.toScalarProgram typed matched covered
    (source.projectionSafe decl member body code) [] []
  simp [supportedDecl, declarationHygiene valid, scalarUniqueParameters valid, abiTypeKnown,
    canonicalAbi type, found, code, supportedCode, selected, supported]

theorem scalarWasmSupported (source : WellTypedScalarProgram program entryName) :
    WasmSupported program := by
  unfold WasmSupported supportedProgram closureFlowSafeProgram reuseCapacitySafeProgram
  simp only [Bool.and_eq_true, Array.all_eq_true']
  refine ⟨⟨fun d member => supportedScalarDecl source (Array.mem_toList_iff.mpr member), ?_⟩, ?_⟩
  · intro d member
    obtain ⟨_, _, _, code, _, _, valid⟩ := declParts (source.declarations d (Array.mem_toList_iff.mpr member))
    simp [code, (scalarCodeSafety valid).1]
  · intro d member
    obtain ⟨_, _, _, code, _, _, valid⟩ := declParts (source.declarations d (Array.mem_toList_iff.mpr member))
    simp [code, (scalarCodeSafety valid).2]

theorem validateScalarSupported (source : WellTypedScalarProgram program entryName) :
    validateSupported program = .ok () := by
  apply FirBlueprint.Targets.CoreFragment.arrayForM_ok
  intro d member
  have present := Array.mem_toList_iff.mpr member
  obtain ⟨_, _, _, code, _, _, valid⟩ := declParts (source.declarations d present)
  simp [validateSupportedDecl, code, supportedScalarDecl source present, (scalarCodeSafety valid).2,
    pure, Except.pure]

private theorem scalarLetKinds {abi : ScalarAbi}
    (typed : scalarAbi? binder.type = some abi)
    (valueTyped : letAbi? program scope abi binder.value = some abi) :
    ∃ raw effective, letValueKind binder = .ok raw ∧
      effectiveLetValueKind program binder = .ok effective ∧ ScalarKindMatches abi effective := by
  have declared : checkedAbiKind binder.type = .ok (scalarKind abi) := by
    rw [type_of_scalarAbi? typed]
    cases abi <;> rfl
  cases eq : binder.value <;> rw [eq] at valueTyped
  case fap name args _ =>
    obtain ⟨target, _, found, _, targetType, _, _⟩ := callParts valueTyped
    obtain ⟨effective, selected, matched⟩ := selectedScalarResult targetType
    have raw : letValueKind binder = .ok (scalarKind abi) := by rw [letValueKind, eq]; exact declared
    exact ⟨_, effective, raw, by simp [effectiveLetValueKind, raw, eq, found, selected,
      matchingCompatible matched (matchingSelf abi), Bind.bind, Except.bind, pure, Except.pure], matched⟩
  case box type id _ =>
    cases boxType : scalarAbi? type with
    | none => simp [letAbi?, boxType] at valueTyped
    | some lane =>
      have allowed : (lane != .tobject && scopeAbi? scope id == some lane) = true := by
        by_contra absent
        simp only [letAbi?, boxType, Bind.bind, Option.bind, absent, ite_false, reduceCtorEq] at valueTyped
      have eqAbi : abi = .tobject := by
        simpa only [letAbi?, boxType, Bind.bind, Option.bind, allowed, ↓reduceIte,
          Option.some.injEq] using valueTyped.symm
      subst abi
      have raw : letValueKind binder = .ok (boxResultKind type .tobject) := by
        simp [letValueKind, eq, declared, scalarKind, Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨_, boxResultKind type .tobject, raw,
        by simp [effectiveLetValueKind, eq, raw, Bind.bind, Except.bind, pure, Except.pure],
        by rw [type_of_scalarAbi? boxType]; cases lane <;> first | rfl | cases allowed⟩
  case lit | ctor | oproj | unbox =>
    have raw : letValueKind binder = .ok (scalarKind abi) := by rw [letValueKind, eq]; exact declared
    exact ⟨_, _, raw, by simp [effectiveLetValueKind, eq, raw, Bind.bind, Except.bind, pure, Except.pure],
      matchingSelf abi⟩
  all_goals cases valueTyped

open Fir.LeanIR.ImpureHygiene (codeBinders altsBinders)

/-- Both production local-collection passes succeed on a scoped scalar body.
Their rows list the same binders in source order. -/
theorem scalarCollectedLocals (valid : ScalarCode program result scope code) :
    ∃ raw effective, collectLocalKindInsertions code = .ok raw ∧
      collectEffectiveLocalKindUpdates program code = .ok effective ∧
      raw.map Prod.fst = codeBinders code ∧ effective.map Prod.fst = codeBinders code := by
  induction valid with
  | ret =>
    exact ⟨[], [], by simp [collectLocalKindInsertions], by simp [collectEffectiveLocalKindUpdates],
      by simp [codeBinders], by simp [codeBinders]⟩
  | @letBind scope extended binder tail bound _ ih =>
    obtain ⟨_, typed, valueTyped, _⟩ := letScopeParts bound
    obtain ⟨rawKind, effectiveKind, rawLet, effectiveLet, _⟩ := scalarLetKinds typed valueTyped
    obtain ⟨raw, effective, rawTail, effectiveTail, rawNames, effectiveNames⟩ := ih
    refine ⟨(binder.fvarId, rawKind) :: raw, (binder.fvarId, effectiveKind) :: effective, ?_, ?_, ?_, ?_⟩
    · simp [collectLocalKindInsertions, rawLet, rawTail, Bind.bind, Except.bind, pure, Except.pure]
    · simp [collectEffectiveLocalKindUpdates, effectiveLet, effectiveTail,
        Bind.bind, Except.bind, pure, Except.pure]
    · simp [codeBinders, rawNames]
    · simp [codeBinders, effectiveNames]
  | @cases scope cases _ _ ih =>
    have arms (alts : List (LCNF.Alt .impure))
        (sub : ∀ alt ∈ alts, ∃ raw effective,
          collectLocalKindInsertions alt.getCode = .ok raw ∧
          collectEffectiveLocalKindUpdates program alt.getCode = .ok effective ∧
          raw.map Prod.fst = codeBinders alt.getCode ∧
          effective.map Prod.fst = codeBinders alt.getCode) :
        ∃ raw effective, collectLocalKindInsertionsAlts alts = .ok raw ∧
          collectEffectiveLocalKindUpdatesAlts program alts = .ok effective ∧
          raw.map Prod.fst = altsBinders alts ∧ effective.map Prod.fst = altsBinders alts := by
      induction alts with
      | nil =>
        exact ⟨[], [], by simp [collectLocalKindInsertionsAlts], by simp [collectEffectiveLocalKindUpdatesAlts],
          by simp [altsBinders], by simp [altsBinders]⟩
      | cons alt rest ih =>
        obtain ⟨raw, effective, rawHead, effectiveHead, rawNames, effectiveNames⟩ := sub alt (by simp)
        obtain ⟨rawRest, effectiveRest, rawTail, effectiveTail, rawOthers, effectiveOthers⟩ :=
          ih (fun other member => sub other (List.mem_cons_of_mem _ member))
        refine ⟨raw ++ rawRest, effective ++ effectiveRest, ?_, ?_, ?_, ?_⟩
        · simp [collectLocalKindInsertionsAlts, rawHead, rawTail, Bind.bind, Except.bind, pure, Except.pure]
        · simp [collectEffectiveLocalKindUpdatesAlts, effectiveHead, effectiveTail,
            Bind.bind, Except.bind, pure, Except.pure]
        · simp [altsBinders, rawNames, rawOthers]
        · simp [altsBinders, effectiveNames, effectiveOthers]
    simpa only [collectLocalKindInsertions, collectEffectiveLocalKindUpdates, codeBinders] using arms _ ih

private def scalarParamRow (row : Name × ScalarAbi) : FVarId × AbiKind :=
  (⟨row.1⟩, scalarKind row.2)

private theorem scalarCheckedAbi {type : Expr} {abi : ScalarAbi}
    (typed : scalarAbi? type = some abi) : checkedAbiKind type = .ok (scalarKind abi) := by
  simp [checkedAbiKind, abiKind, canonicalAbi typed, Bind.bind, Except.bind, pure, Except.pure]

private theorem scalarCheckedParam (source : ScalarProgram program entryName)
    (member : decl ∈ program.decls.toList) {param : LCNF.Param .impure}
    {abi : ScalarAbi} (typed : scalarAbi? param.type = some abi) :
    checkedDeclarationParamKind program decl param = .ok (scalarKind abi) := by
  simp [checkedDeclarationParamKind, checkedAbiKind?, canonicalAbi typed,
    scalarParameterRetained source member, Bind.bind, Except.bind, pure, Except.pure]

private theorem scalarParameterRows (source : ScalarProgram program entryName)
    (member : decl ∈ program.decls.toList) (typed : paramScope? decl = some scope) :
    addDeclarationParams program decl = .ok (applyLocalKindInsertions [] (scope.map scalarParamRow)) := by
  have loop (ps : List (LCNF.Param .impure)) (entries : Scope)
      (mapped : ps.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) = some entries)
      (locals : LocalKinds) :
      ps.foldlM (fun acc p => do
        let kind ← checkedDeclarationParamKind program decl p
        return insertLocal acc p.fvarId kind) locals =
          .ok (applyLocalKindInsertions locals (entries.map scalarParamRow)) := by
    induction ps generalizing entries locals with
    | nil =>
      cases (show some [] = some entries from mapped)
      rfl
    | cons p rest ih =>
      cases pt : scalarAbi? p.type with
      | none => simp [List.mapM_cons, pt] at mapped
      | some abi =>
        cases tail : rest.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) with
        | none => simp [List.mapM_cons, pt, tail] at mapped
        | some rows =>
          have eq : (p.fvarId.name, abi) :: rows = entries := by
            simpa [List.mapM_cons, pt, tail] using mapped
          subst entries
          simpa only [List.foldlM_cons, scalarCheckedParam source member pt, Bind.bind, Except.bind,
            pure, Except.pure, List.map_cons, applyLocalKindInsertions, List.foldl_cons, scalarParamRow] using
              ih rows tail (insertLocal locals p.fvarId (scalarKind abi))
  simpa only [addDeclarationParams, ← Array.foldlM_toList] using loop decl.params.toList scope typed []

private theorem scalarInsertionsReverse (rows prior : LocalKinds)
    (unique : ((prior ++ rows).map (·.fst.name)).Nodup) :
    applyLocalKindInsertions prior.reverse rows = (prior ++ rows).reverse := by
  induction rows generalizing prior with
  | nil => simp [applyLocalKindInsertions]
  | cons row rest ih =>
    have absent : row.1.name ∉ prior.map (·.fst.name) := by
      rw [List.map_append, List.nodup_append] at unique
      exact fun present => unique.2.2 _ present _ (by simp) rfl
    have insertion : insertLocal prior.reverse row.1 row.2 = (prior ++ [row]).reverse := by
      unfold insertLocal
      rw [List.filter_eq_self.mpr, List.reverse_append]
      · cases row
        rfl
      · intro priorRow mem
        apply bne_iff_ne.mpr
        intro same
        apply absent
        exact List.mem_map.mpr ⟨priorRow, List.mem_reverse.mp mem, same⟩
    change applyLocalKindInsertions (insertLocal prior.reverse row.1 row.2) rest = _
    rw [insertion]
    simpa only [List.append_assoc, List.singleton_append] using
      ih (prior ++ [row]) (by simpa only [List.append_assoc, List.singleton_append] using unique)

private theorem scopeParamRow {id : FVarId} {abi : ScalarAbi} (found : scopeAbi? scope id = some abi) :
    (id, scalarKind abi) ∈ scope.map scalarParamRow := by
  obtain ⟨pre, post, split, _⟩ := List.lookup_eq_some_iff.mp found
  apply List.mem_map.mpr
  refine ⟨(id.name, abi), by rw [split]; simp, ?_⟩
  cases id
  rfl

/-- The compiler's final local table contains each canonical parameter and
all effective let kinds, including call results and tagged boxes. -/
private theorem scalarCompileLocals (source : ScalarProgram program entryName)
    (member : decl ∈ program.decls.toList) {body : LCNF.Code .impure}
    (bodyEq : decl.value = .code body) (paramsTyped : paramScope? decl = some scope)
    (typed : ScalarCode program result scope body) :
    ∃ (localRows updates : LocalKinds),
      addDeclarationParams program decl = .ok (scope.map scalarParamRow).reverse ∧
      (∃ raw, collectLocals [] body = .ok raw ∧
        refineNamedCallLocalKinds program raw body = .ok localRows.reverse) ∧
      collectEffectiveLocalKindUpdates program body = .ok updates ∧
      (((scope.map scalarParamRow) ++ localRows).map (·.fst.name)).Nodup ∧
      (∀ id abi, scopeAbi? scope id = some abi →
        findLocalKind? (scope.map scalarParamRow ++ localRows) id = some (scalarKind abi)) ∧
      (∀ row ∈ updates,
        findLocalKind? (scope.map scalarParamRow ++ localRows) row.1 = some row.2) := by
  obtain ⟨raw, updates, rawCollected, effectiveCollected, rawNames, _⟩ := scalarCollectedLocals typed
  have unique : ((paramIds decl.params ++ codeBinders body).map (·.name)).Nodup := by
    simpa only [declBinders, bodyEq] using (source.declarations decl member).2.1
  have parameterNames : (scope.map scalarParamRow).map (·.fst.name) =
      (paramIds decl.params).map (·.name) := by
    simpa [List.map_map, Function.comp_def, scalarParamRow, paramIds] using (paramScopeList paramsTyped).1
  have rawNames' : raw.map (·.fst.name) = (codeBinders body).map (·.name) := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map (·.name)) rawNames
  have paramUnique : ((scope.map scalarParamRow).map (·.fst.name)).Nodup := by
    rw [parameterNames]
    exact (List.nodup_append.mp (by simpa only [List.map_append] using unique)).1
  have rawUnique : (raw.map (·.fst.name)).Nodup := by
    rw [rawNames']
    exact (List.nodup_append.mp (by simpa only [List.map_append] using unique)).2.1
  have binderUnique : Fir.LeanIR.ImpureHygiene.BinderNamesUnique (codeBinders body) := by
    simpa [Fir.LeanIR.ImpureHygiene.BinderNamesUnique, List.nodup_iff_pairwise_ne, List.pairwise_map, rawNames'] using rawUnique
  have reverseRaw : applyLocalKindInsertions [] raw = raw.reverse := by
    simpa only [List.reverse_nil, List.nil_append] using
      scalarInsertionsReverse raw [] (by simpa only [List.nil_append] using rawUnique)
  have reverseParams : applyLocalKindInsertions [] (scope.map scalarParamRow) =
      (scope.map scalarParamRow).reverse := by
    simpa only [List.reverse_nil, List.nil_append] using
      scalarInsertionsReverse (scope.map scalarParamRow) [] (by simpa only [List.nil_append] using paramUnique)
  let compiledLocals := applyEffectiveLocalKindUpdates (applyLocalKindInsertions [] raw) updates
  have localNames : compiledLocals.reverse.map (·.fst.name) = (codeBinders body).map (·.name) := by
    dsimp only [compiledLocals]
    rw [List.map_reverse, applyEffectiveLocalKindUpdates_names, reverseRaw,
      List.map_reverse, List.reverse_reverse, rawNames']
  have allUnique : ((scope.map scalarParamRow ++ compiledLocals.reverse).map (·.fst.name)).Nodup := by
    simpa only [List.map_append, parameterNames, localNames] using unique
  refine ⟨compiledLocals.reverse, updates, ?_, ?_, effectiveCollected, allUnique, ?_, ?_⟩
  · simpa only [reverseParams] using scalarParameterRows source member paramsTyped
  · exact ⟨applyLocalKindInsertions [] raw, by simp [collectLocals, rawCollected, Bind.bind, Except.bind, pure, Except.pure],
      by simp [refineNamedCallLocalKinds, effectiveCollected, compiledLocals, Bind.bind, Except.bind, pure, Except.pure]⟩
  · intro id abi found
    exact FirTalos.Concrete.findLocalKind?_eq_some_of_mem allUnique
      (List.mem_append_left _ (scopeParamRow found)) rfl
  · intro row present
    have found := findLocalKind?_of_collected_effective_mem program body [] raw updates
      rawCollected effectiveCollected binderUnique row.1 row.2 present
    obtain ⟨bound, member, names⟩ := FirTalos.Concrete.findLocalKind?_eq_some_mem found
    exact FirTalos.Concrete.findLocalKind?_eq_some_of_mem allUnique
      (List.mem_append_right _ (List.mem_reverse.mpr member)) names

private abbrev ScalarReads (locals rows : LocalKinds) : Prop :=
  ∀ row ∈ rows, findLocalKind? locals row.1 = some row.2

private abbrev ScalarCoverage (locals : LocalKinds) (scope : Scope) : Prop :=
  ∀ id abi, scopeAbi? scope id = some abi →
    ∃ kind, findLocalKind? locals id = some kind ∧ ScalarKindMatches abi kind

private theorem ScalarCoverage.extend {locals : LocalKinds} {abi : ScalarAbi} {kind : AbiKind}
    (covers : ScalarCoverage locals scope)
    (found : findLocalKind? locals binder.fvarId = some kind)
    (matched : ScalarKindMatches abi kind) :
    ScalarCoverage locals ((binder.fvarId.name, abi) :: scope) := by
  intro id lane relation
  by_cases same : id.name = binder.fvarId.name
  · have sameId : id = binder.fvarId := by
      cases id
      cases row : binder.fvarId
      exact congrArg FVarId.mk (by simpa [row] using same)
    have laneEq : abi = lane := by simpa [scopeAbi?, List.lookup_cons, same] using relation
    subst lane
    exact ⟨kind, sameId.symm ▸ found, matched⟩
  · have before : scopeAbi? scope id = some lane := by
      simpa [scopeAbi?, List.lookup_cons, beq_eq_false_iff_ne.mpr same] using relation
    exact covers _ _ before

private theorem scalarReadArgs {locals : LocalKinds} {args : List (LCNF.Arg .impure)}
    {lanes : List ScalarAbi} (covers : ScalarCoverage locals scope)
    (typed : args.mapM (argAbi? scope) = some lanes) :
    ∃ rows : LocalKinds,
      args = rows.map (fun row => .fvar row.1) ∧ ScalarReads locals rows ∧
      List.Forall₂ (fun row abi => ScalarKindMatches abi row.2) rows lanes := by
  induction args generalizing lanes with
  | nil =>
    cases (show some [] = some lanes from typed)
    exact ⟨[], rfl, by simp, .nil⟩
  | cons arg rest ih =>
    cases atHead : argAbi? scope arg with
    | none => simp [List.mapM_cons, atHead] at typed
    | some lane =>
      cases atTail : rest.mapM (argAbi? scope) with
      | none => simp [List.mapM_cons, atHead, atTail] at typed
      | some abiTail =>
        have eq : lane :: abiTail = lanes := by simpa [List.mapM_cons, atHead, atTail] using typed
        subst lanes
        obtain ⟨id, rfl, found⟩ := typedArgParts atHead
        obtain ⟨kind, read, matched⟩ := covers id lane found
        obtain ⟨rows, layout, reads, related⟩ := ih atTail
        refine ⟨(id, kind) :: rows, by simp [layout], ?_, .cons matched related⟩
        intro row member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact read
        · exact reads row inTail

private theorem scalarCompileArgs {context : Context} {args : Array (LCNF.Arg .impure)}
    {rows : LocalKinds} (layout : args.toList = rows.map (fun row => .fvar row.1))
    (reads : ScalarReads context.localKinds rows) :
    compileArgs context args = .ok (readInstructions rows, (rows.map Prod.snd).toArray) := by
  let step (acc : List Instruction × Array AbiKind) (arg : LCNF.Arg .impure) :
      Except CompileError (List Instruction × Array AbiKind) := do
    let (one, kind) ← compileArg context arg
    return (acc.1 ++ one, acc.2.push kind)
  have loop (rows : LocalKinds) (reads : ScalarReads context.localKinds rows)
      (acc : List Instruction × Array AbiKind) :
      (rows.map (fun row => LCNF.Arg.fvar (pu := .impure) row.1)).foldlM step acc =
        .ok (acc.1 ++ readInstructions rows, acc.2 ++ (rows.map Prod.snd).toArray) := by
    induction rows generalizing acc with
    | nil => simp [readInstructions, pure, Except.pure]
    | cons row rest ih =>
      have head : step acc (.fvar row.1) = .ok (acc.1 ++ [.localGet row.1], acc.2.push row.2) := by
        simp [step, compileArg, reads row (by simp), Bind.bind, Except.bind, pure, Except.pure]
      have next := ih (fun row member => reads row (List.mem_cons_of_mem _ member))
        (acc.1 ++ [.localGet row.1], acc.2.push row.2)
      have arrayCons : acc.2.push row.2 ++ (rest.map Prod.snd).toArray =
          acc.2 ++ ((row :: rest).map Prod.snd).toArray := by
        apply Array.toList_inj.mp
        simp
      simp only [List.map_cons, List.foldlM_cons, head, Bind.bind, Except.bind]
      rw [next, arrayCons]
      simp [readInstructions, List.append_assoc]
  unfold compileArgs
  rw [← Array.foldlM_toList, layout]
  simpa only [List.nil_append, Array.empty_append] using loop rows reads ([], #[])

private theorem scalarCompileNamedArgs {context : Context}
    (source : ScalarProgram context.program entryName) {target : LCNF.Decl .impure}
    (member : target ∈ context.program.decls.toList) {ps : Scope}
    (params : paramScope? target = some ps) {args : Array (LCNF.Arg .impure)} {rows : LocalKinds}
    (layout : args.toList = rows.map (fun row => .fvar row.1))
    (reads : ScalarReads context.localKinds rows)
    (matched : List.Forall₂ (fun row abi => ScalarKindMatches abi row.2) rows (ps.map Prod.snd)) :
    compileDeclarationArguments context target args = .ok (readInstructions rows, (rows.map Prod.snd).toArray) := by
  let step (acc : List Instruction × Array AbiKind) (pair : LCNF.Param .impure × LCNF.Arg .impure) :
      Except CompileError (List Instruction × Array AbiKind) := do
    let expected ← checkedDeclarationParamKind context.program target pair.1
    let (argument, actual) ← compileDeclarationArgument context pair.1 pair.2
    unless actual.leanCompatible expected do
      throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
    return (acc.1 ++ argument, acc.2.push actual)
  have loop (ps : List (LCNF.Param .impure)) (entries : Scope) (rows : LocalKinds)
      (types : ps.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) = some entries)
      (reads : ScalarReads context.localKinds rows)
      (matched : List.Forall₂ (fun row abi => ScalarKindMatches abi row.2) rows (entries.map Prod.snd))
      (acc : List Instruction × Array AbiKind) :
      (ps.zip (rows.map (fun row => LCNF.Arg.fvar (pu := .impure) row.1))).foldlM step acc =
        .ok (acc.1 ++ readInstructions rows, acc.2 ++ (rows.map Prod.snd).toArray) := by
    induction ps generalizing entries rows acc with
    | nil =>
      cases (show some [] = some entries from types)
      cases matched
      simp [readInstructions, pure, Except.pure]
    | cons p rest ih =>
      cases pt : scalarAbi? p.type with
      | none => simp [List.mapM_cons, pt] at types
      | some lane =>
        cases tail : rest.mapM (fun p => Option.map (p.fvarId.name, ·) (scalarAbi? p.type)) with
        | none => simp [List.mapM_cons, pt, tail] at types
        | some scopeTail =>
          have eq : (p.fvarId.name, lane) :: scopeTail = entries := by
            simpa [List.mapM_cons, pt, tail] using types
          subst entries
          simp only [List.map_cons] at matched
          cases matched with
          | cons first later =>
            rename_i row rows
            have compatible := matchingCompatible first (matchingSelf lane)
            have checked := scalarCheckedParam source member pt
            have read := reads row (by simp)
            have head : step acc (p, .fvar row.1) = .ok (acc.1 ++ [.localGet row.1], acc.2.push row.2) := by
              simp [step, checked, compileDeclarationArgument, compileArg, read, checkedAbiKind?,
                canonicalAbi pt, compatible, Bind.bind, Except.bind, pure, Except.pure]
            have next := ih scopeTail rows tail (fun other mem => reads other (by simp [mem]))
              later (acc.1 ++ [.localGet row.1], acc.2.push row.2)
            have arrayCons : acc.2.push row.2 ++ (rows.map Prod.snd).toArray =
                acc.2 ++ ((row :: rows).map Prod.snd).toArray := by
              apply Array.toList_inj.mp
              simp
            simp only [List.map_cons, List.zip_cons_cons, List.foldlM_cons, head, Bind.bind, Except.bind]
            rw [next, arrayCons]
            simp [readInstructions, List.append_assoc]
  have lengths := congrArg List.length (paramScopeList params).1
  have arity : args.size = target.params.size := by
    have kinds := matched.length_eq
    have sizes := congrArg List.length layout
    simp at lengths kinds sizes
    omega
  unfold compileDeclarationArguments
  rw [arity]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ← Array.foldlM_toList, Array.toList_zip, layout]
  simpa only [List.nil_append, Array.empty_append] using loop target.params.toList ps rows params reads matched ([], #[])

inductive ScalarBoxLane : AbiKind → Prop where
  | uint8 : ScalarBoxLane .uint8
  | uint32 : ScalarBoxLane .uint32
  | uint64 : ScalarBoxLane .uint64

inductive ScalarRuntimeOp : RuntimeOp → Prop where
  | core {op : RuntimeOp} (valid : CoreRuntimeOp op) : ScalarRuntimeOp op
  | box {lane kind : AbiKind} (scalar : ScalarBoxLane lane) (object : kind.isObjectLike = true) :
      ScalarRuntimeOp (.box lane kind)
  | unbox {lane : AbiKind} (scalar : ScalarBoxLane lane) : ScalarRuntimeOp (.unbox lane)

theorem ScalarRuntimeOp.wellFormed {op : RuntimeOp} (valid : ScalarRuntimeOp op) :
    op.abiWellFormed = true := by
  cases valid with
  | core core => exact core.wellFormed
  | box scalar object => cases scalar <;> simpa [RuntimeOp.abiWellFormed, AbiKind.isScalar] using object
  | unbox scalar => cases scalar <;> rfl

private abbrev ScalarCompatible (actual expected : List AbiKind) : Prop :=
  List.Forall₂ (fun a e => a.leanCompatible e = true) actual expected

private theorem scalarCompatibleSelf (kinds : List AbiKind) : ScalarCompatible kinds kinds := by
  induction kinds with
  | nil => exact .nil
  | cons hd tl ih => exact .cons (by cases hd <;> rfl) ih

private theorem scalarReadCompatible {rows : LocalKinds} {lanes : List ScalarAbi}
    (matched : List.Forall₂ (fun row abi => ScalarKindMatches abi row.2) rows lanes) :
    ScalarCompatible (rows.map Prod.snd) (lanes.map scalarKind) := by
  induction matched with
  | nil => exact .nil
  | cons matchHead _ ih => exact .cons (matchingCompatible matchHead (matchingSelf _)) ih

/-- The selected signatures at each emitted call site. Declaration calls retain
source lookup, canonical parameter lanes and the actual effective result lane. -/
inductive ScalarCall (program : ImpureProgram) : CallTarget → List AbiKind → AbiKind → Prop where
  | runtime {op : RuntimeOp} {kind : AbiKind} (valid : ScalarRuntimeOp op)
      (result : op.signature.results = #[kind]) :
      ScalarCall program (.runtime op) op.signature.params.toList kind
  | declaration {name : Name} {target : LCNF.Decl .impure} {params : Scope} {kind : AbiKind}
      (found : program.findDecl? name = some target) (paramTypes : paramScope? target = some params)
      (result : effectiveDeclarationResultKind? target = some kind) :
      ScalarCall program (.declaration name) (params.map (scalarKind ∘ Prod.snd)) kind

inductive ScalarValueCode (program : ImpureProgram) (locals : LocalKinds)
    (available : RuntimeOp → Prop) :
    AbiKind → List Instruction → Prop where
  | const8 (value : UInt8) :
      ScalarValueCode program locals available .uint8 [.i32Const .uint8 (UInt32.ofNat value.toNat)]
  | const32 (value : UInt32) : ScalarValueCode program locals available .uint32 [.i32Const .uint32 value]
  | const64 (value : UInt64) : ScalarValueCode program locals available .uint64 [.i64Const .uint64 value]
  | call {rows : LocalKinds} {target : CallTarget} {params : List AbiKind} {kind : AbiKind}
      (reads : ScalarReads locals rows) (signature : ScalarCall program target params kind)
      (typed : ScalarCompatible (rows.map Prod.snd) params) (linked : CallAvailable available target) :
      ScalarValueCode program locals available kind (readInstructions rows ++ [.call target])

inductive ScalarDiscriminator : CaseDiscriminatorMode → AbiKind → Prop where
  | object {kind : AbiKind} (matched : ScalarKindMatches .tobject kind) : ScalarDiscriminator .objectTag kind
  | uint8 : ScalarDiscriminator .scalarUInt8 .uint8

inductive ScalarBody (program : ImpureProgram) (locals : LocalKinds) (result : AbiKind)
    (available : RuntimeOp → Prop) :
    List Instruction → Prop where
  | ret {id : FVarId} {kind : AbiKind} (read : findLocalKind? locals id = some kind)
      (compatible : kind.leanCompatible result = true) : ScalarBody program locals result available [.localGet id, .ret]
  | letBind {id : FVarId} {kind : AbiKind} {head tail : List Instruction}
      (value : ScalarValueCode program locals available kind head) (store : findLocalKind? locals id = some kind)
      (rest : ScalarBody program locals result available tail) :
      ScalarBody program locals result available (head ++ [.localSet id] ++ tail)
  | cases {mode : CaseDiscriminatorMode} {id : FVarId} {kind : AbiKind} {info : LCNF.CtorInfo}
      {yes no : List Instruction} (read : findLocalKind? locals id = some kind)
      (discriminator : ScalarDiscriminator mode kind) (tagHost : mode = .objectTag → available .getTag)
      (onTag : ScalarBody program locals result available yes) (otherwise : ScalarBody program locals result available no) :
      ScalarBody program locals result available (caseTagTest mode id info ++ [caseTagEq mode, .ifElse yes no])
  | unreachable : ScalarBody program locals result available [.unreachable]

private theorem scalarCompileLet {context : Context} {abi : ScalarAbi} {kind : AbiKind}
    (source : ScalarProgram context.program entryName) (covers : ScalarCoverage context.localKinds scope)
    (typed : scalarAbi? binder.type = some abi) (valueTyped : letAbi? context.program scope abi binder.value = some abi)
    (effective : effectiveLetValueKind context.program binder = .ok kind) :
    ∃ instr, compileLetValue context binder = .ok instr ∧
      ScalarValueCode context.program context.localKinds (fun _ => True) kind instr := by
  cases value : binder.value <;> rw [value] at valueTyped
  case lit literal =>
    have raw : letValueKind binder = .ok (scalarKind abi) := by
      rw [letValueKind, value]
      exact scalarCheckedAbi typed
    have effectiveEq : effectiveLetValueKind context.program binder = .ok (scalarKind abi) := by
      simp [effectiveLetValueKind, value, raw, Bind.bind, Except.bind, pure, Except.pure]
    have output := Except.ok.inj (effective.symm.trans effectiveEq)
    subst kind
    refine ⟨compileLiteral (scalarKind abi) literal, ?_, ?_⟩
    · cases literal <;> cases abi <;> try cases valueTyped
      all_goals rw [compileLetValue, raw, value]; rfl
    · cases literal <;> cases abi <;> try cases valueTyped
      all_goals first
        | exact .const8 _
        | exact .const32 _
        | exact .const64 _
        | exact .call (rows := []) (by simp) (.runtime (.core (.literal _)) rfl) .nil trivial
  case ctor info args _ =>
    have checks : (FirBlueprint.Contracts.CoreFragment.ObjectConstructor info args.size ∧
        info.size < UInt32.size) ∧ args.all (fun arg => argAbi? scope arg == some .tobject) = true := by
      have test : (decide (FirBlueprint.Contracts.CoreFragment.ObjectConstructor info args.size ∧
          info.size < UInt32.size) && args.all (fun arg => argAbi? scope arg == some .tobject)) = true := by
        by_contra absent
        simp only [letAbi?, absent, ite_false, reduceCtorEq] at valueTyped
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using test
    have resultEq : abi = .tobject := by simpa [letAbi?, checks.1, checks.2] using valueTyped.symm
    subst abi
    have mapped : args.toList.mapM (argAbi? scope) = some (args.toList.map (fun _ => ScalarAbi.tobject)) := by
      have all (a : LCNF.Arg .impure) (m : a ∈ args.toList) : argAbi? scope a = some .tobject :=
        beq_iff_eq.mp (Array.all_eq_true'.mp checks.2 a (Array.mem_toList_iff.mp m))
      clear checks
      generalize args.toList = xs at all ⊢
      induction xs with
      | nil => rfl
      | cons a rest ih =>
        simp [List.mapM_cons, all a (by simp), ih (fun other m => all other (by simp [m]))]
    obtain ⟨rows, layout, reads, related⟩ := scalarReadArgs covers mapped
    have sizes : rows.length = args.size := by simpa using related.length_eq
    let fields := (rows.map Prod.snd).toArray
    have fieldsSize : fields.size = args.size := by simp [fields, sizes]
    have allObjects : fields.all AbiKind.isObjectLike = true := by
      rw [← Array.all_toList, List.toList_toArray, List.all_eq_true]
      intro k mem
      obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp mem
      have allRelated {rows : LocalKinds} {lanes : List ScalarAbi}
          (typed : List.Forall₂ (fun row abi => ScalarKindMatches abi row.2) rows lanes)
          (objects : ∀ a ∈ lanes, a = .tobject) : ∀ row ∈ rows, row.2.isObjectLike = true := by
        induction typed with
        | nil => simp
        | @cons hd abi rest tail h _ ih =>
          intro row mem
          rcases List.mem_cons.mp mem with rfl | inTail
          · have eq := objects abi (by simp)
            subst abi
            exact matchingObject h
          · exact ih (fun a m => objects a (by simp [m])) row inTail
      exact allRelated related (by simp) row rowMem
    have valid : ScalarRuntimeOp (.allocCtor info fields .tobject) :=
      .core (.ctor (by simpa only [fieldsSize] using checks.1.1) allObjects)
    have kindEq : letValueKind binder = .ok .tobject := by rw [letValueKind, value, type_of_scalarAbi? typed]; rfl
    have effectiveEq : effectiveLetValueKind context.program binder = .ok .tobject := by
      simp [effectiveLetValueKind, value, kindEq, Bind.bind, Except.bind, pure, Except.pure]
    have output := Except.ok.inj (effective.symm.trans effectiveEq)
    subst kind
    exact ⟨_, FirBlueprint.Targets.CoreFragment.compileCoreCtor (type_of_scalarAbi? typed) value checks.1.1
      (scalarCompileArgs layout reads), .call reads (.runtime valid rfl) (scalarCompatibleSelf _) trivial⟩
  case oproj index id _ =>
    have object : scopeAbi? scope id = some .tobject := by
      by_contra absent
      simp [letAbi?, absent] at valueTyped
    have resultEq : abi = .tobject := by simpa [letAbi?, object] using valueTyped.symm
    subst abi
    obtain ⟨objKind, read, matched⟩ := covers id .tobject object
    have kindEq : letValueKind binder = .ok .tobject := by rw [letValueKind, value, type_of_scalarAbi? typed]; rfl
    have effectiveEq : effectiveLetValueKind context.program binder = .ok .tobject := by
      simp [effectiveLetValueKind, value, kindEq, Bind.bind, Except.bind, pure, Except.pure]
    have output := Except.ok.inj (effective.symm.trans effectiveEq)
    subst kind
    exact ⟨_, FirBlueprint.Targets.CoreFragment.compileCoreProj (type_of_scalarAbi? typed) value read,
      .call (rows := [(id, objKind)]) (by simpa using read) (.runtime (.core (.proj index)) rfl)
        (.cons (matchingCompatible matched (matchingSelf .tobject)) .nil) trivial⟩
  case box type id _ =>
    cases typeEq : scalarAbi? type with
    | none => simp [letAbi?, typeEq] at valueTyped
    | some lane =>
      have facts : lane ≠ .tobject ∧ scopeAbi? scope id = some lane := by
        have test : (lane != .tobject && scopeAbi? scope id == some lane) = true := by
          by_contra absent
          simp only [letAbi?, typeEq, Bind.bind, Option.bind, absent, ite_false, reduceCtorEq] at valueTyped
        simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using test
      have resultEq : abi = .tobject := by
        simpa [letAbi?, typeEq, Bind.bind, Option.bind, facts.1, facts.2] using valueTyped.symm
      subst abi
      obtain ⟨argKind, read, matched⟩ := covers id lane facts.2
      rw [matchingScalar matched facts.1] at read
      have declared : checkedAbiKind binder.type = .ok .tobject := by rw [type_of_scalarAbi? typed]; rfl
      have checked := scalarCheckedAbi typeEq
      have kindEq : letValueKind binder = .ok (boxResultKind type .tobject) := by
        simp [letValueKind, value, declared, Bind.bind, Except.bind, pure, Except.pure]
      have effectiveEq : effectiveLetValueKind context.program binder = .ok (boxResultKind type .tobject) := by
        simp [effectiveLetValueKind, value, kindEq, Bind.bind, Except.bind, pure, Except.pure]
      have output := Except.ok.inj (effective.symm.trans effectiveEq)
      subst kind
      have boxLane : ScalarBoxLane (scalarKind lane) := by
        cases lane <;> first | exact .uint8 | exact .uint32 | exact .uint64 | exact False.elim (facts.1 rfl)
      have objectLane : (boxResultKind type .tobject).isObjectLike = true := by
        rw [type_of_scalarAbi? typeEq]
        cases lane <;> first | rfl | exact False.elim (facts.1 rfl)
      refine ⟨_, ?_, .call (rows := [(id, scalarKind lane)]) (by simpa using read)
        (.runtime (.box boxLane objectLane) rfl) (scalarCompatibleSelf _) trivial⟩
      simp [compileLetValue, kindEq, value, getLocal, read, checked, readInstructions, Bind.bind, Except.bind, pure, Except.pure]
  case unbox id _ =>
    have facts : abi ≠ .tobject ∧ scopeAbi? scope id = some .tobject := by
      have test : (abi != .tobject && scopeAbi? scope id == some .tobject) = true := by
        by_contra absent
        simp only [letAbi?, absent, ite_false, reduceCtorEq] at valueTyped
      simpa only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] using test
    obtain ⟨argKind, read, matched⟩ := covers id .tobject facts.2
    have kindEq : letValueKind binder = .ok (scalarKind abi) := by
      rw [letValueKind, value]
      exact scalarCheckedAbi typed
    have effectiveEq : effectiveLetValueKind context.program binder = .ok (scalarKind abi) := by
      simp [effectiveLetValueKind, value, kindEq, Bind.bind, Except.bind, pure, Except.pure]
    have output := Except.ok.inj (effective.symm.trans effectiveEq)
    subst kind
    have lane : ScalarBoxLane (scalarKind abi) := by
      cases abi <;> first | exact .uint8 | exact .uint32 | exact .uint64 | exact False.elim (facts.1 rfl)
    refine ⟨_, ?_, .call (rows := [(id, argKind)]) (by simpa using read) (.runtime (.unbox lane) rfl)
      (.cons (matchingCompatible matched (matchingSelf .tobject)) .nil) trivial⟩
    simp [compileLetValue, kindEq, value, getLocal, read, readInstructions, Bind.bind, Except.bind, pure, Except.pure]
  case fap name args _ =>
    obtain ⟨target, params, found, paramTypes, resultType, argTypes, nonempty⟩ := callParts valueTyped
    obtain ⟨calleeKind, result, matched⟩ := selectedScalarResult resultType
    have kindEq : letValueKind binder = .ok (scalarKind abi) := by
      rw [letValueKind, value]
      exact scalarCheckedAbi typed
    have effectiveEq : effectiveLetValueKind context.program binder = .ok calleeKind := by
      simp [effectiveLetValueKind, value, kindEq, found, result, matchingCompatible matched (matchingSelf abi),
        Bind.bind, Except.bind, pure, Except.pure]
    have output := Except.ok.inj (effective.symm.trans effectiveEq)
    subst kind
    obtain ⟨rows, layout, reads, typedArgs⟩ := scalarReadArgs covers argTypes
    have compiled := scalarCompileNamedArgs source (FirBlueprint.Targets.CoreFragment.targetMember found)
      paramTypes layout reads typedArgs
    refine ⟨_, ?_, .call reads (.declaration found paramTypes result) ?_ trivial⟩
    · simp [compileLetValue, kindEq, value, found, nonempty, compiled, Bind.bind, Except.bind, pure, Except.pure]
    · simpa only [List.map_map] using scalarReadCompatible typedArgs
  all_goals cases valueTyped

private def scalarModeBound : CaseDiscriminatorMode → Nat
  | .objectTag => UInt64.size
  | .scalarUInt8 => UInt8.size

private theorem scalarCompileCaseTable {context : Context} {id : FVarId} {kind resultKind : AbiKind}
    {mode : CaseDiscriminatorMode} {alts : List (LCNF.Alt .impure)}
    (modeEq : caseDiscriminatorMode context id = mode)
    (read : findLocalKind? context.localKinds id = some kind) (discr : ScalarDiscriminator mode kind)
    (table : checkCaseTable (scalarModeBound mode) alts = true)
    (compiled : ∀ alt ∈ alts, ∃ body, compileCode context alt.getCode = .ok body ∧
      ScalarBody context.program context.localKinds resultKind (fun _ => True) body) :
    ∃ fallback body, compileCaseFallback context alts = .ok fallback ∧
      compileCaseChain context id alts fallback = .ok body ∧
      ScalarBody context.program context.localKinds resultKind (fun _ => True) body := by
  induction alts with
  | nil =>
    exact ⟨[.unreachable], [.unreachable], rfl,
      by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure],
      .unreachable⟩
  | cons alt rest ih =>
    obtain ⟨yes, compiledYes, yesBody⟩ := compiled alt (by simp)
    cases alt with
    | ctorAlt info arm =>
      rw [checkCaseTable, Bool.and_eq_true] at table
      obtain ⟨fallback, no, compiledFallback, compiledNo, noBody⟩ :=
        ih table.2 fun other mem => compiled other (List.mem_cons_of_mem _ mem)
      have fits : caseConstructorTagFits mode info = true := by cases mode <;> exact table.1
      refine ⟨fallback, _, ?_, ?_, .cases (info := info) read discr (fun _ => trivial) yesBody noBody⟩
      · simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt] using compiledFallback
      · unfold compileCaseChain compileCaseChainWith at compiledNo ⊢
        rw [modeEq] at compiledNo ⊢
        simp [compileCaseChainWithM, fits, LCNF.Alt.getCode] at compiledYes ⊢
        simp [compiledYes, compiledNo, Bind.bind, Except.bind, pure, Except.pure]
    | default arm =>
      have nil : rest = [] := by simpa [checkCaseTable] using table
      subst rest
      exact ⟨yes, yes,
        by simpa [compileCaseFallback, compileCaseFallbackWithM, isDefaultAlt, LCNF.Alt.getCode] using compiledYes,
        by simp [compileCaseChain, compileCaseChainWith, compileCaseChainWithM, pure, Except.pure], yesBody⟩
    | alt _ _ _ impossible => nomatch impossible

private theorem scalarCompileBody {context : Context} {resultKind : AbiKind}
    (source : ScalarProgram context.program entryName)
    (typed : ScalarCode context.program result scope code) (returnMatches : ScalarKindMatches result resultKind)
    (covers : ScalarCoverage context.localKinds scope)
    (aligned : ConcreteResidualLocalAlignment context context.program code) :
    ∃ body, compileCode context code = .ok body ∧ ScalarBody context.program context.localKinds resultKind (fun _ => True) body := by
  induction typed with
  | @ret scope id typed =>
    obtain ⟨kind, read, matched⟩ := covers id result typed
    exact ⟨_, FirBlueprint.Targets.CoreFragment.compileCoreReturn read,
      .ret read (matchingCompatible matched returnMatches)⟩
  | @letBind scope extended binder tail bound _ ih =>
    obtain ⟨abi, declaration, letValue, rfl⟩ := letScopeParts bound
    obtain ⟨_, kind, _, effective, matched⟩ := scalarLetKinds declaration letValue
    have dest := aligned.letHead effective
    have found : findLocalKind? context.localKinds binder.fvarId = some kind := by
      unfold getLocal at dest
      split at dest <;> simp_all
    obtain ⟨head, compiledHead, headCode⟩ := scalarCompileLet source covers declaration letValue effective
    obtain ⟨rest, compiledRest, restCode⟩ := ih (covers.extend found matched) (aligned.letContinuation effective)
    exact ⟨_, compileCode_let compiledHead compiledRest, .letBind headCode found restCode⟩
  | @cases scope cases table _ ih =>
    obtain ⟨_, lane, bound, typed, boundEq, table⟩ := caseParts table
    obtain ⟨kind, read, matched⟩ := covers cases.discr lane typed
    obtain ⟨mode, modeEq, discr, table⟩ : ∃ mode, caseDiscriminatorMode context cases.discr = mode ∧
        ScalarDiscriminator mode kind ∧
        checkCaseTable (scalarModeBound mode) cases.alts.toList = true := by
      cases lane with
      | uint32 | uint64 => cases boundEq
      | tobject =>
        cases boundEq
        refine ⟨.objectTag, ?_, .object matched, table⟩
        cases kind <;> simp [caseDiscriminatorMode, read] <;> cases matched
      | uint8 =>
        cases boundEq
        obtain rfl := matchingScalar matched (by decide)
        exact ⟨.scalarUInt8, by simp [caseDiscriminatorMode, read, scalarKind], .uint8, table⟩
    obtain ⟨_, body, fallback, chain, valid⟩ := scalarCompileCaseTable modeEq read discr table
      (fun alt member => ih alt member covers (aligned.caseAlternative member))
    exact ⟨body, compileCode_cases fallback chain, valid⟩

structure ScalarFunction (program : ImpureProgram) (decl : LCNF.Decl .impure) (fn : Function) : Prop where
  name : fn.name = decl.name
  params : ∃ scope, paramScope? decl = some scope ∧ fn.params = (scope.map scalarParamRow).toArray
  localsUnique : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup
  result : ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ fn.results = #[kind] ∧
    ScalarBody program (fn.params ++ fn.locals).toList kind (fun _ => True) fn.body

private theorem scalarLowerDeclaration (source : ScalarProgram program entryName)
    (member : decl ∈ program.decls.toList) :
    ∃ fn, lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn) ∧ ScalarFunction program decl fn := by
  obtain ⟨body, scope, result, bodyEq, params, type, typed⟩ := declParts (source.declarations decl member)
  obtain ⟨locals, updates, parameters, ⟨raw, collected, refined⟩, effective, unique, start, lookup⟩ :=
    scalarCompileLocals source member bodyEq params typed
  obtain ⟨resultKind, selected, matched⟩ := selectedScalarResult type
  let context : Context := {program, localKinds := scope.map scalarParamRow ++ locals}
  have aligned : ConcreteResidualLocalAlignment context program body := by
    refine .intro updates effective ?_
    intro id kind member
    simp [getLocal, context, lookup (id, kind) member]
  have covers : ScalarCoverage context.localKinds scope := fun id abi typed =>
    ⟨scalarKind abi, start id abi typed, matchingSelf abi⟩
  obtain ⟨instructions, compiled, valid⟩ := scalarCompileBody source typed matched covers aligned
  let fn : Function := {
    name := decl.name
    params := (scope.map scalarParamRow).toArray
    locals := locals.toArray
    results := #[resultKind]
    body := instructions }
  refine ⟨fn, ?_, ⟨rfl, ⟨scope, params, rfl⟩, ?_, ⟨resultKind, selected, rfl, ?_⟩⟩⟩
  · simp only [lowerDeclWithClosureCandidates, bodyEq, parameters, collected, refined, List.reverse_reverse,
      selected, Bind.bind, Except.bind, pure, Except.pure]
    have emitted : compileCode {program, localKinds := scope.map scalarParamRow ++ locals} body =
        .ok instructions := compiled
    rw [emitted]
  · simpa [fn] using unique
  · simpa [fn, context] using valid

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)
open private FirBlueprint.Targets.CoreFragment.collectReads from FirBlueprint.Targets.CoreFragmentLowering

private def ScalarRuntimeIndex (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  state.1.toList.Nodup ∧ (∀ op ∈ state.1, ScalarRuntimeOp op) ∧
    ∀ op, state.2.contains op = true ↔ op ∈ state.1

private theorem scalarRecordRuntime (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (ok : ScalarRuntimeIndex state) {op : RuntimeOp} (valid : ScalarRuntimeOp op) :
    let next := collectInstruction state (.call (.runtime op))
    ScalarRuntimeIndex next ∧ (∀ other ∈ state.1, other ∈ next.1) ∧ op ∈ next.1 := by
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
      rcases Array.mem_push.mp member with prior | rfl
      · exact ok.2.1 other prior
      · exact valid
    · intro other
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, ok.2.2, Array.mem_push]
      simp only [beq_iff_eq]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)

private theorem ScalarValueCode.weaken {locals : LocalKinds} {kind : AbiKind} {body : List Instruction}
    {before after : RuntimeOp → Prop} (typed : ScalarValueCode program locals before kind body)
    (kept : ∀ op, before op → after op) : ScalarValueCode program locals after kind body := by
  cases typed with
  | const8 v => exact .const8 v
  | const32 v => exact .const32 v
  | const64 v => exact .const64 v
  | call reads sig compatible linked =>
    refine .call reads sig compatible ?_
    cases sig
    · exact kept _ linked
    · trivial

private theorem ScalarBody.weaken {locals : LocalKinds} {kind : AbiKind} {body : List Instruction}
    {before after : RuntimeOp → Prop} (typed : ScalarBody program locals kind before body)
    (kept : ∀ op, before op → after op) : ScalarBody program locals kind after body := by
  induction typed with
  | ret read typed => exact .ret read typed
  | unreachable => exact .unreachable
  | letBind value store _ ih => exact .letBind (value.weaken kept) store ih
  | cases read discr host _ _ yes no => exact .cases read discr (fun h => kept _ (host h)) yes no

private theorem scalarCollectValue {locals : LocalKinds} {kind : AbiKind} {body : List Instruction}
    (typed : ScalarValueCode program locals (fun _ => True) kind body)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : ScalarRuntimeIndex state) :
    let next := body.foldl collectInstruction state
    ScalarRuntimeIndex next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧
      ScalarValueCode program locals (· ∈ next.1) kind body := by
  cases typed with
  | const8 v =>
    simpa only [List.foldl_cons, List.foldl_nil, collectInstruction] using
      (show ScalarRuntimeIndex state ∧ (∀ op ∈ state.1, op ∈ state.1) ∧
          ScalarValueCode program locals (· ∈ state.1) _ _ from ⟨ok, fun _ h => h, .const8 v⟩)
  | const32 v =>
    simpa only [List.foldl_cons, List.foldl_nil, collectInstruction] using
      (show ScalarRuntimeIndex state ∧ (∀ op ∈ state.1, op ∈ state.1) ∧
          ScalarValueCode program locals (· ∈ state.1) _ _ from ⟨ok, fun _ h => h, .const32 v⟩)
  | const64 v =>
    simpa only [List.foldl_cons, List.foldl_nil, collectInstruction] using
      (show ScalarRuntimeIndex state ∧ (∀ op ∈ state.1, op ∈ state.1) ∧
          ScalarValueCode program locals (· ∈ state.1) _ _ from ⟨ok, fun _ h => h, .const64 v⟩)
  | call reads sig compatible _ =>
    simp only [List.foldl_append, FirBlueprint.Targets.CoreFragment.collectReads, List.foldl_cons, List.foldl_nil]
    cases sig with
    | runtime valid result =>
      obtain ⟨good, kept, present⟩ := scalarRecordRuntime state ok valid
      exact ⟨good, kept, .call reads (.runtime valid result) compatible present⟩
    | declaration found params result =>
      simp only [collectInstruction]
      exact ⟨ok, fun _ h => h, .call reads (.declaration found params result) compatible trivial⟩

private theorem scalarCollectBody {locals : LocalKinds} {kind : AbiKind} {body : List Instruction}
    (typed : ScalarBody program locals kind (fun _ => True) body)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : ScalarRuntimeIndex state) :
    let next := body.foldl collectInstruction state
    ScalarRuntimeIndex next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧
      ScalarBody program locals kind (· ∈ next.1) body := by
  induction typed generalizing state with
  | ret read typed =>
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .ret read typed⟩
  | unreachable =>
    simp only [List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨ok, fun _ h => h, .unreachable⟩
  | @letBind id lane head tail value store _ ih =>
    obtain ⟨headOk, retains, checked⟩ := scalarCollectValue value state ok
    obtain ⟨tailOk, keeps, checkedTail⟩ := ih (head.foldl collectInstruction state) headOk
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, collectInstruction]
    exact ⟨tailOk, fun op mem => keeps op (retains op mem), .letBind (checked.weaken keeps) store checkedTail⟩
  | @cases mode id lane info yes no read discr _ _ _ ihYes ihNo =>
    let next := (caseTagTest mode id info ++ [caseTagEq mode]).foldl collectInstruction state
    have tagPrefix : ScalarRuntimeIndex next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧
        (mode = .objectTag → RuntimeOp.getTag ∈ next.1) := by
      cases mode with
      | scalarUInt8 =>
        simp only [next, caseTagTest, caseTagEq, List.cons_append, List.nil_append,
          List.foldl_cons, List.foldl_nil, collectInstruction]
        exact ⟨ok, fun _ h => h, fun h => by cases h⟩
      | objectTag =>
        simp only [next, caseTagTest, caseTagEq, List.cons_append, List.nil_append,
          List.foldl_cons, List.foldl_nil]
        rw [show collectInstruction state (.localGet id) = state by simp [collectInstruction]]
        simp only [show ∀ s, collectInstruction s (.i64Const .uint64 (UInt64.ofNat info.cidx)) = s by
          intro s; simp [collectInstruction], show ∀ s, collectInstruction s .i64Eq = s by
          intro s; simp [collectInstruction]]
        obtain ⟨good, retains, present⟩ := scalarRecordRuntime state ok (.core .tag)
        exact ⟨good, retains, fun _ => present⟩
    obtain ⟨yesOk, keepsTag, yesBody⟩ := ihYes next tagPrefix.1
    obtain ⟨noOk, keepsYes, noBody⟩ := ihNo (yes.foldl collectInstruction next) yesOk
    have result : ScalarRuntimeIndex (no.foldl collectInstruction (yes.foldl collectInstruction next)) ∧
        (∀ op ∈ state.1, op ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1) ∧
        ScalarBody program locals kind (· ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1)
          (caseTagTest mode id info ++ [caseTagEq mode, .ifElse yes no]) :=
      ⟨noOk, fun op mem => keepsYes op (keepsTag op (tagPrefix.2.1 op mem)),
        .cases read discr (fun h => keepsYes _ (keepsTag _ (tagPrefix.2.2 h))) (yesBody.weaken keepsYes) noBody⟩
    simpa only [next, List.foldl_append, List.foldl_cons, List.foldl_nil, collectInstruction] using result

private theorem scalarLowerFunctions (source : ScalarProgram program entryName) :
    ∃ functions,
      program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok functions ∧
      List.Forall₂ (ScalarFunction program) program.decls.toList functions.toList := by
  have loop (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ (fns : List Function), ds.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok fns ∧
        List.Forall₂ (ScalarFunction program) ds fns := by
    induction ds with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons d rest ih =>
      obtain ⟨fns, lowered, facts⟩ := ih (fun item mem => members item (List.mem_cons_of_mem _ mem))
      obtain ⟨fn, compiled, profile⟩ := scalarLowerDeclaration source (members d (by simp))
      exact ⟨fn :: fns, by simp [List.filterMapM_cons, compiled, lowered, Bind.bind, Except.bind, pure, Except.pure],
        .cons profile facts⟩
  obtain ⟨fns, lowered, facts⟩ := loop program.decls.toList (fun _ h => h)
  exact ⟨fns.toArray, by rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, lowered]; rfl,
    facts⟩

private theorem scalarCollectFunctions {functions : Array Function}
    (aligned : List.Forall₂ (ScalarFunction program) program.decls.toList functions.toList) :
    (collectRuntimeOps functions).toList.Nodup ∧
      (∀ op ∈ collectRuntimeOps functions, ScalarRuntimeOp op) ∧
      ∀ fn ∈ functions, ∃ kind, fn.results = #[kind] ∧
        ScalarBody program (fn.params ++ fn.locals).toList kind (· ∈ collectRuntimeOps functions) fn.body := by
  let valid (ops : Array RuntimeOp) (fn : Function) := ∃ kind, fn.results = #[kind] ∧
    ScalarBody program (fn.params ++ fn.locals).toList kind (· ∈ ops) fn.body
  have loop {ds : List (LCNF.Decl .impure)} {fns : List Function}
      (rows : List.Forall₂ (ScalarFunction program) ds fns)
      (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : ScalarRuntimeIndex state) :
      let out := fns.foldl (fun s fn => fn.body.foldl collectInstruction s) state
      ScalarRuntimeIndex out ∧ (∀ op ∈ state.1, op ∈ out.1) ∧ ∀ fn ∈ fns, valid out.1 fn := by
    induction rows generalizing state with
    | nil => exact ⟨ok, fun _ h => h, by simp⟩
    | @cons d fn ds fns info _ ih =>
      obtain ⟨kind, _, resultEq, typed⟩ := info.result
      obtain ⟨good, keeps, head⟩ := scalarCollectBody typed state ok
      obtain ⟨outGood, outKeeps, tail⟩ := ih _ good
      refine ⟨outGood, fun op mem => outKeeps op (keeps op mem), ?_⟩
      intro f member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨kind, resultEq, head.weaken outKeeps⟩
      · exact tail f inTail
  have found := loop aligned (#[], Std.HashSet.emptyWithCapacity functions.size) (by simp [ScalarRuntimeIndex])
  simp only [collectRuntimeOps, collectRuntimeOpsFrom, ← Array.foldl_toList, Array.size_empty, Nat.zero_add]
  exact ⟨found.1.1, found.1.2.1, fun fn member => found.2.2 fn (Array.mem_toList_iff.mpr member)⟩

private theorem ScalarRuntimeOp.noClosures {op : RuntimeOp} (valid : ScalarRuntimeOp op) :
    op.closureTarget? = none ∧ op.closureDescriptor? = none ∧ op.isClosure = false := by
  cases valid with
  | core core => cases core <;> exact ⟨rfl, rfl, rfl⟩
  | box | unbox => exact ⟨rfl, rfl, rfl⟩

/-- The cache-free symbolic module emitted for the mixed scalar fragment. -/
def scalarSymbolicModule (functions : Array Function) : Fir.Wasm.Module :=
  let ops := collectRuntimeOps functions
  { imports := ops.mapIdx runtimeImport
    functions
    exports := functions.map (·.name)
    initializers := #[]
    runtimeOperations := ops }

structure ScalarModule (program : ImpureProgram) (symbolic : Fir.Wasm.Module) : Prop where
  shape : symbolic = scalarSymbolicModule symbolic.functions
  functions : List.Forall₂ (ScalarFunction program) program.decls.toList symbolic.functions.toList
  operationsUnique : symbolic.runtimeOperations.toList.Nodup
  operations : ∀ op ∈ symbolic.runtimeOperations, ScalarRuntimeOp op
  bodies : ∀ fn ∈ symbolic.functions, ∃ kind, fn.results = #[kind] ∧
    ScalarBody program (fn.params ++ fn.locals).toList kind (· ∈ symbolic.runtimeOperations) fn.body

/-- The production lowerer emits a function for every source declaration and
collects exactly the runtime imports used by their mixed scalar bodies. -/
theorem wellTypedScalarLowering (source : WellTypedScalarProgram program entryName) :
    ∃ symbolic, lowerSupported program = .ok symbolic ∧ ScalarModule program symbolic := by
  obtain ⟨fns, lowered, functions⟩ := scalarLowerFunctions source.toScalarProgram
  obtain ⟨unique, operations, bodies⟩ := scalarCollectFunctions functions
  let ops := collectRuntimeOps fns
  have valid : ops.all RuntimeOp.abiWellFormed = true := Array.all_eq_true'.mpr
    fun op present => (operations op present).wellFormed
  have targets : collectClosureDispatch ops = #[] := by
    unfold collectClosureDispatch
    rw [← Array.foldl_toList]
    exact FirBlueprint.Targets.CoreFragment.foldPreserves _ _ _ fun op present => by
      simp [(operations op (Array.mem_toList_iff.mp present)).noClosures.1]
  have descriptors : collectClosureDescriptors ops = #[] := by
    unfold collectClosureDescriptors
    rw [← Array.foldl_toList]
    exact FirBlueprint.Targets.CoreFragment.foldPreserves _ _ _ fun op present => by
      simp [(operations op (Array.mem_toList_iff.mp present)).noClosures.2.1]
  let emit (decl : LCNF.Decl .impure) : Except CompileError (Option Fir.Wasm.Import) :=
    match decl.value with
    | .extern _ => match externalImport decl with
      | .ok row => .ok (some row)
      | .error error => .error (.abi error)
    | .code _ => .ok none
  have externals : program.decls.filterMapM emit = .ok #[] := by
    have loop (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
        ds.filterMapM emit = .ok [] := by
      induction ds with
      | nil => rfl
      | cons d rest ih =>
        obtain ⟨body, _, _, code, _, _, _⟩ := declParts (source.declarations d (members d (by simp)))
        have head : emit d = .ok none := by simp [emit, code]
        simpa [List.filterMapM_cons, head, Bind.bind, Except.bind, pure, Except.pure] using
          ih (fun e mem => members e (by simp [mem]))
    rw [← Array.toArray_toList (xs := program.decls), List.filterMapM_toArray, loop _ (fun _ h => h)]
    rfl
  refine ⟨scalarSymbolicModule fns, ?_, ⟨rfl, functions, unique, operations, bodies⟩⟩
  dsimp only [ops] at valid targets descriptors
  simp only [lowerSupported, validateScalarSupported source, lower, lowerWithClosureTargetFilter,
    scalarCacheEmpty source.toScalarProgram, lowered, show (none : Option (Array Name)).map
      (fun names => program.decls.filter fun d => names.contains d.name) = none from rfl, valid, targets,
    descriptors, scalarSymbolicModule, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  erw [externals]
  simp

open private validateModuleShapeWithIndex validateFunctionWithIndex validateLazyCacheInitializers
  firstDuplicateIndexed? hashSetOfArray
  from Fir.Wasm.Validate
open private noDuplicate foldRuntimeIndex from FirBlueprint.Targets.NatFragmentAcceptance
open private FirBlueprint.Targets.CoreFragment.forIn_ok FirBlueprint.Targets.CoreFragment.runtimeKeyMember
  FirBlueprint.Targets.CoreFragment.indexDeclarationLookup FirBlueprint.Targets.CoreFragment.declNameOfLookup
  FirBlueprint.Targets.CoreFragment.symbolicStep FirBlueprint.Targets.CoreFragment.symbolicReadPrefix
  FirBlueprint.Targets.CoreFragment.checkedImportPrefix
  from FirBlueprint.Targets.CoreFragmentAcceptance

variable {symbolic : Fir.Wasm.Module}

private theorem ScalarModule.names (profile : ScalarModule program symbolic) :
    symbolic.functions.toList.map Function.name = program.decls.toList.map (·.name) := by
  have same {ds : List (LCNF.Decl .impure)} {fs : List Function}
      (aligned : List.Forall₂ (ScalarFunction program) ds fs) :
      fs.map Function.name = ds.map (·.name) := by
    induction aligned with
    | nil => rfl
    | cons hd _ ih => simp [hd.name, ih]
  exact same profile.functions

private theorem ScalarModule.imports (profile : ScalarModule program symbolic) :
    symbolic.imports = symbolic.runtimeOperations.mapIdx runtimeImport := by
  rw [profile.shape]
  rfl

private theorem ScalarModule.functionNamesUnique (profile : ScalarModule program symbolic)
    (source : ScalarProgram program entryName) :
    (symbolic.functions.toList.map Function.name).Nodup := by
  rw [profile.names]
  simpa only [List.nodup_iff_pairwise_ne, List.pairwise_map, Fir.LeanIR.Program.NamesUnique] using source.namesUnique

private theorem ScalarModule.sourceFunction (profile : ScalarModule program symbolic)
    (member : decl ∈ program.decls.toList) :
    ∃ fn ∈ symbolic.functions, ScalarFunction program decl fn := by
  have loop {ds : List (LCNF.Decl .impure)} {fs : List Function}
      (aligned : List.Forall₂ (ScalarFunction program) ds fs) (member : decl ∈ ds) :
      ∃ fn ∈ fs, ScalarFunction program decl fn := by
    induction aligned with
    | nil => cases member
    | cons first _ ih =>
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨_, by simp, first⟩
      · obtain ⟨fn, mem, valid⟩ := ih inTail
        exact ⟨fn, by simp [mem], valid⟩
  obtain ⟨fn, inList, valid⟩ := loop profile.functions member
  exact ⟨fn, Array.mem_toList_iff.mp inList, valid⟩

private theorem ScalarModule.functionSource (profile : ScalarModule program symbolic)
    {fn : Function} (member : fn ∈ symbolic.functions) :
    ∃ decl ∈ program.decls.toList, ScalarFunction program decl fn := by
  have loop {ds : List (LCNF.Decl .impure)} {fs : List Function}
      (aligned : List.Forall₂ (ScalarFunction program) ds fs) (member : fn ∈ fs) :
      ∃ decl ∈ ds, ScalarFunction program decl fn := by
    induction aligned with
    | nil => cases member
    | cons first _ ih =>
      rcases List.mem_cons.mp member with rfl | inTail
      · exact ⟨_, by simp, first⟩
      · obtain ⟨decl, mem, valid⟩ := ih inTail
        exact ⟨decl, by simp [mem], valid⟩
  exact loop profile.functions (Array.mem_toList_iff.mpr member)

private theorem scalarImportName (a b : RuntimeOp) (ha : ScalarRuntimeOp a) (hb : ScalarRuntimeOp b)
    {i j : Nat} (name : (runtimeImport i a).itemName = (runtimeImport j b).itemName) : i = j := by
  cases ha <;> cases hb
  all_goals try (cases ‹CoreRuntimeOp _›)
  all_goals try (cases ‹CoreRuntimeOp _›)
  all_goals first
    | simpa [runtimeImport, RuntimeOp.stem, String.append_assoc, Nat.toString_eq_repr, Nat.repr_inj] using name
    | have firstChar := congrArg (fun s : String => s.toList.head?) name
      simp [runtimeImport, RuntimeOp.stem, String.toList_append, toString] at firstChar

private theorem scalarRuntimeChecks (ops : List RuntimeOp) (valid : ∀ op ∈ ops, ScalarRuntimeOp op)
    (index : Nat) : validateOperations ops index = .ok () := by
  induction ops generalizing index with
  | nil => rfl
  | cons op rest ih =>
    have checked := valid op (by simp)
    simp [validateOperations, checked.wellFormed, checked.noClosures.2.2, Bind.bind, Except.bind,
      ih (fun t m => valid t (by simp [m]))]

private theorem scalarModuleShape (profile : ScalarModule program symbolic)
    (source : ScalarProgram program entryName) :
    validateModuleShapeWithIndex symbolic.checkIndex symbolic = .ok () := by
  let ops := symbolic.runtimeOperations
  let funcs := symbolic.functions
  have imports := profile.imports
  have importKeys : (symbolic.imports.map (·.key)).toList = ops.toList.map ImportKey.runtime := by
    rw [imports]
    apply List.ext_getElem <;> simp [runtimeImport, ops]
  have keys : (symbolic.imports.map (·.key)).toList.Nodup := by
    rw [importKeys]
    exact profile.operationsUnique.map (fun _ _ h => ImportKey.runtime.inj h)
  have importNames : (symbolic.imports.map (fun row => (row.moduleName, row.itemName))).toList.Nodup := by
    rw [imports]
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj same
    have hi' : i < ops.size := by simpa [ops] using hi
    have hj' : j < ops.size := by simpa [ops] using hj
    exact scalarImportName ops[i] ops[j] (profile.operations _ (Array.getElem_mem hi'))
      (profile.operations _ (Array.getElem_mem hj'))
      (by simpa only [Array.toList_map, List.getElem_map, Array.getElem_toList, Array.getElem_mapIdx]
        using congrArg Prod.snd same)
  have functionsUnique : (funcs.map Function.name).toList.Nodup := by
    rw [Array.toList_map]
    exact profile.functionNamesUnique source
  have declarations : symbolic.imports.filterMap (·.declaration?) = #[] := by
    rw [imports, ← Array.toList_inj, Array.toList_filterMap]
    apply List.filterMap_eq_nil_iff.mpr
    intro row member
    obtain ⟨_, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember (Array.mem_toList_iff.mp member)
    rfl
  have exports : symbolic.exports = funcs.map Function.name := congrArg Fir.Wasm.Module.exports profile.shape
  have imported : symbolic.imports.toList = ops.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    rw [imports]
    apply List.ext_getElem <;> simp [ops, List.getElem_zipIdx]
  have checkPrefix : validateImportPrefix (ops.mapIdx runtimeImport).toList symbolic.imports.toList 0 = .ok () := by
    change validateImportPrefix (symbolic.runtimeOperations.mapIdx runtimeImport).toList symbolic.imports.toList 0 = _
    rw [← imports, imported]
    simpa only [List.append_nil] using
      FirBlueprint.Targets.CoreFragment.checkedImportPrefix ops.toList [] (Or.inl rfl) 0 0
  have opChecks := scalarRuntimeChecks ops.toList (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) 0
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
    have loop (xs : List Name) (seen : Std.HashSet Name)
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
    exact loop _ _ (Or.inl (Array.mem_toList_iff.mpr mem))
  have ordered : (symbolic.runtimeOperations == collectRuntimeOps symbolic.functions) = true := by rw [← collected]; simp
  have uniqueFn := noDuplicate _ functionsUnique
  dsimp only [ops, funcs] at uniqueFn opChecks checkPrefix
  simp only [validateModuleShapeWithIndex, dispatch, descriptors, memory, segments, globals, init,
    exports, uniqueFn, declarations, Array.empty_append, noDuplicate _ keys, noDuplicate _ importNames,
    ordered, opChecks, checkPrefix, show firstDuplicateIndexed? (#[] : Array Name) = none from rfl,
    show firstDuplicateIndexed? (#[] : Array (Array AbiKind)) = none from rfl,
    Option.isSome_none, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure]
  rw [show firstDuplicateIndexed? (funcs.map Function.name) = none from uniqueFn]
  conv_lhs =>
    pattern (forIn symbolic.runtimeOperations PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro op mem
      have checked := profile.operations op (Array.mem_toList_iff.mp mem)
      simp only [checked.noClosures.1, checked.noClosures.2.1]
  simp only []
  conv_lhs =>
    pattern (forIn (funcs.map Function.name) PUnit.unit _ : Except SymbolicError PUnit)
    tactic =>
      refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
      rw [← Array.forIn_toList]
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro name mem
      exact ite_eq_left (ownExports name (Array.mem_toList_iff.mp mem))
  rfl

private theorem ScalarModule.runtimeImport (profile : ScalarModule program symbolic)
    {op : RuntimeOp} (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, symbolic.imports[i]? = some (runtimeImport i op) := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
  exact ⟨i, by simp [profile.imports, hi]⟩

private theorem scalarRuntimeSignature (profile : ScalarModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    symbolic.checkIndex.callSignature? (.runtime op) = some op.signature := by
  obtain ⟨i, found⟩ := profile.runtimeImport member
  have indexed := foldRuntimeIndex symbolic.imports.toList
    (Std.HashSet.emptyWithCapacity symbolic.runtimeOperations.size) op
    (Or.inr ⟨_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), rfl⟩)
  simp only [CheckIndex.callSignature?, Module.checkIndex, ← Array.foldl_toList]
  exact ite_eq_left indexed

private theorem scalarNamedSignature (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    {name : Name} {target : LCNF.Decl .impure} {params : Scope} {kind : AbiKind}
    (found : program.findDecl? name = some target) (paramTypes : paramScope? target = some params)
    (result : effectiveDeclarationResultKind? target = some kind) :
    ∃ sig, symbolic.callSignature? (.declaration name) = some sig ∧
      sig.params.toList = params.map (scalarKind ∘ Prod.snd) ∧ sig.results = #[kind] := by
  obtain ⟨fn, member, valid⟩ := profile.sourceFunction (FirBlueprint.Targets.CoreFragment.targetMember found)
  have named := valid.name.trans (FirBlueprint.Targets.CoreFragment.declNameOfLookup found)
  have absent : symbolic.imports.find? (·.declaration? == some name) = none := by
    apply Array.find?_eq_none.mpr
    intro imp member
    rw [profile.imports] at member
    obtain ⟨_, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember member
    simp [runtimeImport, Import.declaration?]
  have index : symbolic.functions.find? (·.name == name) = some fn := by
    have present : (symbolic.functions.find? (·.name == name)).isSome = true :=
      Array.find?_isSome.mpr ⟨fn, member, by simp [named]⟩
    cases equation : symbolic.functions.find? (·.name == name) with
    | none => simp [equation] at present
    | some selected =>
      have nameEq := beq_iff_eq.mp (Array.find?_some (p := fun (f : Function) => f.name == name) equation)
      obtain ⟨i, hi, fnEq⟩ := Array.mem_iff_getElem.mp member
      obtain ⟨j, hj, selectedEq⟩ := Array.mem_iff_getElem.mp (Array.mem_of_find?_eq_some equation)
      have iBound : i < (symbolic.functions.toList.map Function.name).length := by simpa using hi
      have jBound : j < (symbolic.functions.toList.map Function.name).length := by simpa using hj
      have sameName : (symbolic.functions.toList.map Function.name)[i] =
          (symbolic.functions.toList.map Function.name)[j] := by
        simpa [fnEq, selectedEq, named, nameEq]
      have same := List.nodup_iff_eq_of_getElem_eq.mp (profile.functionNamesUnique source) i j (by simpa) (by simpa) sameName
      subst j
      rw [← selectedEq, fnEq]
  obtain ⟨ps, psEq, fnParams⟩ := valid.params
  obtain rfl := Option.some.inj (psEq.symm.trans paramTypes)
  obtain ⟨selected, rEq, fnResults, _⟩ := valid.result
  obtain rfl := Option.some.inj (rEq.symm.trans result)
  refine ⟨fn.signature, ?_, ?_, fnResults⟩
  · simp [Fir.Wasm.Module.callSignature?, absent, index]
  · simp [Function.signature, fnParams, scalarParamRow, List.map_map, Function.comp_def]

private theorem scalarCallSignature (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    {target : CallTarget} {params : List AbiKind} {kind : AbiKind}
    (typed : ScalarCall program target params kind) (linked : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ sig, symbolic.checkIndex.callSignature? target = some sig ∧ sig.params.toList = params ∧ sig.results = #[kind] := by
  cases typed with
  | runtime _ result => exact ⟨_, scalarRuntimeSignature profile linked, rfl, result⟩
  | declaration found ps res =>
    rw [FirBlueprint.Targets.CoreFragment.indexDeclarationLookup]
    exact scalarNamedSignature source profile found ps res

open FirBlueprint.Targets (symbolicValidatorLocalGet symbolicValidatorLocalSet symbolicValidatorCall
  symbolicValidatorReturn)

private theorem scalarStackMatches {actual expected : List AbiKind} (typed : ScalarCompatible actual expected) :
    stackMatches actual expected = true := by
  have pairs : (actual.zip expected).all (fun (a, e) => a.leanCompatible e) = true := by
    induction typed with
    | nil => rfl
    | cons hd _ ih => simp [hd, ih]
  simp [stackMatches, typed.length_eq, pairs]

private theorem scalarPop (name : Name) {actual expected : List AbiKind}
    (typed : ScalarCompatible actual expected) : popKinds name actual expected = .ok [] := by
  simp [popKinds, typed.length_eq, scalarStackMatches typed, pure, Except.pure]

private theorem scalarValueChecked (source : ScalarProgram program entryName)
    (profile : ScalarModule program symbolic) {locals : LocalKinds} {head rest : List Instruction}
    {kind : AbiKind} (valid : ScalarValueCode program locals (· ∈ symbolic.runtimeOperations) kind head)
    (ctx : CheckContext)
    (localKind : ∀ id abi, findLocalKind? locals id = some abi → ctx.localKind? id = some abi)
    (calls : ∀ target, CallAvailable (· ∈ symbolic.runtimeOperations) target →
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target) :
    checkInstructions ctx (some []) (head ++ rest) = checkInstructions ctx (some [kind]) rest := by
  cases valid with
  | const8 v => exact FirBlueprint.Targets.CoreFragment.symbolicStep (show checkInstruction ctx (some []) (.i32Const .uint8 _) =
        .ok { fallthrough := some [.uint8] } by rw [checkInstruction]; rfl) _
  | const32 v => exact FirBlueprint.Targets.CoreFragment.symbolicStep (show checkInstruction ctx (some []) (.i32Const .uint32 _) =
        .ok { fallthrough := some [.uint32] } by rw [checkInstruction]; rfl) _
  | const64 v => exact FirBlueprint.Targets.CoreFragment.symbolicStep (show checkInstruction ctx (some []) (.i64Const .uint64 _) =
        .ok { fallthrough := some [.uint64] } by rw [checkInstruction]; rfl) _
  | @call rows target params kind reads call compat linked =>
    obtain ⟨sig, found, types, result⟩ := scalarCallSignature source profile call linked
    have called : checkInstruction ctx (some (rows.map Prod.snd)) (.call target) =
        .ok { fallthrough := some [kind] } := by
      rw [symbolicValidatorCall, calls target linked, found]
      simp only [Option.mapM_some, types, scalarPop _ compat, result, List.nil_append, Bind.bind, Except.bind,
        pure, Except.pure]
      rfl
    rw [List.append_assoc, FirBlueprint.Targets.CoreFragment.symbolicReadPrefix ctx rows (fun row mem => localKind _ _ (reads row mem))]
    simp only [List.nil_append, List.cons_append, FirBlueprint.Targets.CoreFragment.symbolicStep called]

private theorem scalarBodyChecked (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    {locals : LocalKinds} {body : List Instruction} {kind : AbiKind}
    (valid : ScalarBody program locals kind (· ∈ symbolic.runtimeOperations) body)
    (ctx : CheckContext)
    (localKind : ∀ id abi, findLocalKind? locals id = some abi → ctx.localKind? id = some abi)
    (calls : ∀ target, CallAvailable (· ∈ symbolic.runtimeOperations) target →
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target) (results : ctx.function.results = #[kind]) :
    checkInstructions ctx (some []) body = .ok { fallthrough := none } := by
  induction valid with
  | ret read typed =>
    simp [checkInstructions_cons, checkInstructions_nil, symbolicValidatorLocalGet,
      symbolicValidatorReturn, localKind _ _ read, results, stackMatches, typed,
      Bind.bind, Except.bind, pure, Except.pure]
  | unreachable => simp [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      Bind.bind, Except.bind, pure, Except.pure]
  | @letBind id lane head tail value store _ ih =>
    have stored : checkInstruction ctx (some [lane]) (.localSet id) =
        .ok { fallthrough := some [] } := by
      rw [symbolicValidatorLocalSet, localKind _ _ store]
      simp only [Option.mapM_some, scalarPop _ (scalarCompatibleSelf [lane]), Bind.bind, Except.bind,
        pure, Except.pure]
      rfl
    rw [List.append_assoc, scalarValueChecked source profile value ctx localKind calls]
    simp only [List.cons_append, List.nil_append, FirBlueprint.Targets.CoreFragment.symbolicStep stored, ih]
  | @cases mode id lane info yes no read discr host _ _ ihYes ihNo =>
    have readOne : checkInstruction ctx (some []) (.localGet id) = .ok { fallthrough := some [lane] } := by
      rw [symbolicValidatorLocalGet, localKind _ _ read]
      rfl
    have branch : checkInstruction ctx (some [.uint32]) (.ifElse yes no) =
        .ok { fallthrough := none } := by
      rw [checkInstruction]
      have popCondition : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
      simp only [Option.mapM_some, popCondition, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure,
        ihYes, ihNo, mergeFallthrough]
      rfl
    cases discr with
    | object matched =>
      have tagSig : ctx.callSignature? (.runtime .getTag) = some (RuntimeOp.getTag.signature) :=
        (calls (.runtime .getTag) (host rfl)).trans (scalarRuntimeSignature profile (host rfl))
      have readTag : checkInstruction ctx (some [lane]) (.call (.runtime .getTag)) =
          .ok { fallthrough := some [.uint64] } := by
        rw [symbolicValidatorCall, tagSig]
        have pop : popKinds ctx.function.name [lane] [.tobject] = .ok [] :=
          scalarPop _ (.cons (matchingCompatible matched (matchingSelf .tobject)) .nil)
        simp only [Option.mapM_some, RuntimeOp.signature, pop, Bind.bind, Except.bind, pure, Except.pure]
        rfl
      have comparison : checkInstruction ctx (some [.uint64, .uint64]) .i64Eq =
          .ok { fallthrough := some [.uint32] } := by rw [checkInstruction]; rfl
      have constant : checkInstruction ctx (some [.uint64]) (.i64Const .uint64 (UInt64.ofNat info.cidx)) =
          .ok { fallthrough := some [.uint64, .uint64] } := by rw [checkInstruction]; rfl
      simp only [caseTagTest, caseTagEq, List.cons_append, List.nil_append, FirBlueprint.Targets.CoreFragment.symbolicStep readOne,
        FirBlueprint.Targets.CoreFragment.symbolicStep readTag, FirBlueprint.Targets.CoreFragment.symbolicStep constant, FirBlueprint.Targets.CoreFragment.symbolicStep comparison, FirBlueprint.Targets.CoreFragment.symbolicStep branch, checkInstructions_nil]
    | uint8 =>
      have comparison : checkInstruction ctx (some [.uint8, .uint8]) .i32Eq =
          .ok { fallthrough := some [.uint32] } := by rw [checkInstruction]; rfl
      have constant : checkInstruction ctx (some [.uint8]) (.i32Const .uint8 (UInt32.ofNat info.cidx)) =
          .ok { fallthrough := some [.uint8, .uint8] } := by rw [checkInstruction]; rfl
      simp only [caseTagTest, caseTagEq, List.cons_append, List.nil_append, FirBlueprint.Targets.CoreFragment.symbolicStep readOne,
        FirBlueprint.Targets.CoreFragment.symbolicStep constant, FirBlueprint.Targets.CoreFragment.symbolicStep comparison, FirBlueprint.Targets.CoreFragment.symbolicStep branch, checkInstructions_nil]

private theorem scalarBodyNoLabels {locals : LocalKinds} {body : List Instruction} {kind : AbiKind}
    {available : RuntimeOp → Prop} (valid : ScalarBody program locals kind available body) :
    collectLabels body = [] := by
  induction valid with
  | ret => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | unreachable => simp [collectLabels_eq_flatMap, collectLabelsInstruction]
  | letBind val _ _ ih =>
    simp only [collectLabels_eq_flatMap] at ih ⊢
    have readLabels (rows : LocalKinds) : (readInstructions rows).flatMap collectLabelsInstruction = [] := by
      induction rows with
      | nil => rfl
      | cons row rest h => simp [readInstructions, collectLabelsInstruction, readInstructions] at h ⊢; exact h
    cases val <;> simp [List.flatMap_append, collectLabelsInstruction, readLabels, ih]
  | cases _ discr _ _ _ hy hn =>
    rw [collectLabels_eq_flatMap]
    cases discr <;> simp [caseTagTest, caseTagEq, collectLabelsInstruction, hy, hn]

private theorem scalarIndexedLocal (rows : LocalKinds) (unique : (rows.map (·.fst.name)).Nodup)
    {id : FVarId} {kind : AbiKind} (found : findLocalKind? rows id = some kind)
    (seed : Std.HashMap Name AbiKind) :
    (rows.foldl (fun (index : Std.HashMap Name AbiKind) row => index.insert row.1.name row.2) seed)[id.name]? = some kind := by
  have lookup (rows : LocalKinds) (distinct : (rows.map (·.fst.name)).Nodup) (idx : Std.HashMap Name AbiKind) :
      (rows.foldl (fun (index : Std.HashMap Name AbiKind) row => index.insert row.1.name row.2) idx)[id.name]? =
        (findLocalKind? rows id).or idx[id.name]? := by
    induction rows generalizing idx with
    | nil => rfl
    | cons hd tl ih =>
      have unique := List.nodup_cons.mp distinct
      simp only [List.foldl_cons, ih unique.2, findLocalKind?]
      by_cases named : hd.1.name = id.name
      · have absent : findLocalKind? tl id = none := by
          have missing : ∀ row ∈ tl, row.1.name ≠ id.name := fun r mem eq =>
            unique.1 (List.mem_map.mpr ⟨r, mem, eq.trans named.symm⟩)
          clear ih distinct unique
          induction tl with
          | nil => rfl
          | cons r rs tail =>
            simp [findLocalKind?, missing r (by simp), tail
              (fun row mem => missing row (List.mem_cons_of_mem _ mem))]
        simp [absent, named]
      · simp [named, Std.HashMap.getElem?_insert]
  simp [lookup rows unique seed, found]

private theorem scalarValidatedFunction (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    validateFunctionWithIndex symbolic.checkIndex symbolic fn = .ok () := by
  obtain ⟨_, _, info⟩ := profile.functionSource member
  obtain ⟨kind, result, body⟩ := profile.bodies fn member
  let rows := fn.params ++ fn.locals
  let idx := rows.toList.foldl (fun map (id, kind) => map.insert id.name kind)
    (Std.HashMap.emptyWithCapacity rows.size)
  let ctx : CheckContext := {
    module := symbolic, function := fn, locals := rows.toList, localIndex? := some idx, index? := some symbolic.checkIndex }
  have indexed : ∀ id k, findLocalKind? rows.toList id = some k → ctx.localKind? id = some k := by
    intro id k read
    exact scalarIndexedLocal _ info.localsUnique read _
  have checked := scalarBodyChecked source profile body ctx indexed (fun _ _ => rfl) result
  have unique : (rows.map (·.fst)).toList.Nodup := by
    exact (by simpa only [Array.toList_map, List.map_map, Function.comp_def] using info.localsUnique :
      ((rows.map (·.fst)).toList.map FVarId.name).Nodup).of_map _
  have labels := scalarBodyNoLabels body
  dsimp only [ctx, rows, idx] at checked unique
  simp only [validateFunctionWithIndex, noDuplicate _ unique, labels,
    show firstDuplicateIndexed? (([] : List FVarId).toArray) = none from rfl,
    ← Array.foldl_toList, pure, Except.pure, Bind.bind, Except.bind]
  erw [checked]
  rfl

/-- The symbolic stack checker accepts every function and import emitted for
an admitted mixed-ABI scalar program. -/
theorem wellTypedScalarValidated (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic) :
    validateModule symbolic = .ok () := by
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have lazy : validateLazyCacheInitializers symbolic = .ok () := by
    simp [validateLazyCacheInitializers, Fir.Wasm.Module.lazyCacheInitializersValid, init, listAllUnique,
      pure, Except.pure]
  simp only [validateModule, scalarModuleShape profile source, lazy, Bind.bind, Except.bind]
  exact FirBlueprint.Targets.CoreFragment.arrayForM_ok _ _ (scalarValidatedFunction source profile)

open FirTalos.Concrete (Host ResolvedHosts hostFn? resolveHosts)
open private FirTalos.Concrete.resolveImports from FirTalos.ConcreteResolver

private theorem scalarRuntimeHost {op : RuntimeOp} (valid : ScalarRuntimeOp op) :
    ∃ hostFn : Wasm.HostFn Host,
      hostFn? op = some hostFn ∧ hostFn.params = op.signature.params.toList.map FirTalos.abiKind ∧
        hostFn.results = op.signature.results.toList.map FirTalos.abiKind := by
  cases valid with
  | core valid => cases valid <;> exact ⟨_, rfl, rfl, rfl⟩
  | box lane _ => cases lane <;> exact ⟨_, rfl, rfl, rfl⟩
  | unbox lane => cases lane <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem physicalLanesBEq (lanes : List AbiKind) :
    (lanes.map FirTalos.abiKind == lanes.map FirTalos.abiKind) = true := by
  induction lanes with
  | nil => rfl
  | cons k ks ih =>
    change ((FirTalos.abiKind k == FirTalos.abiKind k) &&
      (ks.map FirTalos.abiKind == ks.map FirTalos.abiKind)) = true
    rw [ih]
    cases k <;> rfl

private theorem scalarResolveImports (ops : List RuntimeOp) (typed : ∀ op ∈ ops, ScalarRuntimeOp op)
    (start index : Nat) :
    ∃ hosts, FirTalos.Concrete.resolveImports index ((ops.zipIdx start).map (fun (op, i) => runtimeImport i op)) =
      .ok hosts := by
  induction ops generalizing index start with
  | nil => exact ⟨[], rfl⟩
  | cons op rest ih =>
    obtain ⟨hosts, resolved⟩ := ih (fun op mem => typed op (List.mem_cons_of_mem _ mem)) (start + 1) (index + 1)
    have checked := typed op (by simp)
    obtain ⟨host, fn, params, results⟩ := scalarRuntimeHost checked
    refine ⟨{ key := .runtime op, function := host } :: hosts, ?_⟩
    simp only [List.zipIdx_cons, List.map_cons, FirTalos.Concrete.resolveImports, runtimeImport,
      checked.wellFormed, fn, params, results, beq_self_eq_true, bne, physicalLanesBEq,
      Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    erw [resolved]

/-- The concrete runtime resolver accepts all emitted mixed scalar imports
in production order. -/
theorem wellTypedScalarResolved (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic) :
    ∃ hosts, resolveHosts symbolic = .ok hosts := by
  have ordered : symbolic.imports.toList =
      symbolic.runtimeOperations.toList.zipIdx.map (fun (op, i) => runtimeImport i op) := by
    rw [profile.imports]
    apply List.ext_getElem <;> simp [List.getElem_zipIdx]
  obtain ⟨hosts, resolved⟩ := scalarResolveImports symbolic.runtimeOperations.toList
    (fun op mem => profile.operations op (Array.mem_toList_iff.mp mem)) 0 0
  refine ⟨{ hosts }, ?_⟩
  simp only [resolveHosts, wellTypedScalarValidated source profile, ordered, resolved,
    Bind.bind, Except.bind, pure, Except.pure]

open FirTalos (AdaptedModule LabelContext)
open FirTalos.Correctness (instruction_localGet instruction_localSet instruction_call instruction_ifElse
  instructions_append_of_success)
open private FirBlueprint.Targets.CoreFragment.physicalSignature FirBlueprint.Targets.CoreFragment.physicalSignatureAt
  FirBlueprint.Targets.CoreFragment.numericNamedSlot FirBlueprint.Targets.CoreFragment.explicitTerminal
  FirBlueprint.Targets.CoreFragment.terminalMarker FirBlueprint.Targets.CoreFragment.physicalModule
  FirBlueprint.Targets.CoreFragment.numericTape FirBlueprint.Targets.CoreFragment.emptyResultTypes
  from FirBlueprint.Targets.CoreFragmentAcceptance

private theorem scalarPhysicalKind {a b : AbiKind} (compatible : a.leanCompatible b = true) :
    FirTalos.abiKind a = FirTalos.abiKind b := by
  cases a <;> cases b <;> first | rfl | cases compatible

private theorem scalarPhysicalLanes {as bs : List AbiKind} (compatible : ScalarCompatible as bs) :
    as.map FirTalos.abiKind = bs.map FirTalos.abiKind := by
  induction compatible with
  | nil => rfl
  | cons hd _ ih => simp only [List.map_cons, scalarPhysicalKind hd, ih]

private theorem scalarNumericRuntime (profile : ScalarModule program symbolic) {op : RuntimeOp}
    (member : op ∈ symbolic.runtimeOperations) :
    ∃ i, FirTalos.callIndex? symbolic (.runtime op) = some i ∧
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic i =
        some (FirBlueprint.Targets.CoreFragment.physicalSignature op.signature) := by
  obtain ⟨i, imp⟩ := profile.runtimeImport member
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
      exact beq_iff_eq.mp (show pred row = true from tested)
    have good : row.signature = op.signature := by
      have rowMem := Array.mem_of_getElem? eq
      rw [profile.imports] at rowMem
      obtain ⟨j, _, rfl⟩ := FirBlueprint.Targets.CoreFragment.runtimeKeyMember rowMem
      simp [runtimeImport, Import.operation?] at selects
      simp [runtimeImport, selects]
    exact ⟨slot, by simpa [FirTalos.callIndex?, FirTalos.findImportTarget?, pred, slot] using found,
      by simp [FirBlueprint.Targets.CoreFragment.physicalSignatureAt, eq, good]⟩

private theorem scalarNumericCall (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    {target : CallTarget} {params : List AbiKind} {kind : AbiKind}
    (signature : ScalarCall program target params kind) (linked : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
    ∃ i, FirTalos.callIndex? symbolic target = some i ∧
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic i =
        some {params := params.map FirTalos.abiKind, results := [FirTalos.abiKind kind]} := by
  cases signature with
  | runtime _ result =>
    obtain ⟨i, call, sig⟩ := scalarNumericRuntime profile linked
    exact ⟨i, call, by simpa [FirBlueprint.Targets.CoreFragment.physicalSignature, result] using sig⟩
  | declaration found ps res =>
    obtain ⟨sig, named, inputs, output⟩ := scalarNamedSignature source profile found ps res
    obtain ⟨i, call, sigEq⟩ := FirBlueprint.Targets.CoreFragment.numericNamedSlot named
    exact ⟨i, call, by simpa [FirBlueprint.Targets.CoreFragment.physicalSignature, inputs, output] using sigEq⟩

private theorem scalarNumericSlot {ls : LocalKinds} {id : FVarId} {kind : AbiKind}
    (found : findLocalKind? ls id = some kind) :
    ∃ i, FirTalos.findFVar? ls id = some i ∧ (ls.map Prod.snd)[i]? = some kind := by
  induction ls with
  | nil => cases found
  | cons hd tl ih =>
    obtain ⟨candidate, lane⟩ := hd
    by_cases same : candidate.name = id.name
    · have eq : lane = kind := by simpa [findLocalKind?, same] using found
      exact ⟨0, by simp [FirTalos.findFVar?, same], by simp [eq]⟩
    · have next : findLocalKind? tl id = some kind := by simpa [findLocalKind?, same] using found
      obtain ⟨i, idx, bound⟩ := ih next
      exact ⟨i + 1, by simp [FirTalos.findFVar?, same, idx], by simpa using bound⟩

private inductive ScalarPhysicalStep (sigs : Nat → Option Wasm.FuncType) (locals : List AbiKind) :
    List Wasm.ValueType → List Wasm.ValueType → Wasm.Instruction → Prop where
  | get {i : Nat} {kind : AbiKind} {stack : List Wasm.ValueType} (atSlot : locals[i]? = some kind) :
      ScalarPhysicalStep sigs locals stack (FirTalos.abiKind kind :: stack) (.localGet i)
  | set {i : Nat} {kind : AbiKind} {stack : List Wasm.ValueType} (atSlot : locals[i]? = some kind) :
      ScalarPhysicalStep sigs locals (FirTalos.abiKind kind :: stack) stack (.localSet i)
  | const32 (v : UInt32) (stack : List Wasm.ValueType) :
      ScalarPhysicalStep sigs locals stack (.i32 :: stack) (.const v)
  | const64 (v : UInt64) (stack : List Wasm.ValueType) :
      ScalarPhysicalStep sigs locals stack (.i64 :: stack) (.constI64 v)
  | eq32 : ScalarPhysicalStep sigs locals [.i32, .i32] [.i32] .eq
  | eq64 : ScalarPhysicalStep sigs locals [.i64, .i64] [.i32] .eqI64
  | call {i : Nat} {params : List AbiKind} {kind : AbiKind}
      (signature : sigs i = some {params := params.map FirTalos.abiKind, results := [FirTalos.abiKind kind]}) :
      ScalarPhysicalStep sigs locals (params.map FirTalos.abiKind).reverse [FirTalos.abiKind kind] (.call i)

private inductive ScalarPhysicalPrefix (sigs : Nat → Option Wasm.FuncType) (locals : List AbiKind) :
    List Wasm.ValueType → List Wasm.ValueType → Wasm.Program → Prop where
  | nil {types : List Wasm.ValueType} : ScalarPhysicalPrefix sigs locals types types []
  | cons {start mid stop : List Wasm.ValueType} {inst : Wasm.Instruction} {rest : Wasm.Program}
      (one : ScalarPhysicalStep sigs locals start mid inst) (tail : ScalarPhysicalPrefix sigs locals mid stop rest) :
      ScalarPhysicalPrefix sigs locals start stop (inst :: rest)

private theorem ScalarPhysicalPrefix.append {sigs : Nat → Option Wasm.FuncType} {locals : List AbiKind}
    {start mid stop : List Wasm.ValueType} {head tail : Wasm.Program}
    (first : ScalarPhysicalPrefix sigs locals start mid head) (last : ScalarPhysicalPrefix sigs locals mid stop tail) :
    ScalarPhysicalPrefix sigs locals start stop (head ++ tail) := by
  induction first with
  | nil => exact last
  | cons inst _ ih => exact .cons inst (ih last)

private inductive ScalarPhysicalBody (sigs : Nat → Option Wasm.FuncType) (locals : List AbiKind)
    (result : AbiKind) : Wasm.Program → Bool → Prop where
  | ret {p : Wasm.Program} (gets : ScalarPhysicalPrefix sigs locals [] [FirTalos.abiKind result] p) :
      ScalarPhysicalBody sigs locals result (p ++ [.ret]) true
  | letBind {p rest : Wasm.Program} {ends : Bool} (one : ScalarPhysicalPrefix sigs locals [] [] p)
      (tail : ScalarPhysicalBody sigs locals result rest ends) :
      ScalarPhysicalBody sigs locals result (p ++ rest) ends
  | branch {p yes no : Wasm.Program} {endYes endNo : Bool} (test : ScalarPhysicalPrefix sigs locals [] [.i32] p)
      (onTag : ScalarPhysicalBody sigs locals result yes endYes)
      (otherwise : ScalarPhysicalBody sigs locals result no endNo) :
      ScalarPhysicalBody sigs locals result (p ++ [.iff 0 0 yes no]) false
  | unreachable : ScalarPhysicalBody sigs locals result [.unreachable] true

private abbrev functionRows (fn : Function) : LocalKinds := (fn.params ++ fn.locals).toList

private theorem scalarAdaptReads {fn : Function} (rows : LocalKinds)
    (read : ScalarReads (functionRows fn) rows) (labels : LabelContext) (stack : List Wasm.ValueType) :
    ∃ out, FirTalos.instructions symbolic fn labels (readInstructions rows) = .ok out ∧
      ScalarPhysicalPrefix (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) ((functionRows fn).map Prod.snd)
        stack ((rows.map (FirTalos.abiKind ∘ Prod.snd)).reverse ++ stack) out := by
  induction rows generalizing stack with
  | nil => exact ⟨[], by simp [readInstructions, FirTalos.instructions, pure, Except.pure], .nil⟩
  | cons row rest ih =>
    obtain ⟨idx, slot, kind⟩ := scalarNumericSlot (read row (by simp))
    obtain ⟨tail, code, typed⟩ := ih (fun r mem => read r (by simp [mem])) (FirTalos.abiKind row.2 :: stack)
    have encoded := instruction_localGet (sourceModule := symbolic) (source := fn) (labels := labels)
      (by simpa only [functionRows, Array.toList_append] using slot)
    refine ⟨.localGet idx :: tail, ?_, ?_⟩
    · change FirTalos.instructions symbolic fn labels (.localGet row.1 :: readInstructions rest) = _
      simp only [FirTalos.instructions, encoded, code, Bind.bind, Except.bind, pure, Except.pure]
    · simpa only [List.map_cons, Function.comp_apply, List.reverse_cons, List.append_assoc, List.singleton_append] using
        (ScalarPhysicalPrefix.cons (.get kind) typed)

private theorem scalarAdaptValue (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    {fn : Function} {kind : AbiKind} {body : List Instruction}
    (valid : ScalarValueCode program (functionRows fn) (· ∈ symbolic.runtimeOperations) kind body)
    (labels : LabelContext) :
    ∃ out, FirTalos.instructions symbolic fn labels body = .ok out ∧
      ScalarPhysicalPrefix (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) ((functionRows fn).map Prod.snd)
        [] [FirTalos.abiKind kind] out := by
  cases valid with
  | const8 v => exact ⟨[.const (UInt32.ofNat v.toNat)],
      by simp [FirTalos.instructions, FirTalos.instruction, pure, Except.pure, Bind.bind, Except.bind],
      .cons (.const32 _ []) .nil⟩
  | const32 v => exact ⟨[.const v],
      by simp [FirTalos.instructions, FirTalos.instruction, pure, Except.pure, Bind.bind, Except.bind],
      .cons (.const32 _ []) .nil⟩
  | const64 v => exact ⟨[.constI64 v],
      by simp [FirTalos.instructions, FirTalos.instruction, pure, Except.pure, Bind.bind, Except.bind],
      .cons (.const64 _ []) .nil⟩
  | @call rows target params kind reads sig compat linked =>
    obtain ⟨args, compiledArgs, typedArgs⟩ := scalarAdaptReads rows reads labels (symbolic := symbolic) []
    obtain ⟨callee, index, physical⟩ := scalarNumericCall source profile sig linked
    have encoded := instruction_call (source := fn) (labels := labels) index
    have code : FirTalos.instructions symbolic fn labels [.call target] = .ok [.call callee] := by
      simp [FirTalos.instructions, encoded, Bind.bind, Except.bind, pure, Except.pure]
    refine ⟨_, instructions_append_of_success compiledArgs code, ?_⟩
    have argsEq : (rows.map (FirTalos.abiKind ∘ Prod.snd)).reverse ++ [] = (params.map FirTalos.abiKind).reverse := by
      simpa only [List.append_nil, List.map_map] using congrArg List.reverse (scalarPhysicalLanes compat)
    rw [argsEq] at typedArgs
    exact typedArgs.append (.cons (.call physical) .nil)

private theorem scalarAdaptBody (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    {fn : Function} {body : List Instruction} {kind : AbiKind}
    (valid : ScalarBody program (functionRows fn) kind (· ∈ symbolic.runtimeOperations) body)
    (labels : LabelContext) :
    ∃ out, FirTalos.instructions symbolic fn labels body = .ok out ∧
      ScalarPhysicalBody (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) ((functionRows fn).map Prod.snd)
        kind out (FirBlueprint.Targets.CoreFragment.explicitTerminal body) := by
  induction valid generalizing labels with
  | @ret id lane read compat =>
    obtain ⟨idx, slot, atLocal⟩ := scalarNumericSlot read
    have encoded := instruction_localGet (sourceModule := symbolic) (source := fn) (labels := labels)
      (by simpa only [functionRows, Array.toList_append] using slot)
    refine ⟨[.localGet idx, .ret], ?_, .ret (p := [.localGet idx]) ?_⟩
    · simp [FirTalos.instructions, FirTalos.instruction, encoded, Bind.bind, Except.bind, pure, Except.pure]
    · rw [← scalarPhysicalKind compat]
      exact .cons (.get atLocal) .nil
  | unreachable => exact ⟨_, by simp [FirTalos.instructions, FirTalos.instruction,
      Bind.bind, Except.bind, pure, Except.pure], .unreachable⟩
  | @letBind id lane head tail val store validTail ih =>
    obtain ⟨value, compiled, validValue⟩ := scalarAdaptValue source profile val labels
    obtain ⟨idx, slot, atLocal⟩ := scalarNumericSlot store
    obtain ⟨rest, encodedRest, validRest⟩ := ih labels
    have encoded := instruction_localSet (sourceModule := symbolic) (source := fn) (labels := labels)
      (by simpa only [functionRows, Array.toList_append] using slot)
    have after : FirTalos.instructions symbolic fn labels ([.localSet id] ++ tail) =
        .ok ([.localSet idx] ++ rest) := by
      simp [FirTalos.instructions, encoded, encodedRest, Bind.bind, Except.bind, pure, Except.pure]
    have same : FirBlueprint.Targets.CoreFragment.explicitTerminal (head ++ [.localSet id] ++ tail) =
        FirBlueprint.Targets.CoreFragment.explicitTerminal tail := by
      have nonempty : tail ≠ [] := by cases validTail <;> simp [caseTagTest]
      cases last : tail.getLast? with
      | none => exact False.elim (nonempty (List.getLast?_eq_none_iff.mp last))
      | some inst =>
        have endOfTail : (Instruction.localSet id :: tail).getLast? = some inst := by
          rw [show Instruction.localSet id :: tail = [Instruction.localSet id] ++ tail from rfl, List.getLast?_append, last]
          rfl
        simp [FirBlueprint.Targets.CoreFragment.explicitTerminal, List.getLast?_append, List.append_assoc, last, endOfTail]
    refine ⟨value ++ [.localSet idx] ++ rest, ?_, ?_⟩
    · rw [List.append_assoc, List.append_assoc]
      exact instructions_append_of_success compiled after
    · rw [same]
      exact .letBind (validValue.append (.cons (.set atLocal) .nil)) validRest
  | @cases mode id lane info yes no read discr host _ _ ihYes ihNo =>
    obtain ⟨idx, slot, atLocal⟩ := scalarNumericSlot read
    obtain ⟨y, thenAdapt, thenBody⟩ := ihYes (none :: labels)
    obtain ⟨n, elseAdapt, elseBody⟩ := ihNo (none :: labels)
    have get := instruction_localGet (sourceModule := symbolic) (source := fn) (labels := labels)
      (by simpa only [functionRows, Array.toList_append] using slot)
    have arms := instruction_ifElse thenAdapt elseAdapt
    cases discr with
    | object matched =>
      obtain ⟨callee, index, sig⟩ := scalarNumericRuntime profile (host rfl)
      have encodedCall := instruction_call (source := fn) (labels := labels) index
      have laneEq := scalarPhysicalKind (matchingCompatible matched (matchingSelf .tobject))
      have callSig : FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic callee =
          some {params := [FirTalos.abiKind lane], results := [FirTalos.abiKind .uint64]} := by
        simpa [laneEq, FirBlueprint.Targets.CoreFragment.physicalSignature, RuntimeOp.signature, scalarKind] using sig
      refine ⟨[.localGet idx, .call callee, .constI64 (UInt64.ofNat info.cidx), .eqI64, .iff 0 0 y n], ?_, ?_⟩
      · simp [caseTagTest, caseTagEq, FirTalos.instructions, get, encodedCall, arms, FirTalos.instruction,
          Bind.bind, Except.bind, pure, Except.pure]
      · exact .branch (p := [_, _, _, _]) (.cons (.get atLocal) (.cons (.call (params := [lane]) callSig)
          (.cons (.const64 _ _) (.cons .eq64 .nil)))) thenBody elseBody
    | uint8 =>
      refine ⟨[.localGet idx, .const (UInt32.ofNat info.cidx), .eq, .iff 0 0 y n], ?_, ?_⟩
      · simp [caseTagTest, caseTagEq, FirTalos.instructions, get, arms, FirTalos.instruction,
          Bind.bind, Except.bind, pure, Except.pure]
      · exact .branch (p := [_, _, _]) (.cons (.get atLocal) (.cons (.const32 _ _) (.cons .eq32 .nil))) thenBody elseBody

private def scalarCheckState (stack : List Wasm.ValueType) (initialized transfers : List Nat) : Wasm.CheckState :=
  {stack := stack.map some, initialized, transfers}

private theorem scalarWasmPop (m : Wasm.Module) (kind : AbiKind) (state : Wasm.CheckState) :
    ({state with stack := some (FirTalos.abiKind kind) :: state.stack} : Wasm.CheckState).popExpected m
      (FirTalos.abiKind kind) = .ok state := by
  cases state
  cases kind <;> rfl

private theorem scalarWasmApplySig (m : Wasm.Module) (params : List AbiKind) (kind : AbiKind)
    (state : Wasm.CheckState) :
    ({state with stack := (params.map FirTalos.abiKind).map some} : Wasm.CheckState).applySig m
      (params.map FirTalos.abiKind, [FirTalos.abiKind kind]) =
        .ok {state with stack := [some (FirTalos.abiKind kind)]} := by
  let pop (expected : Wasm.ValueType) (s : Wasm.CheckState) : Except String (ForInStep Wasm.CheckState) := do
    pure (.yield (← s.popExpected m expected))
  have dropped (ps : List AbiKind) :
      (forIn (ps.map FirTalos.abiKind) {state with stack := (ps.map FirTalos.abiKind).map some} pop) =
        .ok {state with stack := []} := by
    induction ps with
    | nil => rfl
    | cons hd tl ih =>
      have first : pop (FirTalos.abiKind hd) {state with
          stack := some (FirTalos.abiKind hd) :: (tl.map FirTalos.abiKind).map some} =
          .ok (.yield {state with stack := (tl.map FirTalos.abiKind).map some}) := by
        dsimp only [pop]
        rw [show ({state with stack := some (FirTalos.abiKind hd) :: (tl.map FirTalos.abiKind).map some} : Wasm.CheckState).popExpected m
          (FirTalos.abiKind hd) = .ok {state with stack := (tl.map FirTalos.abiKind).map some} from
            scalarWasmPop m hd {state with stack := (tl.map FirTalos.abiKind).map some}]
        rfl
      simp only [List.map_cons, List.forIn_cons, first, Bind.bind, Except.bind]
      exact ih
  unfold Wasm.CheckState.applySig
  change (do
    let out ← forIn (params.map FirTalos.abiKind) {state with stack := (params.map FirTalos.abiKind).map some} pop
    pure {out with stack := [some (FirTalos.abiKind kind)] ++ out.stack}) = _
  rw [dropped]
  rfl

private theorem ScalarPhysicalStep.checked {m : Wasm.Module} {locals : List AbiKind}
    {start stop : List Wasm.ValueType} {inst : Wasm.Instruction}
    (step : ScalarPhysicalStep m.funcSig? locals start stop inst)
    (results : List Wasm.ValueType) (labels : List Wasm.LabelType) (initialized transfers : List Nat) :
    ∃ updated, ∀ rest, Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) results labels (inst :: rest)
      (scalarCheckState start initialized transfers) =
      Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) results labels rest
        (scalarCheckState stop updated transfers) := by
  cases step with
  | @get i kind stack hit =>
    have atType : (locals.map FirTalos.abiKind)[i]? = some (FirTalos.abiKind kind) := by simp [hit]
    have how : (FirTalos.abiKind kind).isDefaultable = true := by cases kind <;> rfl
    refine ⟨initialized, fun rest => ?_⟩
    rw [Wasm.Program.checkTypes.eq_def]
    simp [scalarCheckState, atType, how, Wasm.CheckState.applySig, pure, Except.pure,
      Bind.bind, Except.bind, Functor.map, Except.map]
  | @set i kind _ hit =>
    have atType : (locals.map FirTalos.abiKind)[i]? = some (FirTalos.abiKind kind) := by simp [hit]
    refine ⟨(scalarCheckState stop initialized transfers |>.initialize i).initialized, fun rest => ?_⟩
    rw [Wasm.Program.checkTypes.eq_def]
    have popped := scalarWasmPop m kind (scalarCheckState stop initialized transfers)
    simp only [scalarCheckState, List.map_cons] at popped ⊢
    simp [atType, Wasm.CheckState.applySig, popped, Bind.bind, Except.bind, pure, Except.pure, scalarCheckState]
    by_cases h : i ∈ initialized <;> simp [Wasm.CheckState.initialize, h]
  | const32 | const64 | eq32 | eq64 =>
    refine ⟨initialized, fun rest => ?_⟩
    rw [Wasm.Program.checkTypes.eq_def]
    rfl
  | @call i params kind signature =>
    refine ⟨initialized, fun rest => ?_⟩
    rw [Wasm.Program.checkTypes.eq_def]
    have applied := scalarWasmApplySig m params.reverse kind (scalarCheckState [] initialized transfers)
    simp only [scalarCheckState, List.map_reverse, List.map_nil] at applied
    rw [← List.map_reverse] at applied
    simp only [Wasm.Instruction.straightSig, signature, Option.map_some, scalarCheckState,
      applied, Functor.map, Except.map, Bind.bind, Except.bind, List.map_cons, List.map_nil]

private theorem ScalarPhysicalPrefix.checked {m : Wasm.Module} {locals : List AbiKind}
    {start stop : List Wasm.ValueType} {body : Wasm.Program}
    (code : ScalarPhysicalPrefix m.funcSig? locals start stop body)
    (results : List Wasm.ValueType) (labels : List Wasm.LabelType) (initialized transfers : List Nat) :
    ∃ updated, ∀ rest, Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) results labels (body ++ rest)
      (scalarCheckState start initialized transfers) =
      Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) results labels rest
        (scalarCheckState stop updated transfers) := by
  induction code generalizing initialized with
  | nil => exact ⟨initialized, fun _ => rfl⟩
  | cons step _ ih =>
    obtain ⟨mid, stepEq⟩ := step.checked results labels initialized transfers
    obtain ⟨updated, later⟩ := ih mid
    exact ⟨updated, fun rest => (stepEq _).trans (later rest)⟩

private theorem ScalarPhysicalBody.checked {m : Wasm.Module} {locals : List AbiKind}
    {kind : AbiKind} {body : Wasm.Program} {ends : Bool}
    (code : ScalarPhysicalBody m.funcSig? locals kind body ends)
    (labels : List Wasm.LabelType) (initialized transfers : List Nat) :
    ∃ final : Wasm.CheckState, final.stack = [] ∧ final.unreachable = ends ∧ ∀ rest,
      Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind] labels (body ++ rest)
        (scalarCheckState [] initialized transfers) =
      Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind] labels rest final := by
  induction code generalizing labels initialized transfers with
  | ret gets =>
    obtain ⟨updated, typed⟩ := gets.checked [FirTalos.abiKind kind] labels initialized transfers
    refine ⟨{stack := [], initialized := updated, transfers := 0 :: transfers, unreachable := true}, rfl, rfl, ?_⟩
    intro rest
    rw [List.append_assoc, typed, List.cons_append, List.nil_append, Wasm.Program.checkTypes]
    have pop := scalarWasmPop m kind (scalarCheckState [] updated transfers)
    simp only [scalarCheckState, List.map_nil] at pop
    simp [Wasm.CheckState.applySig, scalarCheckState, pop, Bind.bind, Except.bind, pure, Except.pure]
  | letBind before _ ih =>
    obtain ⟨updated, typed⟩ := before.checked [FirTalos.abiKind kind] labels initialized transfers
    obtain ⟨final, empty, ending, later⟩ := ih labels updated transfers
    exact ⟨final, empty, ending, fun rest => by rw [List.append_assoc, typed, later]⟩
  | @branch prefixCode yes no _ _ before _ _ ihYes ihNo =>
    obtain ⟨updated, tested⟩ := before.checked [FirTalos.abiKind kind] labels initialized transfers
    obtain ⟨y, yEmpty, _, yChecked⟩ := ihYes ((0, some []) :: labels) updated []
    obtain ⟨n, nEmpty, _, nChecked⟩ := ihNo ((0, some []) :: labels) updated []
    have yBody : Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind]
        ((0, some []) :: labels) yes (scalarCheckState [] updated []) = .ok (some y) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using yChecked []
    have nBody : Wasm.Program.checkTypes m (locals.map FirTalos.abiKind) [FirTalos.abiKind kind]
        ((0, some []) :: labels) no (scalarCheckState [] updated []) = .ok (some n) := by
      simpa [Wasm.Program.checkTypes, pure, Except.pure] using nChecked []
    refine ⟨{ stack := [], initialized := updated, transfers := Wasm.lowerTransfers y.transfers ++
      Wasm.lowerTransfers n.transfers ++ transfers }, rfl, rfl, ?_⟩
    intro rest
    rw [List.append_assoc, tested, List.cons_append, List.nil_append, Wasm.Program.checkTypes]
    simp only [scalarCheckState, List.map_nil] at yBody nBody
    simp [scalarCheckState, Wasm.CheckState.applySig, Wasm.CheckState.popExpected, Wasm.checkedCompat,
      Wasm.Module.vtCompat, Wasm.declaredTypes?, yBody, nBody,
      FirBlueprint.Targets.CoreFragment.emptyResultTypes _ _ yEmpty,
      FirBlueprint.Targets.CoreFragment.emptyResultTypes _ _ nEmpty, Bind.bind, Except.bind, pure, Except.pure]
  | unreachable =>
    refine ⟨{ stack := [], initialized, transfers, unreachable := true }, rfl, rfl, ?_⟩
    intro rest
    rw [List.cons_append, List.nil_append, Wasm.Program.checkTypes]
    rfl

private inductive ScalarPhysicalRef (m : Wasm.Module) (locals : Nat) : Wasm.Instruction → Prop where
  | get {i : Nat} (ok : i < locals) : ScalarPhysicalRef m locals (.localGet i)
  | set {i : Nat} (ok : i < locals) : ScalarPhysicalRef m locals (.localSet i)
  | call {i : Nat} {sig : Wasm.FuncType} (ok : m.funcSig? i = some sig) : ScalarPhysicalRef m locals (.call i)
  | const32 (n : UInt32) : ScalarPhysicalRef m locals (.const n)
  | const64 (n : UInt64) : ScalarPhysicalRef m locals (.constI64 n)
  | eq32 : ScalarPhysicalRef m locals .eq
  | eq64 : ScalarPhysicalRef m locals .eqI64
  | iff (yes no : Wasm.Program) : ScalarPhysicalRef m locals (.iff 0 0 yes no)
  | ret : ScalarPhysicalRef m locals .ret
  | unreachable : ScalarPhysicalRef m locals .unreachable

private theorem scalarTapeAppend (head tail : Wasm.Program) : (head ++ tail).allInstrs = head.allInstrs ++ tail.allInstrs := by
  rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_append,
    ← FirBlueprint.Targets.CoreFragment.numericTape (body := head),
    ← FirBlueprint.Targets.CoreFragment.numericTape (body := tail)]

private theorem ScalarPhysicalPrefix.references {m : Wasm.Module} {locals : List AbiKind} {body : Wasm.Program}
    {before after : List Wasm.ValueType} (code : ScalarPhysicalPrefix m.funcSig? locals before after body) :
    ∀ i ∈ body.allInstrs, ScalarPhysicalRef m locals.length i := by
  induction code with
  | nil =>
    intro i member
    rw [FirBlueprint.Targets.CoreFragment.numericTape] at member
    cases member
  | @cons _ _ _ inst rest step _ ih =>
    have expanded : Wasm.Program.allInstrs (inst :: rest) = inst :: rest.allInstrs := by
      rw [FirBlueprint.Targets.CoreFragment.numericTape, List.flatMap_cons,
        ← FirBlueprint.Targets.CoreFragment.numericTape (body := rest)]
      cases step <;> rfl
    intro i member
    rw [expanded] at member
    rcases List.mem_cons.mp member with rfl | inTail
    · cases step with
      | get found => exact .get (List.getElem?_eq_some_iff.mp found).choose
      | set found => exact .set (List.getElem?_eq_some_iff.mp found).choose
      | call selected => exact .call selected
      | const32 v _ => exact .const32 v
      | const64 v _ => exact .const64 v
      | eq32 => exact .eq32
      | eq64 => exact .eq64
    · exact ih i inTail

private theorem ScalarPhysicalBody.references {m : Wasm.Module} {locals : List AbiKind} {body : Wasm.Program}
    {result : AbiKind} {ends : Bool} (code : ScalarPhysicalBody m.funcSig? locals result body ends) :
    ∀ i ∈ body.allInstrs, ScalarPhysicalRef m locals.length i := by
  induction code with
  | ret reads =>
    intro i member
    rw [scalarTapeAppend] at member
    rcases List.mem_append.mp member with inside | last
    · exact reads.references i inside
    · rw [FirBlueprint.Targets.CoreFragment.numericTape] at last
      have eq : i = .ret := by simpa using last
      exact eq.symm ▸ .ret
  | letBind val _ ih =>
    intro i member
    rw [scalarTapeAppend] at member
    exact (List.mem_append.mp member).elim (val.references i) (ih i)
  | branch test _ _ y n =>
    intro i member
    rw [scalarTapeAppend] at member
    rcases List.mem_append.mp member with first | second
    · exact test.references i first
    · rw [FirBlueprint.Targets.CoreFragment.numericTape] at second
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.mem_cons,
        List.mem_append] at second
      rcases second with rfl | yes | no
      · exact .iff _ _
      · exact y i yes
      · exact n i no
  | unreachable =>
    intro i member
    rw [FirBlueprint.Targets.CoreFragment.numericTape] at member
    have eq : i = .unreachable := by simpa using member
    exact eq.symm ▸ .unreachable

private theorem ScalarPhysicalPrefix.depth {sigs : Nat → Option Wasm.FuncType} {locals : List AbiKind}
    {body rest : Wasm.Program} {before after : List Wasm.ValueType}
    (code : ScalarPhysicalPrefix sigs locals before after body) (depth : Nat)
    (tail : rest.checkBranchDepth depth = .ok ()) : Wasm.Program.checkBranchDepth depth (body ++ rest) = .ok () := by
  induction code with
  | nil => exact tail
  | cons step _ ih =>
    rw [Wasm.Program.checkBranchDepth.eq_def] at ih
    rw [List.cons_append, Wasm.Program.checkBranchDepth.eq_def]
    cases step <;> simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using ih

private theorem ScalarPhysicalBody.depth {sigs : Nat → Option Wasm.FuncType} {locals : List AbiKind}
    {body : Wasm.Program} {result : AbiKind} {ends : Bool} (code : ScalarPhysicalBody sigs locals result body ends)
    (depth : Nat) (rest : Wasm.Program) (checked : rest.checkBranchDepth depth = .ok ()) :
    Wasm.Program.checkBranchDepth depth (body ++ rest) = .ok () := by
  induction code generalizing depth rest with
  | ret prefixCode =>
    rw [List.append_assoc]
    apply prefixCode.depth
    rw [Wasm.Program.checkBranchDepth.eq_def] at checked
    rw [List.cons_append, List.nil_append, Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using checked
  | letBind first _ ih =>
    rw [List.append_assoc]
    exact first.depth depth (ih depth rest checked)
  | @branch prefixCode yes no _ _ test _ _ y n =>
    have yDepth : yes.checkBranchDepth (depth + 1) = .ok () := by
      simpa only [List.append_nil] using y (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    have nDepth : no.checkBranchDepth (depth + 1) = .ok () := by
      simpa only [List.append_nil] using n (depth + 1) [] (by rw [Wasm.Program.checkBranchDepth.eq_def]; rfl)
    rw [List.append_assoc]
    apply test.depth
    rw [Wasm.Program.checkBranchDepth.eq_def] at checked
    rw [List.cons_append, List.nil_append, Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.forIn'_cons, yDepth, nDepth, Bind.bind, Except.bind, pure, Except.pure] using checked
  | unreachable =>
    rw [Wasm.Program.checkBranchDepth.eq_def] at checked
    rw [List.cons_append, List.nil_append, Wasm.Program.checkBranchDepth.eq_def]
    simpa only [List.forIn'_cons, Bind.bind, Except.bind, pure, Except.pure] using checked

private structure AdaptedScalarFunction (symbolic : Fir.Wasm.Module) (fn : Function) (target : Wasm.Function) : Prop where
  signature : {params := target.params, results := target.results : Wasm.FuncType} =
    FirBlueprint.Targets.CoreFragment.physicalSignature fn.signature
  locals : target.params ++ target.locals = ((functionRows fn).map Prod.snd).map FirTalos.abiKind
  code : ∃ kind body ends, target.results = [FirTalos.abiKind kind] ∧
    ScalarPhysicalBody (FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) ((functionRows fn).map Prod.snd)
      kind body ends ∧ target.body = body ++ FirBlueprint.Targets.CoreFragment.terminalMarker ends

private theorem scalarAdaptedFunction (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    (fn : Function) (member : fn ∈ symbolic.functions) :
    ∃ target, FirTalos.function symbolic fn = .ok target ∧ AdaptedScalarFunction symbolic fn target := by
  obtain ⟨kind, result, typed⟩ := profile.bodies fn member
  obtain ⟨body, adapted, valid⟩ := scalarAdaptBody source profile typed []
  let ctx : CheckContext := {module := symbolic, function := fn, locals := functionRows fn}
  have callLookup (target : CallTarget) (available : CallAvailable (· ∈ symbolic.runtimeOperations) target) :
      ctx.callSignature? target = symbolic.checkIndex.callSignature? target := by
    cases target with
    | declaration name => exact (FirBlueprint.Targets.CoreFragment.indexDeclarationLookup symbolic name).symm
    | runtime op =>
      obtain ⟨index, imported⟩ := profile.runtimeImport available
      rw [scalarRuntimeSignature profile available]
      have hit : symbolic.imports.any (·.key == .runtime op) = true := Array.any_eq_true'.mpr
        ⟨_, Array.mem_of_getElem? imported, by simp [runtimeImport]⟩
      change symbolic.callSignature? (.runtime op) = _
      simp only [Fir.Wasm.Module.callSignature?, hit, ↓reduceIte]
  have checked := scalarBodyChecked source profile typed ctx (fun _ _ h => h) callLookup result
  let ends := FirBlueprint.Targets.CoreFragment.explicitTerminal fn.body
  have terminal : FirTalos.functionTerminal symbolic fn = FirBlueprint.Targets.CoreFragment.terminalMarker ends := by
    unfold FirTalos.functionTerminal
    dsimp only
    dsimp only [ctx, functionRows] at checked
    rw [checked]
    unfold ends FirBlueprint.Targets.CoreFragment.terminalMarker FirBlueprint.Targets.CoreFragment.explicitTerminal
    cases fn.body.getLast? with
    | none => rfl
    | some i => cases i <;> rfl
  let target : Wasm.Function := {
    params := fn.params.toList.map fun row => FirTalos.abiKind row.2
    locals := fn.locals.toList.map fun row => FirTalos.abiKind row.2
    results := fn.results.toList.map FirTalos.abiKind
    body := body ++ FirBlueprint.Targets.CoreFragment.terminalMarker ends }
  exact ⟨target, by simp [FirTalos.function, adapted, terminal, target, Bind.bind, Except.bind, pure, Except.pure],
    by simp [target, FirBlueprint.Targets.CoreFragment.physicalSignature, Function.signature, List.map_map, Function.comp_def],
    by simp [target, functionRows, List.map_map, Function.comp_def], kind, body, ends,
    by simp [target, result], valid, rfl⟩

private theorem scalarAdaptedFunctions (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic) :
    ∃ fns, symbolic.functions.toList.mapM (FirTalos.function symbolic) = .ok fns ∧
      List.Forall₂ (AdaptedScalarFunction symbolic) symbolic.functions.toList fns := by
  have go (fns : List Function) (mem : ∀ fn ∈ fns, fn ∈ symbolic.functions) :
      ∃ target, fns.mapM (FirTalos.function symbolic) = .ok target ∧
        List.Forall₂ (AdaptedScalarFunction symbolic) fns target := by
    induction fns with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons hd tl ih =>
      obtain ⟨f, adapted, verified⟩ := scalarAdaptedFunction source profile hd (mem hd (by simp))
      obtain ⟨fs, rest, others⟩ := ih fun f member => mem f (List.mem_cons_of_mem _ member)
      exact ⟨f :: fs, by simp [adapted, rest, Bind.bind, Except.bind, pure, Except.pure], .cons verified others⟩
  exact go _ fun fn h => Array.mem_toList_iff.mp h

private theorem scalarAdaptedSignatures {fns : List Wasm.Function}
    (aligned : List.Forall₂ (AdaptedScalarFunction symbolic) symbolic.functions.toList fns) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).funcSig? =
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic := by
  have sigs : fns.map (fun f => {params := f.params, results := f.results : Wasm.FuncType}) =
      symbolic.functions.toList.map (FirBlueprint.Targets.CoreFragment.physicalSignature ∘ Function.signature) := by
    generalize symbolic.functions.toList = fs at aligned ⊢
    induction aligned with
    | nil => rfl
    | cons row _ ih => simp only [List.map_cons, row.signature, Function.comp_apply, ih]
  funext i
  unfold Wasm.Module.funcSig? FirBlueprint.Targets.CoreFragment.physicalSignatureAt
  simp only [FirBlueprint.Targets.CoreFragment.physicalModule, List.getElem?_map, List.length_map,
    Array.length_toList, Array.getElem?_toList]
  cases imported : symbolic.imports[i]? with
  | some row => rfl
  | none =>
    have eq := congrArg (fun rows : List Wasm.FuncType => rows[i - symbolic.imports.size]?) sigs
    simp only [List.getElem?_map, Array.getElem?_toList] at eq
    cases bound : fns[i - symbolic.imports.size]? <;> simpa only [imported, Option.map, bound] using eq

private theorem scalarPhysicalInterface (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    {fns : List Wasm.Function}
    (sig : (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).funcSig? =
      FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).checkInterface = .ok () := by
  let target := FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns
  have exports : symbolic.exports = symbolic.functions.map Function.name := congrArg Fir.Wasm.Module.exports profile.shape
  have names : (target.exports.map (·.name)) = symbolic.exports.toList.map Name.toString := by
    simp only [target, FirBlueprint.Targets.CoreFragment.physicalModule, List.map_filterMap]
    rw [← List.filterMap_eq_map']
    apply List.filterMap_congr rfl
    intro name mem
    rw [exports, Array.toList_map] at mem
    obtain ⟨fn, present, named⟩ := List.mem_map.mp mem
    have idx := Array.findIdx?_eq_some_of_exists (p := fun (f : Function) => f.name == name)
      ⟨fn, Array.mem_toList_iff.mp present, by simp [named]⟩
    simp [idx]
  have unique : (target.exports.map (·.name)).Nodup := by
    rw [names, exports, Array.toList_map, profile.names]
    simpa [List.map_map, Function.comp_def] using source.exportsUnique
  have exported : ∀ exp ∈ target.exports, ∃ s, target.funcSig? exp.funcIdx = some s := by
    intro exp mem
    obtain ⟨name, _, exported⟩ := List.mem_filterMap.mp mem
    cases eq : symbolic.functions.findIdx? (·.name == name) with
    | none => simp [eq] at exported
    | some i =>
      simp only [eq, Option.map_some, Option.some.injEq] at exported
      have bound := (Array.findIdx?_eq_some_iff_getElem.mp eq).choose
      have noImp : symbolic.imports[symbolic.imports.size + i]? = none := Array.getElem?_eq_none (by omega)
      rw [← exported, sig, FirBlueprint.Targets.CoreFragment.physicalSignatureAt, noImp, Nat.add_sub_cancel_left,
        Array.getElem?_eq_getElem bound]
      exact ⟨_, rfl⟩
  change target.checkInterface = _
  have checks : (forIn target.exports PUnit.unit fun exp _ => do
      if (target.funcSig? exp.funcIdx).isNone then throw "unknown function"
      pure (.yield PUnit.unit) : Except String PUnit) = .ok PUnit.unit := by
    apply FirBlueprint.Targets.CoreFragment.forIn_ok
    intro exp mem
    obtain ⟨s, found⟩ := exported exp mem
    simp [found, pure, Except.pure]
  simp only [Wasm.Module.checkInterface, show target.globalExports = [] from rfl,
    show target.tableExports = [] from rfl, show target.memoryExports = [] from rfl,
    List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
  simp only [Bind.bind, Except.bind, pure, Except.pure] at checks
  erw [checks]
  simp [unique, show target.startFunc = none from rfl, Wasm.Module.checkStart]

private theorem scalarFunctionTypecheck {fn : Function} {f : Wasm.Function} {m : Wasm.Module}
    (signatureEq : m.funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic)
    (info : AdaptedScalarFunction symbolic fn f) : m.checkFuncStraight f = .ok () := by
  obtain ⟨kind, body, ends, results, typed, terminal⟩ := info.code
  have valid : ScalarPhysicalBody m.funcSig? ((functionRows fn).map Prod.snd) kind body ends := signatureEq ▸ typed
  obtain ⟨last, empty, unreach, checked⟩ := valid.checked [(1, some [FirTalos.abiKind kind])] (List.range f.params.length) []
  have evaluation : ∃ final,
      Wasm.Program.checkTypes m (f.params ++ f.locals) f.results [(1, some [FirTalos.abiKind kind])] f.body
        {stack := [], initialized := List.range f.params.length} = .ok (some final) ∧
      final.stack = [] ∧ final.unreachable = true := by
    rw [info.locals, results, terminal]
    change ∃ final, Wasm.Program.checkTypes m _ _ _ _ (scalarCheckState [] (List.range f.params.length) []) =
      .ok (some final) ∧ final.stack = [] ∧ final.unreachable = true
    rw [checked]
    cases ends with
    | true => exact ⟨last, by simp [FirBlueprint.Targets.CoreFragment.terminalMarker, Wasm.Program.checkTypes,
        pure, Except.pure], empty, unreach⟩
    | false => exact ⟨{last with stack := [], unreachable := true}, by simp [FirBlueprint.Targets.CoreFragment.terminalMarker,
        Wasm.Program.checkTypes, Bind.bind, Except.bind, pure, Except.pure], rfl, rfl⟩
  obtain ⟨final, checked, empty, noFallthrough⟩ := evaluation
  unfold Wasm.Module.checkFuncStraight
  rw [results]
  simp only [List.length_singleton, results] at checked ⊢
  rw [checked]
  simp [Wasm.CheckState.requireArity, noFallthrough, empty, Wasm.checkedCompat,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem scalarPhysicalValidated (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic)
    {fns : List Wasm.Function} (aligned : List.Forall₂ (AdaptedScalarFunction symbolic) symbolic.functions.toList fns) :
    (FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns).validate = .ok () := by
  have memberInfo (f : Wasm.Function) (member : f ∈ fns) : ∃ fn, AdaptedScalarFunction symbolic fn f := by
    generalize symbolic.functions.toList = fs at aligned
    induction aligned with
    | nil => simp at member
    | @cons hd f' tl ts info _ ih =>
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨hd, info⟩
      · exact ih member
  let target := FirBlueprint.Targets.CoreFragment.physicalModule symbolic fns
  have signatureEq : target.funcSig? = FirBlueprint.Targets.CoreFragment.physicalSignatureAt symbolic := scalarAdaptedSignatures aligned
  have interface : target.checkInterface = .ok () := scalarPhysicalInterface source profile signatureEq
  have refs (f : Wasm.Function) (member : f ∈ fns) :
      ∀ i ∈ f.body.allInstrs, ScalarPhysicalRef target (f.params.length + f.locals.length) i := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨kind, body, ends, results, valid, eq⟩ := info.code
    have known : ScalarPhysicalBody target.funcSig? _ _ _ _ := signatureEq ▸ valid
    have count : f.params.length + f.locals.length = ((functionRows fn).map Prod.snd).length := by
      simpa only [List.length_append, List.length_map] using congrArg List.length info.locals
    rw [count, eq, scalarTapeAppend]
    intro i mem
    rcases List.mem_append.mp mem with earlier | marker
    · exact known.references i earlier
    · cases ends with
      | true =>
        rw [FirBlueprint.Targets.CoreFragment.terminalMarker, if_pos rfl,
          FirBlueprint.Targets.CoreFragment.numericTape] at marker
        simp at marker
      | false =>
        rw [FirBlueprint.Targets.CoreFragment.terminalMarker, if_neg (by decide),
          FirBlueprint.Targets.CoreFragment.numericTape] at marker
        have same : i = .unreachable := by simpa using marker
        subst i
        exact .unreachable
  have control (f : Wasm.Function) (member : f ∈ fns) : f.body.checkBranchDepth 0 = .ok () := by
    obtain ⟨fn, info⟩ := memberInfo f member
    obtain ⟨kind, body, ends, _, valid, eq⟩ := info.code
    rw [eq]
    apply valid.depth
    cases ends <;> rw [FirBlueprint.Targets.CoreFragment.terminalMarker, Wasm.Program.checkBranchDepth.eq_def] <;> rfl
  have typecheck (f : Wasm.Function) (member : f ∈ fns) : target.checkFuncStraight f = .ok () := by
    obtain ⟨_, info⟩ := memberInfo f member
    exact scalarFunctionTypecheck signatureEq info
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
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro f member
      conv_lhs =>
        pattern (forIn f.body.allInstrs PUnit.unit _ : Except String PUnit)
        tactic =>
          refine Eq.trans (b := Except.ok PUnit.unit) ?_ rfl
          apply FirBlueprint.Targets.CoreFragment.forIn_ok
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
      apply FirBlueprint.Targets.CoreFragment.forIn_ok
      intro f member
      simp [control f member, typecheck f member]

/-- The Talos adapter translates all scalar lanes and validates the resulting
physical Wasm module. -/
theorem wellTypedScalarAdapted (source : ScalarProgram program entryName) (profile : ScalarModule program symbolic) :
    ∃ target, FirTalos.adapt symbolic = .ok target := by
  obtain ⟨functions, adapted, aligned⟩ := scalarAdaptedFunctions source profile
  have targetValid := scalarPhysicalValidated source profile aligned
  have memory : symbolic.memory = none := congrArg Fir.Wasm.Module.memory profile.shape
  have init : symbolic.initializers = #[] := congrArg Fir.Wasm.Module.initializers profile.shape
  have globals : symbolic.globals = #[] := congrArg Fir.Wasm.Module.globals profile.shape
  have noGlobals : FirTalos.globalDecls symbolic = [] := by
    simp [FirTalos.globalDecls, Fir.Wasm.Module.cacheGlobalKinds, init, globals]
  let target : AdaptedModule := {
    wasmModule := FirBlueprint.Targets.CoreFragment.physicalModule symbolic functions
    sourceMap := {functionOrigins := symbolic.imports.map (FirTalos.FunctionOrigin.import ·.key) ++
      symbolic.functions.map (FirTalos.FunctionOrigin.definition ·.name)} }
  refine ⟨target, ?_⟩
  simp only [FirTalos.adapt, wellTypedScalarValidated source profile, adapted, memory, noGlobals,
    Option.map_none, Option.toList_none, List.filterMap_nil, pure, Except.pure, Bind.bind, Except.bind]
  change (match (FirBlueprint.Targets.CoreFragment.physicalModule symbolic functions).validate with
    | .ok _ => _
    | .error error => throw (FirTalos.AdapterError.targetValidation error)) = _
  rw [targetValid]
  rfl

/-- Every well-typed mixed scalar program passes the entire production
compiler front end, symbolic validation, Talos adaptation and host resolution. -/
theorem wellTypedScalarCompilerAcceptance (source : WellTypedScalarProgram program entryName) :
    program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧ cachedDeclarationNames program = #[] ∧
    ∃ symbolic target hosts, lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts := by
  obtain ⟨symbolic, lowered, profile⟩ := wellTypedScalarLowering source
  obtain ⟨target, adapted⟩ := wellTypedScalarAdapted source.toScalarProgram profile
  obtain ⟨hosts, resolved⟩ := wellTypedScalarResolved source.toScalarProgram profile
  exact ⟨source.namesUnique, scalarImpureHygienic source.toScalarProgram, scalarWasmSupported source,
    scalarCacheEmpty source.toScalarProgram, symbolic, target, hosts, lowered,
    wellTypedScalarValidated source.toScalarProgram profile, adapted, resolved⟩

end FirBlueprint.Targets.ScalarFragment
