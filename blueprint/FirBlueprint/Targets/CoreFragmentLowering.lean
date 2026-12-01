import FirBlueprint.Contracts.CoreFragment
import FirBlueprint.Targets.NatFragmentLowering

/-! Static admission and exact symbolic lowering for Tier 2. -/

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

namespace FirBlueprint.Targets.CoreFragment

open NatFragment (objectRows additionImport)

variable {program : ImpureProgram} {entryName : Name} {scope : Scope}
variable {code : LCNF.Code .impure} {decl : LCNF.Decl .impure}

private theorem targetMember {name : Name} (found : program.findDecl? name = some decl) :
    decl ∈ program.decls.toList :=
  Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some found)

private theorem callTarget {name : Name} {arity : Nat} (valid : CoreCall program name arity) :
    ∃ target, program.findDecl? name = some target ∧ 0 < arity ∧ arity = target.params.size := by
  unfold CoreCall at valid
  split at valid
  · exact ⟨_, by assumption, valid⟩
  · exact False.elim valid

private theorem alt_all {p : LCNF.Alt .impure → Bool} (alts : Array (LCNF.Alt .impure))
    (ok : ∀ alt ∈ alts.toList, p alt = true) : alts.all p = true :=
  Array.all_eq_true'.mpr fun alt member => ok alt (Array.mem_toList_iff.mpr member)

private theorem codeScope (valid : CoreCode program scope code)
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
      | call _ args => exact operands args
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

private theorem declarationHygiene (valid : CoreDecl program decl) (typed : CanonicalCoreDecl decl) :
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
    have bodyValid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
      by simpa only [value] using valid.2.2
    have annotations : checkCoreAnnotations body = true := by simpa only [value] using typed.2.2
    have bodyScoped := codeScope bodyValid annotations (paramIds decl.params) rfl
    simpa [Fir.LeanIR.ImpureHygiene.declHygienic, declBinders, value,
      signature, typed.1, LCNF.ImpureType.tobject, bodyScoped] using distinct

private theorem foldPreserves {α β : Type} (step : β → α → β) (xs : List α)
    (acc : β) (stable : ∀ a ∈ xs, step acc a = acc) : xs.foldl step acc = acc := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldl_cons, stable a (by simp)]
    exact ih fun b member => stable b (List.mem_cons_of_mem _ member)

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

theorem coreCacheEmpty (source : CoreProgram program entryName) :
    cachedDeclarationNames program = #[] := by
  rw [cachedDeclarationNames, ← Array.foldl_toList]
  apply foldPreserves
  intro decl member
  have valid := (source.declarations decl member).2.2
  cases value : decl.value with
  | extern _ => rfl
  | code code => exact codeCache (by simpa only [value] using valid) #[]

private theorem codeStaticSafety (valid : CoreCode program scope code) :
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
      apply alt_all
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
private theorem noForwarding (valid : CoreCode program scope code) (fuel : Nat)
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

private theorem noErasedSink (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) (fuel : Nat) (visited : List (Name × Name))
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
        have valid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
          by simpa only [value] using (source.declarations decl member).2.2
        have absent := noForwarding valid fuel ((decl.name, param.fvarId.name) :: visited)
          param.fvarId (fun target found p pFound => ih _ target found p pFound)
        simp [erasedOnlyParameterAux, value, absent]
    rw [parameterAcceptsErasedForwardingAux, (canonical decl member).2.1 param paramMember]
    simp [erasedParameterSinkType_tobject, noPath]

private theorem parameterRetained (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) : erasedOnlyParameter program decl param = false := by
  cases value : decl.value with
  | extern data => simp [erasedOnlyParameter, value]
  | code body =>
    have valid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
      by simpa only [value] using (source.declarations decl member).2.2
    simp [erasedOnlyParameter, value, fvarForwardedToErasedParameter,
      noForwarding valid _ [] param.fvarId (noErasedSink source canonical _ [])]

private theorem objectKindFacts {kind : AbiKind} (object : kind.isObjectLike = true) :
    kind.isObjectField = true ∧ kind.refines .tobject = true ∧ FirTalos.abiKind kind = .i32 := by
  cases kind <;> first | exact ⟨rfl, rfl, rfl⟩ | cases object

theorem coreObjectCompatible {actual expected : AbiKind}
    (actualObject : actual.isObjectLike = true) (expectedObject : expected.isObjectLike = true) :
    actual.leanCompatible expected = true := by
  simp [AbiKind.leanCompatible, actualObject, expectedObject]

private theorem coreResultKind (typed : CanonicalCoreDecl decl) :
    ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ kind.isObjectLike = true := by
  have compatible := FirBlueprint.Targets.tobjectResultCompatible decl
    (by rw [typed.1, abiKind?_tobject])
  cases selected : effectiveDeclarationResultKind? decl with
  | none => simp [selected, resultKindCompatible] at compatible
  | some kind =>
    refine ⟨kind, rfl, ?_⟩
    cases kind <;> first | rfl | simp [selected, resultKindCompatible, AbiKind.leanCompatible,
      AbiKind.refines, AbiKind.isObjectLike] at compatible

private theorem externalResultKind (typed : CanonicalCoreDecl decl) {data : Lean.ExternAttrData}
    (value : decl.value = .extern data) : effectiveDeclarationResultKind? decl = some .tobject := by
  simp [effectiveDeclarationResultKind?, typed.1, value, abiKind?_tobject,
    Bind.bind, Option.bind, pure, Pure.pure]

private def ParameterABI (program : ImpureProgram) (decl : LCNF.Decl .impure) : Prop :=
  ∀ param ∈ decl.params.toList,
    param.type = LCNF.ImpureType.tobject ∧ erasedOnlyParameter program decl param = false

private theorem parameterABI (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) (member : decl ∈ program.decls.toList) :
    ParameterABI program decl :=
  fun param occurs => ⟨(canonical decl member).2.1 param occurs,
    parameterRetained source canonical member param⟩

private theorem parameterKind (abi : ParameterABI program decl) {param : LCNF.Param .impure}
    (occurs : param ∈ decl.params.toList) : declarationParamKind? program decl param = some .tobject := by
  simp [declarationParamKind?, (abi param occurs).1, (abi param occurs).2, abiKind?_tobject]

private theorem checkedParameterKind (abi : ParameterABI program decl) {param : LCNF.Param .impure}
    (occurs : param ∈ decl.params.toList) : checkedDeclarationParamKind program decl param = .ok .tobject := by
  simp [checkedDeclarationParamKind, checkedAbiKind?, (abi param occurs).1, (abi param occurs).2,
    abiKind?_tobject, Bind.bind, Except.bind, pure, Except.pure]

private theorem parameterKinds (abi : ParameterABI program decl) :
    declarationParameterKinds? program decl = some (Array.replicate decl.params.size .tobject) := by
  have go (params : List (LCNF.Param .impure)) (mem : ∀ p ∈ params, p ∈ decl.params.toList) :
      params.mapM (declarationParamKind? program decl) = some (List.replicate params.length .tobject) := by
    induction params with
    | nil => rfl
    | cons p rest ih =>
      simp [List.mapM_cons, List.replicate_succ, parameterKind abi (mem p (by simp)),
        ih (fun q occurs => mem q (List.mem_cons_of_mem _ occurs))]
  rw [declarationParameterKinds?, Array.mapM_eq_mapM_toList, go decl.params.toList (fun _ h => h)]
  simp

private theorem parameterRows (abi : ParameterABI program decl)
    (locals : LocalKinds := []) :
    addSupportedDeclarationParams? program decl locals =
        some (applyLocalKindInsertions locals (objectRows (paramIds decl.params))) ∧
      addDeclarationParams program decl =
        .ok (applyLocalKindInsertions [] (objectRows (paramIds decl.params))) := by
  have go (params : List (LCNF.Param .impure)) (mem : ∀ p ∈ params, p ∈ decl.params.toList) :
      (∀ acc, params.foldlM (fun acc p => do
          if !abiTypeKnown p.type then none
          let kind ← declarationParamKind? program decl p
          some (insertLocal acc p.fvarId kind)) acc =
            some (applyLocalKindInsertions acc (objectRows (params.map (·.fvarId))))) ∧
      (∀ acc, params.foldlM (fun acc p => do
          let kind ← checkedDeclarationParamKind program decl p
          pure (insertLocal acc p.fvarId kind)) acc =
            .ok (applyLocalKindInsertions acc (objectRows (params.map (·.fvarId))))) := by
    induction params with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons p rest ih =>
      have occurs := mem p (by simp)
      have tail := ih (fun q occurs => mem q (List.mem_cons_of_mem _ occurs))
      constructor <;> intro acc
      · simpa [List.foldlM_cons, (abi p occurs).1, abiTypeKnown, parameterKind abi occurs,
          abiKind?_tobject, objectRows, applyLocalKindInsertions] using
          tail.1 (insertLocal acc p.fvarId .tobject)
      · simpa [List.foldlM_cons, checkedParameterKind abi occurs, objectRows,
          applyLocalKindInsertions, Bind.bind, Except.bind, pure, Except.pure] using
          tail.2 (insertLocal acc p.fvarId .tobject)
  have steps := go decl.params.toList (fun _ h => h)
  exact ⟨by simpa [addSupportedDeclarationParams?, paramIds] using steps.1 locals,
    by simpa [addDeclarationParams, paramIds] using steps.2 []⟩

def ObjectLocal (locals : LocalKinds) (row : FVarId × AbiKind) : Prop :=
  findLocalKind? locals row.1 = some row.2 ∧ row.2.isObjectLike = true

private def Covers (locals : LocalKinds) (vars : List Name) : Prop :=
  ∀ id : FVarId, id.name ∈ vars → ∃ kind, ObjectLocal locals (id, kind)

private theorem objectArgRows {locals : LocalKinds} {args : Array (LCNF.Arg .impure)}
    (operands : ScopedArgs scope args) (covers : Covers locals scope.vars) :
    ∃ rows : LocalKinds, args.toList = rows.map (fun row => .fvar row.1) ∧
      ∀ row ∈ rows, ObjectLocal locals row := by
  have go (args : List (LCNF.Arg .impure)) (valid : ∀ arg ∈ args, ScopedArg scope arg) :
      ∃ rows : LocalKinds, args = rows.map (fun row => .fvar row.1) ∧
        ∀ row ∈ rows, ObjectLocal locals row := by
    induction args with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons arg rest ih =>
      obtain ⟨rows, eq, checked⟩ := ih (fun arg member => valid arg (List.mem_cons_of_mem _ member))
      have bound := valid arg (by simp)
      cases arg with
      | fvar id =>
        obtain ⟨kind, object⟩ := covers id bound
        refine ⟨(id, kind) :: rows, by simp [eq], ?_⟩
        intro row member
        rcases List.mem_cons.mp member with rfl | member
        · exact object
        · exact checked row member
      | erased => exact False.elim bound
      | type _ impossible => nomatch impossible
  exact go _ operands

private theorem supportedArgRows {locals : LocalKinds} (rows : LocalKinds)
    (reads : ∀ row ∈ rows, ObjectLocal locals row) :
    (rows.map (fun row => LCNF.Arg.fvar (pu := .impure) row.1)).mapM
      (supportedArgKind? locals) = some (rows.map Prod.snd) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp [List.mapM_cons, supportedArgKind?, (reads row (by simp)).1,
      ih (fun row member => reads row (List.mem_cons_of_mem _ member))]

private theorem supportedNamedArgs {locals : LocalKinds} {target : LCNF.Decl .impure}
    (abi : ParameterABI program target) {args : Array (LCNF.Arg .impure)} {rows : LocalKinds}
    (layout : args.toList = rows.map (fun row => .fvar row.1))
    (reads : ∀ row ∈ rows, ObjectLocal locals row) (arity : args.size = target.params.size) :
    supportedDeclarationArgumentKinds? program locals target args = some (rows.map Prod.snd).toArray := by
  have go (ps : List (LCNF.Param .impure)) (rows : LocalKinds)
      (sizes : ps.length = rows.length) (params : ∀ p ∈ ps, p ∈ target.params.toList)
      (refs : ∀ row ∈ rows, ObjectLocal locals row) :
      ((ps.zip (rows.map (fun row => LCNF.Arg.fvar (pu := .impure) row.1))).zip
        (List.replicate ps.length (.tobject : AbiKind))).mapM (fun pair => do
          let actual ← supportedArgKind? locals pair.1.2
          match abiValueKind? pair.1.1.type with
          | none => some .erased
          | some _ => if actual.leanCompatible pair.2 then some actual else none) =
        some (rows.map Prod.snd) := by
    induction ps generalizing rows with
    | nil => cases rows <;> simp_all
    | cons p ps ih =>
      cases rows with
      | nil => simp at sizes
      | cons row rest =>
        have read := refs row (by simp)
        have compatible := coreObjectCompatible read.2 (rfl : AbiKind.tobject.isObjectLike = true)
        have next := ih rest (by simpa using sizes) (fun q occurs => params q (List.mem_cons_of_mem _ occurs))
          (fun other occurs => refs other (List.mem_cons_of_mem _ occurs))
        simp only [List.map_cons, List.zip_cons_cons, List.length_cons, List.replicate_succ, List.mapM_cons]
        rw [next]
        simp [supportedArgKind?, read.1, (abi p (params p (by simp))).1,
          abiValueKind?, abiKind?_tobject, compatible]
  have sizes : target.params.toList.length = rows.length := by
    simpa [arity] using congrArg List.length layout
  have next := go target.params.toList rows sizes (fun _ h => h) reads
  simp only [Array.length_toList] at next
  simp only [supportedDeclarationArgumentKinds?, arity, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, parameterKinds abi, Bind.bind, Option.bind_some, Array.mapM_eq_mapM_toList,
    Array.toList_zip, Array.toList_replicate, layout]
  exact congrArg (Option.map List.toArray) next

private def StableLocals (locals : LocalKinds) (scope : Scope) : Prop :=
  Covers locals scope.vars ∧ ∀ id : FVarId, id.name ∈ scope.vars → id.name ∉ scope.internalResults →
    findLocalKind? locals id = some .tobject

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
      simp [stable (by simpa [same] using notRefined)]
    · rename_i different
      have occurs : id.name ∈ binder.fvarId.name :: scope.vars := member
      exact valid.2 id ((List.mem_cons.mp occurs).resolve_left (Ne.symm different))
        (fun old => notRefined (preserves _ old))

private theorem ctorTagFits {info : LCNF.CtorInfo} {arity : Nat}
    (layout : ObjectConstructor info arity) : constructorTagFitsI32 info = true := by
  unfold constructorTagFitsI32
  apply decide_eq_true
  have := layout.1
  have bound : 244 < UInt32.size := by decide
  omega

private theorem ctorRefines (info : LCNF.CtorInfo) : (constructorKind info).refines .tobject = true := by
  unfold constructorKind
  split <;> rfl

private theorem supportedValue (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) {locals : LocalKinds} {binder : LCNF.LetDecl .impure}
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
      obtain ⟨result, selected, object⟩ := coreResultKind targetTyped
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows operands localKinds.1
      have arguments := supportedNamedArgs (parameterABI source canonical (targetMember found))
        argLayout reads arity
      have supported : supportedNamedCall program locals .tobject name args = true := by
        cases body : target.value <;>
          simp [supportedNamedCall, found, body, selected, arguments, (objectKindFacts object).2.1]
      refine ⟨result, by simp [supportedLetDeclKind?, abi, value, supported, found, selected], object, ?_⟩
      intro stable
      cases body : target.value with
      | extern data => exact Option.some.inj (selected.symm.trans (externalResultKind targetTyped body))
      | code body => exact False.elim (stable (by simp [Scope.bind, value, found, body]))
  | _ => rw [value] at valid; cases valid

private theorem normalizedCaseTable {alts : List (LCNF.Alt .impure)} (valid : CoreCaseTable alts) :
    caseAltsNormalized alts = true := by
  induction alts with
  | nil => rfl
  | cons alt rest ih =>
    cases alt with
    | ctorAlt info body =>
      rw [CoreCaseTable] at valid
      simpa [caseAltsNormalized] using ih valid.2
    | default body => simp [CoreCaseTable] at valid; simp [caseAltsNormalized, valid]
    | alt _ _ _ impossible => nomatch impossible

private theorem supportedBody (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) (valid : CoreCode program scope code)
    (typed : checkCoreAnnotations code = true) {expected : AbiKind}
    (result : expected.isObjectLike = true) {locals : LocalKinds} (rows : StableLocals locals scope)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    supportedCodeWithJoins program [] locals (some expected) facts sharing code = true := by
  induction valid generalizing locals facts sharing with
  | ret occurs =>
    obtain ⟨_, found, object⟩ := rows.1 _ occurs
    simp [supportedCodeWithJoins, found, coreObjectCompatible object result]
  | @letBind scope binder tail value _ ih =>
    obtain ⟨annotation, next⟩ := coreAnnotations_let typed
    obtain ⟨kind, found, object, stable⟩ := supportedValue source canonical value annotation rows
    have nextSupported := ih next (extendLocals rows object stable) facts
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
      normalizedCaseTable table, found, mode, allArms]

private theorem uniqueParams (valid : CoreDecl program decl) :
    ((paramIds decl.params).map (·.name)).Nodup := by
  have unique := valid.2.1
  cases value : decl.value with
  | extern _ => simpa [declBinders, value] using unique
  | code body =>
    simp only [declBinders, value, List.map_append, List.nodup_append] at unique
    exact unique.1

private theorem uniqueParamIds (valid : CoreDecl program decl) :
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

private theorem supportedDeclaration (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) (member : decl ∈ program.decls.toList) :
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
  have existsLocal : StableLocals (objectRows params.reverse) { vars := params.map (·.name) } := by
    have lookup (id : FVarId) (mem : id.name ∈ params.map (·.name)) :
        findLocalKind? (objectRows params.reverse) id = some .tobject :=
      findObjectRow (by simpa [List.map_reverse] using mem)
    exact ⟨fun id member => ⟨.tobject, lookup id member, rfl⟩, fun id member _ => lookup id member⟩
  simp only [supportedDecl, declarationHygiene valid typed, uniqueParamIds valid,
    head, rows, Bool.true_and]
  cases value : decl.value with
  | extern _ => rfl
  | code body =>
    have bodyValid : CoreCode program { vars := params.map (·.name) } body :=
      by simpa only [value] using valid.2.2
    have annotated : checkCoreAnnotations body = true := by simpa only [value] using typed.2.2
    obtain ⟨kind, selected, object⟩ := coreResultKind typed
    simp only [supportedCode, selected]
    exact supportedBody source canonical bodyValid annotated object existsLocal [] []

theorem coreWasmSupported (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) : WasmSupported program := by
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

private theorem arrayForM_ok {α ε : Type} (xs : Array α) (visit : α → Except ε PUnit)
    (ok : ∀ a ∈ xs, visit a = .ok ()) : xs.forM visit = .ok () := by
  have go (xs : List α) (ok : ∀ a ∈ xs, visit a = .ok ()) :
      xs.forM visit = .ok () := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      have tail := ih (fun b member => ok b (List.mem_cons_of_mem _ member))
      change forM rest visit = .ok () at tail
      simp [List.forM_cons, ok a (by simp), Bind.bind, Except.bind, tail]
  change forM xs visit = .ok ()
  simpa only [← List.forM_toArray, Array.toArray_toList] using
    go xs.toList (fun a occurs => ok a (Array.mem_toList_iff.mp occurs))

private theorem validateCoreSupported (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) : validateSupported program = .ok () := by
  apply arrayForM_ok
  intro decl member
  have supported := supportedDeclaration source canonical (Array.mem_toList_iff.mpr member)
  have valid := (source.declarations decl (Array.mem_toList_iff.mpr member)).2.2
  cases value : decl.value with
  | extern _ => simp [validateSupportedDecl, value, supported, pure, Except.pure]
  | code body =>
    have reuse := (codeStaticSafety (by simpa only [value] using valid)).2 []
    simp [validateSupportedDecl, value, supported, reuse, pure, Except.pure]

/-- The runtime identities introduced by Tier 2. A constructor import records
its actual object-family argument kinds, including named-call refinements. -/
inductive CoreRuntimeOp : RuntimeOp → Prop where
  | literal (n : Nat) : CoreRuntimeOp (.literal (.nat n) .tobject)
  | ctor {info : LCNF.CtorInfo} {fields : Array AbiKind}
      (layout : ObjectConstructor info fields.size) (objectFields : fields.all AbiKind.isObjectLike = true) :
      CoreRuntimeOp (.allocCtor info fields .tobject)
  | proj (index : Nat) : CoreRuntimeOp (.objectProj index .tobject)
  | tag : CoreRuntimeOp .getTag

theorem CoreRuntimeOp.wellFormed {op : RuntimeOp} (valid : CoreRuntimeOp op) : op.abiWellFormed = true := by
  cases valid with
  | literal => rfl
  | @ctor info fields layout objects =>
    have allFields := Array.all_eq_true'.mpr fun k member =>
      (objectKindFacts (Array.all_eq_true'.mp objects k member)).1
    simp only [RuntimeOp.abiWellFormed, layout.2.1, beq_self_eq_true, allFields,
      ctorRefines, Bool.and_self]
  | proj => rfl
  | tag => rfl

/-- Calls that consume object operands and produce an object-family value. -/
inductive CoreValueCall (program : ImpureProgram) : CallTarget → Nat → Prop where
  | runtime {op : RuntimeOp} {arity : Nat} (valid : CoreRuntimeOp op)
      (params : op.signature.params.size = arity) (result : op.signature.results = #[.tobject]) :
      CoreValueCall program (.runtime op) arity
  | named {name : Name} {arity : Nat} (valid : CoreCall program name arity) :
      CoreValueCall program (.declaration name) arity

def readInstructions (rows : LocalKinds) : List Instruction :=
  rows.map fun row => .localGet row.1

def CallAvailable (available : RuntimeOp → Prop) : CallTarget → Prop
  | .runtime op => available op
  | .declaration _ => True

/-- The exact symbolic instruction forms selected by the production compiler.
`ifElse` has two terminating arms. An omitted default lowers to `unreachable`. -/
inductive CoreBody (program : ImpureProgram) (locals : LocalKinds)
    (available : RuntimeOp → Prop) : List Instruction → Prop where
  | ret {row : FVarId × AbiKind} (read : ObjectLocal locals row) :
      CoreBody program locals available [.localGet row.1, .ret]
  | letCall {inputs : LocalKinds} {target : CallTarget} {result : FVarId × AbiKind}
      {tail : List Instruction} (reads : ∀ row ∈ inputs, ObjectLocal locals row)
      (call : CoreValueCall program target inputs.length)
      (linked : CallAvailable available target)
      (store : ObjectLocal locals result)
      (next : CoreBody program locals available tail) :
      CoreBody program locals available (readInstructions inputs ++ [.call target, .localSet result.1] ++ tail)
  | branch {row : FVarId × AbiKind} (read : ObjectLocal locals row) (tag : UInt64) (linked : available .getTag)
      {yes no : List Instruction} (onTag : CoreBody program locals available yes) (otherwise : CoreBody program locals available no) :
      CoreBody program locals available [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag,
        .i64Eq, .ifElse yes no]
  | unreachable : CoreBody program locals available [.unreachable]

private theorem coreLetValueKind {binder : LCNF.LetDecl .impure}
    (valid : CoreLet program scope binder.value) (typed : binder.type = LCNF.ImpureType.tobject) :
    letValueKind binder = .ok .tobject := by
  unfold letValueKind
  generalize binder.value = v at valid ⊢
  cases valid <;> rw [typed] <;> rfl

/-- A natural literal invokes the literal host in the canonical object lane. -/
theorem compileCoreLiteral (context : Context) {binder : LCNF.LetDecl .impure} {n : Nat}
    (typed : binder.type = LCNF.ImpureType.tobject) (value : binder.value = .lit (.nat n)) :
    compileLetValue context binder = .ok [.call (.runtime (.literal (.nat n) .tobject))] := by
  have kind : letValueKind binder = .ok .tobject := by
    rw [letValueKind, value, typed]
    rfl
  simp [compileLetValue, kind, value, AbiKind.acceptsLiteral, compileLiteral,
    Bind.bind, Except.bind, pure, Except.pure]

/-- Allocation loads the actual object operand kinds before calling the exact
constructor import. -/
theorem compileCoreCtor {context : Context} {binder : LCNF.LetDecl .impure}
    {info : LCNF.CtorInfo} {args : Array (LCNF.Arg .impure)} {instructions : List Instruction}
    {fields : Array AbiKind} (typed : binder.type = LCNF.ImpureType.tobject)
    (value : binder.value = .ctor info args) (layout : ObjectConstructor info args.size)
    (compiled : compileArgs context args = .ok (instructions, fields)) :
    compileLetValue context binder = .ok (instructions ++ [.call (.runtime (.allocCtor info fields .tobject))]) := by
  have kind : letValueKind binder = .ok .tobject := by
    rw [letValueKind, value, typed]
    rfl
  simp [compileLetValue, kind, value, ctorTagFits layout, compiled, Bind.bind, Except.bind,
    pure, Except.pure]

/-- Final impure object projection reads its operand and calls the indexed
field host. -/
theorem compileCoreProj {context : Context} {binder : LCNF.LetDecl .impure}
    {index : Nat} {id : FVarId} {kind : AbiKind} (typed : binder.type = LCNF.ImpureType.tobject)
    (value : binder.value = .oproj index id) (found : findLocalKind? context.localKinds id = some kind) :
    compileLetValue context binder = .ok [.localGet id, .call (.runtime (.objectProj index .tobject))] := by
  have lane : letValueKind binder = .ok .tobject := by
    rw [letValueKind, value, typed]
    rfl
  simp [compileLetValue, lane, value, getLocal, found, Bind.bind, Except.bind, pure, Except.pure]

/-- With positive arity the compiler emits a direct declaration call, even
when the callee is the current declaration. -/
theorem compileCoreCall {context : Context} {binder : LCNF.LetDecl .impure} {name : Name}
    {args : Array (LCNF.Arg .impure)} {target : LCNF.Decl .impure} {instructions : List Instruction}
    {kinds : Array AbiKind} (typed : binder.type = LCNF.ImpureType.tobject)
    (value : binder.value = .fap name args) (found : context.program.findDecl? name = some target)
    (arity : 0 < args.size) (compiled : compileDeclarationArguments context target args = .ok (instructions, kinds)) :
    compileLetValue context binder = .ok (instructions ++ [.call (.declaration name)]) := by
  have lane : letValueKind binder = .ok .tobject := by
    rw [letValueKind, value, typed]
    rfl
  have nonempty : args.isEmpty = false := by
    have notNil : args ≠ #[] := by intro nil; simp [nil] at arity
    simpa using notNil
  simp [compileLetValue, lane, value, found, nonempty, compiled, Bind.bind, Except.bind, pure, Except.pure]

theorem compileCoreReturn {context : Context} {id : FVarId} {kind : AbiKind}
    (found : findLocalKind? context.localKinds id = some kind) :
    compileCode context (.return id) = .ok [.localGet id, .ret] :=
  compileCode_return (kind := kind) (by simp [getLocal, found])

/-- One step of the constructor chain reads the discriminator, tests the
unsigned 64-bit tag, and chooses the compiled arm or the remaining chain. -/
theorem compileCoreCaseArm {context : Context} {id : FVarId} {info : LCNF.CtorInfo}
    {arm : LCNF.Code .impure} {rest : List (LCNF.Alt .impure)} {fallback yes no : List Instruction}
    (mode : caseDiscriminatorMode context id = .objectTag) (tag : info.cidx < UInt64.size)
    (selected : compileCode context arm = .ok yes)
    (other : compileCaseChain context id rest fallback = .ok no) :
    compileCaseChain context id (.ctorAlt info arm :: rest) fallback =
      .ok [.localGet id, .call (.runtime .getTag), .i64Const .uint64 (UInt64.ofNat info.cidx),
        .i64Eq, .ifElse yes no] := by
  unfold compileCaseChain compileCaseChainWith at other ⊢
  have fits : caseConstructorTagFits .objectTag info = true := decide_eq_true tag
  rw [mode] at other ⊢
  simp [compileCaseChainWithM, fits, selected, other, caseTagTest, caseTagEq,
    Bind.bind, Except.bind, pure, Except.pure]

private theorem compileArgsFromRows {context : Context} {args : Array (LCNF.Arg .impure)}
    {rows : LocalKinds} (layout : args.toList = rows.map (fun row => .fvar row.1))
    (reads : ∀ row ∈ rows, ObjectLocal context.localKinds row) :
    compileArgs context args = .ok (readInstructions rows, (rows.map Prod.snd).toArray) := by
  let step (acc : List Instruction × Array AbiKind) (arg : LCNF.Arg .impure) :
      Except CompileError (List Instruction × Array AbiKind) := do
    let (one, kind) ← compileArg context arg
    return (acc.1 ++ one, acc.2.push kind)
  have go (rows : LocalKinds) (reads : ∀ row ∈ rows, ObjectLocal context.localKinds row)
      (acc : List Instruction × Array AbiKind) :
      (rows.map (fun row => LCNF.Arg.fvar (pu := .impure) row.1)).foldlM step acc =
        .ok (acc.1 ++ readInstructions rows, acc.2 ++ (rows.map Prod.snd).toArray) := by
    induction rows generalizing acc with
    | nil => simp [readInstructions, pure, Except.pure]
    | cons row rest ih =>
      have head : step acc (.fvar row.1) = .ok (acc.1 ++ [.localGet row.1], acc.2.push row.2) := by
        simp [step, compileArg, (reads row (by simp)).1, Bind.bind, Except.bind, pure, Except.pure]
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
  simpa only [List.nil_append, Array.empty_append] using go rows reads ([], #[])

private theorem compileNamedArgs {context : Context} {target : LCNF.Decl .impure}
    (abi : ParameterABI context.program target) {args : Array (LCNF.Arg .impure)} {rows : LocalKinds}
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
        have compatible := coreObjectCompatible read.2 (rfl : AbiKind.tobject.isObjectLike = true)
        have next := ih rest (by simpa using sizes) (fun q occurs => params q (List.mem_cons_of_mem _ occurs))
          (fun other occurs => refs other (List.mem_cons_of_mem _ occurs))
          (acc.1 ++ [.localGet row.1], acc.2.push row.2)
        have arrayCons : acc.2.push row.2 ++ (rest.map Prod.snd).toArray =
            acc.2 ++ ((row :: rest).map Prod.snd).toArray := by
          apply Array.toList_inj.mp
          simp
        have head : step acc (p, .fvar row.1) = .ok (acc.1 ++ [.localGet row.1], acc.2.push row.2) := by
          simp [step, compileDeclarationArgument, compileArg, read.1, checkedAbiKind?,
            (abi p (params p (by simp))).1, abiKind?_tobject,
            checkedParameterKind abi (params p (by simp)), compatible,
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

private theorem compiledValue (source : CoreProgram program entryName) (canonical : CanonicalCoreProgram program)
    {context : Context} (ctx : context.program = program) {binder : LCNF.LetDecl .impure}
    (valid : CoreLet program scope binder.value) (typed : binder.type = LCNF.ImpureType.tobject)
    (covers : Covers context.localKinds scope.vars) :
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
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows fields covers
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
        compileCoreCtor typed value layout (compileArgsFromRows argLayout reads)⟩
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
      obtain ⟨target, found, nonempty, arity⟩ := callTarget called
      obtain ⟨rows, argLayout, reads⟩ := objectArgRows operands covers
      have sizes : args.size = rows.length := by simpa using congrArg List.length argLayout
      have abi : ParameterABI context.program target := ctx ▸ parameterABI source canonical (targetMember found)
      exact ⟨rows, _, reads, .named (sizes ▸ called), compileCoreCall typed value (ctx ▸ found) nonempty
        (compileNamedArgs abi argLayout reads arity)⟩
  | _ => rw [value] at valid; cases valid

private theorem compilerCaseMode {context : Context} {row : FVarId × AbiKind}
    (read : ObjectLocal context.localKinds row) : caseDiscriminatorMode context row.1 = .objectTag := by
  unfold caseDiscriminatorMode
  rw [read.1]
  have object := read.2
  rcases row with ⟨id, kind⟩
  cases kind <;> first | rfl | cases object

private theorem compileCoreCaseTable {context : Context} {id : FVarId} {kind : AbiKind}
    (discr : ObjectLocal context.localKinds (id, kind)) {alts : List (LCNF.Alt .impure)}
    (table : CoreCaseTable alts)
    (compiled : ∀ alt ∈ alts, ∃ body, compileCode context alt.getCode = .ok body ∧
      CoreBody context.program context.localKinds (fun _ => True) body) :
    ∃ fallback body, compileCaseFallback context alts = .ok fallback ∧
      compileCaseChain context id alts fallback = .ok body ∧ CoreBody context.program context.localKinds (fun _ => True) body := by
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
theorem compileCoreCases {context : Context} {cases : LCNF.Cases .impure} {kind : AbiKind}
    (discr : ObjectLocal context.localKinds (cases.discr, kind)) (table : CoreCaseTable cases.alts.toList)
    (branches : ∀ alt ∈ cases.alts.toList, ∃ body, compileCode context alt.getCode = .ok body ∧
      CoreBody context.program context.localKinds (fun _ => True) body) :
    ∃ body, compileCode context (.cases cases) = .ok body ∧ CoreBody context.program context.localKinds (fun _ => True) body := by
  obtain ⟨_, body, fallback, chain, valid⟩ := compileCoreCaseTable discr table branches
  exact ⟨body, compileCode_cases fallback chain, valid⟩

private theorem altBindersSublist {alt : LCNF.Alt .impure} {alts : List (LCNF.Alt .impure)}
    (member : alt ∈ alts) : (codeBinders alt.getCode).Sublist (altsBinders alts) := by
  induction alts with
  | nil => simp at member
  | cons head rest ih =>
    rw [altsBinders]
    rcases List.mem_cons.mp member with rfl | tail
    · exact List.sublist_append_left ..
    · exact (ih tail).trans (List.sublist_append_right ..)

/-- The exact body and call structure, relative to a compiler local table that
covers parameters and all let binders. -/
theorem compileCoreBody (source : CoreProgram program entryName) (canonical : CanonicalCoreProgram program)
    {context : Context} (ctx : context.program = program) (valid : CoreCode program scope code)
    (typed : checkCoreAnnotations code = true)
    (covers : ∀ id, id.name ∈ scope.vars ++ (codeBinders code).map (·.name) →
      ∃ kind, ObjectLocal context.localKinds (id, kind)) :
    ∃ body, compileCode context code = .ok body ∧ CoreBody context.program context.localKinds (fun _ => True) body := by
  induction valid with
  | ret member =>
    obtain ⟨kind, read⟩ := covers _ (List.mem_append_left _ member)
    exact ⟨_, compileCoreReturn read.1, .ret read⟩
  | @letBind scope binder tail value _ ih =>
    obtain ⟨annotation, next⟩ := coreAnnotations_let typed
    obtain ⟨inputs, target, reads, call, head⟩ := compiledValue source canonical ctx value annotation
      (fun id member => covers id (List.mem_append_left _ member))
    obtain ⟨kind, store⟩ := covers binder.fvarId (by simp [codeBinders])
    obtain ⟨body, compiled, valid⟩ := ih next (fun id member =>
      covers id (by simpa [Scope.bind, codeBinders, or_comm, or_left_comm] using member))
    have combined := compileCode_let head compiled
    refine ⟨_, ?_, CoreBody.letCall reads (ctx ▸ call) (by cases target <;> trivial) store valid⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using combined
  | @cases scope cases occurs table _ ih =>
    obtain ⟨kind, discr⟩ := covers _ (List.mem_append_left _ occurs)
    obtain ⟨_, annotated⟩ := coreAnnotations_cases typed
    apply compileCoreCases discr table
    intro alt member
    apply ih alt member (annotated alt member)
    intro id occurs
    apply covers
    rw [codeBinders]
    rcases List.mem_append.mp occurs with old | new
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ (((altBindersSublist member).map FVarId.name).subset new)

private theorem collectedRows (canonical : CanonicalCoreProgram program)
    (valid : CoreCode program scope code) (typed : checkCoreAnnotations code = true) :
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
          obtain ⟨target, found, _, _⟩ := callTarget called
          obtain ⟨kind, selected, object⟩ := coreResultKind (canonical target (targetMember found))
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

private theorem allObjectUpdates (locals updates : LocalKinds)
    (old : ∀ row ∈ locals, row.2.isObjectLike = true) (new : ∀ row ∈ updates, row.2.isObjectLike = true) :
    ∀ row ∈ applyEffectiveLocalKindUpdates locals updates, row.2.isObjectLike = true := by
  induction updates generalizing locals with
  | nil => exact old
  | cons update rest ih =>
    change ∀ row ∈ applyEffectiveLocalKindUpdates
      (replaceLocalKind locals update.1 update.2) rest, row.2.isObjectLike = true
    apply ih
    · intro row member
      obtain ⟨prior, present, rfl⟩ := List.mem_map.mp member
      split <;> first | exact new update (by simp) | exact old prior present
    · exact fun row occurs => new row (List.mem_cons_of_mem _ occurs)

private theorem lookupObjectRow (locals : LocalKinds) (objects : ∀ row ∈ locals, row.2.isObjectLike = true)
    (id : FVarId) (member : id.name ∈ locals.map (·.fst.name)) :
    ∃ kind, ObjectLocal locals (id, kind) := by
  induction locals with
  | nil => simp at member
  | cons row rest ih =>
    by_cases same : row.1.name = id.name
    · exact ⟨row.2, by simp [ObjectLocal, findLocalKind?, same, objects row (by simp)]⟩
    · obtain ⟨kind, found, object⟩ := ih (fun row mem => objects row (List.mem_cons_of_mem _ mem))
        (by simpa [Ne.symm same] using member)
      exact ⟨kind, by simp [ObjectLocal, findLocalKind?, same, found, object]⟩

/-- The selected declaration ABI and its exact symbolic body. The compiler may
refine result/local lanes within the object family while retaining binders. -/
structure CoreFunction (program : ImpureProgram) (decl : LCNF.Decl .impure) (fn : Function) : Prop where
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
  instructions : CoreBody program (fn.params ++ fn.locals).toList (fun _ => True) fn.body

private theorem lowerCoreDeclaration (source : CoreProgram program entryName)
    (canonical : CanonicalCoreProgram program) (member : decl ∈ program.decls.toList)
    {body : LCNF.Code .impure} (value : decl.value = .code body) :
    ∃ fn, lowerDeclWithClosureCandidates program #[] none decl = .ok (some fn) ∧ CoreFunction program decl fn := by
  have valid := source.declarations decl member
  have typed := canonical decl member
  have paramsInserted := (parameterRows (parameterABI source canonical member)).2
  let params := paramIds decl.params
  let binders := codeBinders body
  have unique : ((params ++ binders).map (·.name)).Nodup := by
    simpa only [declBinders, value] using valid.2.1
  have uniqueBody : (binders.map (·.name)).Nodup := by
    rw [List.map_append, List.nodup_append] at unique
    exact unique.2.1
  have paramRows : addDeclarationParams program decl = .ok (objectRows params.reverse) :=
    paramsInserted.trans (congrArg Except.ok (insertObjectRows [] params (uniqueParams valid)))
  have bodyValid : CoreCode program { vars := params.map (·.name) } body := by simpa only [value] using valid.2.2
  have annotation : checkCoreAnnotations body = true := by simpa only [value] using typed.2.2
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
    · exact allObjectUpdates _ _ (objectRowsAll _) objects row (List.mem_reverse.mp bodyMember)
  have bodyNames : refined.reverse.map (·.fst.name) = binders.map (·.name) := by
    rw [List.map_reverse, applyEffectiveLocalKindUpdates_names]
    simp [objectRows, List.map_reverse, List.map_map, Function.comp_def]
  have names : locals.map (·.fst.name) = (params ++ binders).map (·.name) := by
    simp [locals, List.map_append, bodyNames, objectRows, List.map_map, Function.comp_def]
  let context : Context := { program, localKinds := locals, cachedDeclarations := #[] }
  obtain ⟨instructions, compiled, coreBody⟩ := compileCoreBody source canonical (context := context) rfl
    bodyValid annotation (fun id mem => lookupObjectRow locals allObjects id (by simpa [names] using mem))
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

private theorem externalImportCore (valid : CoreDecl program decl) (typed : CanonicalCoreDecl decl)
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

/-- The symbolic imports of the optional canonical `Nat.add` external. -/
def coreExternalImports (program : ImpureProgram) : Array Fir.Wasm.Import :=
  (program.decls.filter (fun decl => !isCodeDecl decl)).map (fun _ => additionImport)

/-- Module layout selected by production lowering, with no lazy-cache globals. -/
def coreSymbolicModule (program : ImpureProgram) (functions : Array Function) : Fir.Wasm.Module :=
  let ops := collectRuntimeOps functions
  { imports := ops.mapIdx runtimeImport ++ coreExternalImports program
    functions
    exports := functions.map (·.name)
    initializers := #[]
    runtimeOperations := ops }

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

private def RuntimeIndexGood (state : Array RuntimeOp × Std.HashSet RuntimeOp) : Prop :=
  state.1.toList.Nodup ∧ (∀ op ∈ state.1, CoreRuntimeOp op) ∧
    (∀ op, state.2.contains op = true ↔ op ∈ state.1)

private theorem collectRuntimeStep (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : RuntimeIndexGood state)
    {op : RuntimeOp} (valid : CoreRuntimeOp op) :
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
    (valid : CoreBody program locals haveOp instructions) (sub : ∀ op, haveOp op → haveMore op) :
    CoreBody program locals haveMore instructions := by
  induction valid with
  | ret read => exact .ret read
  | letCall reads call linked store _ ih =>
    refine .letCall reads call ?_ store ih
    cases call with
    | runtime _ _ _ => exact sub _ linked
    | named _ => trivial
  | branch read tag linked _ _ yes no => exact .branch read tag (sub _ linked) yes no
  | unreachable => exact .unreachable

private theorem collectReads (state : Array RuntimeOp × Std.HashSet RuntimeOp) (rows : LocalKinds) :
    (readInstructions rows).foldl collectInstruction state = state := by
  induction rows with
  | nil => rfl
  | cons row rest ih => simpa [readInstructions, collectInstruction] using ih

private theorem collectCoreBody {locals : LocalKinds} {instructions : List Instruction}
    (valid : CoreBody program locals (fun _ => True) instructions)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : RuntimeIndexGood state) :
    let next := instructions.foldl collectInstruction state
    RuntimeIndexGood next ∧ (∀ op ∈ state.1, op ∈ next.1) ∧ CoreBody program locals (· ∈ next.1) instructions := by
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
    exact ⟨good, fun op member => grows op (added.2.1 op member), .letCall reads call linked store verified⟩
  | @branch row read tag _ yes no _ _ ihYes ihNo =>
    let next := collectInstruction state (.call (.runtime .getTag))
    obtain ⟨tagValid, retains, tagPresent⟩ := collectRuntimeStep state ok .tag
    obtain ⟨yesOk, keepsTag, yesBody⟩ := ihYes next tagValid
    obtain ⟨noOk, keepsYes, noBody⟩ := ihNo (yes.foldl collectInstruction next) yesOk
    have out : RuntimeIndexGood (no.foldl collectInstruction (yes.foldl collectInstruction next)) ∧
        (∀ op ∈ state.1, op ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1) ∧
        CoreBody program locals (· ∈ (no.foldl collectInstruction (yes.foldl collectInstruction next)).1)
          [.localGet row.1, .call (.runtime .getTag), .i64Const .uint64 tag, .i64Eq, .ifElse yes no] :=
      ⟨noOk, fun op mem => keepsYes op (keepsTag op (retains op mem)),
        .branch read tag (keepsYes _ (keepsTag _ tagPresent)) (coreBodyMono yesBody keepsYes) noBody⟩
    simpa only [next, List.foldl_cons, List.foldl_nil, collectInstruction] using out

private theorem collectCoreFunctions {functions : Array Function}
    (valid : ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, CoreFunction program d fn) :
    (collectRuntimeOps functions).toList.Nodup ∧
      (∀ op ∈ collectRuntimeOps functions, CoreRuntimeOp op) ∧
      ∀ fn ∈ functions, CoreBody program (fn.params ++ fn.locals).toList (· ∈ collectRuntimeOps functions) fn.body := by
  have go (fns : List Function) (facts : ∀ fn ∈ fns,
      CoreBody program (fn.params ++ fn.locals).toList (fun _ => True) fn.body)
      (state : Array RuntimeOp × Std.HashSet RuntimeOp) (ok : RuntimeIndexGood state) :
      let out := fns.foldl (fun s fn => fn.body.foldl collectInstruction s) state
      RuntimeIndexGood out ∧ (∀ op ∈ state.1, op ∈ out.1) ∧
        ∀ fn ∈ fns, CoreBody program (fn.params ++ fn.locals).toList (· ∈ out.1) fn.body := by
    induction fns generalizing state with
    | nil => exact ⟨ok, fun _ mem => mem, by simp⟩
    | cons fn rest ih =>
      obtain ⟨good, keeps, head⟩ := collectCoreBody (facts fn (by simp)) state ok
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

theorem CoreRuntimeOp.noClosureTarget {op : RuntimeOp} (valid : CoreRuntimeOp op) :
    op.closureTarget? = none := by cases valid <;> rfl

theorem CoreRuntimeOp.noClosureDescriptor {op : RuntimeOp} (valid : CoreRuntimeOp op) :
    op.closureDescriptor? = none := by cases valid <;> rfl

private theorem loweredExternals (source : CoreProgram program entryName) (canonical : CanonicalCoreProgram program) :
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

private theorem loweredFunctions (source : CoreProgram program entryName) (canonical : CanonicalCoreProgram program) :
    ∃ functions,
      program.decls.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok functions ∧
      functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name) ∧
      ∀ fn ∈ functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ CoreFunction program d fn := by
  have go (ds : List (LCNF.Decl .impure)) (members : ∀ d ∈ ds, d ∈ program.decls.toList) :
      ∃ (fns : List Function), ds.filterMapM (lowerDeclWithClosureCandidates program #[] none) = .ok fns ∧
        fns.map (·.name) = (ds.filter isCodeDecl).map (·.name) ∧
        ∀ fn ∈ fns, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ CoreFunction program d fn := by
    induction ds with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons d rest ih =>
      obtain ⟨fns, lowered, names, facts⟩ := ih (fun item mem => members item (List.mem_cons_of_mem _ mem))
      cases value : d.value with
      | extern _ => exact ⟨fns, by simp [lowerDeclWithClosureCandidates, value, lowered,
          Bind.bind, Except.bind, pure, Except.pure], by simpa [isCodeDecl, value] using names, facts⟩
      | code _ =>
        have present := members d (by simp)
        obtain ⟨fn, compiled, profile⟩ := lowerCoreDeclaration source canonical present value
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
structure CoreModule (program : ImpureProgram) (symbolic : Fir.Wasm.Module) : Prop where
  shape : symbolic = coreSymbolicModule program symbolic.functions
  names : symbolic.functions.toList.map (·.name) = (program.decls.toList.filter isCodeDecl).map (·.name)
  functions : ∀ fn ∈ symbolic.functions, ∃ d ∈ program.decls.toList, isCodeDecl d = true ∧ CoreFunction program d fn
  operationsUnique : symbolic.runtimeOperations.toList.Nodup
  operations : ∀ op ∈ symbolic.runtimeOperations, CoreRuntimeOp op
  bodies : ∀ fn ∈ symbolic.functions,
    CoreBody program (fn.params ++ fn.locals).toList (· ∈ symbolic.runtimeOperations) fn.body

/-- Exact, cache-free symbolic lowering, including the compiler's declaration
and first-use runtime import order. -/
theorem coreFragmentLowering (source : CoreProgram program entryName) (canonical : CanonicalCoreProgram program) :
    ∃ symbolic, lowerSupported program = .ok symbolic ∧ CoreModule program symbolic := by
  obtain ⟨fns, functions, names, facts⟩ := loweredFunctions source canonical
  obtain ⟨unique, operations, bodies⟩ := collectCoreFunctions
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
  simp only [lowerSupported, validateCoreSupported source canonical, lower, lowerWithClosureTargetFilter,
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

end FirBlueprint.Targets.CoreFragment
