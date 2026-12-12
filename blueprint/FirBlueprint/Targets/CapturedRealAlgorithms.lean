import FirBlueprint.Targets.CapturedObjectFamilyPrograms
import FirBlueprint.Targets.CountedRC

/-! Concrete execution of the unchanged final LCNF for the three source algorithms. -/

open Lean Lean.Compiler Elab Command
open Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open Fir.LeanIR.ImpureHygiene (paramIds codeBinders altsBinders declBinders)
open FirTalos (AdaptedModule)
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment (ScopedArgs ScopedArg CoreLet CoreCaseTable isCodeDecl ObjectConstructor)
open FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.ObjectFamilyRCFragment
open private CoreProgram CoreProgram.mk CoreProgram.declarations CoreDecl CoreCode
  CoreCode.rec CoreCode.casesOn checkDeclaration ObjectFamilyRCAnnotations
  checkAnnotations annotationsLet annotationsCases checkCoreProgram checkCoreProgram_iff uniqueParams
  constructorDescriptors from FirBlueprint.Targets.ObjectFamilyRCFragment
open private annotatedExprScoped annotationKind? checkLetAnnotation letAnnotation_kind annotation_isSome from FirBlueprint.Targets.ObjectFamilyCoreFragment
open private bindersUniqueOfNames from FirBlueprint.Targets.NatFragmentLowering
open private codeOf evalOne evalTwo natValue immediateRelated consInfo from FirBlueprint.Targets.CoreFragmentPreservation
open private alt_all targetMember ParameterABI parameterRows parameterKinds from FirBlueprint.Targets.CoreFragmentLowering
open private erasedOnlyParameterAux parameterAcceptsErasedForwardingAux
  erasedParameterTraversalFuel fvarForwardedToErasedParameterAux
  namedArgsForwardToErasedParameterAux letValueForwardsToErasedParameterAux
  fvarForwardedToErasedParameterAltAux from Fir.Wasm.Lower
open private CoreState CoreState.mk CoreState.related CoreState.objects CoreState.installed
  CoreState.clear CoreState.budget AllObjectFields.constructor ObjectWords ObjectWords.objects
  exampleInitial emptyExampleState from FirBlueprint.Targets.CoreFragmentUniversal
open private relatedWord from FirBlueprint.Targets.CoreFragmentPreservation
open private wideResult from FirBlueprint.Targets.CapturedObjectFamilyPrograms

namespace FirBlueprint.Targets.CapturedRealAlgorithms

def sourceListSum : (@& List Nat) → Nat
  | [] => 0
  | x :: xs => x + sourceListSum xs

run_cmd do
  let qualify := (`FirBlueprint.Targets.CapturedRealAlgorithms ++ ·)
  let artifact ← liftCoreM <| withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry ``sourceListSum
  let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact (qualify `capturedListSum) artifact
  for (program, entry, declaration) in #[
      (``capturedAffineNat, ``Nat.add, `affineAddDecl),
      (``capturedRecursiveLength, ``Nat.add, `lengthAddDecl),
      (qualify `capturedListSum, ``sourceListSum, `sumDecl),
      (qualify `capturedListSum, ``Nat.add, `sumAddDecl)] do
    liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations program entry (qualify declaration)
  addDeclarationRangesFromSyntax (qualify `capturedListSum) (← getRef)

section Admission
variable {program : ImpureProgram} {entry : Name} {scope : FirBlueprint.Contracts.CoreFragment.Scope}
variable {code : LCNF.Code .impure} {decl : LCNF.Decl .impure}
private theorem codeScope (valid : CoreCode program scope code)
    (typed : checkAnnotations code = true) (vars : List FVarId)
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
    obtain ⟨annotation, next⟩ := annotationsLet typed
    obtain ⟨_, kind⟩ := letAnnotation_kind annotation
    have annScoped := annotatedExprScoped vars kind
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
    simpa [Fir.LeanIR.ImpureHygiene.codeScoped, annScoped, scopedValue] using ih next (decl.fvarId :: vars) nextIds
  | @cases scope cases inScope table _ ih =>
    have typedBranches := annotationsCases typed
    have result : (annotationKind? cases.resultType).isSome = true := by
      rw [checkAnnotations, Bool.and_eq_true] at typed
      exact typed.1
    obtain ⟨_, kind⟩ := annotation_isSome result
    have annScoped := annotatedExprScoped vars kind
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
    simp [Fir.LeanIR.ImpureHygiene.codeScoped, annScoped, found, branches _ (fun alt member => ih alt member (typedBranches alt member) vars ids)]

  | inc occurs next ih =>
    have member := contains vars _ (ids ▸ occurs)
    have rest := ih (by simpa [checkAnnotations] using typed) vars ids
    simpa [Fir.LeanIR.ImpureHygiene.codeScoped, rest] using member
  | dec occurs next ih =>
    have member := contains vars _ (ids ▸ occurs)
    have rest := ih (by simpa [checkAnnotations] using typed) vars ids
    simpa [Fir.LeanIR.ImpureHygiene.codeScoped, rest] using member

private theorem checkedDeclarationHygiene (valid : CoreDecl program decl)
    (checked : checkDeclaration program decl = true) :
    Fir.LeanIR.ImpureHygiene.declHygienic decl = true := by
  have distinct := bindersUniqueOfNames valid.2.1
  cases value : decl.value with
  | extern _ =>
    rw [declBinders, value] at distinct
    simp only [checkDeclaration, value, Bool.and_eq_true, Array.all_eq_true', beq_iff_eq] at checked
    have params : decl.params.all (fun p =>
        Fir.LeanIR.ImpureHygiene.exprScoped (paramIds decl.params) p.type) = true :=
      Array.all_eq_true'.mpr fun p m => annotatedExprScoped _ (checked.2 p m)
    simp [Fir.LeanIR.ImpureHygiene.declHygienic, value, distinct, params, annotatedExprScoped _ checked.1]
  | code body =>
    rw [declBinders, value] at distinct
    simp only [checkDeclaration, value, Bool.and_eq_true, Array.all_eq_true'] at checked
    have validBody : CoreCode program { vars := (paramIds decl.params).map (·.name) } body := by
      simpa only [value] using valid.2.2
    have bodyScoped := codeScope validBody checked.2 (paramIds decl.params) rfl
    have params : decl.params.all (fun p =>
        Fir.LeanIR.ImpureHygiene.exprScoped (paramIds decl.params) p.type) = true :=
      Array.all_eq_true'.mpr fun p m =>
        let ⟨_, kind⟩ := annotation_isSome (checked.1.2 p m).1
        annotatedExprScoped _ kind
    obtain ⟨_, kind⟩ := annotation_isSome checked.1.1
    simp [Fir.LeanIR.ImpureHygiene.declHygienic, value, distinct, params, bodyScoped, annotatedExprScoped _ kind]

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

  | inc _ _ ih =>
    simpa [closureFlowSafeCode, reuseCapacitySafeCode] using ih
  | dec _ _ ih =>
    simpa [closureFlowSafeCode, reuseCapacitySafeCode] using ih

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
  | inc _ _ ih => simpa [fvarForwardedToErasedParameterAux] using ih
  | dec _ _ ih => simpa [fvarForwardedToErasedParameterAux] using ih

private theorem captureParametersRetained {program : ImpureProgram} {entry : Name}
    (source : CoreProgram program entry)
    (wide : ∀ decl ∈ program.decls.toList, ∀ p ∈ decl.params.toList,
      p.type = LCNF.ImpureType.tobject)
    {decl : LCNF.Decl .impure} (member : decl ∈ program.decls.toList)
    (param : LCNF.Param .impure) : erasedOnlyParameter program decl param = false := by
  have noSink (fuel : Nat) (visited : List (Name × Name)) (d : LCNF.Decl .impure)
      (mem : d ∈ program.decls.toList) (p : LCNF.Param .impure) (pm : p ∈ d.params.toList) :
      parameterAcceptsErasedForwardingAux program fuel visited d p = false := by
    induction fuel generalizing visited d p with
    | zero =>
      rw [parameterAcceptsErasedForwardingAux, wide d mem p pm]
      simp [erasedParameterSinkType_tobject, erasedParameterCarrierType, erasedOnlyParameterAux]
    | succ fuel ih =>
      have noPath : erasedOnlyParameterAux program (fuel + 1) visited d p = false := by
        cases value : d.value with
        | extern _ => simp [erasedOnlyParameterAux, value]
        | code body =>
          have valid : CoreCode program { vars := (paramIds d.params).map (·.name) } body :=
            by simpa only [value] using (CoreProgram.declarations source d mem).2.2
          have absent := noForwarding valid fuel ((d.name, p.fvarId.name) :: visited) p.fvarId
            (fun callee found parameter parameterMem => ih _ callee found parameter parameterMem)
          simp [erasedOnlyParameterAux, value, absent]
      rw [parameterAcceptsErasedForwardingAux, wide d mem p pm]
      simp [erasedParameterSinkType_tobject, noPath]
  cases value : decl.value with
  | extern _ => simp [erasedOnlyParameter, value]
  | code body =>
    have valid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
      by simpa only [value] using (CoreProgram.declarations source decl member).2.2
    simp [erasedOnlyParameter, value, fvarForwardedToErasedParameter,
      noForwarding valid _ [] param.fvarId (noSink _ [])]

private theorem captureSupported {program : ImpureProgram} {entry : Name}
    (source : CoreProgram program entry)
    (supported : ∀ decl ∈ program.decls.toList, supportedDecl program decl = true) :
    WasmSupported program := by
  simp only [WasmSupported, supportedProgram, closureFlowSafeProgram, reuseCapacitySafeProgram,
    Bool.and_eq_true, Array.all_eq_true']
  refine ⟨⟨fun d member => supported d (Array.mem_toList_iff.mpr member), ?_⟩, ?_⟩
  · intro d member
    have valid := (CoreProgram.declarations source d (Array.mem_toList_iff.mpr member)).2.2
    cases value : d.value with
    | extern _ => rfl
    | code body => exact (codeStaticSafety (by simpa only [value] using valid)).1 []
  · intro d member
    have valid := (CoreProgram.declarations source d (Array.mem_toList_iff.mpr member)).2.2
    cases value : d.value with
    | extern _ => rfl
    | code body => exact (codeStaticSafety (by simpa only [value] using valid)).2 []

private theorem captureParameterABI {program : ImpureProgram} {entry : Name}
    (source : CoreProgram program entry)
    (wide : ∀ decl ∈ program.decls.toList, ∀ p ∈ decl.params.toList,
      p.type = LCNF.ImpureType.tobject)
    {decl : LCNF.Decl .impure} (member : decl ∈ program.decls.toList) :
    ParameterABI program decl :=
  fun p occurs => ⟨wide decl member p occurs, captureParametersRetained source wide member p⟩
private theorem uniqueParamIds (distinct : ((paramIds decl.params).map (·.name)).Nodup) :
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
  simp [go _ distinct id member]

private theorem affineCore : CoreProgram capturedAffineNat ``sourceAffineNat := by
  refine CoreProgram.mk (by unfold Program.NamesUnique; decide +kernel) (List.nodup_singleton _)
    (by rw [affineDecl.findDecl]; rfl) ?_
  intro d member
  change d ∈ [affineDecl, affineAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | external <;> subst d <;> decide +kernel

private theorem affineParams : ∀ d ∈ capturedAffineNat.decls.toList, ∀ p ∈ d.params.toList,
    p.type = LCNF.ImpureType.tobject := by
  intro d member p pm
  change d ∈ [affineDecl, affineAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | external
  · subst d
    change p ∈ [affineDecl.params[0], affineDecl.params[1]] at pm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl <;> rfl
  · subst d
    change p ∈ [affineAddDecl.params[0], affineAddDecl.params[1]] at pm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl <;> rfl

private theorem lengthCore : CoreProgram capturedRecursiveLength ``sourceRecursiveLength := by
  refine CoreProgram.mk (by unfold Program.NamesUnique; decide +kernel) (List.nodup_singleton _)
    (by rw [recursiveLengthDecl.findDecl]; rfl) ?_
  intro d member
  change d ∈ [recursiveLengthDecl, lengthAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | external <;> subst d <;> decide +kernel

private theorem lengthParams : ∀ d ∈ capturedRecursiveLength.decls.toList, ∀ p ∈ d.params.toList,
    p.type = LCNF.ImpureType.tobject := by
  intro d member p pm
  change d ∈ [recursiveLengthDecl, lengthAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | external
  · subst d
    change p ∈ [recursiveLengthDecl.params[0]] at pm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pm
    subst p; rfl
  · subst d
    change p ∈ [lengthAddDecl.params[0], lengthAddDecl.params[1]] at pm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl <;> rfl

private theorem sumCore : CoreProgram capturedListSum ``sourceListSum := by
  refine CoreProgram.mk (by unfold Program.NamesUnique; decide +kernel) (List.nodup_singleton _)
    (by rw [sumDecl.findDecl]; rfl) ?_
  intro d member
  change d ∈ [sumDecl, sumAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | external <;> subst d <;> decide +kernel

private theorem sumParams : ∀ d ∈ capturedListSum.decls.toList, ∀ p ∈ d.params.toList,
    p.type = LCNF.ImpureType.tobject := by
  intro d member p pm
  change d ∈ [sumDecl, sumAddDecl] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | external
  · subst d
    change p ∈ [sumDecl.params[0]] at pm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pm
    subst p; rfl
  · subst d
    change p ∈ [sumAddDecl.params[0], sumAddDecl.params[1]] at pm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at pm
    rcases pm with rfl | rfl <;> rfl

private theorem externalSupported {d : LCNF.Decl .impure} {data : ExternAttrData}
    (valid : CoreDecl program d) (value : d.value = .extern data)
    (ann : checkDeclaration program d = true) (abi : ParameterABI program d)
    (known : abiTypeKnown d.type = true) : supportedDecl program d = true := by
  rw [supportedDecl, checkedDeclarationHygiene valid ann, uniqueParamIds (uniqueParams valid),
    known, (parameterRows abi).1, value]
  rfl

private theorem affineAdmission : ObjectFamilyRCProgram capturedAffineNat ``sourceAffineNat := by
  have mainMember : affineDecl ∈ capturedAffineNat.decls.toList := by
    change affineDecl ∈ [affineDecl, affineAddDecl]
    simp
  have addMember : affineAddDecl ∈ capturedAffineNat.decls.toList := by
    change affineAddDecl ∈ [affineDecl, affineAddDecl]
    simp
  have mainABI := captureParameterABI affineCore affineParams mainMember
  have addABI := captureParameterABI affineCore affineParams addMember
  have mainAnn : checkDeclaration capturedAffineNat affineDecl = true := by
    have kept := captureParametersRetained affineCore affineParams mainMember
    rw [checkDeclaration, affineDecl.body]
    have params : affineDecl.params = #[affineDecl.params[0], affineDecl.params[1]] := rfl
    rw [params]
    simp only [kept, Bool.not_false]
    decide +kernel
  have addAnn : checkDeclaration capturedAffineNat affineAddDecl = true := by decide +kernel
  have mainSupported : supportedDecl capturedAffineNat affineDecl = true := by
    have core := CoreProgram.declarations affineCore _ mainMember
    have rows : addSupportedDeclarationParams? capturedAffineNat affineDecl = some [(⟨.num `_uniq 2⟩, .tobject), (⟨.num `_uniq 1⟩, .tobject)] :=
      (parameterRows mainABI).1
    have addKinds : declarationParameterKinds? capturedAffineNat affineAddDecl = some #[.tobject, .tobject] :=
      parameterKinds addABI
    have known : abiTypeKnown affineDecl.type = true := rfl
    rw [supportedDecl, checkedDeclarationHygiene core mainAnn, uniqueParamIds (uniqueParams core),
      known, rows, affineDecl.body]
    change supportedCode capturedAffineNat [(⟨.num `_uniq 2⟩, .tobject), (⟨.num `_uniq 1⟩, .tobject)] (effectiveDeclarationResultKind? affineDecl) _ = true
    obtain ⟨kind, selected, object⟩ := wideResult (decl := affineDecl) rfl
    rw [selected]
    cases kind <;> cases object <;>
      simp [supportedCode, supportedCodeWithJoins, supportedLetDeclKind?, supportedNamedCall,
        supportedDeclarationArgumentKinds?, abiValueKind?, AbiKind.leanCompatible, AbiKind.refines,
        AbiKind.isObjectLike, AbiKind.acceptsLiteralInvariant, findLocalKind?, insertLocal,
        supportedArgKind?, Bind.bind, Option.bind, addKinds, affineAddDecl.findDecl,
        affineAddDecl.body] <;> decide +kernel
  have addSupported := externalSupported (CoreProgram.declarations affineCore _ addMember) affineAddDecl.body addAnn addABI rfl
  have checks : ∀ d ∈ capturedAffineNat.decls.toList,
      checkDeclaration capturedAffineNat d = true ∧ supportedDecl capturedAffineNat d = true := by
    intro d member
    change d ∈ [affineDecl, affineAddDecl] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨mainAnn, mainSupported⟩
    · exact ⟨addAnn, addSupported⟩
  exact ⟨affineCore, fun d member => (checks d member).1,
    captureSupported affineCore (fun d member => (checks d member).2)⟩

private theorem lengthAdmission : ObjectFamilyRCProgram capturedRecursiveLength ``sourceRecursiveLength := by
  have mainMember : recursiveLengthDecl ∈ capturedRecursiveLength.decls.toList := by
    change recursiveLengthDecl ∈ [recursiveLengthDecl, lengthAddDecl]
    simp
  have addMember : lengthAddDecl ∈ capturedRecursiveLength.decls.toList := by
    change lengthAddDecl ∈ [recursiveLengthDecl, lengthAddDecl]
    simp
  have mainABI := captureParameterABI lengthCore lengthParams mainMember
  have addABI := captureParameterABI lengthCore lengthParams addMember
  have mainAnn : checkDeclaration capturedRecursiveLength recursiveLengthDecl = true := by
    have kept := captureParametersRetained lengthCore lengthParams mainMember
    rw [checkDeclaration, recursiveLengthDecl.body]
    have params : recursiveLengthDecl.params = #[recursiveLengthDecl.params[0]] := rfl
    rw [params]
    simp only [kept, Bool.not_false]
    decide +kernel
  have addAnn : checkDeclaration capturedRecursiveLength lengthAddDecl = true := by decide +kernel
  have mainSupported : supportedDecl capturedRecursiveLength recursiveLengthDecl = true := by
    have core := CoreProgram.declarations lengthCore _ mainMember
    have rows : addSupportedDeclarationParams? capturedRecursiveLength recursiveLengthDecl = some [(⟨.num `_uniq 1⟩, .tobject)] :=
      (parameterRows mainABI).1
    have addKinds : declarationParameterKinds? capturedRecursiveLength lengthAddDecl = some #[.tobject, .tobject] :=
      parameterKinds addABI
    have mainKinds : declarationParameterKinds? capturedRecursiveLength recursiveLengthDecl = some #[.tobject] :=
      parameterKinds mainABI
    have known : abiTypeKnown recursiveLengthDecl.type = true := rfl
    rw [supportedDecl, checkedDeclarationHygiene core mainAnn, uniqueParamIds (uniqueParams core),
      known, rows, recursiveLengthDecl.body]
    change supportedCode capturedRecursiveLength [(⟨.num `_uniq 1⟩, .tobject)] (effectiveDeclarationResultKind? recursiveLengthDecl) _ = true
    obtain ⟨kind, selected, object⟩ := wideResult (decl := recursiveLengthDecl) rfl
    rw [selected]
    cases kind <;> cases object <;>
      simp [supportedCode, supportedCodeWithJoins, supportedAltsWithJoins, supportedLetDeclKind?,
        supportedNamedCall, supportedDeclarationArgumentKinds?, abiValueKind?, abiTypeKnown,
        LCNF.Cases.resultType, LCNF.Cases.discr, LCNF.Cases.alts, caseAltsNormalized,
        supportedCaseDiscriminatorMode?, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
        AbiKind.isObjectField, AbiKind.acceptsLiteralInvariant, resultKindCompatible,
        findLocalKind?, insertLocal, supportedArgKind?, Bind.bind, Option.bind,
        mainKinds, addKinds, recursiveLengthDecl.findDecl, lengthAddDecl.findDecl, recursiveLengthDecl.body,
        lengthAddDecl.body, selected] <;> decide +kernel
  have addSupported := externalSupported (CoreProgram.declarations lengthCore _ addMember) lengthAddDecl.body addAnn addABI rfl
  have checks : ∀ d ∈ capturedRecursiveLength.decls.toList,
      checkDeclaration capturedRecursiveLength d = true ∧ supportedDecl capturedRecursiveLength d = true := by
    intro d member
    change d ∈ [recursiveLengthDecl, lengthAddDecl] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨mainAnn, mainSupported⟩
    · exact ⟨addAnn, addSupported⟩
  exact ⟨lengthCore, fun d member => (checks d member).1,
    captureSupported lengthCore (fun d member => (checks d member).2)⟩

private theorem sumAdmission : ObjectFamilyRCProgram capturedListSum ``sourceListSum := by
  have mainMember : sumDecl ∈ capturedListSum.decls.toList := by
    change sumDecl ∈ [sumDecl, sumAddDecl]
    simp
  have addMember : sumAddDecl ∈ capturedListSum.decls.toList := by
    change sumAddDecl ∈ [sumDecl, sumAddDecl]
    simp
  have mainABI := captureParameterABI sumCore sumParams mainMember
  have addABI := captureParameterABI sumCore sumParams addMember
  have mainAnn : checkDeclaration capturedListSum sumDecl = true := by
    have kept := captureParametersRetained sumCore sumParams mainMember
    rw [checkDeclaration, sumDecl.body]
    have params : sumDecl.params = #[sumDecl.params[0]] := rfl
    rw [params]
    simp only [kept, Bool.not_false]
    decide +kernel
  have addAnn : checkDeclaration capturedListSum sumAddDecl = true := by decide +kernel
  have mainSupported : supportedDecl capturedListSum sumDecl = true := by
    have core := CoreProgram.declarations sumCore _ mainMember
    have rows : addSupportedDeclarationParams? capturedListSum sumDecl = some [(⟨.num `_uniq 1⟩, .tobject)] :=
      (parameterRows mainABI).1
    have addKinds : declarationParameterKinds? capturedListSum sumAddDecl = some #[.tobject, .tobject] :=
      parameterKinds addABI
    have mainKinds : declarationParameterKinds? capturedListSum sumDecl = some #[.tobject] :=
      parameterKinds mainABI
    have known : abiTypeKnown sumDecl.type = true := rfl
    rw [supportedDecl, checkedDeclarationHygiene core mainAnn, uniqueParamIds (uniqueParams core),
      known, rows, sumDecl.body]
    change supportedCode capturedListSum [(⟨.num `_uniq 1⟩, .tobject)] (effectiveDeclarationResultKind? sumDecl) _ = true
    obtain ⟨kind, selected, object⟩ := wideResult (decl := sumDecl) rfl
    rw [selected]
    cases kind <;> cases object <;>
      simp [supportedCode, supportedCodeWithJoins, supportedAltsWithJoins, supportedLetDeclKind?,
        supportedNamedCall, supportedDeclarationArgumentKinds?, abiValueKind?, abiTypeKnown,
        LCNF.Cases.resultType, LCNF.Cases.discr, LCNF.Cases.alts, caseAltsNormalized,
        supportedCaseDiscriminatorMode?, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
        AbiKind.isObjectField, AbiKind.acceptsLiteralInvariant, resultKindCompatible,
        findLocalKind?, insertLocal, supportedArgKind?, Bind.bind, Option.bind,
        mainKinds, addKinds, sumDecl.findDecl, sumAddDecl.findDecl, sumDecl.body,
        sumAddDecl.body, selected] <;> decide +kernel
  have addSupported := externalSupported (CoreProgram.declarations sumCore _ addMember) sumAddDecl.body addAnn addABI rfl
  have checks : ∀ d ∈ capturedListSum.decls.toList,
      checkDeclaration capturedListSum d = true ∧ supportedDecl capturedListSum d = true := by
    intro d member
    change d ∈ [sumDecl, sumAddDecl] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact ⟨mainAnn, mainSupported⟩
    · exact ⟨addAnn, addSupported⟩
  exact ⟨sumCore, fun d member => (checks d member).1,
    captureSupported sumCore (fun d member => (checks d member).2)⟩

end Admission

private abbrev CompilerAccepts (program : ImpureProgram) : Prop :=
  program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
  cachedDeclarationNames program = #[] ∧
  ∃ symbolic target hosts,
    lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
    FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts

theorem capturedAffineNat_acceptance : CompilerAccepts capturedAffineNat :=
  objectFamilyRCCompilerAcceptance affineAdmission

theorem capturedRecursiveLength_acceptance : CompilerAccepts capturedRecursiveLength :=
  objectFamilyRCCompilerAcceptance lengthAdmission

theorem capturedListSum_acceptance : CompilerAccepts capturedListSum :=
  objectFamilyRCCompilerAcceptance sumAdmission

/-- A finite list in the source heap. Constructor reads expose both fields.
The head is a natural in the same runtime as the rest of the list. -/
inductive EncodedNatList (runtime : RuntimeState) : Value → List Nat → Prop where
  | nil : EncodedNatList runtime (.object (.tagged 0)) []
  | cons (tag : getTag runtime input = .ok 1)
      (head : getObjectField runtime input 0 = .ok headValue)
      (tail : getObjectField runtime input 1 = .ok tailValue)
      (natural : NatArgument runtime headValue n)
      (rest : EncodedNatList runtime tailValue ns) :
      EncodedNatList runtime input (n :: ns)

/-- The captured length case split tests only tags zero and one.
The nonempty branch projects just the tail. -/
inductive LengthSpine (s : RuntimeState) : Value → Nat → Prop where
  | nil (tag : getTag s input = .ok 0) : LengthSpine s input 0
  | cons (tag : getTag s input = .ok 1) (tail : getObjectField s input 1 = .ok rest)
      (next : LengthSpine s rest n) : LengthSpine s input (n + 1)

theorem EncodedNatList.toSpine {runtime input xs}
    (list : EncodedNatList runtime input xs) : LengthSpine runtime input xs.length := by
  induction list with
  | nil => exact .nil rfl
  | cons tag _ tail _ _ rest => exact .cons tag tail rest

/-- The sum case split accepts any terminal with tag zero. Each
nonempty node needs a natural head as well as a readable tail. -/
inductive SumSpine (runtime : RuntimeState) : Value → List Nat → Prop where
  | nil (tag : getTag runtime input = .ok 0) : SumSpine runtime input []
  | cons (tag : getTag runtime input = .ok 1)
      (head : getObjectField runtime input 0 = .ok headValue)
      (tail : getObjectField runtime input 1 = .ok tailValue)
      (natural : NatArgument runtime headValue n)
      (rest : SumSpine runtime tailValue ns) :
      SumSpine runtime input (n :: ns)

theorem EncodedNatList.toSumSpine {runtime input xs}
    (list : EncodedNatList runtime input xs) : SumSpine runtime input xs := by
  induction list with
  | nil => exact .nil rfl
  | cons tag head tail natural _ rest => exact .cons tag head tail natural rest

theorem SumSpine.toSpine {runtime input xs}
    (list : SumSpine runtime input xs) : LengthSpine runtime input xs.length := by
  induction list with
  | nil tag => exact .nil tag
  | cons tag _ tail _ _ rest => exact .cons tag tail rest

private abbrev CellsBefore (runtime : RuntimeState) : Prop :=
  ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation

/-- Temporary allocation and release preserve every cell from the caller.
Locations never get reused, even when a temporary's reference count reaches zero. -/
private structure RuntimeExtension (before after : RuntimeState) : Prop where
  next : before.nextLocation ≤ after.nextLocation
  lookup : ∀ location, location < before.nextLocation →
    findCell? after.heap location = findCell? before.heap location

private theorem RuntimeExtension.refl (runtime : RuntimeState) : RuntimeExtension runtime runtime :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem RuntimeExtension.trans {a b c : RuntimeState}
    (first : RuntimeExtension a b) (second : RuntimeExtension b c) : RuntimeExtension a c :=
  ⟨Nat.le_trans first.next second.next, fun _ below =>
    (second.lookup _ (Nat.lt_of_lt_of_le below first.next)).trans (first.lookup _ below)⟩

private theorem RuntimeExtension.live {before after : RuntimeState} {location : Location}
    {cell : HeapCell} (frame : RuntimeExtension before after)
    (fresh : CellsBefore before) (found : getLiveCell before location = .ok cell) :
    getLiveCell after location = .ok cell := by
  have hit := (Fir.LeanIR.Passes.ElimDead.getLiveCell_spec found).1
  simpa only [getLiveCell, frame.lookup _ (fresh _ _ hit)] using found

private theorem RuntimeExtension.natural {before after : RuntimeState} {value : Value} {n : Nat}
    (frame : RuntimeExtension before after) (fresh : CellsBefore before)
    (input : NatArgument before value n) : NatArgument after value n := by
  cases input with
  | tagged payload => exact .tagged payload
  | heap location cell n found kind => exact .heap location cell n (frame.live fresh found) kind

private def naturalCell (n : Nat) : HeapCell := { object := .natural n }

/-- An intermediate natural is immediate in the source or a fresh, count-one
allocation. The concrete relation may promote source immediates to heap words. -/
private inductive TemporaryNat (floor : Location) (runtime : RuntimeState) : Value → Nat → Prop where
  | tagged (payload : UInt64) : TemporaryNat floor runtime (.object (.tagged payload)) payload.toNat
  | allocated (above : floor ≤ location)
      (live : getLiveCell runtime location = .ok (naturalCell number)) :
      TemporaryNat floor runtime (.object (.heap location)) number

private theorem TemporaryNat.argument {floor : Location} {runtime : RuntimeState} {value : Value}
    {n : Nat} (temporary : TemporaryNat floor runtime value n) : NatArgument runtime value n := by
  cases temporary with
  | tagged payload => exact .tagged payload
  | allocated _ live => exact .heap _ _ _ live rfl

private theorem TemporaryNat.transport {floor : Location} {before after : RuntimeState}
    {value : Value} {n : Nat} (temporary : TemporaryNat floor before value n)
    (live : ∀ {location cell}, value = .object (.heap location) →
      getLiveCell before location = .ok cell → getLiveCell after location = .ok cell) :
    TemporaryNat floor after value n := by
  cases temporary with
  | tagged payload => exact .tagged payload
  | allocated above found => exact .allocated above (live rfl found)

private theorem TemporaryNat.afterExtension {floor : Location} {before after : RuntimeState}
    {value : Value} {n : Nat} (temporary : TemporaryNat floor before value n)
    (fresh : CellsBefore before) (frame : RuntimeExtension before after) :
    TemporaryNat floor after value n :=
  temporary.transport fun _ => frame.live fresh

private theorem TemporaryNat.lowerFloor {floor other : Location} {runtime : RuntimeState}
    {value : Value} {n : Nat} (temporary : TemporaryNat floor runtime value n) (le : other ≤ floor) :
    TemporaryNat other runtime value n := by
  cases temporary with
  | tagged payload => exact .tagged payload
  | allocated above found => exact .allocated (Nat.le_trans le above) found

private theorem literalExtension (runtime : RuntimeState) (n : Nat) :
    RuntimeExtension runtime (literal runtime (.nat n)).1 := by
  rw [literal]
  split
  · exact .refl _
  · refine ⟨Nat.le_succ _, fun location below => ?_⟩
    simp [alloc, findCell?, Nat.ne_of_gt below]

private theorem literalFresh (runtime : RuntimeState) (n : Nat) (fresh : CellsBefore runtime) :
    CellsBefore (literal runtime (.nat n)).1 := by
  rw [literal]
  split
  · exact fresh
  · intro loc cell found
    by_cases same : runtime.nextLocation = loc
    · simp [alloc, ← same]
    · have old : findCell? runtime.heap loc = some cell := by simpa [alloc, findCell?, same] using found
      exact Nat.lt_succ_of_lt (fresh _ _ old)

private theorem literalTemporary (runtime : RuntimeState) (n : Nat) :
    TemporaryNat runtime.nextLocation (literal runtime (.nat n)).1 (literal runtime (.nat n)).2 n := by
  rw [literal]
  split
  · rename_i fits
    have size : n < UInt64.size := Nat.lt_of_le_of_lt fits (by decide)
    simpa [UInt64.toNat_ofNat, Nat.mod_eq_of_lt size] using
      (TemporaryNat.tagged (floor := runtime.nextLocation) (runtime := runtime) (UInt64.ofNat n))
  · exact .allocated (Nat.le_refl _) (by simp [alloc, getLiveCell, findCell?, naturalCell])

private theorem additionExtension (runtime : RuntimeState) (left right : Value) (n : Nat) :
    RuntimeExtension runtime (NatFragment.additionRuntime runtime left right n) :=
  ⟨(literalExtension runtime n).next, (literalExtension runtime n).lookup⟩

private theorem additionFresh (runtime : RuntimeState) (left right : Value) (n : Nat)
    (fresh : CellsBefore runtime) :
    CellsBefore (NatFragment.additionRuntime runtime left right n) :=
  literalFresh runtime n fresh

private theorem additionTemporary (runtime : RuntimeState) (left right : Value) (n : Nat) :
    TemporaryNat runtime.nextLocation (NatFragment.additionRuntime runtime left right n)
      (literal runtime (.nat n)).2 n := by
  exact (literalTemporary runtime n).transport (by intros; assumption)

private structure ReleaseFrame (before after : RuntimeState) (discarded : Value) : Prop where
  next : after.nextLocation = before.nextLocation
  lookup : ∀ location, discarded ≠ .object (.heap location) →
    findCell? after.heap location = findCell? before.heap location
  input : ∀ location cell, findCell? after.heap location = some cell →
    ∃ prior, findCell? before.heap location = some prior

private theorem ReleaseFrame.fresh {before after : RuntimeState} {discarded : Value}
    (frame : ReleaseFrame before after discarded) (prior : CellsBefore before) : CellsBefore after := by
  intro loc cell found
  obtain ⟨_, hit⟩ := frame.input loc cell found
  simpa only [frame.next] using prior _ _ hit

private theorem ReleaseFrame.live {before after : RuntimeState} {discarded : Value}
    {location : Location} {cell : HeapCell} (frame : ReleaseFrame before after discarded)
    (different : discarded ≠ .object (.heap location))
    (found : getLiveCell before location = .ok cell) : getLiveCell after location = .ok cell := by
  simpa only [getLiveCell, frame.lookup _ different] using found

private theorem TemporaryNat.release {floor : Location} {before : RuntimeState}
    {value : Value} {n : Nat} (temporary : TemporaryNat floor before value n) :
    ∃ after, decValue before value 1 true = .ok after ∧ ReleaseFrame before after value ∧
      ∀ location, location < floor →
        findCell? after.heap location = findCell? before.heap location := by
  cases temporary with
  | tagged payload => exact ⟨_, rfl, ⟨rfl, fun _ _ => rfl, fun _ cell hit => ⟨cell, hit⟩⟩, fun _ _ => rfl⟩
  | @allocated location n above live =>
    let freed := { naturalCell n with rc := 0, live := false }
    have found := (Fir.LeanIR.Passes.ElimDead.getLiveCell_spec live).1
    obtain ⟨after, updated, released, frame, _, next, _, _, _⟩ :=
      Fir.LeanIR.Impure.setCell_spec_of_find before location (naturalCell n) freed found
    have dec : decValue before (.object (.heap location)) 1 true = .ok after := by
      change (decLocation before location >>= fun r => Except.ok r) = .ok after
      rw [decLocation, decLocationFuel]
      simp [live, naturalCell, HeapObject.ownedValues, Bind.bind, Except.bind, pure, Except.pure]
      rw [show setCell before location { object := .natural n, rc := 0, live := false } =
        .ok after from updated]
    refine ⟨after, dec, ⟨next, ?_, ?_⟩, ?_⟩
    · intro other different
      exact frame other (fun eq => different (by rw [eq]))
    · intro other cell hit
      by_cases eq : other = location
      · subst other
        exact ⟨_, found⟩
      · exact ⟨_, (frame other eq) ▸ hit⟩
    · intro other below
      exact frame other (Nat.ne_of_lt (Nat.lt_of_lt_of_le below above))

private theorem ReleaseFrame.extension {before allocated after : RuntimeState} {discarded : Value}
    (prior : RuntimeExtension before allocated) (frame : ReleaseFrame allocated after discarded)
    (lookup : ∀ loc, loc < before.nextLocation →
      findCell? after.heap loc = findCell? allocated.heap loc) : RuntimeExtension before after :=
  ⟨frame.next.symm ▸ prior.next, fun loc below => (lookup loc below).trans (prior.lookup loc below)⟩

private theorem TemporaryNat.survivesRelease {firstFloor releaseFloor : Location} {before after : RuntimeState}
    {discarded retained : Value} {a b : Nat}
    (first : TemporaryNat firstFloor before retained a)
    (second : TemporaryNat releaseFloor before discarded b)
    (frame : ReleaseFrame before after discarded)
    (below : ∀ location, retained = .object (.heap location) → location < releaseFloor) :
    TemporaryNat firstFloor after retained a := by
  apply first.transport
  intro loc cell eq found
  apply frame.live _ found
  intro clash
  cases second with
  | tagged => cases clash
  | allocated above _ =>
    cases clash
    exact (Nat.not_lt_of_ge above) (below _ eq)

private theorem TemporaryNat.heapBelow {floor : Location} {runtime : RuntimeState}
    {value : Value} {n : Nat} (temporary : TemporaryNat floor runtime value n)
    (fresh : CellsBefore runtime) :
    ∀ location, value = .object (.heap location) → location < runtime.nextLocation := by
  intro location eq
  cases temporary with
  | tagged => cases eq
  | allocated _ found =>
    cases eq
    exact fresh _ _ (Fir.LeanIR.Passes.ElimDead.getLiveCell_spec found).1

private theorem TemporaryNat.survivesOlderRelease {floor : Location} {before after : RuntimeState}
    {discarded retained : Value} {n : Nat}
    (temporary : TemporaryNat floor before retained n) (frame : ReleaseFrame before after discarded)
    (below : ∀ location, discarded = .object (.heap location) → location < floor) :
    TemporaryNat floor after retained n := by
  cases temporary with
  | tagged payload => exact .tagged payload
  | allocated above found =>
    refine .allocated above (frame.live ?_ found)
    exact fun eq => (Nat.not_lt_of_ge above) (below _ eq)

/-- Exact concrete allocation charge of the three additions and the literal. -/
def affineBytes (a b : Nat) : Nat :=
  naturalAllocationBytes (a + b) +
    (naturalAllocationBytes 1 +
      (naturalAllocationBytes (a + 1) + naturalAllocationBytes ((a + b) + (a + 1))))

private theorem affineSource {runtime : RuntimeState} {av bv : Value} {a b : Nat}
    (aInput : NatArgument runtime av a) (bInput : NatArgument runtime bv b)
    (fresh : CellsBefore runtime) :
    ∃ final result, NatArgument final result ((a + b) + (a + 1)) ∧
      CountedRC capturedAffineNat runtime
        (bind (bind [] affineDecl.params[0].fvarId av) affineDecl.params[1].fvarId bv)
        (codeOf affineDecl) final result (affineBytes a b) 13 := by
  let first := NatFragment.additionRuntime runtime av bv (a + b)
  let firstValue := (literal runtime (.nat (a + b))).2
  let one := (literal first (.nat 1)).1
  let oneValue := (literal first (.nat 1)).2
  let second := NatFragment.additionRuntime one av oneValue (a + 1)
  let secondValue := (literal one (.nat (a + 1))).2
  let combined := NatFragment.additionRuntime second firstValue secondValue ((a + b) + (a + 1))
  let result := (literal second (.nat ((a + b) + (a + 1)))).2
  have firstFresh : CellsBefore first := additionFresh _ _ _ _ fresh
  have oneFresh : CellsBefore one := literalFresh _ _ firstFresh
  have secondFresh : CellsBefore second := additionFresh _ _ _ _ oneFresh
  have firstToOne : RuntimeExtension first one := literalExtension _ _
  have oneToSecond : RuntimeExtension one second := additionExtension _ _ _ _
  have secondToCombined : RuntimeExtension second combined := additionExtension _ _ _ _
  have firstTemp := additionTemporary runtime av bv (a + b)
  have firstAtSecond := firstTemp.afterExtension firstFresh (firstToOne.trans oneToSecond)
  have secondTemp := additionTemporary one av oneValue (a + 1)
  have firstAtCombined := firstAtSecond.afterExtension secondFresh secondToCombined
  have secondAtCombined := secondTemp.afterExtension secondFresh secondToCombined
  have resultTemp := additionTemporary second firstValue secondValue ((a + b) + (a + 1))
  obtain ⟨releasedSecond, decSecond, frameSecond, _⟩ := secondAtCombined.release
  have firstAtReleased := firstAtCombined.survivesRelease secondAtCombined frameSecond
    (fun loc eq => Nat.lt_of_lt_of_le (firstTemp.heapBelow firstFresh loc eq) firstToOne.next)
  obtain ⟨final, decFirst, frameFirst, _⟩ := firstAtReleased.release
  have resultAtReleased :=
    resultTemp.survivesOlderRelease frameSecond (secondTemp.heapBelow secondFresh)
  have resultAtFinal :=
    resultAtReleased.survivesOlderRelease frameFirst (firstAtSecond.heapBelow secondFresh)
  refine ⟨final, result, resultAtFinal.argument, ?_⟩
  have aOne : NatArgument one av a :=
    ((additionExtension runtime av bv (a + b)).trans firstToOne).natural fresh aInput
  have oneArg : NatArgument one oneValue 1 := NatFragment.literalNatArgument first 1
  refine .add (target := affineAddDecl) rfl (evalTwo rfl rfl) affineAddDecl.findDecl rfl rfl
    aInput bInput (.literal (n := 1) rfl ?_)
  refine .add (target := affineAddDecl) rfl (evalTwo rfl rfl) affineAddDecl.findDecl rfl rfl
    aOne oneArg ?_
  exact .add (target := affineAddDecl) rfl (evalTwo rfl rfl) affineAddDecl.findDecl rfl rfl
    firstAtSecond.argument secondTemp.argument
      (.dec rfl decSecond (.dec rfl decFirst (.ret (lookup_bind_self ..))))

/-- Allocation charge along the captured recursive length body. -/
def lengthBytes : List Nat → Nat
  | [] => naturalAllocationBytes 0
  | _ :: xs => lengthBytes xs + (naturalAllocationBytes 1 + naturalAllocationBytes (xs.length + 1))

/-- The length charge depends only on the number of tail projections. -/
def spineBytes : Nat → Nat
  | 0 => naturalAllocationBytes 0
  | n + 1 => spineBytes n + (naturalAllocationBytes 1 + naturalAllocationBytes (n + 1))

theorem lengthBytes_eq (xs : List Nat) : lengthBytes xs = spineBytes xs.length := by
  induction xs <;> simp_all [lengthBytes, spineBytes]

/-- Allocation charge along the captured recursive sum body. -/
def sumBytes : List Nat → Nat
  | [] => naturalAllocationBytes 0
  | x :: xs => sumBytes xs + naturalAllocationBytes (x + xs.sum)

private theorem spineSource {runtime : RuntimeState} {input : Value} {size : Nat}
    (encoded : LengthSpine runtime input size) (fresh : CellsBefore runtime) :
    ∃ final result, RuntimeExtension runtime final ∧ CellsBefore final ∧
      TemporaryNat runtime.nextLocation final result size ∧
      CountedRC capturedRecursiveLength runtime [(recursiveLengthDecl.params[0].fvarId, input)]
        (codeOf recursiveLengthDecl) final result (spineBytes size) (11 * size + 3) := by
  induction encoded with
  | nil tag =>
    exact ⟨runtime, .object (.tagged 0), .refl _, fresh, .tagged 0,
      .caseOf ⟨_, 0, rfl, tag, rfl⟩ (.literal (n := 0) rfl (.ret (lookup_bind_self ..)))⟩
  | @cons input tailValue n tag tail rest ih =>
    obtain ⟨middle, count, extension, middleFresh, countTemp, recursive⟩ := ih
    let one := (literal middle (.nat 1)).1
    let oneValue := (literal middle (.nat 1)).2
    let added := NatFragment.additionRuntime one count oneValue (n + 1)
    let result := (literal one (.nat (n + 1))).2
    have middleToOne : RuntimeExtension middle one := literalExtension _ _
    have oneFresh : CellsBefore one := literalFresh _ _ middleFresh
    have oneToAdded : RuntimeExtension one added := additionExtension _ _ _ _
    have addedFresh : CellsBefore added := additionFresh _ _ _ _ oneFresh
    have countAtOne := countTemp.afterExtension middleFresh middleToOne
    have countAtAdded := countAtOne.afterExtension oneFresh oneToAdded
    obtain ⟨final, released, frame, old⟩ := countAtAdded.release
    have kept := (additionTemporary one count oneValue (n + 1)).survivesOlderRelease
      frame (countAtOne.heapBelow oneFresh)
    have preFinal := (extension.trans middleToOne).trans oneToAdded
    refine ⟨final, result, frame.extension preFinal old, frame.fresh addedFresh,
      kept.lowerFloor (extension.trans middleToOne).next, ?_⟩
    refine .caseOf ⟨_, 1, rfl, tag, rfl⟩ (.proj rfl rfl tail ?_)
    refine .call (ticks := 6) (target := recursiveLengthDecl) rfl (evalOne rfl) recursiveLengthDecl.findDecl
      rfl (by decide +kernel) rfl recursive (.literal (n := 1) rfl ?_)
    exact .add (target := lengthAddDecl) rfl (evalTwo rfl rfl) lengthAddDecl.findDecl rfl rfl
      countAtOne.argument (NatFragment.literalNatArgument middle 1)
      (.dec rfl released (.ret (lookup_bind_self ..)))

private theorem lengthSource {runtime : RuntimeState} {input : Value} {xs : List Nat}
    (encoded : EncodedNatList runtime input xs) (fresh : CellsBefore runtime) :
    ∃ final result, RuntimeExtension runtime final ∧ CellsBefore final ∧
      TemporaryNat runtime.nextLocation final result xs.length ∧
      CountedRC capturedRecursiveLength runtime [(recursiveLengthDecl.params[0].fvarId, input)]
        (codeOf recursiveLengthDecl) final result (lengthBytes xs) (11 * xs.length + 3) := by
  rw [lengthBytes_eq]
  exact spineSource encoded.toSpine fresh

private theorem sumSpineSource {runtime : RuntimeState} {input : Value} {xs : List Nat}
    (encoded : SumSpine runtime input xs) (fresh : CellsBefore runtime) :
    ∃ final result, RuntimeExtension runtime final ∧ CellsBefore final ∧
      TemporaryNat runtime.nextLocation final result xs.sum ∧
      CountedRC capturedListSum runtime [(sumDecl.params[0].fvarId, input)]
        (codeOf sumDecl) final result (sumBytes xs) (11 * xs.length + 3) := by
  induction encoded with
  | nil tag =>
    exact ⟨runtime, .object (.tagged 0), .refl _, fresh, .tagged 0,
      .caseOf ⟨_, 0, rfl, tag, rfl⟩ (.literal (n := 0) rfl (.ret (lookup_bind_self ..)))⟩
  | @cons input headValue tailValue n ns tag head tail natural rest ih =>
    obtain ⟨middle, count, extension, middleFresh, countTemp, recursive⟩ := ih
    let added := NatFragment.additionRuntime middle headValue count (n + ns.sum)
    let result := (literal middle (.nat (n + ns.sum))).2
    have middleToAdded : RuntimeExtension middle added := additionExtension _ _ _ _
    have addedFresh : CellsBefore added := additionFresh _ _ _ _ middleFresh
    have countAtAdded := countTemp.afterExtension middleFresh middleToAdded
    obtain ⟨final, released, frame, old⟩ := countAtAdded.release
    have kept := (additionTemporary middle headValue count (n + ns.sum)).survivesOlderRelease
      frame (countTemp.heapBelow middleFresh)
    refine ⟨final, result, frame.extension (extension.trans middleToAdded) old,
      frame.fresh addedFresh, kept.lowerFloor extension.next, ?_⟩
    refine .caseOf ⟨_, 1, rfl, tag, rfl⟩ (.proj rfl rfl head (.proj rfl rfl tail ?_))
    refine .call (ticks := 5) (target := sumDecl) rfl (evalOne rfl) sumDecl.findDecl rfl
      (by decide +kernel) rfl recursive ?_
    exact .add (target := sumAddDecl) rfl (evalTwo rfl rfl) sumAddDecl.findDecl rfl rfl
      (extension.natural fresh natural) countTemp.argument
      (.dec rfl released (.ret (lookup_bind_self ..)))

private theorem sumSource {runtime : RuntimeState} {input : Value} {xs : List Nat}
    (encoded : EncodedNatList runtime input xs) (fresh : CellsBefore runtime) :
    ∃ final result, RuntimeExtension runtime final ∧ CellsBefore final ∧
      TemporaryNat runtime.nextLocation final result xs.sum ∧
      CountedRC capturedListSum runtime [(sumDecl.params[0].fvarId, input)]
        (codeOf sumDecl) final result (sumBytes xs) (11 * xs.length + 3) :=
  sumSpineSource encoded.toSumSpine fresh

/-- A successful concrete export returns a related value representing the given
natural. In particular the result may occupy a natural-number heap object. -/
def ReturnsNatural (target : AdaptedModule) (hosts : ResolvedHosts) (entry : Name)
    (initial : Wasm.Store Host) (arguments : List Wasm.Value) (natural : Nat) : Prop :=
  ∃ final result, NatArgument final result natural ∧
    ConcreteExportTerminatesWith hosts.env target.wasmModule entry.toString initial arguments
      (RefinedReturnPost final result .tobject [])

/-- The captured affine body computes the stated result for arbitrary natural
operands represented in a related initial heap with the required allocation budget. -/
theorem capturedAffineNat_preservation :
    ∃ symbolic target hosts,
      lowerSupported capturedAffineNat = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ (a b : Nat) {runtime : RuntimeState} {initial : Wasm.Store Host}
        {witness : RefinementWitness} {av bv : Value} {aw bw : Word32},
        NatArgument runtime av a →
        NatArgument runtime bv b →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        AllObjectFields runtime →
        initial.host.closureDescriptors = witness.closureDescriptors →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        ValueRel witness .tobject (.word32 aw) av →
        ValueRel witness .tobject (.word32 bw) bv →
        initial.host.runtime.heap.AddressSpaceBudget (affineBytes a b) →
        ReturnsNatural target hosts ``sourceAffineNat initial
          [physicalOfLane (.word32 bw), physicalOfLane (.word32 aw)] ((a + b) + (a + 1)) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    objectFamilyRCUniversalPreservation affineAdmission
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro a b runtime initial witness av bv aw bw aInput bInput related fields descriptors installed clear
    aWord bWord budget
  obtain ⟨final, result, decoded, trace⟩ := affineSource aInput bInput related.heap.locationsBeforeNext
  exact ⟨final, result, decoded, preserves related fields descriptors installed clear
    (.cons aWord (.cons bWord .nil)) budget affineDecl.findDecl affineDecl.body rfl trace.execution⟩

/-- The actual recursive length export returns the length of every related
finite list encoding with the required allocation budget. -/
theorem capturedRecursiveLength_preservation :
    ∃ symbolic target hosts,
      lowerSupported capturedRecursiveLength = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ (xs : List Nat) {runtime : RuntimeState} {initial : Wasm.Store Host}
        {witness : RefinementWitness} {input : Value} {word : Word32},
        EncodedNatList runtime input xs →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        AllObjectFields runtime →
        initial.host.closureDescriptors = witness.closureDescriptors →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        ValueRel witness .tobject (.word32 word) input →
        initial.host.runtime.heap.AddressSpaceBudget (lengthBytes xs) →
        ReturnsNatural target hosts ``sourceRecursiveLength initial [physicalOfLane (.word32 word)] xs.length := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    objectFamilyRCUniversalPreservation lengthAdmission
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro xs runtime initial witness input word encoded related fields descriptors installed clear operand budget
  obtain ⟨final, result, _, _, natural, trace⟩ := lengthSource encoded related.heap.locationsBeforeNext
  exact ⟨final, result, natural.argument, preserves related fields descriptors installed clear
    (.cons operand .nil) budget recursiveLengthDecl.findDecl recursiveLengthDecl.body rfl trace.execution⟩

/-- The actual recursive sum export returns the sum of every related finite
list of naturals with the required allocation budget. -/
theorem capturedListSum_preservation :
    ∃ symbolic target hosts,
      lowerSupported capturedListSum = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ (xs : List Nat) {runtime : RuntimeState} {initial : Wasm.Store Host}
        {witness : RefinementWitness} {input : Value} {word : Word32},
        EncodedNatList runtime input xs →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        AllObjectFields runtime →
        initial.host.closureDescriptors = witness.closureDescriptors →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        ValueRel witness .tobject (.word32 word) input →
        initial.host.runtime.heap.AddressSpaceBudget (sumBytes xs) →
        ReturnsNatural target hosts ``sourceListSum initial [physicalOfLane (.word32 word)] xs.sum := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    objectFamilyRCUniversalPreservation sumAdmission
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro xs runtime initial witness input word encoded related fields descriptors installed clear operand budget
  obtain ⟨final, result, _, _, natural, trace⟩ := sumSource encoded related.heap.locationsBeforeNext
  exact ⟨final, result, natural.argument, preserves related fields descriptors installed clear
    (.cons operand .nil) budget sumDecl.findDecl sumDecl.body rfl trace.execution⟩

private def fixtureInput : List Nat → Value
  | [] => natValue 0
  | _ :: xs => .object (.heap xs.length)

private def fixtureRuntime : List Nat → RuntimeState
  | [] => {}
  | n :: ns => semanticConstructorResult (fixtureRuntime ns) consInfo #[natValue n, fixtureInput ns]

private theorem fixtureNext (xs : List Nat) : (fixtureRuntime xs).nextLocation = xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp [fixtureRuntime, semanticConstructorResult, ih]

private def fixtureBytes : List Nat → Nat
  | [] => 0
  | _ :: xs => fixtureBytes xs + constructorAllocationBytes consInfo

private theorem relatedFixture (xs : List Nat) (small : ∀ n ∈ xs, n ≤ maxImmediatePayload)
    {reserve : Nat}
    (capacity : exampleInitial.host.runtime.heap.AddressSpaceBudget (fixtureBytes xs + reserve)) :
    ∃ (store : Wasm.Store Host) (witness : RefinementWitness) (word : Word32),
      CoreState (fixtureRuntime xs) store witness reserve ∧
      store.host.closureDescriptors = witness.closureDescriptors ∧
      ValueRel witness .tobject (.word32 word) (fixtureInput xs) := by
  induction xs generalizing reserve with
  | nil =>
    exact ⟨exampleInitial, initialWitness #[] #[], _,
      emptyExampleState (by simpa [fixtureBytes] using capacity), rfl,
      immediateRelated _ (n := 0) (by decide)⟩
  | cons n ns ih =>
    obtain ⟨initial, witness, tailWord, state, descriptors, tailRelated⟩ :=
      ih (fun m mem => small m (List.mem_cons_of_mem _ mem))
        (reserve := constructorAllocationBytes consInfo + reserve)
        (by simpa [fixtureBytes, Nat.add_assoc] using capacity)
    let fields := #[natValue n, fixtureInput ns]
    have layout : ObjectConstructor consInfo fields.size :=
      show ObjectConstructor consInfo 2 by decide +kernel
    have nonempty : ¬ ((consInfo.size = 0 ∧ consInfo.usize = 0) ∧ consInfo.ssize = 0) := by decide +kernel
    have operands : ObjectWords witness [_, tailWord] fields.toList :=
      .cons (immediateRelated _ (small n (by simp))) (.cons tailRelated .nil)
    obtain ⟨after, word, post, middle, value, allocated, invoked, related, represented,
      extension, installed, clear, budget⟩ :=
      constructorHostStep (fieldKinds := #[.tobject, .tobject]) (CoreState.related state)
        layout rfl operands (CoreState.budget state) (Nat.le_add_right ..)
    have wf := AllObjectFields.constructor (CoreState.objects state)
      (fun v mem => ObjectWords.objects operands v (Array.mem_toList_iff.mpr mem)) allocated
    rw [allocCtor_nonempty_eq _ _ _ layout.2.1.symm nonempty] at allocated
    cases allocated
    rw [Nat.add_sub_cancel_left] at budget
    refine ⟨after, post, word, CoreState.mk related wf (installed.trans (CoreState.installed state))
      clear budget, ?_, ?_⟩
    · exact (constructorDescriptors (kind := .tobject) invoked).trans
        (descriptors.trans extension.closureDescriptors.symm)
    · simpa only [fixtureInput, fixtureNext] using relatedWord represented

/-- The captured recursive length export runs on the concrete encoding of
`[7, 5]` and returns 2. -/
theorem capturedRecursiveLength_two :
    ∃ (symbolic : Fir.Wasm.Module) (target : AdaptedModule) (hosts : ResolvedHosts)
      (initial : Wasm.Store Host) (word : Word32) (witness : RefinementWitness),
      lowerSupported capturedRecursiveLength = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ConcreteRuntimeRel initial.host.runtime witness (fixtureRuntime [7, 5]) ∧
      ValueRel witness .tobject (.word32 word) (fixtureInput [7, 5]) ∧
      ReturnsNatural target hosts ``sourceRecursiveLength initial [physicalOfLane (.word32 word)] 2 := by
  have cap : exampleInitial.host.runtime.heap.AddressSpaceBudget (fixtureBytes [7, 5] + lengthBytes [7, 5]) := by
    constructor <;> decide +kernel
  obtain ⟨initial, witness, word, state, desc, operand⟩ :=
    relatedFixture [7, 5] (by intro n mem; simp at mem; rcases mem with rfl | rfl <;> decide)
      cap
  have input : EncodedNatList (fixtureRuntime [7, 5]) (fixtureInput [7, 5]) [7, 5] :=
    .cons rfl rfl rfl (.tagged 7) (.cons rfl rfl rfl (.tagged 5) .nil)
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    capturedRecursiveLength_preservation
  exact ⟨symbolic, target, hosts, initial, word, witness, lowered, validated, adapted, resolved,
    CoreState.related state, operand, preserves [7, 5] input (CoreState.related state)
      (CoreState.objects state) desc (CoreState.installed state) (CoreState.clear state) operand
      (CoreState.budget state)⟩

/-- The captured recursive sum export runs on the concrete encoding of
`[7, 5, 30]` and returns 42. -/
theorem capturedListSum_fortyTwo :
    ∃ (symbolic : Fir.Wasm.Module) (target : AdaptedModule) (hosts : ResolvedHosts)
      (initial : Wasm.Store Host) (word : Word32) (witness : RefinementWitness),
      lowerSupported capturedListSum = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ConcreteRuntimeRel initial.host.runtime witness (fixtureRuntime [7, 5, 30]) ∧
      ValueRel witness .tobject (.word32 word) (fixtureInput [7, 5, 30]) ∧
      ReturnsNatural target hosts ``sourceListSum initial [physicalOfLane (.word32 word)] 42 := by
  have cap : exampleInitial.host.runtime.heap.AddressSpaceBudget
      (fixtureBytes [7, 5, 30] + sumBytes [7, 5, 30]) := by constructor <;> decide +kernel
  obtain ⟨initial, witness, word, state, desc, operand⟩ :=
    relatedFixture [7, 5, 30]
      (by intro n mem; simp at mem; rcases mem with rfl | rfl | rfl <;> decide) cap
  have input : EncodedNatList (fixtureRuntime [7, 5, 30]) (fixtureInput [7, 5, 30]) [7, 5, 30] :=
    .cons rfl rfl rfl (.tagged 7) (.cons rfl rfl rfl (.tagged 5) (.cons rfl rfl rfl (.tagged 30) .nil))
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    capturedListSum_preservation
  exact ⟨symbolic, target, hosts, initial, word, witness, lowered, validated, adapted, resolved,
    CoreState.related state, operand, preserves [7, 5, 30] input (CoreState.related state)
      (CoreState.objects state) desc (CoreState.installed state) (CoreState.clear state) operand
      (CoreState.budget state)⟩

end FirBlueprint.Targets.CapturedRealAlgorithms
