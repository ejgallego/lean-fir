import FirBlueprint.Contracts.NatFragmentSupport
import FirBlueprint.Targets.NatAddSupported
import FirTalos.ConcreteRuntimeAlignment
import Std.Data.HashSet.Lemmas

/-! Production admission and symbolic lowering of the canonical Nat fragment. -/

open Lean Lean.Compiler Fir.Wasm
open FirBlueprint.Contracts.NatFragment
open private fvarForwardedToErasedParameterAux letValueForwardsToErasedParameterAux
  namedArgsForwardToErasedParameterAux externalParameterRejects erasedParameterTraversalFuel
  parameterAcceptsErasedForwardingAux replaceLocalKind
  from Fir.Wasm.Lower

namespace FirBlueprint.Targets.NatFragment

/-- The declarations and annotations extracted from the two independent
fragment predicates. Both original declaration orders are retained. -/
structure EntryProfile (program : Fir.LeanIR.ImpureProgram) (entryName : Name) where
  entry : LCNF.Decl .impure
  external : LCNF.Decl .impure
  left : LCNF.Param .impure
  right : LCNF.Param .impure
  externalLeft : LCNF.Param .impure
  externalRight : LCNF.Param .impure
  code : LCNF.Code .impure
  declarations : program.decls = #[entry, external] ∨ program.decls = #[external, entry]
  entryNamed : entry.name = entryName
  externalNamed : external.name = ``Nat.add
  distinct : entryName ≠ ``Nat.add
  entryParams : entry.params = #[left, right]
  externalParams : external.params = #[externalLeft, externalRight]
  entryCode : entry.value = .code code
  externalValue : external.value = .extern { entries := [.standard `all "lean_nat_add"] }
  entryType : entry.type = LCNF.ImpureType.tobject
  externalType : external.type = LCNF.ImpureType.tobject
  leftType : left.type = LCNF.ImpureType.tobject
  rightType : right.type = LCNF.ImpureType.tobject
  externalLeftType : externalLeft.type = LCNF.ImpureType.tobject
  externalRightType : externalRight.type = LCNF.ImpureType.tobject
  different : right.fvarId.name ≠ left.fvarId.name
  externalDifferent : externalRight.fvarId.name ≠ externalLeft.fvarId.name
  sourceCode : SourceCode [left.fvarId.name, right.fvarId.name] [] code
  canonical : CanonicalTObjectCode code

private theorem profileOfPair {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    {entry external : LCNF.Decl .impure}
    (order : program.decls = #[entry, external] ∨ program.decls = #[external, entry])
    (source : SourcePair entry external entryName)
    (canonical : CanonicalTObjectPair entry external) :
    Nonempty (EntryProfile program entryName) := by
  obtain ⟨entryNamed, externalNamed, distinct, _, _, _, _, _, _, entryValid, externalValid⟩ :=
    source
  obtain ⟨entryType, externalType, entryTypes, externalTypes, canonicalCode, externalValue⟩ :=
    canonical
  unfold EntrySourceFragment at entryValid
  split at entryValid
  next left right code params value =>
    rw [params] at entryTypes
    rw [value] at canonicalCode
    split at externalValid
    next externalLeft externalRight metadata extParams _ =>
      rw [extParams] at externalTypes
      exact ⟨{
        entry, external, left, right, externalLeft, externalRight, code
        declarations := order
        entryNamed, externalNamed, distinct
        entryParams := by simpa using congrArg List.toArray params
        externalParams := by simpa using congrArg List.toArray extParams
        entryCode := value
        externalValue, entryType, externalType
        leftType := entryTypes left (by simp)
        rightType := entryTypes right (by simp)
        externalLeftType := externalTypes externalLeft (by simp)
        externalRightType := externalTypes externalRight (by simp)
        different := entryValid.2.2.1
        externalDifferent := externalValid.2.2
        sourceCode := entryValid.2.2.2
        canonical := canonicalCode }⟩
    next => contradiction
  next => contradiction

private theorem incompatibleOrientation {entry external : LCNF.Decl .impure} {name : Name}
    (source : SourcePair entry external name) (canonical : CanonicalTObjectPair external entry) :
    False := by
  obtain ⟨_, _, _, _, _, _, _, _, _, valid, _⟩ := source
  unfold EntrySourceFragment at valid
  rw [canonical.2.2.2.2.2] at valid
  split at valid <;> contradiction

theorem entryProfile {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
    (source : SourceProgram program entryName)
    (canonical : CanonicalTObjectProgram program) :
    Nonempty (EntryProfile program entryName) := by
  unfold SourceProgram at source
  split at source
  next first second decls =>
    have order : program.decls = #[first, second] := by
      simpa using congrArg List.toArray decls
    rw [CanonicalTObjectProgram, decls] at canonical
    rcases source with source | source <;> rcases canonical with canonical | canonical
    · exact profileOfPair (Or.inl order) source canonical
    · exact False.elim (incompatibleOrientation source canonical)
    · exact False.elim (incompatibleOrientation source canonical)
    · exact profileOfPair (Or.inr order) source canonical
  next => contradiction

variable {program : Fir.LeanIR.ImpureProgram} {entryName : Name}
variable {borrowed produced : FirBlueprint.Contracts.NatFragment.Scope}
variable {code : LCNF.Code .impure}

theorem EntryProfile.findEntry (profile : EntryProfile program entryName) :
    program.findDecl? entryName = some profile.entry := by
  rcases profile.declarations with order | order <;>
    simp [Fir.LeanIR.Program.findDecl?, order, profile.entryNamed, profile.externalNamed,
      Ne.symm profile.distinct]

theorem EntryProfile.findExternal (profile : EntryProfile program entryName) :
    program.findDecl? ``Nat.add = some profile.external := by
  rcases profile.declarations with order | order <;>
    simp [Fir.LeanIR.Program.findDecl?, order, profile.entryNamed, profile.externalNamed,
      profile.distinct]

theorem EntryProfile.namesUnique (profile : EntryProfile program entryName) :
    program.NamesUnique := by
  rcases profile.declarations with order | order <;>
    simp [Fir.LeanIR.Program.NamesUnique, order, profile.entryNamed, profile.externalNamed,
      profile.distinct, Ne.symm profile.distinct]

private theorem codeCache (valid : SourceCode borrowed produced code) (acc : Array Name) :
    collectCachedCallsCode acc code = acc := by
  induction valid with
  | ret => exact collectCachedCallsCode_return _ _
  | literal value _ _ ih => simpa only [collectCachedCallsCode, value] using ih
  | add value _ _ _ _ ih =>
    rw [collectCachedCallsCode_nonemptyFap _ _ _ _ _ value rfl, ih]

theorem EntryProfile.cacheEmpty (profile : EntryProfile program entryName) :
    cachedDeclarationNames program = #[] := by
  rcases profile.declarations with order | order <;>
    simp [cachedDeclarationNames, order, profile.entryCode, profile.externalValue,
      codeCache profile.sourceCode]

private theorem checkedTObject : checkedAbiKind LCNF.ImpureType.tobject = .ok .tobject := rfl
private theorem tobjectScoped (scope : List FVarId) :
    Fir.LeanIR.ImpureHygiene.exprScoped scope LCNF.ImpureType.tobject = true :=
  Fir.LeanIR.ImpureHygiene.exprScoped_const _ _ _

private theorem knownTObject : abiTypeKnown LCNF.ImpureType.tobject = true := rfl
private theorem valueKindTObject : abiValueKind? LCNF.ImpureType.tobject = some .tobject := rfl

private theorem EntryProfile.externalResult (profile : EntryProfile program entryName) :
    effectiveDeclarationResultKind? profile.external = some .tobject := by
  simp [effectiveDeclarationResultKind?, profile.externalType, profile.externalValue,
    abiKind?_tobject, Bind.bind, Option.bind, pure, Pure.pure]

/-- Every named call reaches a non-sink external. In particular, an unused
parameter cannot meet the existential forwarding condition for erasure. -/
private theorem EntryProfile.noForwarding (profile : EntryProfile program entryName)
    (valid : SourceCode borrowed produced code) (tracked : FVarId) :
    fvarForwardedToErasedParameter program tracked code = false := by
  let fuel := erasedParameterTraversalFuel program
  have external := profile.externalValue
  have rejects (param : LCNF.Param .impure) (typed : param.type = LCNF.ImpureType.tobject) :
      parameterAcceptsErasedForwardingAux program fuel [] profile.external param =
        false :=
    externalParameterRejects program fuel [] profile.external param _ external
      (by rw [typed, erasedParameterSinkType_tobject])
  unfold fvarForwardedToErasedParameter
  change fvarForwardedToErasedParameterAux program fuel [] tracked code = false
  induction valid with
  | ret => simp [fvarForwardedToErasedParameterAux]
  | literal value _ _ ih =>
    simp [fvarForwardedToErasedParameterAux, letValueForwardsToErasedParameterAux, value, ih]
  | @add _ _ _ left right value _ _ _ _ ih =>
    let args : Array (LCNF.Arg .impure) := #[.fvar left, .fvar right]
    have pairs : (profile.external.params.extract 0 args.size).zip args =
        #[(profile.externalLeft, .fvar left), (profile.externalRight, .fvar right)] := by
      rw [profile.externalParams]
      apply Array.toList_inj.mp
      simp [args]
    simp only [fvarForwardedToErasedParameterAux, letValueForwardsToErasedParameterAux,
      value, ih, Bool.or_false, namedArgsForwardToErasedParameterAux, profile.findExternal]
    change (_ && ((profile.external.params.extract 0 args.size).zip args).attach.any _) = false
    rw [pairs]
    simp [rejects _ profile.externalLeftType, rejects _ profile.externalRightType]

theorem EntryProfile.entryRetained (profile : EntryProfile program entryName)
    (parameter : LCNF.Param .impure) :
    erasedOnlyParameter program profile.entry parameter = false := by
  simp [erasedOnlyParameter, profile.entryCode, profile.noForwarding profile.sourceCode]

private theorem EntryProfile.externalRetained (profile : EntryProfile program entryName)
    (parameter : LCNF.Param .impure) :
    erasedOnlyParameter program profile.external parameter = false := by
  simp [erasedOnlyParameter, profile.externalValue]

def objectRows (binders : List FVarId) : LocalKinds :=
  binders.map fun id => (id, .tobject)

private theorem eq_of_name_eq {left right : FVarId} (same : left.name = right.name) :
    left = right := by
  cases left; cases right; cases same; rfl

private theorem contains_of_name_mem {vars : List FVarId} {id : FVarId}
    (member : id.name ∈ vars.map (·.name)) : vars.contains id = true := by
  obtain ⟨other, occurs, same⟩ := List.mem_map.mp member
  simpa [eq_of_name_eq same] using occurs

private theorem findObjectRow {binders : List FVarId} {id : FVarId}
    (member : id.name ∈ binders.map (·.name)) :
    findLocalKind? (objectRows binders) id = some .tobject := by
  induction binders with
  | nil => simp at member
  | cons head tail ih =>
    by_cases same : head.name = id.name
    · simp [objectRows, findLocalKind?, same]
    · simpa [objectRows, findLocalKind?, same] using
        ih (by simpa [Ne.symm same] using member)

private theorem codeScope (valid : SourceCode borrowed produced code)
    (canonical : CanonicalTObjectCode code) (scope : Fir.LeanIR.ImpureHygiene.Scope)
    (covers : ∀ name ∈ borrowed ++ produced, name ∈ scope.vars.map (·.name)) :
    Fir.LeanIR.ImpureHygiene.codeScoped scope code = true := by
  induction valid generalizing scope with
  | ret owned =>
    simpa [Fir.LeanIR.ImpureHygiene.codeScoped] using
      contains_of_name_mem (covers _ (List.mem_append_right _ owned))
  | @literal _ decl _ _ value fresh next ih =>
    cases canonical with
    | letBind typed tail =>
      have sourceCode := ih tail { scope with vars := decl.fvarId :: scope.vars } (by
        intro name member
        simp only [List.mem_append, List.mem_cons] at member
        rcases member with prior | rfl | prior
        · exact List.mem_cons_of_mem _ (covers _ (List.mem_append_left _ prior))
        · simp
        · exact List.mem_cons_of_mem _ (covers _ (List.mem_append_right _ prior)))
      simpa [Fir.LeanIR.ImpureHygiene.codeScoped, typed, value,
        Fir.LeanIR.ImpureHygiene.letValueScoped, tobjectScoped] using sourceCode
  | @add _ decl _ _ _ value leftScoped rightScoped fresh next ih =>
    cases canonical with
    | letBind typed tail =>
      have left := List.contains_iff_mem.mp (contains_of_name_mem (covers _ leftScoped))
      have right := List.contains_iff_mem.mp (contains_of_name_mem (covers _ rightScoped))
      have sourceCode := ih tail { scope with vars := decl.fvarId :: scope.vars } (by
        intro name member
        simp only [List.mem_append, List.mem_cons] at member
        rcases member with prior | rfl | prior
        · exact List.mem_cons_of_mem _ (covers _ (List.mem_append_left _ prior))
        · simp
        · exact List.mem_cons_of_mem _ (covers _ (List.mem_append_right _ prior)))
      simpa [Fir.LeanIR.ImpureHygiene.codeScoped, typed, value, left, right,
        Fir.LeanIR.ImpureHygiene.letValueScoped, Fir.LeanIR.ImpureHygiene.argsScoped,
        Fir.LeanIR.ImpureHygiene.argScoped, tobjectScoped] using sourceCode

theorem codeBinderNames (valid : SourceCode borrowed produced code) :
    (Fir.LeanIR.ImpureHygiene.codeBinders code).map (·.name) = localNames code := by
  induction valid <;> simp_all [Fir.LeanIR.ImpureHygiene.codeBinders, localNames]

private theorem bindersUniqueOfNames {binders : List FVarId}
    (unique : (binders.map (·.name)).Nodup) :
    Fir.LeanIR.ImpureHygiene.bindersUnique binders = true := by
  have go (seen : Std.HashSet Name)
      (disjoint : ∀ id ∈ binders, id.name ∉ seen) :
      Fir.LeanIR.ImpureHygiene.bindersUnique.go seen binders = true := by
    induction binders generalizing seen with
    | nil => rfl
    | cons id rest ih =>
      have unique := List.nodup_cons.mp unique
      simp only [Fir.LeanIR.ImpureHygiene.bindersUnique.go, Bool.and_eq_true]
      refine ⟨?_, ih unique.2 _ ?_⟩
      · simpa [Std.HashSet.contains_eq_false_iff_not_mem] using disjoint id (by simp)
      · intro other member
        have different : other.name ≠ id.name := fun equal =>
          unique.1 (List.mem_map.mpr ⟨other, member, equal⟩)
        simp [Ne.symm different, disjoint other (List.mem_cons_of_mem _ member)]
  exact go {} (by simp)

theorem EntryProfile.binders (profile : EntryProfile program entryName) :
    (([profile.left.fvarId, profile.right.fvarId] ++
      Fir.LeanIR.ImpureHygiene.codeBinders profile.code).map (·.name)).Nodup := by
  simp only [List.map_append, List.map_cons, List.map_nil, codeBinderNames profile.sourceCode]
  have avoids := profile.sourceCode.localNamesFresh
  refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, profile.sourceCode.localNamesUnique⟩⟩
  · intro member
    rcases List.mem_cons.mp member with same | member
    · exact profile.different same.symm
    · exact avoids _ member (by simp)
  · intro member
    exact avoids _ member (by simp)

private theorem EntryProfile.entryHygienic (profile : EntryProfile program entryName) :
    Fir.LeanIR.ImpureHygiene.declHygienic profile.entry = true := by
  have unique := bindersUniqueOfNames profile.binders
  have sourceCode := codeScope profile.sourceCode profile.canonical
    { vars := [profile.left.fvarId, profile.right.fvarId] } (by simp)
  simp [Fir.LeanIR.ImpureHygiene.declHygienic, Fir.LeanIR.ImpureHygiene.paramIds,
    profile.entryCode, profile.entryParams, profile.entryType, profile.leftType, profile.rightType,
    tobjectScoped, show Fir.LeanIR.ImpureHygiene.bindersUnique
      (profile.left.fvarId :: profile.right.fvarId ::
        Fir.LeanIR.ImpureHygiene.codeBinders profile.code) = true from unique, sourceCode]

private theorem EntryProfile.externalHygienic (profile : EntryProfile program entryName) :
    Fir.LeanIR.ImpureHygiene.declHygienic profile.external = true := by
  have unique : Fir.LeanIR.ImpureHygiene.bindersUnique
        [profile.externalLeft.fvarId, profile.externalRight.fvarId] = true :=
    bindersUniqueOfNames (by simp [Ne.symm profile.externalDifferent])
  simp [Fir.LeanIR.ImpureHygiene.declHygienic, Fir.LeanIR.ImpureHygiene.paramIds,
    profile.externalValue, profile.externalParams, profile.externalType,
    profile.externalLeftType, profile.externalRightType, tobjectScoped,
    unique]

theorem EntryProfile.hygienic (profile : EntryProfile program entryName) :
    program.ImpureHygienic := by
  rcases profile.declarations with order | order <;>
    simp [Fir.LeanIR.Program.ImpureHygienic, order, profile.entryHygienic, profile.externalHygienic]

private theorem twoParameterIdsUnique {decl : LCNF.Decl .impure}
    {left right : LCNF.Param .impure} (params : decl.params = #[left, right])
    (different : right.fvarId.name ≠ left.fvarId.name) :
    declarationParameterIdsUnique decl = true := by
  simp [declarationParameterIdsUnique, params, sameFVar, different, Ne.symm different]

private theorem EntryProfile.supportedParams (profile : EntryProfile program entryName) :
    addSupportedDeclarationParams? program profile.entry =
        some (objectRows [profile.right.fvarId, profile.left.fvarId]) ∧
    addSupportedDeclarationParams? program profile.external =
        some (objectRows [profile.externalRight.fvarId, profile.externalLeft.fvarId]) := by
  constructor <;> simp [addSupportedDeclarationParams?, declarationParamKind?, profile.entryParams,
    profile.externalParams, abiKind?_tobject, knownTObject, profile.leftType, profile.rightType,
    profile.externalLeftType, profile.externalRightType, profile.entryRetained,
    profile.externalRetained, Bind.bind, Option.bind, insertLocal, Ne.symm profile.different,
    Ne.symm profile.externalDifferent, objectRows]

private theorem EntryProfile.supportedAdd (profile : EntryProfile program entryName)
    {locals : LocalKinds} {decl : LCNF.LetDecl .impure} {left right : FVarId}
    (typed : decl.type = LCNF.ImpureType.tobject)
    (value : decl.value = .fap ``Nat.add #[.fvar left, .fvar right])
    (leftFound : findLocalKind? locals left = some .tobject)
    (rightFound : findLocalKind? locals right = some .tobject) :
    supportedLetDeclKind? program locals decl = some .tobject := by
  simp [supportedLetDeclKind?, typed, value, valueKindTObject, supportedNamedCall,
    profile.findExternal, profile.externalValue, profile.externalResult,
    supportedDeclarationArgumentKinds?, declarationParameterKinds?, declarationParamKind?,
    profile.externalParams, profile.externalLeftType, profile.externalRightType,
    profile.externalRetained, abiKind?_tobject, valueKindTObject, supportedArgKind?, leftFound,
    rightFound, AbiKind.leanCompatible, AbiKind.refines, Bind.bind, Option.bind, Pure.pure]

private theorem insertObjectRow (id : FVarId) (vars : List FVarId)
    (fresh : id.name ∉ vars.map (·.name)) :
    insertLocal (objectRows vars) id .tobject = objectRows (id :: vars) := by
  unfold insertLocal objectRows
  apply congrArg ((id, AbiKind.tobject) :: ·)
  apply List.filter_eq_self.mpr
  intro pair member
  obtain ⟨old, occurs, rfl⟩ := List.mem_map.mp member
  have different : old.name ≠ id.name := fun equal =>
    fresh (List.mem_map.mpr ⟨old, occurs, equal⟩)
  simp [different]

private theorem EntryProfile.supportedBody (profile : EntryProfile program entryName)
    (valid : SourceCode borrowed produced code) (typed : CanonicalTObjectCode code)
    (vars : List FVarId) (names : ∀ name, name ∈ vars.map (·.name) ↔ name ∈ borrowed ++ produced)
    (sharing : SupportedSharingFacts) :
    supportedCodeWithJoins program [] (objectRows vars)
      (effectiveDeclarationResultKind? profile.entry) [] sharing code = true := by
  have compatible := FirBlueprint.Targets.tobjectResultCompatible profile.entry
    (by rw [profile.entryType, abiKind?_tobject])
  induction valid generalizing vars sharing with
  | @ret _ id owned =>
    have found := findObjectRow (binders := vars) (id := id) (by
      exact (names _).mpr (List.mem_append_right _ owned))
    rw [supportedCodeWithJoins.eq_def]
    simp only
    rw [found]
    cases selected : effectiveDeclarationResultKind? profile.entry with
    | none => simp [selected, resultKindCompatible] at compatible
    | some kind => simpa [selected, resultKindCompatible] using compatible
  | @literal _ decl _ _ value fresh next ih =>
    cases typed with
    | letBind annotation tail =>
      have allFresh : decl.fvarId.name ∉ vars.map (·.name) := by
        exact fun member => fresh ((names _).mp member)
      simp [supportedCodeWithJoins, supportedLetDeclKind?, annotation, value, valueKindTObject,
        AbiKind.acceptsLiteralInvariant, Bind.bind, Option.bind, insertObjectRow _ _ allFresh,
        ih tail (decl.fvarId :: vars) (by intro name; simp [names, or_left_comm])]
  | @add _ decl _ left right value leftScoped rightScoped fresh next ih =>
    cases typed with
    | letBind annotation tail =>
      have foundLeft := findObjectRow (binders := vars) (id := left) (by
        exact (names _).mpr leftScoped)
      have foundRight := findObjectRow (binders := vars) (id := right) (by
        exact (names _).mpr rightScoped)
      have allFresh : decl.fvarId.name ∉ vars.map (·.name) := by
        exact fun member => fresh ((names _).mp member)
      simp [supportedCodeWithJoins, profile.supportedAdd annotation value foundLeft foundRight,
        value, insertObjectRow _ _ allFresh,
        ih tail (decl.fvarId :: vars) (by intro name; simp [names, or_left_comm])]

private theorem EntryProfile.entrySupported (profile : EntryProfile program entryName) :
    supportedDecl program profile.entry = true := by
  have body := profile.supportedBody profile.sourceCode profile.canonical
    [profile.right.fvarId, profile.left.fvarId] (by simp [or_comm]) []
  simpa [supportedDecl, profile.entryHygienic,
    twoParameterIdsUnique profile.entryParams profile.different, profile.entryType, knownTObject,
    profile.supportedParams.1, profile.entryCode, supportedCode] using body

private theorem EntryProfile.externalSupported (profile : EntryProfile program entryName) :
    supportedDecl program profile.external = true := by
  simp [supportedDecl, profile.externalHygienic,
    twoParameterIdsUnique profile.externalParams profile.externalDifferent, profile.externalType,
    knownTObject, profile.supportedParams.2, profile.externalValue]

theorem EntryProfile.wasmSupported (profile : EntryProfile program entryName)
    (source : SourceProgram program entryName) : WasmSupported program := by
  apply source.wasmSupported_iff_supportedDecls.mpr
  rcases profile.declarations with order | order <;>
    simp [order, profile.entrySupported, profile.externalSupported]

private theorem EntryProfile.validateSupported (profile : EntryProfile program entryName) :
    Fir.Wasm.validateSupported program = .ok () := by
  have reuse := profile.sourceCode.reuseCapacitySafe []
  have entry : validateSupportedDecl program profile.entry = .ok () := by
    simp [validateSupportedDecl, profile.entryCode, profile.entrySupported, reuse, pure, Except.pure]
  have external : validateSupportedDecl program profile.external = .ok () := by
    simp [validateSupportedDecl, profile.externalValue, profile.externalSupported, pure, Except.pure]
  unfold Fir.Wasm.validateSupported
  rcases profile.declarations with order | order <;>
    rw [order] <;>
    first
    | change (validateSupportedDecl program profile.entry >>= fun _ =>
        validateSupportedDecl program profile.external >>= fun _ => .ok ()) = .ok ()
      rw [entry, external]
      rfl
    | change (validateSupportedDecl program profile.external >>= fun _ =>
        validateSupportedDecl program profile.entry >>= fun _ => .ok ()) = .ok ()
      rw [entry, external]
      rfl

/-- Symbolic instruction shape used to describe the production compiler's
output on the fragment. All natural literals use the runtime allocation import. -/
def symbolicBody : LCNF.Code .impure → List Instruction
  | .return result => [.localGet result, .ret]
  | .let decl tail =>
    match decl.value with
    | .lit (.nat value) =>
        .call (.runtime (.literal (.nat value) .tobject)) ::
          .localSet decl.fvarId :: symbolicBody tail
    | .fap _ args =>
      match args.toList with
      | [.fvar left, .fvar right] =>
          .localGet left :: .localGet right :: .call (.declaration ``Nat.add) ::
            .localSet decl.fvarId :: symbolicBody tail
      | _ => []
    | _ => []
  | _ => []

private theorem literalKind {decl : LCNF.LetDecl .impure} {natural : Nat}
    (value : decl.value = .lit (.nat natural))
    (typed : decl.type = LCNF.ImpureType.tobject) :
    letValueKind decl = .ok .tobject := by
  simp only [letValueKind, value, typed, checkedTObject]

private theorem addKind {decl : LCNF.LetDecl .impure} {left right : FVarId}
    (value : decl.value = .fap ``Nat.add #[.fvar left, .fvar right])
    (typed : decl.type = LCNF.ImpureType.tobject) :
    letValueKind decl = .ok .tobject := by
  simp only [letValueKind, value, typed, checkedTObject]

private theorem EntryProfile.compiledAdd (profile : EntryProfile program entryName)
    {context : Context} (thisProgram : context.program = program)
    {decl : LCNF.LetDecl .impure} {left right : FVarId}
    (value : decl.value = .fap ``Nat.add #[.fvar left, .fvar right])
    (typed : decl.type = LCNF.ImpureType.tobject)
    (leftFound : findLocalKind? context.localKinds left = some .tobject)
    (rightFound : findLocalKind? context.localKinds right = some .tobject) :
    compileLetValue context decl =
      .ok [.localGet left, .localGet right, .call (.declaration ``Nat.add)] := by
  simp [compileLetValue, addKind value typed, value, thisProgram, profile.findExternal,
    compileDeclarationArguments, profile.externalParams, checkedDeclarationParamKind,
    checkedAbiKind?, abiKind?_tobject, profile.externalLeftType, profile.externalRightType,
    profile.externalRetained, compileDeclarationArgument, compileArg, leftFound, rightFound,
    AbiKind.leanCompatible, AbiKind.refines, Bind.bind, Except.bind, pure, Except.pure]

/-- Every checked source instruction has its exact production lowering with
the complete canonical local row available. -/
private theorem EntryProfile.compileCode (profile : EntryProfile program entryName)
    (valid : SourceCode borrowed produced code) (typed : CanonicalTObjectCode code)
    (vars : List FVarId)
    (covers : ∀ name ∈ borrowed ++ produced ++ localNames code, name ∈ vars.map (·.name)) :
    Fir.Wasm.compileCode { program, localKinds := objectRows vars } code =
      .ok (symbolicBody code) := by
  induction valid with
  | @ret _ id owned =>
    have found := findObjectRow (binders := vars) (id := id) (covers _ (by simp [localNames, owned]))
    apply compileCode_return (kind := .tobject)
    simp [getLocal, found]
  | @literal produced decl tail natural value fresh next ih =>
    cases typed with
    | letBind annotation typedTail =>
      have compiled : compileLetValue { program, localKinds := objectRows vars } decl =
          .ok [.call (.runtime (.literal (.nat natural) .tobject))] := by
        simp [compileLetValue, literalKind value annotation, value, compileLiteral,
          AbiKind.acceptsLiteral, Bind.bind, Except.bind, pure, Except.pure]
      have rest := ih typedTail (by
        intro name member
        apply covers
        simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member)
      simpa [symbolicBody, value] using compileCode_let compiled rest
  | @add produced decl tail left right value leftScoped rightScoped fresh next ih =>
    cases typed with
    | letBind annotation typedTail =>
      have leftFound := findObjectRow (binders := vars) (id := left)
        (covers _ (List.mem_append_left _ leftScoped))
      have rightFound := findObjectRow (binders := vars) (id := right)
        (covers _ (List.mem_append_left _ rightScoped))
      have compiled := profile.compiledAdd (context := { program, localKinds := objectRows vars })
        rfl value annotation leftFound rightFound
      have rest := ih typedTail (by
        intro name member
        apply covers
        simpa [localNames, List.mem_append, or_assoc, or_left_comm] using member)
      simpa [symbolicBody, value] using compileCode_let compiled rest

private theorem rawRows (valid : SourceCode borrowed produced code)
    (typed : CanonicalTObjectCode code) :
    collectLocalKindInsertions code = .ok (objectRows (Fir.LeanIR.ImpureHygiene.codeBinders code)) := by
  induction valid with
  | ret => simp [collectLocalKindInsertions, Fir.LeanIR.ImpureHygiene.codeBinders, objectRows]
  | literal value _ _ ih =>
    cases typed with
    | letBind annotation typedTail =>
      simp [collectLocalKindInsertions, Fir.LeanIR.ImpureHygiene.codeBinders,
        literalKind value annotation, ih typedTail, objectRows, Bind.bind, Except.bind,
        pure, Except.pure]
  | add value _ _ _ _ ih =>
    cases typed with
    | letBind annotation typedTail =>
      simp [collectLocalKindInsertions, Fir.LeanIR.ImpureHygiene.codeBinders,
        addKind value annotation, ih typedTail, objectRows, Bind.bind, Except.bind,
        pure, Except.pure]

private theorem EntryProfile.effectiveRows (profile : EntryProfile program entryName)
    (valid : SourceCode borrowed produced code) (typed : CanonicalTObjectCode code) :
    collectEffectiveLocalKindUpdates program code =
      .ok (objectRows (Fir.LeanIR.ImpureHygiene.codeBinders code)) := by
  induction valid with
  | ret =>
      simp [collectEffectiveLocalKindUpdates, Fir.LeanIR.ImpureHygiene.codeBinders, objectRows]
  | literal value _ _ ih =>
    cases typed with
    | letBind annotation typedTail =>
      simp [collectEffectiveLocalKindUpdates, Fir.LeanIR.ImpureHygiene.codeBinders,
        effectiveLetValueKind, value, literalKind value annotation, ih typedTail, objectRows,
        Bind.bind, Except.bind, pure, Except.pure]
  | add value _ _ _ _ ih =>
    cases typed with
    | letBind annotation typedTail =>
      simp [collectEffectiveLocalKindUpdates, Fir.LeanIR.ImpureHygiene.codeBinders, objectRows,
        effectiveLetValueKind, addKind value annotation, value, profile.findExternal,
        profile.externalResult, AbiKind.leanCompatible, AbiKind.refines, ih typedTail,
        Bind.bind, Except.bind, pure, Except.pure]

private theorem insertObjectRows (earlier later : List FVarId)
    (unique : ((earlier ++ later).map (·.name)).Nodup) :
    applyLocalKindInsertions (objectRows earlier.reverse) (objectRows later) =
      objectRows (earlier ++ later).reverse := by
  induction later generalizing earlier with
  | nil => simp [objectRows, applyLocalKindInsertions]
  | cons id rest ih =>
    have fresh : id.name ∉ earlier.reverse.map (·.name) := by
      intro occurs
      change List.Pairwise (· ≠ ·) _ at unique
      rw [List.map_append, List.map_cons] at unique
      have pairwise := List.pairwise_append.mp unique
      exact pairwise.2.2 _ (by simpa using occurs) _ (by simp) rfl
    change applyLocalKindInsertions (insertLocal (objectRows earlier.reverse) id .tobject)
      (objectRows rest) = _
    rw [insertObjectRow _ _ fresh]
    simpa [List.reverse_append, List.append_assoc] using
      ih (earlier ++ [id]) (by simpa [List.append_assoc] using unique)

private theorem updateObjectRows (binders updates : List FVarId) :
    applyEffectiveLocalKindUpdates (objectRows binders) (objectRows updates) =
      objectRows binders := by
  induction updates with
  | nil => rfl
  | cons id rest ih =>
    have unchanged : replaceLocalKind (objectRows binders) id .tobject = objectRows binders := by
      simp only [replaceLocalKind, objectRows, List.map_map]
      apply List.map_congr_left
      intro old _
      simp
    change applyEffectiveLocalKindUpdates (replaceLocalKind (objectRows binders) id .tobject)
      (objectRows rest) = _
    rw [unchanged, ih]

/-- The sole function has the original entry name and two retained inputs.
The production effective-result selector is represented by its selected lane. -/
def EntryProfile.symbolicFunction (profile : EntryProfile program entryName)
    (result : AbiKind) : Function where
  name := entryName
  params := (objectRows [profile.left.fvarId, profile.right.fvarId]).toArray
  locals := (objectRows (Fir.LeanIR.ImpureHygiene.codeBinders profile.code)).toArray
  results := #[result]
  body := symbolicBody profile.code

/-- Canonical source and symbolic ABI metadata of the sole external. -/
def additionImport : Fir.Wasm.Import where
  key := .external ``Nat.add
  moduleName := "lean.extern"
  itemName := (``Nat.add : Name).toString
  signature := { params := #[.tobject, .tobject], results := #[.tobject] }
  externalTypes? := some {
    params := #[LCNF.ImpureType.tobject, LCNF.ImpureType.tobject]
    result := LCNF.ImpureType.tobject }

private theorem EntryProfile.externalImport (profile : EntryProfile program entryName) :
    Fir.Wasm.externalImport profile.external = .ok additionImport := by
  simp [Fir.Wasm.externalImport, additionImport, ExternalTypes.signature, resultKinds,
    profile.externalNamed, profile.externalParams, profile.externalLeftType,
    profile.externalRightType, profile.externalType, abiKind?_tobject, Bind.bind, Except.bind,
    pure, Except.pure]

private theorem EntryProfile.lowerEntry (profile : EntryProfile program entryName)
    {result : AbiKind} (selected : effectiveDeclarationResultKind? profile.entry = some result) :
    lowerDeclWithClosureCandidates program #[] none profile.entry =
      .ok (some (profile.symbolicFunction result)) := by
  let binders := Fir.LeanIR.ImpureHygiene.codeBinders profile.code
  have unique : (binders.map (·.name)).Nodup := by
    rw [codeBinderNames profile.sourceCode]
    exact profile.sourceCode.localNamesUnique
  have applied := insertObjectRows [] binders (by simpa using unique)
  have vars : ∀ name ∈ [profile.left.fvarId.name, profile.right.fvarId.name] ++ [] ++
      localNames profile.code,
      name ∈ ([profile.left.fvarId, profile.right.fvarId] ++ binders).map (·.name) := by
    simp [binders, codeBinderNames profile.sourceCode]
  have compiled := profile.compileCode profile.sourceCode profile.canonical
    ([profile.left.fvarId, profile.right.fvarId] ++ binders) vars
  have params : addDeclarationParams program profile.entry =
      .ok (objectRows [profile.right.fvarId, profile.left.fvarId]) := by
    simp [addDeclarationParams, profile.entryParams, checkedDeclarationParamKind, checkedAbiKind?,
      profile.leftType, profile.rightType, abiKind?_tobject, profile.entryRetained,
      insertLocal, Ne.symm profile.different, objectRows, Bind.bind, Except.bind, pure, Except.pure]
  have locals : collectLocals [] profile.code = .ok (objectRows binders.reverse) := by
    simp only [collectLocals, rawRows profile.sourceCode profile.canonical, Bind.bind, Except.bind,
      pure, Except.pure]
    exact congrArg Except.ok applied
  have refined : refineNamedCallLocalKinds program (objectRows binders.reverse) profile.code =
      .ok (objectRows binders.reverse) := by
    simp [refineNamedCallLocalKinds, profile.effectiveRows profile.sourceCode profile.canonical,
      ← show binders = Fir.LeanIR.ImpureHygiene.codeBinders profile.code from rfl,
      updateObjectRows, Bind.bind, Except.bind, pure, Except.pure]
  have localContext : (objectRows [profile.right.fvarId, profile.left.fvarId]).reverse ++
      (objectRows binders.reverse).reverse =
      objectRows ([profile.left.fvarId, profile.right.fvarId] ++ binders) := by
    simp [objectRows, List.map_reverse]
  simp only [lowerDeclWithClosureCandidates, profile.entryCode, params, locals, refined,
    Bind.bind, Except.bind, localContext, compiled, selected, pure, Except.pure]
  simp only [EntryProfile.symbolicFunction, profile.entryNamed]
  have localRows : (objectRows binders.reverse).reverse = objectRows binders := by
    simp [objectRows, List.map_reverse]
  rw [localRows]
  rfl

/-- The runtime-import list contains just the distinct natural literals needed
by the symbolic body, in production first-use order. -/
def LiteralOperation (operation : RuntimeOp) : Prop :=
  ∃ natural, operation = .literal (.nat natural) .tobject

open Fir.Wasm.collectRuntimeOpsFrom (collectInstruction)

private theorem collectRuntimeFold (valid : SourceCode borrowed produced code)
    (state : Array RuntimeOp × Std.HashSet RuntimeOp)
    (unique : state.1.toList.Nodup)
    (literals : ∀ operation ∈ state.1, LiteralOperation operation)
    (indexed : ∀ operation, state.2.contains operation = true ↔ operation ∈ state.1) :
    let operations := ((symbolicBody code).foldl collectInstruction state).1
    operations.toList.Nodup ∧ (∀ operation ∈ operations, LiteralOperation operation) ∧
      (∀ operation ∈ state.1, operation ∈ operations) ∧
      (∀ natural, .call (.runtime (.literal (.nat natural) .tobject)) ∈ symbolicBody code →
        .literal (.nat natural) .tobject ∈ operations) := by
  induction valid generalizing state with
  | ret =>
    simpa [symbolicBody, collectInstruction, unique] using literals
  | @literal produced decl tail natural value fresh next ih =>
    let operation : RuntimeOp := .literal (.nat natural) .tobject
    have rest : symbolicBody (.let decl tail) =
        .call (.runtime operation) :: .localSet decl.fvarId :: symbolicBody tail := by
      simp [symbolicBody, value, operation]
    rw [rest]
    simp only [List.foldl_cons, collectInstruction]
    by_cases repeated : state.2.contains operation = true
    · simp only [repeated, ↓reduceIte]
      obtain ⟨nodup, typed, old, found⟩ := ih state unique literals indexed
      refine ⟨nodup, typed, old, ?_⟩
      intro natural member
      simp only [List.mem_cons, Instruction.call.injEq, CallTarget.runtime.injEq] at member
      rcases member with equal | impossible | member
      · exact old _ (equal ▸ (indexed _).mp repeated)
      · cases impossible
      · exact found _ member
    · simp only [repeated]
      let added := (state.1.push operation, state.2.insert operation)
      have fresh : operation ∉ state.1 := fun member => repeated ((indexed _).mpr member)
      have addedUnique : added.1.toList.Nodup := by
        rw [show added.1.toList = state.1.toList ++ [operation] from Array.toList_push]
        apply List.nodup_append.mpr
        refine ⟨unique, by simp, ?_⟩
        intro other member last lastMember equal
        have same : last = operation := by simpa using lastMember
        subst last other
        exact fresh (by simpa using member)
      have addedLiterals : ∀ other ∈ added.1, LiteralOperation other := by
        intro other member
        rw [show added.1 = state.1.push operation from rfl, Array.mem_push] at member
        rcases member with member | rfl
        · exact literals _ member
        · exact ⟨natural, rfl⟩
      have addedIndex : ∀ other, added.2.contains other = true ↔ other ∈ added.1 := by
        intro other
        change (state.2.insert operation).contains other = true ↔ other ∈ state.1.push operation
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, indexed, Array.mem_push]
        simp only [beq_iff_eq]
        exact or_comm.trans (or_congr Iff.rfl eq_comm)
      obtain ⟨nodup, typed, old, found⟩ := ih added addedUnique addedLiterals addedIndex
      refine ⟨nodup, typed, fun other member => old other (Array.mem_push.mpr (Or.inl member)), ?_⟩
      intro natural member
      simp only [List.mem_cons, Instruction.call.injEq, CallTarget.runtime.injEq] at member
      rcases member with equal | impossible | member
      · exact old _ (Array.mem_push.mpr (Or.inr equal))
      · cases impossible
      · exact found _ member
  | add value _ _ _ _ ih =>
    simpa [symbolicBody, value, collectInstruction] using ih state unique literals indexed

theorem EntryProfile.runtimeOperations (profile : EntryProfile program entryName) (result : AbiKind) :
    let operations := collectRuntimeOps #[profile.symbolicFunction result]
    operations.toList.Nodup ∧ (∀ operation ∈ operations, LiteralOperation operation) ∧
      (∀ natural, .call (.runtime (.literal (.nat natural) .tobject)) ∈ symbolicBody profile.code →
        .literal (.nat natural) .tobject ∈ operations) := by
  change _ ∧ _ ∧ _
  have collected := collectRuntimeFold profile.sourceCode
    (#[], Std.HashSet.emptyWithCapacity 1) (by simp) (by simp) (by simp)
  have operations : collectRuntimeOps #[profile.symbolicFunction result] =
      ((symbolicBody profile.code).foldl collectInstruction
        (#[], Std.HashSet.emptyWithCapacity 1)).1 := rfl
  rw [operations]
  exact ⟨collected.1, collected.2.1, collected.2.2.2⟩

/-- The exact production module shape, including literal imports selected by
the production collector and the fixed external row that follows them. -/
def symbolicModule (function : Function) : Fir.Wasm.Module :=
  let operations := collectRuntimeOps #[function]
  { imports := operations.mapIdx runtimeImport ++ #[additionImport]
    functions := #[function]
    exports := #[function.name]
    initializers := #[]
    runtimeOperations := operations }

theorem EntryProfile.lowered (profile : EntryProfile program entryName) :
    ∃ result, AbiKind.tobject.leanCompatible result = true ∧
      lowerSupported program = .ok (symbolicModule (profile.symbolicFunction result)) := by
  have compatible := FirBlueprint.Targets.tobjectResultCompatible profile.entry
    (by rw [profile.entryType, abiKind?_tobject])
  cases selected : effectiveDeclarationResultKind? profile.entry with
  | none => simp [selected, resultKindCompatible] at compatible
  | some result =>
    have wellTyped := (profile.runtimeOperations result).2.1
    have safe : (collectRuntimeOps #[profile.symbolicFunction result]).all
        RuntimeOp.abiWellFormed = true := Array.all_eq_true'.mpr (by
      intro operation member
      obtain ⟨natural, rfl⟩ := wellTyped operation member
      rfl)
    have dispatch :
        collectClosureDispatch (collectRuntimeOps #[profile.symbolicFunction result]) = #[] := by
      unfold collectClosureDispatch
      rw [← Array.foldl_toList]
      generalize ops : (collectRuntimeOps #[profile.symbolicFunction result]).toList = list
      have typed : ∀ operation ∈ list, LiteralOperation operation := by
        rw [← ops]
        simpa using wellTyped
      clear ops wellTyped safe
      induction list with
      | nil => rfl
      | cons operation rest ih =>
        obtain ⟨_, rfl⟩ := typed operation (List.mem_cons_self ..)
        exact ih (fun op member => typed op (List.mem_cons_of_mem _ member))
    have descriptors :
        collectClosureDescriptors (collectRuntimeOps #[profile.symbolicFunction result]) = #[] := by
      unfold collectClosureDescriptors
      rw [← Array.foldl_toList]
      generalize ops : (collectRuntimeOps #[profile.symbolicFunction result]).toList = list
      have typed : ∀ operation ∈ list, LiteralOperation operation := by
        rw [← ops]
        simpa using wellTyped
      clear ops wellTyped safe
      induction list with
      | nil => rfl
      | cons operation rest ih =>
        obtain ⟨_, rfl⟩ := typed operation (List.mem_cons_self ..)
        exact ih (fun op member => typed op (List.mem_cons_of_mem _ member))
    refine ⟨result, by simpa [selected, resultKindCompatible] using compatible, ?_⟩
    have external : lowerDeclWithClosureCandidates program #[] none profile.external =
        .ok none := by simp [lowerDeclWithClosureCandidates, profile.externalValue, pure, Except.pure]
    have ordinary : lower program = .ok (symbolicModule (profile.symbolicFunction result)) := by
      unfold lower lowerWithClosureTargetFilter
      rw [profile.cacheEmpty]
      have functions : program.decls.filterMapM
          (lowerDeclWithClosureCandidates program #[] none) =
          .ok #[profile.symbolicFunction result] := by
        rcases profile.declarations with order | order <;>
          simp [order, profile.lowerEntry selected, external, Array.filterMapM,
            Bind.bind, Except.bind, pure, Except.pure]
      simp only [Option.map_none, functions, Bind.bind, Except.bind, safe, ↓reduceIte]
      rcases profile.declarations with order | order <;>
        simp [order, profile.entryCode, profile.externalValue, profile.externalImport,
          dispatch, descriptors, symbolicModule, Array.filterMapM, Bind.bind, Except.bind,
          pure, Except.pure]
    simp [lowerSupported, profile.validateSupported, ordinary, pure, Except.pure]

end FirBlueprint.Targets.NatFragment
