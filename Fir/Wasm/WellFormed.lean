import Fir.Wasm.Lower
import Fir.Wasm.ConstructorField

namespace Fir.Wasm

open Lean
open Lean.Compiler

/--
The proof-oriented backend fragment: literals, erased values, constructors,
object/usize/integer-scalar projections, boxing, object mutation, constructor
cases, ownership operations, reset/reuse, exact external calls (including
lazy caching of zero-argument declarations), direct calls, statically tracked
partial applications, closure dispatch, recursion, returns, and unreachable
code. Closure applications use the generated metadata trampoline; the flow
gate deliberately rejects oversaturation and closure values whose provenance
is not statically known.
-/
def supportedLetValue : LCNF.LetValue .impure → Bool
  | .lit _ | .erased | .ctor _ _ | .oproj _ _ => true
  | .proj _ _ _ h | .const _ _ _ h => nomatch h
  | .fvar .. | .uproj .. | .sproj .. | .fap .. | .pap .. | .reset ..
  | .reuse .. | .box .. | .unbox .. | .isShared .. => false

def abiTypeKnown (type : Expr) : Bool :=
  match abiKind? type with
  | .ok _ => true
  | .error _ => false

def abiValueKind? (type : Expr) : Option AbiKind :=
  match abiKind? type with
  | .ok kind? => kind?
  | .error _ => none

/-- Declaration parameters occupy one source scope and therefore must have
distinct free-variable identities. The symbolic Wasm local namespace has the
same requirement. -/
def declarationParameterIdsUnique (decl : LCNF.Decl .impure) : Bool :=
  let ids := decl.params.toList.map (·.fvarId)
  ids.all fun id => (ids.filter (sameFVar id)).length == 1

/-- Scalar field values represented by the shared impure runtime.
`USize` uses the distinct `uproj` instruction. -/
def supportedScalarProjectionKind : AbiKind → Bool
  | .uint8 | .uint16 | .uint32 | .uint64 | .float32 | .float => true
  | _ => false

def supportedBoxScalarKind (kind : AbiKind) : Bool :=
  supportedScalarProjectionKind kind || kind == .usize

/-- Final-impure cases use either an object tag or the compiler's scalar
`UInt8` constructor-index lane. Other scalar widths are not accepted merely
because they share a physical Wasm representation. -/
def supportedCaseDiscriminatorMode? : AbiKind → Option CaseDiscriminatorMode
  | .object | .tagged | .tobject => some .objectTag
  | .uint8 => some .scalarUInt8
  | _ => none

def addSupportedParams? (locals : LocalKinds) (params : Array (LCNF.Param .impure)) :
    Option LocalKinds :=
  params.foldlM (init := locals) fun locals param => do
    if !abiTypeKnown param.type then
      none
    else
      match abiValueKind? param.type with
      | some kind => some (insertLocal locals param.fvarId kind)
      | none => some locals

def addSupportedDeclarationParams? (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) (locals : LocalKinds := []) :
    Option LocalKinds := do
  decl.params.foldlM (init := locals) fun locals param => do
    if !abiTypeKnown param.type then none
    let kind ← declarationParamKind? program decl param
    some (insertLocal locals param.fvarId kind)

def supportedArgKind? (locals : LocalKinds) : LCNF.Arg .impure → Option AbiKind
  | .erased => some .erased
  | .fvar fvarId => findLocalKind? locals fvarId
  | .type _ h => nomatch h

/-- Validate and normalize the arguments to one exact named declaration.
Source `void` parameters consume a physical but unobservable erased lane, so
their compiler-selected input representation is checked for existence and
then canonicalized to `.erased`. -/
def supportedDeclarationArgumentKinds? (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (target : LCNF.Decl .impure)
    (args : Array (LCNF.Arg .impure)) : Option (Array AbiKind) := do
  if args.size != target.params.size then none
  let expected ← declarationParameterKinds? program target
  ((target.params.zip args).zip expected).mapM fun pair => do
    let param := pair.fst.fst
    let arg := pair.fst.snd
    let expectedKind := pair.snd
    let actual ← supportedArgKind? locals arg
    match abiValueKind? param.type with
    | none => some .erased
    | some _ =>
        if actual.leanCompatible expectedKind then some actual else none

/-- Validate one exact fixed-capture descriptor against the declaration's
physical Lean ABI. Object-family captures retain their actual descriptor kind
and are widened only when projected for the eventual ordinary call. -/
def supportedPartialArgumentKinds? (locals : LocalKinds)
    (params : Array (LCNF.Param .impure)) (args : Array (LCNF.Arg .impure))
    (expected : Array AbiKind) :
    Option (Array AbiKind) := do
  if params.size != args.size || args.size != expected.size then none
  ((params.zip args).zip expected).mapM fun pair => do
    let param := pair.fst.fst
    let arg := pair.fst.snd
    let expectedKind := pair.snd
    let actual ← supportedArgKind? locals arg
    let actual := match abiValueKind? param.type with
      | none => .erased
      | some _ => actual
    if actual.leanCompatible expectedKind then some actual else none

def supportedNamedCall (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (declared : AbiKind) (name : Name)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  match program.findDecl? name with
  | none => false
  | some target =>
      match target.value, effectiveDeclarationResultKind? target,
          supportedDeclarationArgumentKinds? program locals target args with
      | .extern _, some result, some _
      | .code _, some result, some _ =>
          (!args.isEmpty || result != .erased) &&
            (result.refines declared ||
              (args.isEmpty && target.params.isEmpty &&
                result.leanCompatible declared))
      | _, _, _ => false

def supportedPartialApply (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (declared : AbiKind) (name : Name)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  match program.findDecl? name,
      args.mapM (supportedArgKind? locals) with
  | some target, some argKinds =>
      match declarationParameterKinds? program target with
      | some paramKinds =>
          argKinds.size < paramKinds.size && declared.isObjectLike &&
            (supportedPartialArgumentKinds? locals
              (target.params.extract 0 argKinds.size) args
              (paramKinds.extract 0 argKinds.size)).isSome
      | none => false
  | _, _ => false

def supportedClosureCall (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (declared : AbiKind) (closureId : FVarId)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  match findLocalKind? locals closureId,
      args.mapM (supportedArgKind? locals) with
  | some closureKind, some argKinds =>
      if args.isEmpty then closureKind.refines declared
      else closureKind.isObjectLike && program.decls.any fun target =>
        match declarationParameterKinds? program target with
        | some paramKinds =>
            argKinds.size <= paramKinds.size &&
              (List.range (paramKinds.size - argKinds.size + 1)).any fun fixed =>
                (compileClosureCandidateAt closureId closureId declared [] argKinds
                  target paramKinds fixed).isSome
        | none => false
  | _, _ => false

/-- Byte offset of an object field fits in wasm32 `u32` (matching
`ResidentRuntime.checkedProjectionOffset` and `ResidentMutation.checkedOffset`). -/
def objectFieldOffsetFitsU32 (index : Nat) : Bool :=
  decide (ConstructorField.slotOffset index < UInt32.size)

/-- Byte offset of a scalar field fits in wasm32 `u32` (matching
`ResidentRuntime.checkedProjectionOffset` and `ResidentMutation.checkedOffset`,
which also bounds `width < UInt32.size` and `byteOffset + bytes < UInt32.size`
for every scalar width `bytes ≤ 8 ≤ Concrete.headerBytes`). -/
def scalarFieldOffsetFitsU32 (width byteOffset : Nat) : Bool :=
  decide (ConstructorField.scalarOffset width byteOffset < UInt32.size)

def supportedLetDeclKind? (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (decl : LCNF.LetDecl .impure) :
    Option AbiKind := do
  let declared ← abiValueKind? decl.type
  match decl.value with
  | .lit literal =>
      if declared.acceptsLiteralInvariant literal then some declared else none
  | .erased =>
      if declared == .erased then some declared else none
  | .ctor info args =>
      let kinds ← args.mapM (supportedArgKind? locals)
      if constructorTagFitsI32 info && info.size == args.size &&
          kinds.all AbiKind.isObjectField &&
          (constructorKind info).refines declared then
        some declared
      else
        none
  | .oproj index objectId =>
      let objectKind ← findLocalKind? locals objectId
      if objectFieldOffsetFitsU32 index &&
          (objectKind == .object || objectKind == .tobject) && declared.isObjectField then
        some declared
      else
        none
  | .uproj index objectId =>
      let objectKind ← findLocalKind? locals objectId
      if objectFieldOffsetFitsU32 index &&
          (objectKind == .object || objectKind == .tobject) && declared == .usize then
        some declared
      else
        none
  | .sproj width byteOffset objectId =>
      let objectKind ← findLocalKind? locals objectId
      if scalarFieldOffsetFitsU32 width byteOffset &&
          (objectKind == .object || objectKind == .tobject) &&
          supportedScalarProjectionKind declared then
        some declared
      else
        none
  | .box type scalarId =>
      let scalarKind ← findLocalKind? locals scalarId
      let annotationKind ← abiValueKind? type
      let upstreamResultKind ← upstreamBoxResultKind? type
      let resultKind := boxResultKind type declared
      if annotationKind == scalarKind && supportedBoxScalarKind scalarKind &&
          (declared == .tobject || declared == upstreamResultKind) then
        some resultKind
      else
        none
  | .unbox objectId =>
      let objectKind ← findLocalKind? locals objectId
      if objectKind.isObjectLike && supportedBoxScalarKind declared then
        some declared
      else
        none
  | .isShared objectId =>
      let objectKind ← findLocalKind? locals objectId
      if objectKind.isObjectLike && declared == .uint8 then
        some declared
      else
        none
  | .reset _ objectId =>
      let objectKind ← findLocalKind? locals objectId
      if objectKind.isObjectLike then some .reuseToken else none
  | .reuse tokenId info _ args =>
      let tokenKind ← findLocalKind? locals tokenId
      let kinds ← args.mapM (supportedArgKind? locals)
      if tokenKind == .reuseToken && constructorTagFitsI32 info &&
          info.size == args.size && kinds.all AbiKind.isObjectField &&
          (constructorKind info).refines declared then
        some declared
      else
        none
  | .pap name args =>
      if supportedPartialApply program locals declared name args then
        some declared
      else
        none
  | .fvar closureId args =>
      if supportedClosureCall program locals declared closureId args then
        some declared
      else
        none
  | .fap name args =>
      if supportedNamedCall program locals declared name args then do
        let target ← program.findDecl? name
        effectiveDeclarationResultKind? target
      else none
  | value => if supportedLetValue value then some declared else none

def resultKindCompatible (actual expected : Option AbiKind) : Bool :=
  match actual, expected with
  | none, none => true
  | some actual, some expected => actual.leanCompatible expected
  | _, _ => false

abbrev SupportedCaseFacts := List (FVarId × Nat)
abbrev SupportedSharingFacts := List (FVarId × FVarId)

def findSupportedCaseFact? : SupportedCaseFacts → FVarId → Option Nat
  | [], _ => none
  | (candidate, tag) :: rest, fvarId =>
      if sameFVar candidate fvarId then some tag else findSupportedCaseFact? rest fvarId

def eraseSupportedCaseFact (facts : SupportedCaseFacts) (fvarId : FVarId) :
    SupportedCaseFacts :=
  facts.filter fun entry => !sameFVar entry.fst fvarId

def insertSupportedCaseFact (facts : SupportedCaseFacts) (fvarId : FVarId) (tag : Nat) :
    SupportedCaseFacts :=
  (fvarId, tag) :: eraseSupportedCaseFact facts fvarId

def findSupportedSharingObject? : SupportedSharingFacts → FVarId → Option FVarId
  | [], _ => none
  | (candidate, objectId) :: rest, fvarId =>
      if sameFVar candidate fvarId then some objectId
      else findSupportedSharingObject? rest fvarId

def eraseSupportedSharingFact (facts : SupportedSharingFacts) (fvarId : FVarId) :
    SupportedSharingFacts :=
  facts.filter fun entry => !sameFVar entry.fst fvarId

def insertSupportedSharingFact (facts : SupportedSharingFacts)
    (fvarId objectId : FVarId) : SupportedSharingFacts :=
  (fvarId, objectId) :: eraseSupportedSharingFact facts fvarId

def guardedErasedJoinArgumentSafe (facts : SupportedCaseFacts)
    (sharing : SupportedSharingFacts) (decl : LCNF.FunDecl .impure)
    (args : Array (LCNF.Arg .impure)) (targetParam : LCNF.Param .impure) : Bool :=
  (decl.params.zip args).any fun pair =>
    abiValueKind? pair.fst.type == some .uint8 &&
      match pair.snd with
      | .fvar actualGuard =>
          findSupportedCaseFact? facts actualGuard == some 1 &&
            (findSupportedSharingObject? sharing actualGuard).isSome &&
            fvarUsesOnlyInFalseGuard targetParam.fvarId pair.fst.fvarId false decl.value
      | _ => false

/--
The false result of `isShared actualObject` refines that exact `tobject` value
to a heap object: tagged values always report shared. The join-body check keeps
the refined parameter out of every path where that fact is unavailable.
-/
def guardedObjectJoinArgumentSafe (facts : SupportedCaseFacts)
    (sharing : SupportedSharingFacts) (decl : LCNF.FunDecl .impure)
    (args : Array (LCNF.Arg .impure)) (targetParam : LCNF.Param .impure)
    (targetArg : LCNF.Arg .impure) : Bool :=
  match targetArg with
  | .fvar actualObject =>
      (decl.params.zip args).any fun pair =>
        abiValueKind? pair.fst.type == some .uint8 &&
          match pair.snd with
          | .fvar actualGuard =>
              findSupportedCaseFact? facts actualGuard == some 0 &&
                (match findSupportedSharingObject? sharing actualGuard with
                | some sharingObject => sameFVar sharingObject actualObject
                | none => false) &&
                fvarUsesOnlyInFalseGuard targetParam.fvarId pair.fst.fvarId false decl.value
          | _ => false
  | _ => false

def supportedJumpArgs (locals : LocalKinds) (facts : SupportedCaseFacts)
    (sharing : SupportedSharingFacts) (decl : LCNF.FunDecl .impure)
    (args : Array (LCNF.Arg .impure)) : Bool :=
  args.size == decl.params.size &&
    (decl.params.zip args).all fun pair =>
      match joinParamAbiKind? decl pair.fst, supportedArgKind? locals pair.snd with
      | some expected, some actual =>
          actual.leanCompatible expected ||
            ((match pair.snd with | .erased => true | _ => false) &&
              expected == .object &&
              guardedErasedJoinArgumentSafe facts sharing decl args pair.fst) ||
            (actual == .tobject && expected == .object &&
              guardedObjectJoinArgumentSafe facts sharing decl args pair.fst pair.snd)
      | _, _ => false

/-- Production-facing case-table order accepted by the Wasm backend.

Constructor alternatives form a prefix and an optional default is last.  The
source interpreter and the generated comparison chain then inspect the same
ordered table.  This check is intentionally independent of branch-body
validation so its proof can be projected from every residual validated case
node. -/
def caseAltsNormalized : List (LCNF.Alt .impure) → Bool
  | [] => true
  | .ctorAlt _ _ :: rest => caseAltsNormalized rest
  | .default _ :: rest => rest.isEmpty
  | .alt _ _ _ h :: _ => nomatch h

private theorem supportedCode_caseAlts_sizeOf_lt (cases : LCNF.Cases .impure) :
    sizeOf cases.alts.toList < sizeOf (LCNF.Code.cases cases) := by
  rcases cases with ⟨typeName, resultType, discr, alts⟩
  rcases alts with ⟨alts⟩
  simp [LCNF.Cases.alts]
  omega

private theorem supportedCode_funDeclValue_sizeOf_lt
    (declaration : LCNF.FunDecl .impure)
    (continuation : LCNF.Code .impure) :
    sizeOf declaration.value <
      sizeOf (LCNF.Code.jp declaration continuation) := by
  cases declaration
  simp_wf
  simp only [LCNF.FunDecl.value]
  omega

mutual

def supportedCodeWithJoins (program : Fir.LeanIR.ImpureProgram)
    (joins : JoinPoints) (locals : LocalKinds) (expectedResult : Option AbiKind)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts) :
    LCNF.Code .impure → Bool
  | .let decl continuation =>
      match supportedLetDeclKind? program locals decl with
      | some kind =>
          let sharing :=
            match decl.value with
            | .isShared objectId =>
                insertSupportedSharingFact sharing decl.fvarId objectId
            | _ => eraseSupportedSharingFact sharing decl.fvarId
          supportedCodeWithJoins program joins (insertLocal locals decl.fvarId kind)
            expectedResult facts sharing continuation
      | none => false
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      let joins := (decl.fvarId, decl) :: joins
      match decl.params.foldlM (init := locals) (fun locals param => do
          let kind ← joinParamAbiKind? decl param
          some (insertLocal locals param.fvarId kind)) with
      | some bodyLocals =>
          abiTypeKnown decl.type &&
            resultKindCompatible (abiValueKind? decl.type) expectedResult &&
            supportedCodeWithJoins program joins bodyLocals
              (abiValueKind? decl.type) [] [] decl.value &&
            supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
      | none => false
  | .jmp fvarId args =>
      match findJoinPoint? joins fvarId with
      | some decl =>
          resultKindCompatible (abiValueKind? decl.type) expectedResult &&
            supportedJumpArgs locals facts sharing decl args
      | none => false
  | .cases cases =>
      let resultKnown := abiTypeKnown cases.resultType
      let altsSupported :=
        match findLocalKind? locals cases.discr with
        | some kind =>
            match supportedCaseDiscriminatorMode? kind with
            | some mode =>
                supportedAltsWithJoins program joins locals expectedResult facts
                  sharing mode cases.discr cases.alts.toList
            | none => false
        | none => false
      resultKnown &&
        resultKindCompatible (abiValueKind? cases.resultType) expectedResult &&
        caseAltsNormalized cases.alts.toList && altsSupported
  | .return fvarId =>
      match findLocalKind? locals fvarId, expectedResult with
      | some actual, some expected => actual.leanCompatible expected
      | _, _ => false
  | .unreach type =>
      abiTypeKnown type && resultKindCompatible (abiValueKind? type) expectedResult
  | .oset objectId index arg continuation =>
      match findLocalKind? locals objectId, supportedArgKind? locals arg with
      | some .object, some fieldKind =>
          objectFieldOffsetFitsU32 index && fieldKind.isObjectField &&
            supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
      | _, _ => false
  | .uset objectId index fieldId continuation =>
      objectFieldOffsetFitsU32 index &&
        findLocalKind? locals objectId == some .object &&
        findLocalKind? locals fieldId == some .usize &&
        supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
  | .sset objectId width byteOffset fieldId type continuation =>
      match findLocalKind? locals objectId, findLocalKind? locals fieldId,
          abiValueKind? type with
      | some .object, some fieldKind, some annotationKind =>
          scalarFieldOffsetFitsU32 width byteOffset &&
            fieldKind == annotationKind && supportedScalarProjectionKind fieldKind &&
            supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
      | _, _, _ => false
  | .setTag objectId tag continuation =>
      decide (tag < UInt32.size) &&
        findLocalKind? locals objectId == some .object &&
        supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
  | .inc objectId _ _ persistent continuation =>
      if persistent then
        supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
      else
        (findLocalKind? locals objectId).any AbiKind.isObjectLike &&
          supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
  | .dec objectId _ _ persistent _ continuation =>
      if persistent then
        supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
      else
        (findLocalKind? locals objectId).any AbiKind.isObjectLike &&
          supportedCodeWithJoins program joins locals expectedResult facts sharing continuation
  | .del objectId continuation =>
      findLocalKind? locals objectId == some .object &&
        supportedCodeWithJoins program joins locals expectedResult facts sharing continuation

termination_by code => sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | apply supportedCode_caseAlts_sizeOf_lt
    | apply supportedCode_funDeclValue_sizeOf_lt

def supportedAltsWithJoins (program : Fir.LeanIR.ImpureProgram)
    (joins : JoinPoints) (locals : LocalKinds) (expectedResult : Option AbiKind)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts)
    (mode : CaseDiscriminatorMode) (discr : FVarId) :
    List (LCNF.Alt .impure) → Bool
  | [] => true
  | .ctorAlt info code :: rest =>
      caseConstructorTagFits mode info &&
        supportedCodeWithJoins program joins locals expectedResult
          (insertSupportedCaseFact facts discr info.cidx) sharing code &&
        supportedAltsWithJoins program joins locals expectedResult facts sharing
          mode discr rest
  | .default code :: rest =>
      supportedCodeWithJoins program joins locals expectedResult
          (eraseSupportedCaseFact facts discr) sharing code &&
        supportedAltsWithJoins program joins locals expectedResult facts sharing
          mode discr rest
  | .alt _ _ _ h :: _ => nomatch h

termination_by alts => sizeOf alts
decreasing_by all_goals simp_all <;> omega

end

/-- Validate one alternative in the same residual state used by the total
list traversal. -/
def supportedAltWithJoins (program : Fir.LeanIR.ImpureProgram)
    (joins : JoinPoints) (locals : LocalKinds) (expectedResult : Option AbiKind)
    (facts : SupportedCaseFacts) (sharing : SupportedSharingFacts)
    (mode : CaseDiscriminatorMode) (discr : FVarId) : LCNF.Alt .impure → Bool
  | .ctorAlt info code =>
      caseConstructorTagFits mode info &&
        supportedCodeWithJoins program joins locals expectedResult
          (insertSupportedCaseFact facts discr info.cidx) sharing code
  | .default code => supportedCodeWithJoins program joins locals expectedResult
      (eraseSupportedCaseFact facts discr) sharing code
  | .alt _ _ _ h => nomatch h

/-- The proof-visible list traversal is extensionally the ordinary
one-alternative validation of every member. -/
theorem supportedAltsWithJoins_eq_all
    (program : Fir.LeanIR.ImpureProgram)
    (joins : JoinPoints) (locals : LocalKinds)
    (expectedResult : Option AbiKind) (facts : SupportedCaseFacts)
    (sharing : SupportedSharingFacts) (mode : CaseDiscriminatorMode)
    (discr : FVarId) (alternatives : List (LCNF.Alt .impure)) :
    supportedAltsWithJoins program joins locals expectedResult facts sharing mode
        discr alternatives =
      alternatives.all (supportedAltWithJoins program joins locals
        expectedResult facts sharing mode discr) := by
  induction alternatives with
  | nil => simp [supportedAltsWithJoins]
  | cons alternative rest ih =>
      cases alternative with
      | alt ctorName params code impossible => nomatch impossible
      | ctorAlt info code purity =>
          simp [supportedAltsWithJoins, supportedAltWithJoins, ih,
            Bool.and_assoc]
      | default code =>
          simp [supportedAltsWithJoins, supportedAltWithJoins, ih]

/-- In particular, the total traversal used by `supportedCodeWithJoins`
accepts exactly the alternatives accepted by the former `Array.all` shape. -/
theorem supportedAltsWithJoins_toList_eq_arrayAll
    (program : Fir.LeanIR.ImpureProgram)
    (joins : JoinPoints) (locals : LocalKinds)
    (expectedResult : Option AbiKind) (facts : SupportedCaseFacts)
    (sharing : SupportedSharingFacts) (mode : CaseDiscriminatorMode)
    (discr : FVarId) (alternatives : Array (LCNF.Alt .impure)) :
    supportedAltsWithJoins program joins locals expectedResult facts sharing mode
        discr alternatives.toList =
      alternatives.all (supportedAltWithJoins program joins locals
        expectedResult facts sharing mode discr) := by
  rw [supportedAltsWithJoins_eq_all]
  simp

/-- Every member accepted by the total alternative-list traversal is accepted
by the corresponding one-alternative judgment. -/
theorem supportedAltWithJoins_of_mem
    {program : Fir.LeanIR.ImpureProgram}
    {joins : JoinPoints} {locals : LocalKinds}
    {expectedResult : Option AbiKind} {facts : SupportedCaseFacts}
    {sharing : SupportedSharingFacts} {mode : CaseDiscriminatorMode}
    {discr : FVarId} {alternatives : List (LCNF.Alt .impure)}
    {selected : LCNF.Alt .impure}
    (supported : supportedAltsWithJoins program joins locals expectedResult facts
      sharing mode discr alternatives = true)
    (member : selected ∈ alternatives) :
    supportedAltWithJoins program joins locals expectedResult facts sharing mode
      discr selected = true := by
  induction alternatives with
  | nil => simp_all
  | cons alternative rest ih =>
      have member' := List.mem_cons.mp member
      cases alternative with
      | alt ctorName params code impossible => nomatch impossible
      | ctorAlt info code purity =>
          simp only [supportedAltsWithJoins, Bool.and_eq_true] at supported
          rcases member' with selectedHead | selectedRest
          · subst selected
            simpa [supportedAltWithJoins, Bool.and_eq_true] using supported.1
          · exact ih supported.2 selectedRest
      | default code =>
          simp only [supportedAltsWithJoins, Bool.and_eq_true] at supported
          rcases member' with selectedHead | selectedRest
          · subst selected
            simpa [supportedAltWithJoins] using supported.1
          · exact ih supported.2 selectedRest

def supportedCode (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (expectedResult : Option AbiKind) :
    LCNF.Code .impure → Bool :=
  supportedCodeWithJoins program [] locals expectedResult [] []

def supportedAlt (program : Fir.LeanIR.ImpureProgram)
    (locals : LocalKinds) (expectedResult : Option AbiKind)
    (mode : CaseDiscriminatorMode) : LCNF.Alt .impure → Bool :=
  supportedAltWithJoins program [] locals expectedResult [] [] mode ⟨`discr⟩

structure ClosureShape where
  function : Name
  arity : Nat
  fixed : Nat
  deriving Inhabited, BEq

abbrev ClosureShapes := List (FVarId × ClosureShape)

def findClosureShape? : ClosureShapes → FVarId → Option ClosureShape
  | [], _ => none
  | (candidate, shape) :: rest, fvarId =>
      if candidate.name == fvarId.name then some shape
      else findClosureShape? rest fvarId

def insertClosureShape (shapes : ClosureShapes) (fvarId : FVarId)
    (shape? : Option ClosureShape) : ClosureShapes :=
  let rest := shapes.filter fun entry => entry.fst.name != fvarId.name
  match shape? with
  | some shape => (fvarId, shape) :: rest
  | none => rest

def closureResultShape? (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) : LCNF.LetValue .impure → Option ClosureShape
  | .pap name args => do
      let target ← program.findDecl? name
      if args.size < target.params.size then
        some { function := name, arity := target.params.size, fixed := args.size }
      else
        none
  | .fvar fvarId args => do
      let shape ← findClosureShape? shapes fvarId
      let newFixed := shape.fixed + args.size
      if args.isEmpty then some shape
      else if newFixed < shape.arity then some { shape with fixed := newFixed }
      else none
  | _ => none

def closureApplicationSafe (shapes : ClosureShapes) : LCNF.LetValue .impure → Bool
  | .fvar fvarId args =>
      if args.isEmpty then (findClosureShape? shapes fvarId).isSome
      else
        (findClosureShape? shapes fvarId).any fun shape =>
          shape.fixed + args.size <= shape.arity
  | _ => true

private theorem closureFlowSafeCode_alt_sizeOf_lt
    (cases : LCNF.Cases .impure) (alternative : LCNF.Alt .impure)
    (member : alternative ∈ cases.alts) :
    sizeOf alternative < sizeOf (LCNF.Code.cases cases) := by
  have smaller := Array.sizeOf_lt_of_mem member
  cases cases
  simp [LCNF.Cases.alts] at *
  omega

mutual

/-- Production closure-flow traversal. Attached case alternatives carry only
the membership evidence needed for structural descent; the executable array
walk, shape propagation and application checks are unchanged. -/
def closureFlowSafeCode (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) : LCNF.Code .impure → Bool
  | .let decl continuation =>
      closureApplicationSafe shapes decl.value &&
        closureFlowSafeCode program
          (insertClosureShape shapes decl.fvarId
            (closureResultShape? program shapes decl.value)) continuation
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      let bodyShapes := decl.params.foldl (init := shapes) fun shapes param =>
        insertClosureShape shapes param.fvarId none
      closureFlowSafeCode program bodyShapes decl.value &&
        closureFlowSafeCode program shapes continuation
  | .jmp .. => true
  | .cases cases =>
      cases.alts.attach.all fun alternative =>
        closureFlowSafeAlt program shapes alternative.val
  | .oset _ _ _ continuation
  | .uset _ _ _ continuation
  | .sset _ _ _ _ _ continuation
  | .setTag _ _ continuation
  | .inc _ _ _ _ continuation
  | .dec _ _ _ _ _ continuation
  | .del _ continuation => closureFlowSafeCode program shapes continuation
  | .return .. | .unreach .. => true

termination_by code => sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | apply supportedCode_funDeclValue_sizeOf_lt
    | apply closureFlowSafeCode_alt_sizeOf_lt
      exact Subtype.property _

def closureFlowSafeAlt (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) : LCNF.Alt .impure → Bool
  | .ctorAlt _ code | .default code => closureFlowSafeCode program shapes code
  | .alt _ _ _ h => nomatch h

termination_by alternative => sizeOf alternative
decreasing_by all_goals simp_all <;> omega

end

@[simp] theorem closureFlowSafeCode_return (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (fvarId : FVarId) :
    closureFlowSafeCode program shapes (.return fvarId) = true := by
  rw [closureFlowSafeCode]

@[simp] theorem closureFlowSafeCode_unreach (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (type : Expr) :
    closureFlowSafeCode program shapes (.unreach type) = true := by
  rw [closureFlowSafeCode]

@[simp] theorem closureFlowSafeCode_jmp (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (fvarId : FVarId) (args : Array (LCNF.Arg .impure)) :
    closureFlowSafeCode program shapes (.jmp fvarId args) = true := by
  rw [closureFlowSafeCode]

theorem closureFlowSafeCode_let (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (decl : LCNF.LetDecl .impure)
    (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (.let decl continuation) =
      (closureApplicationSafe shapes decl.value &&
        closureFlowSafeCode program
          (insertClosureShape shapes decl.fvarId
            (closureResultShape? program shapes decl.value)) continuation) := by
  rw [closureFlowSafeCode]

theorem closureFlowSafeCode_jp (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (decl : LCNF.FunDecl .impure)
    (continuation : LCNF.Code .impure) :
    closureFlowSafeCode program shapes (.jp decl continuation) =
      (closureFlowSafeCode program
          (decl.params.foldl (init := shapes) fun shapes param =>
            insertClosureShape shapes param.fvarId none) decl.value &&
        closureFlowSafeCode program shapes continuation) := by
  rw [closureFlowSafeCode]

/-- Recover the original array-all branch equation without exposing the
proof-only attached element view to callers. This is an equation for the
total production traversal, not a correspondence axiom for the old opaque one. -/
theorem closureFlowSafeCode_cases (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (cases : LCNF.Cases .impure) :
    closureFlowSafeCode program shapes (.cases cases) =
      cases.alts.all (closureFlowSafeAlt program shapes) := by
  rw [closureFlowSafeCode]
  simpa only [Array.unattach_attach] using
    (Array.all_subtype (xs := cases.alts.attach)
      (g := closureFlowSafeAlt program shapes) (by intros; rfl) rfl)

@[simp] theorem closureFlowSafeAlt_ctorAlt (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (info : LCNF.CtorInfo) (code : LCNF.Code .impure) :
    closureFlowSafeAlt program shapes (.ctorAlt info code) =
      closureFlowSafeCode program shapes code := by
  rw [closureFlowSafeAlt]

@[simp] theorem closureFlowSafeAlt_default (program : Fir.LeanIR.ImpureProgram)
    (shapes : ClosureShapes) (code : LCNF.Code .impure) :
    closureFlowSafeAlt program shapes (.default code) =
      closureFlowSafeCode program shapes code := by
  rw [closureFlowSafeAlt]

def closureFlowSafeProgram (program : Fir.LeanIR.ImpureProgram) : Bool :=
  program.decls.all fun decl =>
    match decl.value with
    | .code code => closureFlowSafeCode program [] code
    | .extern _ => true

/-- Program lifting retains every declaration check. In particular, this is
not a special acceptance path for return-only programs. -/
theorem closureFlowSafeProgram_iff (program : Fir.LeanIR.ImpureProgram) :
    closureFlowSafeProgram program = true ↔
      ∀ declaration ∈ program.decls,
        (match declaration.value with
        | .code code => closureFlowSafeCode program [] code
        | .extern _ => true) = true := by
  simp only [closureFlowSafeProgram, Array.all_eq_true']

theorem closureFlowSafeProgram_singleton (program : Fir.LeanIR.ImpureProgram)
    (declaration : LCNF.Decl .impure) (declarations : program.decls = #[declaration]) :
    closureFlowSafeProgram program =
      match declaration.value with
      | .code code => closureFlowSafeCode program [] code
      | .extern _ => true := by
  simp [closureFlowSafeProgram, declarations]
  rfl

theorem closureFlowSafeProgram_singleton_code (program : Fir.LeanIR.ImpureProgram)
    (declaration : LCNF.Decl .impure) (declarations : program.decls = #[declaration])
    (code : LCNF.Code .impure) (body : declaration.value = .code code) :
    closureFlowSafeProgram program = closureFlowSafeCode program [] code := by
  rw [closureFlowSafeProgram_singleton program declaration declarations, body]

theorem closureFlowSafeProgram_singleton_extern (program : Fir.LeanIR.ImpureProgram)
    (declaration : LCNF.Decl .impure) (declarations : program.decls = #[declaration])
    (external : ExternAttrData) (body : declaration.value = .extern external) :
    closureFlowSafeProgram program = true := by
  rw [closureFlowSafeProgram_singleton program declaration declarations, body]

/--
Static evidence carried from a constructor value through `reset` to `reuse`.

`emptyToken` means that resetting the value can only produce the zero reuse
token. `retainedAtLeast bytes` means that every nonzero token produced by
reset retains an allocation of at least `bytes`; reset may still produce zero
for a shared or persistent object.
-/
inductive ReuseCapacityEvidence where
  | emptyToken
  | retainedAtLeast (bytes : Nat)
  deriving Inhabited, BEq, Repr

abbrev ReuseCapacityFacts := List (FVarId × ReuseCapacityEvidence)

def eraseReuseCapacityFact (facts : ReuseCapacityFacts) (fvarId : FVarId) :
    ReuseCapacityFacts :=
  facts.filter fun entry => entry.fst.name != fvarId.name

def insertReuseCapacityFact (facts : ReuseCapacityFacts) (fvarId : FVarId)
    (evidence : ReuseCapacityEvidence) : ReuseCapacityFacts :=
  (fvarId, evidence) :: eraseReuseCapacityFact facts fvarId

def findReuseCapacityEvidence? : ReuseCapacityFacts → FVarId →
    Option ReuseCapacityEvidence
  | [], _ => none
  | (candidate, evidence) :: rest, fvarId =>
      if candidate.name == fvarId.name then some evidence
      else findReuseCapacityEvidence? rest fvarId

def constructorAllocatesHeap (info : LCNF.CtorInfo) : Bool :=
  info.size != 0 || info.usize != 0 || info.ssize != 0

def constructorReuseCapacityEvidence (info : LCNF.CtorInfo) :
    ReuseCapacityEvidence :=
  if constructorAllocatesHeap info then
    .retainedAtLeast (Concrete.ConstructorLayout.ofInfo info).allocationBytes
  else
    .emptyToken

/--
An empty token always allocates fresh storage. A nonempty token is safe only
when the replacement fits the lower bound carried from its reset source.
-/
def ReuseCapacityEvidence.fits (evidence : ReuseCapacityEvidence)
    (info : LCNF.CtorInfo) : Bool :=
  match evidence with
  | .emptyToken => true
  | .retainedAtLeast bytes =>
      decide ((Concrete.ConstructorLayout.ofInfo info).allocationBytes ≤ bytes)

/--
Capacity evidence for the value returned by a successful reuse. A definitely
empty token follows ordinary constructor allocation. Otherwise either the
operation allocated fresh storage or it retained a fitting old allocation, so
the replacement layout is a valid lower bound for subsequent reuse.
-/
def ReuseCapacityEvidence.afterReuse (evidence : ReuseCapacityEvidence)
    (info : LCNF.CtorInfo) : ReuseCapacityEvidence :=
  match evidence with
  | .emptyToken => constructorReuseCapacityEvidence info
  | .retainedAtLeast _ =>
      .retainedAtLeast (Concrete.ConstructorLayout.ofInfo info).allocationBytes

def findFittingReuseCapacityEvidence? (facts : ReuseCapacityFacts)
    (tokenId : FVarId) (info : LCNF.CtorInfo) :
    Option ReuseCapacityEvidence := do
  let evidence ← findReuseCapacityEvidence? facts tokenId
  if evidence.fits info then some evidence else none

/-
Conservative wasm32 retained-capacity analysis for reset/reuse.

Facts are created by direct constructor allocation and preserved through
successful fitting reuse. Unknown object-producing operations remain
admissible, but a later reuse of a token reset from such an object is rejected
until a stronger provenance theorem is supplied. Join parameters likewise do
not inherit facts implicitly.
-/

private theorem reuseCapacity_caseAlts_sizeOf_lt (cases : LCNF.Cases .impure) :
    sizeOf cases.alts.toList < sizeOf (LCNF.Code.cases cases) := by
  rcases cases with ⟨typeName, resultType, discr, alts⟩
  rcases alts with ⟨alts⟩
  simp [LCNF.Cases.alts]
  omega

private theorem reuseCapacity_funDeclValue_sizeOf_lt
    (declaration : LCNF.FunDecl .impure)
    (continuation : LCNF.Code .impure) :
    sizeOf declaration.value <
      sizeOf (LCNF.Code.jp declaration continuation) := by
  cases declaration
  simp_wf
  simp only [LCNF.FunDecl.value]
  omega

/-- Authoritative static fact transfer for one result-producing `let`.
`none` is the validator's rejection of a reuse whose token provenance is
unknown or whose retained allocation is too small. -/
def reuseCapacityLetFacts? (facts : ReuseCapacityFacts)
    (decl : LCNF.LetDecl .impure) : Option ReuseCapacityFacts :=
  match decl.value with
  | .ctor info _ =>
      some (insertReuseCapacityFact facts decl.fvarId
        (constructorReuseCapacityEvidence info))
  | .reset _ objectId =>
      some <| match findReuseCapacityEvidence? facts objectId with
        | some evidence => insertReuseCapacityFact facts decl.fvarId evidence
        | none => eraseReuseCapacityFact facts decl.fvarId
  | .reuse tokenId info _ _ =>
      match findFittingReuseCapacityEvidence? facts tokenId info with
      | some evidence =>
          some (insertReuseCapacityFact facts decl.fvarId
            (evidence.afterReuse info))
      | none => none
  | _ => some (eraseReuseCapacityFact facts decl.fvarId)

mutual

def reuseCapacitySafeCode (facts : ReuseCapacityFacts) :
    LCNF.Code .impure → Bool
  | .let decl continuation =>
      match reuseCapacityLetFacts? facts decl with
      | some nextFacts => reuseCapacitySafeCode nextFacts continuation
      | none => false
  | .fun _ _ h => nomatch h
  | .jp decl continuation =>
      reuseCapacitySafeCode facts decl.value &&
        reuseCapacitySafeCode facts continuation
  | .cases cases => reuseCapacitySafeAlts facts cases.alts.toList
  | .oset _ _ _ continuation
  | .uset _ _ _ continuation
  | .sset _ _ _ _ _ continuation
  | .setTag _ _ continuation
  | .inc _ _ _ _ continuation
  | .dec _ _ _ _ _ continuation
  | .del _ continuation => reuseCapacitySafeCode facts continuation
  | .jmp .. | .return .. | .unreach .. => true

termination_by code => sizeOf code
decreasing_by
  all_goals simp_all <;> try omega
  all_goals first
    | apply reuseCapacity_caseAlts_sizeOf_lt
    | apply reuseCapacity_funDeclValue_sizeOf_lt

def reuseCapacitySafeAlts (facts : ReuseCapacityFacts) :
    List (LCNF.Alt .impure) → Bool
  | [] => true
  | .ctorAlt _ code :: rest
  | .default code :: rest =>
      reuseCapacitySafeCode facts code && reuseCapacitySafeAlts facts rest
  | .alt _ _ _ h :: _ => nomatch h

termination_by alts => sizeOf alts
decreasing_by all_goals simp_all <;> omega

end

def reuseCapacitySafeProgram (program : Fir.LeanIR.ImpureProgram) : Bool :=
  program.decls.all fun decl =>
    match decl.value with
    | .code code => reuseCapacitySafeCode [] code
    | .extern _ => true

theorem ReuseCapacityEvidence.retainedAtLeast_fits_iff
    (available : Nat) (info : LCNF.CtorInfo) :
    (ReuseCapacityEvidence.retainedAtLeast available).fits info = true ↔
      (Concrete.ConstructorLayout.ofInfo info).allocationBytes ≤ available := by
  simp [ReuseCapacityEvidence.fits]

/--
The reuse gate can return evidence only when it came from the token's tracked
provenance and fits the concrete replacement layout.
-/
theorem findFittingReuseCapacityEvidence?_eq_some
    (facts : ReuseCapacityFacts) (tokenId : FVarId)
    (info : LCNF.CtorInfo) (evidence : ReuseCapacityEvidence)
    (found :
      findFittingReuseCapacityEvidence? facts tokenId info = some evidence) :
    findReuseCapacityEvidence? facts tokenId = some evidence ∧
      evidence.fits info = true := by
  cases trackedEq : findReuseCapacityEvidence? facts tokenId with
  | none =>
      simp [findFittingReuseCapacityEvidence?, trackedEq] at found
  | some tracked =>
      by_cases fits : tracked.fits info = true
      · simp [findFittingReuseCapacityEvidence?, trackedEq, fits] at found
        subst tracked
        exact ⟨rfl, fits⟩
      · simp [findFittingReuseCapacityEvidence?, trackedEq, fits] at found

theorem findFittingReuseCapacityEvidence?_retained_layoutFits
    (facts : ReuseCapacityFacts) (tokenId : FVarId)
    (info : LCNF.CtorInfo) (available : Nat)
    (found : findFittingReuseCapacityEvidence? facts tokenId info =
      some (.retainedAtLeast available)) :
    (Concrete.ConstructorLayout.ofInfo info).allocationBytes ≤ available := by
  have fits :=
    (findFittingReuseCapacityEvidence?_eq_some facts tokenId info
      (.retainedAtLeast available) found).2
  exact
    (ReuseCapacityEvidence.retainedAtLeast_fits_iff available info).mp fits

/-- An accepted result-producing head checks its continuation under the
authoritative fact transfer. -/
theorem reuseCapacitySafeCode_let_head
    (facts nextFacts : ReuseCapacityFacts)
    (decl : LCNF.LetDecl .impure)
    (continuation : LCNF.Code .impure)
    (transfer : reuseCapacityLetFacts? facts decl = some nextFacts)
    (safe : reuseCapacitySafeCode facts (.let decl continuation) = true) :
    reuseCapacitySafeCode nextFacts continuation = true := by
  simpa only [reuseCapacitySafeCode, transfer] using safe

/--
Every reuse at the head of an accepted code spine has tracked, fitting
capacity evidence. This is the decomposition rule used by the
syntax-directed concrete simulation.
-/
theorem reuseCapacitySafeCode_reuse_head
    (facts : ReuseCapacityFacts) (decl : LCNF.LetDecl .impure)
    (continuation : LCNF.Code .impure) (tokenId : FVarId)
    (info : LCNF.CtorInfo) (updateHeader : Bool)
    (args : Array (LCNF.Arg .impure))
    (valueEq : decl.value = .reuse tokenId info updateHeader args)
    (safe : reuseCapacitySafeCode facts (.let decl continuation) = true) :
    ∃ evidence,
      findFittingReuseCapacityEvidence? facts tokenId info = some evidence ∧
        findReuseCapacityEvidence? facts tokenId = some evidence ∧
        evidence.fits info = true := by
  cases found :
      findFittingReuseCapacityEvidence? facts tokenId info with
  | some evidence =>
    have tracked :=
      findFittingReuseCapacityEvidence?_eq_some facts tokenId info evidence found
    exact ⟨evidence, rfl, tracked⟩
  | none =>
    simp [reuseCapacitySafeCode, reuseCapacityLetFacts?, valueEq, found] at safe

theorem reuseCapacitySafeProgram_code
    (program : Fir.LeanIR.ImpureProgram) (decl : LCNF.Decl .impure)
    (code : LCNF.Code .impure)
    (safe : reuseCapacitySafeProgram program = true)
    (member : decl ∈ program.decls)
    (valueEq : decl.value = .code code) :
    reuseCapacitySafeCode [] code = true := by
  unfold reuseCapacitySafeProgram at safe
  have declSafe := (Array.all_eq_true'.mp safe) decl member
  simpa [valueEq] using declSafe

def supportedDecl (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) : Bool :=
  Fir.LeanIR.ImpureHygiene.declHygienic decl &&
    ((declarationParameterIdsUnique decl && (applyArity? decl.name == none)) &&
      abiTypeKnown decl.type &&
      match addSupportedDeclarationParams? program decl, decl.value with
      | some _, .extern _ => true
      | some locals, .code code =>
          supportedCode program locals (effectiveDeclarationResultKind? decl) code
      | _, _ => false)

theorem supportedDecl_declHygienic
    (accepted : supportedDecl program decl = true) :
    Fir.LeanIR.ImpureHygiene.declHygienic decl = true := by
  simp only [supportedDecl, Bool.and_eq_true] at accepted
  exact accepted.1

def supportedProgram (program : Fir.LeanIR.ImpureProgram) : Bool :=
  program.decls.all (supportedDecl program) &&
    closureFlowSafeProgram program &&
    reuseCapacitySafeProgram program

/-- Proposition used as the domain of the initial lowering theorem. -/
def WasmSupported (program : Fir.LeanIR.ImpureProgram) : Prop :=
  supportedProgram program = true

theorem WasmSupported.reuseCapacitySafe
    {program : Fir.LeanIR.ImpureProgram} (supported : WasmSupported program) :
    reuseCapacitySafeProgram program = true := by
  simp [WasmSupported, supportedProgram] at supported
  exact supported.2

/-- Wasm admission retains the existing impure phase hygiene invariant. -/
theorem WasmSupported.impureHygienic
    {program : Fir.LeanIR.ImpureProgram} (supported : WasmSupported program) :
    program.ImpureHygienic := by
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at supported
  unfold Fir.LeanIR.Program.ImpureHygienic
  rw [Array.all_eq_true']
  intro decl member
  exact supportedDecl_declHygienic
    ((Array.all_eq_true'.mp supported.1.1) decl member)

inductive ValidationError where
  | externalDeclaration (name : Name)
  | unsupportedCode (name : Name)
  deriving Inhabited, BEq, Repr

def validateSupportedDecl (program : Fir.LeanIR.ImpureProgram)
    (decl : LCNF.Decl .impure) : Except ValidationError Unit := do
  match decl.value with
  | .extern _ =>
      unless supportedDecl program decl do
        throw (.externalDeclaration decl.name)
  | .code code =>
      unless supportedDecl program decl && reuseCapacitySafeCode [] code do
        throw (.unsupportedCode decl.name)

def validateSupported (program : Fir.LeanIR.ImpureProgram) : Except ValidationError Unit :=
  program.decls.forM (validateSupportedDecl program)

inductive SupportedLoweringError where
  | validation (error : ValidationError)
  | lowering (error : CompileError)
  deriving Inhabited, BEq, Repr

def lowerSupported (program : Fir.LeanIR.ImpureProgram) :
    Except SupportedLoweringError Module := do
  match validateSupported program with
  | .ok _ => pure ()
  | .error error => throw (.validation error)
  match lower program with
  | .ok module => pure module
  | .error error => throw (.lowering error)

/--
Validate the ordinary supported-LCNF contract, then lower closure applications
against an explicitly supplied finite target set. The semantic closed-boundary
premise is intentionally supplied by the higher-level package capability.
-/
def lowerSupportedWithClosureTargets (program : Fir.LeanIR.ImpureProgram)
    (targets : Array Name) : Except SupportedLoweringError Module := do
  match validateSupported program with
  | .ok _ => pure ()
  | .error error => throw (.validation error)
  match lowerWithClosureTargets program targets with
  | .ok module => pure module
  | .error error => throw (.lowering error)

end Fir.Wasm
