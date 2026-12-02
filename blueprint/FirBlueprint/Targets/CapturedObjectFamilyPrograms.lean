import FirBlueprint.Targets.CapturedCorePrograms
import FirBlueprint.Targets.ObjectFamilyCoreFragment

/-!
# Captured object-family programs

The declarations below use the compiler's final impure LCNF, reified directly
from the Lean source. The option-to-pair example uses the previously captured
declaration group.
-/

open Lean Lean.Compiler Elab Command
open Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts.CoreFragment FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.CapturedCorePrograms
open FirBlueprint.Targets.ObjectFamilyCoreFragment

namespace FirBlueprint.Targets.CapturedObjectFamilyPrograms

inductive Chain where
  | unmarked
  | marked
  | next (tail : Chain)

/-- Read the terminal constructor after following any number of links. -/
def sourceChainMarker (chain : @& Chain) : Nat :=
  match chain with
  | .unmarked => 0
  | .marked => 1
  | .next tail => sourceChainMarker tail

inductive Choice where
  | empty
  | single (value : Nat)
  | paired (value : Nat × Nat)

@[noinline] def sourceBuildChoice (input : @& Option Nat) (fallback : Nat) : Choice :=
  match input with
  | none => .single fallback
  | some _ => .paired (fallback, 7)

def sourceMatchChoice (input : @& Choice) : Nat :=
  match input with
  | .empty => 7
  | .single n => n + n
  | .paired pair => pair.1 + pair.2

run_cmd do
  let qualify := (`FirBlueprint.Targets.CapturedObjectFamilyPrograms ++ ·)
  for (entry, program, declarations) in #[
      (``sourceChainMarker, `capturedChainMarker, #[(``sourceChainMarker, `chainDecl)]),
      (``sourceBuildChoice, `capturedBuildChoice, #[(``sourceBuildChoice, `buildDecl)]),
      (``sourceMatchChoice, `capturedMatchChoice,
        #[(``sourceMatchChoice, `matchDecl), (``Nat.add, `matchAddDecl)])] do
    let artifact ← liftCoreM <| withoutModifyingEnv <| Fir.Compiler.Lcnf.compileEntry entry
    let program := qualify program
    let _ ← liftCoreM <| Fir.Compiler.Lcnf.Reify.defineArtifact program artifact
    for (name, declaration) in declarations do
      liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations program name (qualify declaration)
    addDeclarationRangesFromSyntax program (← getRef)
  liftTermElabM <| Fir.Compiler.Lcnf.Reify.defineDeclEquations
    ``capturedOptionPair ``Nat.add (qualify `pairAddDecl)

open private codeOf evalOne evalTwo from FirBlueprint.Targets.CoreFragmentPreservation

theorem capturedChainMarker_core : CoreProgram capturedChainMarker ``sourceChainMarker := by
  refine ⟨by unfold Program.NamesUnique; decide +kernel, by apply List.nodup_singleton,
    rfl, ?_⟩
  intro decl member
  change decl ∈ [chainDecl] at member
  rw [List.mem_singleton] at member
  subst decl
  decide +kernel

theorem capturedBuildChoice_core : CoreProgram capturedBuildChoice ``sourceBuildChoice := by
  refine ⟨by unfold Program.NamesUnique; decide +kernel, by apply List.nodup_singleton,
    rfl, ?_⟩
  intro decl member
  change decl ∈ [buildDecl] at member
  rw [List.mem_singleton] at member
  subst decl
  decide +kernel

theorem capturedMatchChoice_core : CoreProgram capturedMatchChoice ``sourceMatchChoice := by
  refine ⟨by unfold Program.NamesUnique; decide +kernel, by apply List.nodup_singleton,
    rfl, ?_⟩
  intro decl member
  change decl ∈ [matchDecl, capturedMatchChoice.decls[1]] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with head | external
  all_goals subst decl; decide +kernel

open private checkDeclaration checkAnnotations annotationKind? checkedDeclarationHygiene
  from FirBlueprint.Targets.ObjectFamilyCoreFragment
open private noForwarding codeStaticSafety uniqueParamIds ParameterABI parameterRows parameterKinds from FirBlueprint.Targets.CoreFragmentLowering
open private erasedOnlyParameterAux parameterAcceptsErasedForwardingAux
  erasedParameterTraversalFuel fvarForwardedToErasedParameterAux from Fir.Wasm.Lower
open Fir.LeanIR.ImpureHygiene (paramIds)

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
            by simpa only [value] using (source.declarations d mem).2.2
          have absent := noForwarding valid fuel ((d.name, p.fvarId.name) :: visited) p.fvarId
            (fun callee found parameter parameterMem => ih _ callee found parameter parameterMem)
          simp [erasedOnlyParameterAux, value, absent]
      rw [parameterAcceptsErasedForwardingAux, wide d mem p pm]
      simp [erasedParameterSinkType_tobject, noPath]
  cases value : decl.value with
  | extern _ => simp [erasedOnlyParameter, value]
  | code body =>
    have valid : CoreCode program { vars := (paramIds decl.params).map (·.name) } body :=
      by simpa only [value] using (source.declarations decl member).2.2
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
    have valid := (source.declarations d (Array.mem_toList_iff.mpr member)).2.2
    cases value : d.value with
    | extern _ => rfl
    | code body => exact (codeStaticSafety (by simpa only [value] using valid)).1 []
  · intro d member
    have valid := (source.declarations d (Array.mem_toList_iff.mpr member)).2.2
    cases value : d.value with
    | extern _ => rfl
    | code body => exact (codeStaticSafety (by simpa only [value] using valid)).2 []

private theorem wideResult {decl : LCNF.Decl .impure} (wide : decl.type = LCNF.ImpureType.tobject) :
    ∃ kind, effectiveDeclarationResultKind? decl = some kind ∧ kind.isObjectLike = true := by
  have compatible := FirBlueprint.Targets.tobjectResultCompatible decl (by rw [wide, abiKind?_tobject])
  cases selected : effectiveDeclarationResultKind? decl with
  | none => simp [selected, resultKindCompatible] at compatible
  | some kind =>
    refine ⟨kind, rfl, ?_⟩
    cases kind <;> first | rfl | simp [selected, resultKindCompatible, AbiKind.leanCompatible,
      AbiKind.refines, AbiKind.isObjectLike] at compatible

private theorem pairParameters :
    ∀ d ∈ capturedOptionPair.decls.toList, ∀ p ∈ d.params.toList,
      p.type = LCNF.ImpureType.tobject := by
  intro d hd p hp
  change d ∈ [optionPairDecl, makePairDecl, pairAddDecl] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd | hd | hd <;> subst d <;>
    (change _ ∈ [_, _] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp;
     rcases hp with rfl | rfl <;> rfl)

private theorem chainParameters :
    ∀ d ∈ capturedChainMarker.decls.toList, ∀ p ∈ d.params.toList,
      p.type = LCNF.ImpureType.tobject := by
  intro d hd p hp
  change d ∈ [chainDecl] at hd
  obtain rfl := List.mem_singleton.mp hd
  change p ∈ [chainDecl.params[0]] at hp
  obtain rfl := List.mem_singleton.mp hp
  rfl

private theorem buildParameters :
    ∀ d ∈ capturedBuildChoice.decls.toList, ∀ p ∈ d.params.toList,
      p.type = LCNF.ImpureType.tobject := by
  intro d hd p hp
  change d ∈ [buildDecl] at hd
  obtain rfl := List.mem_singleton.mp hd
  change p ∈ [buildDecl.params[0], buildDecl.params[1]] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

private theorem matchParameters :
    ∀ d ∈ capturedMatchChoice.decls.toList, ∀ p ∈ d.params.toList,
      p.type = LCNF.ImpureType.tobject := by
  intro d hd p hp
  change d ∈ [matchDecl, matchAddDecl] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · change p ∈ [matchDecl.params[0]] at hp
    obtain rfl := List.mem_singleton.mp hp
    rfl
  · change p ∈ [matchAddDecl.params[0], matchAddDecl.params[1]] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl

private theorem captureParameterABI {program : ImpureProgram} {entry : Name}
    (source : CoreProgram program entry)
    (wide : ∀ decl ∈ program.decls.toList, ∀ p ∈ decl.params.toList,
      p.type = LCNF.ImpureType.tobject)
    {decl : LCNF.Decl .impure} (member : decl ∈ program.decls.toList) :
    ParameterABI program decl :=
  fun p occurs => ⟨wide decl member p occurs, captureParametersRetained source wide member p⟩

@[local simp] private theorem abiTobj : abiKind? (.const `tobj []) = .ok (some .tobject) := rfl
@[local simp] private theorem abiObj : abiKind? (.const `obj []) = .ok (some .object) := rfl
@[local simp] private theorem abiTagged : abiKind? (.const `tagged []) = .ok (some .tagged) := rfl

private theorem chainDeclMember : chainDecl ∈ capturedChainMarker.decls.toList := by
  change chainDecl ∈ [chainDecl]
  simp

private theorem chainDeclAnnotations : checkDeclaration capturedChainMarker chainDecl = true := by
  have kept : ∀ p : LCNF.Param .impure, erasedOnlyParameter capturedChainMarker chainDecl p = false :=
    captureParametersRetained capturedChainMarker_core chainParameters chainDeclMember
  rw [checkDeclaration, chainDecl.body]
  have parameters : chainDecl.params = #[chainDecl.params[0]] := rfl
  rw [parameters]
  simp only [kept, Bool.not_false]
  decide +kernel

private theorem buildDeclMember : buildDecl ∈ capturedBuildChoice.decls.toList := by
  change buildDecl ∈ [buildDecl]
  simp

private theorem buildDeclAnnotations : checkDeclaration capturedBuildChoice buildDecl = true := by
  have kept : ∀ p : LCNF.Param .impure, erasedOnlyParameter capturedBuildChoice buildDecl p = false :=
    captureParametersRetained capturedBuildChoice_core buildParameters buildDeclMember
  rw [checkDeclaration, buildDecl.body]
  have parameters : buildDecl.params = #[buildDecl.params[0], buildDecl.params[1]] := rfl
  rw [parameters]
  simp only [kept, Bool.not_false]
  decide +kernel

private theorem matchDeclMember : matchDecl ∈ capturedMatchChoice.decls.toList := by
  change matchDecl ∈ [matchDecl, matchAddDecl]
  simp

private theorem matchDeclAnnotations : checkDeclaration capturedMatchChoice matchDecl = true := by
  have kept : ∀ p : LCNF.Param .impure, erasedOnlyParameter capturedMatchChoice matchDecl p = false :=
    captureParametersRetained capturedMatchChoice_core matchParameters matchDeclMember
  rw [checkDeclaration, matchDecl.body]
  have parameters : matchDecl.params = #[matchDecl.params[0]] := rfl
  rw [parameters]
  simp only [kept, Bool.not_false]
  decide +kernel

private theorem matchAddDeclMember : matchAddDecl ∈ capturedMatchChoice.decls.toList := by
  change matchAddDecl ∈ [matchDecl, matchAddDecl]
  simp

private theorem matchAddDeclAnnotations : checkDeclaration capturedMatchChoice matchAddDecl = true := by
  decide +kernel

private theorem matchAddDeclSupported : supportedDecl capturedMatchChoice matchAddDecl = true := by
  have core := capturedMatchChoice_core.declarations matchAddDecl matchAddDeclMember
  have hygiene := checkedDeclarationHygiene core matchAddDeclAnnotations
  have abi := captureParameterABI capturedMatchChoice_core matchParameters matchAddDeclMember
  rw [supportedDecl, hygiene, uniqueParamIds core, (parameterRows abi).1, matchAddDecl.body]
  rfl

private theorem optionPairDeclMember : optionPairDecl ∈ capturedOptionPair.decls.toList := by
  change optionPairDecl ∈ [optionPairDecl, makePairDecl, pairAddDecl]
  simp

private theorem optionPairDeclAnnotations : checkDeclaration capturedOptionPair optionPairDecl = true := by
  have kept : ∀ p : LCNF.Param .impure, erasedOnlyParameter capturedOptionPair optionPairDecl p = false :=
    captureParametersRetained capturedOptionPair_core pairParameters optionPairDeclMember
  rw [checkDeclaration, optionPairDecl.body]
  have parameters : optionPairDecl.params = #[optionPairDecl.params[0], optionPairDecl.params[1]] := rfl
  rw [parameters]
  simp only [kept, Bool.not_false]
  decide +kernel

private theorem pairAddDeclMember : pairAddDecl ∈ capturedOptionPair.decls.toList := by
  change pairAddDecl ∈ [optionPairDecl, makePairDecl, pairAddDecl]
  simp

private theorem pairAddDeclAnnotations : checkDeclaration capturedOptionPair pairAddDecl = true := by
  decide +kernel

private theorem pairAddDeclSupported : supportedDecl capturedOptionPair pairAddDecl = true := by
  have core := capturedOptionPair_core.declarations pairAddDecl pairAddDeclMember
  have hygiene := checkedDeclarationHygiene core pairAddDeclAnnotations
  have abi := captureParameterABI capturedOptionPair_core pairParameters pairAddDeclMember
  rw [supportedDecl, hygiene, uniqueParamIds core, (parameterRows abi).1, pairAddDecl.body]
  rfl

private theorem makePairDeclMember : makePairDecl ∈ capturedOptionPair.decls.toList := by
  change makePairDecl ∈ [optionPairDecl, makePairDecl, pairAddDecl]
  simp

private theorem makePairDeclAnnotations : checkDeclaration capturedOptionPair makePairDecl = true := by
  have kept : ∀ p : LCNF.Param .impure, erasedOnlyParameter capturedOptionPair makePairDecl p = false :=
    captureParametersRetained capturedOptionPair_core pairParameters makePairDeclMember
  rw [checkDeclaration, makePairDecl.body]
  have parameters : makePairDecl.params = #[makePairDecl.params[0], makePairDecl.params[1]] := rfl
  rw [parameters]
  simp only [kept, Bool.not_false]
  decide +kernel

private theorem chainDeclSupported : supportedDecl capturedChainMarker chainDecl = true := by
  have core := capturedChainMarker_core.declarations chainDecl chainDeclMember
  have hygiene := checkedDeclarationHygiene core chainDeclAnnotations
  have rows : addSupportedDeclarationParams? capturedChainMarker chainDecl =
      some [(⟨.num `_uniq 1⟩, .tobject)] :=
    (parameterRows (captureParameterABI capturedChainMarker_core chainParameters chainDeclMember)).1
  have known : abiTypeKnown chainDecl.type = true := rfl
  rw [supportedDecl, hygiene, uniqueParamIds core, known, rows, chainDecl.body]
  change supportedCode capturedChainMarker
    [(⟨.num `_uniq 1⟩, .tobject)] (effectiveDeclarationResultKind? chainDecl) _ = true
  have kinds : declarationParameterKinds? capturedChainMarker chainDecl = some #[.tobject] :=
    parameterKinds (captureParameterABI capturedChainMarker_core chainParameters chainDeclMember)
  obtain ⟨kind, selected, object⟩ := wideResult (decl := chainDecl) rfl
  rw [selected]
  cases kind <;> cases object <;>
    simp [supportedCode, supportedCodeWithJoins, supportedAltsWithJoins, supportedLetDeclKind?,
      supportedNamedCall, supportedDeclarationArgumentKinds?, abiValueKind?, abiTypeKnown,
      LCNF.Cases.resultType, LCNF.Cases.discr, LCNF.Cases.alts, caseAltsNormalized,
      supportedCaseDiscriminatorMode?, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
      AbiKind.isObjectField, AbiKind.acceptsLiteralInvariant, resultKindCompatible,
      findLocalKind?, insertLocal, supportedArgKind?, Bind.bind, Option.bind,
      kinds, chainDecl.findDecl, chainDecl.body, selected] <;> decide +kernel

private theorem buildDeclSupported : supportedDecl capturedBuildChoice buildDecl = true := by
  have core := capturedBuildChoice_core.declarations buildDecl buildDeclMember
  have hygiene := checkedDeclarationHygiene core buildDeclAnnotations
  have rows : addSupportedDeclarationParams? capturedBuildChoice buildDecl =
      some [(⟨.num `_uniq 2⟩, .tobject), (⟨.num `_uniq 1⟩, .tobject)] :=
    (parameterRows (captureParameterABI capturedBuildChoice_core buildParameters buildDeclMember)).1
  have known : abiTypeKnown buildDecl.type = true := rfl
  rw [supportedDecl, hygiene, uniqueParamIds core, known, rows, buildDecl.body]
  change supportedCode capturedBuildChoice
    [(⟨.num `_uniq 2⟩, .tobject), (⟨.num `_uniq 1⟩, .tobject)] (effectiveDeclarationResultKind? buildDecl) _ = true
  obtain ⟨kind, selected, object⟩ := wideResult (decl := buildDecl) rfl
  rw [selected]
  cases kind <;> cases object <;>
    simp [supportedCode, supportedCodeWithJoins, supportedAltsWithJoins, supportedLetDeclKind?,
      abiValueKind?, abiTypeKnown,
      LCNF.Cases.resultType, LCNF.Cases.discr, LCNF.Cases.alts, caseAltsNormalized,
      supportedCaseDiscriminatorMode?, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
      AbiKind.isObjectField, AbiKind.acceptsLiteralInvariant, resultKindCompatible,
      findLocalKind?, insertLocal, supportedArgKind?, Bind.bind, Option.bind] <;> decide +kernel

private theorem matchDeclSupported : supportedDecl capturedMatchChoice matchDecl = true := by
  have core := capturedMatchChoice_core.declarations matchDecl matchDeclMember
  have hygiene := checkedDeclarationHygiene core matchDeclAnnotations
  have rows : addSupportedDeclarationParams? capturedMatchChoice matchDecl =
      some [(⟨.num `_uniq 1⟩, .tobject)] :=
    (parameterRows (captureParameterABI capturedMatchChoice_core matchParameters matchDeclMember)).1
  have known : abiTypeKnown matchDecl.type = true := rfl
  rw [supportedDecl, hygiene, uniqueParamIds core, known, rows, matchDecl.body]
  change supportedCode capturedMatchChoice
    [(⟨.num `_uniq 1⟩, .tobject)] (effectiveDeclarationResultKind? matchDecl) _ = true
  have kinds : declarationParameterKinds? capturedMatchChoice matchAddDecl = some #[.tobject, .tobject] :=
    parameterKinds (captureParameterABI capturedMatchChoice_core matchParameters matchAddDeclMember)
  have externalResult : effectiveDeclarationResultKind? matchAddDecl = some .tobject := rfl
  obtain ⟨kind, selected, object⟩ := wideResult (decl := matchDecl) rfl
  rw [selected]
  cases kind <;> cases object <;>
    simp [supportedCode, supportedCodeWithJoins, supportedAltsWithJoins, supportedLetDeclKind?,
      supportedNamedCall, supportedDeclarationArgumentKinds?, abiValueKind?, abiTypeKnown,
      LCNF.Cases.resultType, LCNF.Cases.discr, LCNF.Cases.alts, caseAltsNormalized,
      supportedCaseDiscriminatorMode?, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
      AbiKind.isObjectField, AbiKind.acceptsLiteralInvariant, resultKindCompatible,
      findLocalKind?, insertLocal, supportedArgKind?, Bind.bind, Option.bind,
      kinds, matchAddDecl.findDecl, matchAddDecl.body, externalResult] <;> decide +kernel

private theorem optionPairDeclSupported : supportedDecl capturedOptionPair optionPairDecl = true := by
  have core := capturedOptionPair_core.declarations optionPairDecl optionPairDeclMember
  have hygiene := checkedDeclarationHygiene core optionPairDeclAnnotations
  have rows : addSupportedDeclarationParams? capturedOptionPair optionPairDecl =
      some [(⟨.num `_uniq 2⟩, .tobject), (⟨.num `_uniq 1⟩, .tobject)] :=
    (parameterRows (captureParameterABI capturedOptionPair_core pairParameters optionPairDeclMember)).1
  have known : abiTypeKnown optionPairDecl.type = true := rfl
  rw [supportedDecl, hygiene, uniqueParamIds core, known, rows, optionPairDecl.body]
  change supportedCode capturedOptionPair
    [(⟨.num `_uniq 2⟩, .tobject), (⟨.num `_uniq 1⟩, .tobject)] (effectiveDeclarationResultKind? optionPairDecl) _ = true
  have externalKinds : declarationParameterKinds? capturedOptionPair pairAddDecl = some #[.tobject, .tobject] :=
    parameterKinds (captureParameterABI capturedOptionPair_core pairParameters pairAddDeclMember)
  have helperKinds : declarationParameterKinds? capturedOptionPair makePairDecl = some #[.tobject, .tobject] :=
    parameterKinds (captureParameterABI capturedOptionPair_core pairParameters makePairDeclMember)
  have externalResult : effectiveDeclarationResultKind? pairAddDecl = some .tobject := rfl
  have helperResult : effectiveDeclarationResultKind? makePairDecl = some .object := rfl
  have selected : effectiveDeclarationResultKind? optionPairDecl = some .object := rfl
  rw [selected]
  simp [supportedCode, supportedCodeWithJoins, supportedAltsWithJoins, supportedLetDeclKind?,
    supportedNamedCall, supportedDeclarationArgumentKinds?, abiValueKind?, abiTypeKnown,
    LCNF.Cases.resultType, LCNF.Cases.discr, LCNF.Cases.alts, caseAltsNormalized,
    supportedCaseDiscriminatorMode?, AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike,
    AbiKind.isObjectField, resultKindCompatible, findLocalKind?, insertLocal, supportedArgKind?,
    Bind.bind, Option.bind, externalKinds, helperKinds, pairAddDecl.findDecl, makePairDecl.findDecl,
    pairAddDecl.body, makePairDecl.body, externalResult, helperResult]
  decide +kernel

private theorem makePairDeclSupported : supportedDecl capturedOptionPair makePairDecl = true := by
  have core := capturedOptionPair_core.declarations makePairDecl makePairDeclMember
  have hygiene := checkedDeclarationHygiene core makePairDeclAnnotations
  have rows : addSupportedDeclarationParams? capturedOptionPair makePairDecl =
      some [(⟨.num `_uniq 2⟩, .tobject), (⟨.num `_uniq 1⟩, .tobject)] :=
    (parameterRows (captureParameterABI capturedOptionPair_core pairParameters makePairDeclMember)).1
  have known : abiTypeKnown makePairDecl.type = true := rfl
  rw [supportedDecl, hygiene, uniqueParamIds core, known, rows, makePairDecl.body]
  change supportedCode capturedOptionPair
    [(⟨.num `_uniq 2⟩, .tobject), (⟨.num `_uniq 1⟩, .tobject)] (effectiveDeclarationResultKind? makePairDecl) _ = true
  have selected : effectiveDeclarationResultKind? makePairDecl = some .object := rfl
  rw [selected]
  simp [supportedCode, supportedCodeWithJoins, supportedLetDeclKind?, abiValueKind?,
    AbiKind.leanCompatible, AbiKind.refines, AbiKind.isObjectLike, AbiKind.isObjectField,
    findLocalKind?, insertLocal, supportedArgKind?, Bind.bind, Option.bind]
  decide +kernel

theorem capturedChainMarker_objectFamily : ObjectFamilyCoreProgram capturedChainMarker := by
  have members (d : LCNF.Decl .impure) (h : d ∈ capturedChainMarker.decls.toList) :
      checkDeclaration capturedChainMarker d = true ∧ supportedDecl capturedChainMarker d = true := by
    change d ∈ [chainDecl] at h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨chainDeclAnnotations, chainDeclSupported⟩
  exact ⟨fun d member => (members d member).1,
    captureSupported capturedChainMarker_core (fun d member => (members d member).2)⟩

theorem capturedBuildChoice_objectFamily : ObjectFamilyCoreProgram capturedBuildChoice := by
  have members (d : LCNF.Decl .impure) (h : d ∈ capturedBuildChoice.decls.toList) :
      checkDeclaration capturedBuildChoice d = true ∧ supportedDecl capturedBuildChoice d = true := by
    change d ∈ [buildDecl] at h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨buildDeclAnnotations, buildDeclSupported⟩
  exact ⟨fun d member => (members d member).1,
    captureSupported capturedBuildChoice_core (fun d member => (members d member).2)⟩

theorem capturedMatchChoice_objectFamily : ObjectFamilyCoreProgram capturedMatchChoice := by
  have members (d : LCNF.Decl .impure) (h : d ∈ capturedMatchChoice.decls.toList) :
      checkDeclaration capturedMatchChoice d = true ∧ supportedDecl capturedMatchChoice d = true := by
    change d ∈ [matchDecl, matchAddDecl] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨matchDeclAnnotations, matchDeclSupported⟩
    · exact ⟨matchAddDeclAnnotations, matchAddDeclSupported⟩
  exact ⟨fun d member => (members d member).1,
    captureSupported capturedMatchChoice_core (fun d member => (members d member).2)⟩

theorem capturedOptionPair_objectFamily : ObjectFamilyCoreProgram capturedOptionPair := by
  have members (d : LCNF.Decl .impure) (h : d ∈ capturedOptionPair.decls.toList) :
      checkDeclaration capturedOptionPair d = true ∧ supportedDecl capturedOptionPair d = true := by
    change d ∈ [optionPairDecl, makePairDecl, pairAddDecl] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨optionPairDeclAnnotations, optionPairDeclSupported⟩
    · exact ⟨makePairDeclAnnotations, makePairDeclSupported⟩
    · exact ⟨pairAddDeclAnnotations, pairAddDeclSupported⟩
  exact ⟨fun d member => (members d member).1,
    captureSupported capturedOptionPair_core (fun d member => (members d member).2)⟩

private abbrev CompilerAccepts (program : ImpureProgram) : Prop :=
  program.NamesUnique ∧ program.ImpureHygienic ∧ WasmSupported program ∧
  cachedDeclarationNames program = #[] ∧
  ∃ symbolic target hosts,
    lowerSupported program = .ok symbolic ∧ validateModule symbolic = .ok () ∧
    FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts

theorem capturedChainMarker_acceptance : CompilerAccepts capturedChainMarker :=
  objectFamilyCoreCompilerAcceptance capturedChainMarker_core capturedChainMarker_objectFamily

theorem capturedBuildChoice_acceptance : CompilerAccepts capturedBuildChoice :=
  objectFamilyCoreCompilerAcceptance capturedBuildChoice_core capturedBuildChoice_objectFamily

theorem capturedMatchChoice_acceptance : CompilerAccepts capturedMatchChoice :=
  objectFamilyCoreCompilerAcceptance capturedMatchChoice_core capturedMatchChoice_objectFamily

theorem capturedOptionPair_acceptance : CompilerAccepts capturedOptionPair :=
  objectFamilyCoreCompilerAcceptance capturedOptionPair_core capturedOptionPair_objectFamily

/-- A finite Lean chain encoded in one source runtime. Every link witnesses
both the constructor tag and its tail field. -/
inductive EncodedChain (runtime : RuntimeState) : Value → Chain → Prop where
  | unmarked : EncodedChain runtime (.object (.tagged 0)) .unmarked
  | marked : EncodedChain runtime (.object (.tagged 1)) .marked
  | next (tag : getTag runtime input = .ok 2)
      (field : getObjectField runtime input 0 = .ok tailValue)
      (tail : EncodedChain runtime tailValue chain) :
      EncodedChain runtime input (.next chain)

private theorem chainSourceBody {runtime : RuntimeState} {input : Value} {chain : Chain}
    (encoded : EncodedChain runtime input chain) :
    CoreExecutionBudget capturedChainMarker runtime [(chainDecl.params[0].fvarId, input)]
      (codeOf chainDecl) runtime (.object (.tagged (UInt64.ofNat (sourceChainMarker chain)))) 0 := by
  induction encoded with
  | unmarked =>
    exact .caseOf ⟨_, 0, rfl, rfl, rfl⟩ (.literal (n := 0) rfl (.ret (lookup_bind_self ..)))
  | marked =>
    exact .caseOf ⟨_, 1, rfl, rfl, rfl⟩ (.literal (n := 1) rfl (.ret (lookup_bind_self ..)))
  | next tag field _ ih =>
    refine .caseOf ⟨_, 2, rfl, tag, rfl⟩ (.proj rfl rfl field ?_)
    exact .call rfl (evalOne (lookup_bind_self ..)) chainDecl.findDecl rfl (by decide)
      rfl ih (.ret (lookup_bind_self ..))

/-- The captured self-call runs for every finitely encoded chain. The result
uses zero allocation bytes and is the marker at the terminal constructor. -/
theorem capturedChainMarker_preservation :
    ∃ symbolic target hosts,
      lowerSupported capturedChainMarker = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
        {chain : Chain} {input : Value} {word : Word32},
        EncodedChain runtime input chain →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        AllObjectFields runtime →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        ValueRel witness .tobject (.word32 word) input →
        initial.host.runtime.heap.AddressSpaceBudget 0 →
        ConcreteExportTerminatesWith hosts.env target.wasmModule (``sourceChainMarker).toString
          initial [physicalOfLane (.word32 word)]
          (RefinedReturnPost runtime (.object (.tagged (UInt64.ofNat (sourceChainMarker chain)))) .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    objectFamilyCoreUniversalPreservation capturedChainMarker_core capturedChainMarker_objectFamily
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial witness chain input word encoded related fields installed clear operand budget
  exact preserves related fields installed clear (.cons operand .nil) budget
    chainDecl.findDecl rfl rfl (chainSourceBody encoded)

/-- A semantic pair, with both fields decoded as Lean natural numbers. -/
structure EncodedNatProd (runtime : RuntimeState) (input : Value) (result : Nat × Nat) : Prop where
  tag : getTag runtime input = .ok 0
  fields : ∃ left right, getObjectField runtime input 0 = .ok left ∧
    getObjectField runtime input 1 = .ok right ∧
    NatArgument runtime left result.1 ∧ NatArgument runtime right result.2

private def productInfo : LCNF.CtorInfo :=
  { name := ``Prod.mk, cidx := 0, size := 2, usize := 0, ssize := 0 }

private abbrev LocationsBeforeNext (runtime : RuntimeState) : Prop :=
  ∀ location cell, findCell? runtime.heap location = some cell → location < runtime.nextLocation

private theorem nextAfterCtor (runtime : RuntimeState) (info : LCNF.CtorInfo)
    (fields : Array Value) (fresh : LocationsBeforeNext runtime) :
    LocationsBeforeNext (semanticConstructorResult runtime info fields) := by
  intro loc cell found
  by_cases same : runtime.nextLocation = loc
  · simp [semanticConstructorResult, ← same]
  · have old : findCell? runtime.heap loc = some cell := by
      simpa [semanticConstructorResult, findCell?, same] using found
    exact Nat.lt_succ_of_lt (fresh _ _ old)

private theorem nextAfterLiteral (runtime : RuntimeState) (n : Nat) (fresh : LocationsBeforeNext runtime) :
    LocationsBeforeNext (literal runtime (.nat n)).1 := by
  rw [literal]
  split
  · exact fresh
  · intro loc cell found
    by_cases same : runtime.nextLocation = loc
    · simp [alloc, ← same]
    · have old : findCell? runtime.heap loc = some cell := by simpa [alloc, findCell?, same] using found
      exact Nat.lt_succ_of_lt (fresh _ _ old)

private theorem naturalAfterCtor {runtime : RuntimeState} {value : Value} {n : Nat}
    (natural : NatArgument runtime value n) (fresh : LocationsBeforeNext runtime)
    (info : LCNF.CtorInfo) (fields : Array Value) :
    NatArgument (semanticConstructorResult runtime info fields) value n := by
  cases natural with
  | tagged payload => exact .tagged payload
  | heap location cell _ live natural =>
    refine .heap location cell _ ?_ natural
    cases found : findCell? runtime.heap location with
    | none => simp [getLiveCell, found] at live
    | some old =>
      have different := Nat.ne_of_gt (fresh location old found)
      simpa [getLiveCell, semanticConstructorResult, findCell?, different, found] using
        (show (if old.live then Except.ok old else Except.error (RuntimeFault.deadObject location)) =
          .ok cell from by simpa [getLiveCell, found] using live)

private theorem freshCtorTag (runtime : RuntimeState) (info : LCNF.CtorInfo) (fields : Array Value) :
    getTag (semanticConstructorResult runtime info fields) (.object (.heap runtime.nextLocation)) =
      .ok info.cidx := by
  simp [getTag, getLiveCell, semanticConstructorResult, semanticConstructorCell, semanticConstructorObject,
    findCell?, Bind.bind, Except.bind, pure, Except.pure]

private theorem freshCtorField (runtime : RuntimeState) (info : LCNF.CtorInfo)
    (fields : Array Value) (index : Nat) {value : Value} (field : fields[index]? = some value) :
    getObjectField (semanticConstructorResult runtime info fields) (.object (.heap runtime.nextLocation))
      index = .ok value := by
  simp [getObjectField, getConstructor, getLiveCell, semanticConstructorResult, semanticConstructorCell,
    semanticConstructorObject, findCell?, field, Bind.bind, Except.bind, pure, Except.pure]

private theorem encodedFreshPair {runtime : RuntimeState} {left right : Value} {a b : Nat}
    (fresh : LocationsBeforeNext runtime) (leftNat : NatArgument runtime left a)
    (rightNat : NatArgument runtime right b) :
    EncodedNatProd (semanticConstructorResult runtime productInfo #[left, right])
      (.object (.heap runtime.nextLocation)) (a, b) :=
  ⟨freshCtorTag .., left, right, freshCtorField _ _ _ _ rfl, freshCtorField _ _ _ _ rfl,
    naturalAfterCtor leftNat fresh _ _, naturalAfterCtor rightNat fresh _ _⟩

private theorem pairHelperBody (runtime : RuntimeState) (left right : Value) :
    CoreExecutionBudget capturedOptionPair runtime
      (bind (bind [] makePairDecl.params[0].fvarId left) makePairDecl.params[1].fvarId right)
      (codeOf makePairDecl) (semanticConstructorResult runtime productInfo #[left, right])
      (.object (.heap runtime.nextLocation)) (constructorAllocationBytes productInfo) := by
  exact .ctor rfl (evalTwo rfl rfl)
    (allocCtor_nonempty_eq runtime productInfo #[left, right] rfl (by decide)) (.ret (lookup_bind_self ..))

private theorem optionPairSourceBody {runtime : RuntimeState} {input fallbackValue : Value}
    {option : Option Nat} {fallback : Nat} (encoded : EncodedNatOption runtime input option)
    (fallbackNat : NatArgument runtime fallbackValue fallback) :
    ∃ operand,
      let sum := option.getD fallback + option.getD fallback
      let added := NatFragment.additionRuntime runtime operand operand sum
      let sumValue := (literal runtime (.nat sum)).2
      CoreExecutionBudget capturedOptionPair runtime
        (bind (bind [] optionPairDecl.params[0].fvarId input) optionPairDecl.params[1].fvarId fallbackValue)
        (codeOf optionPairDecl) (semanticConstructorResult added productInfo #[fallbackValue, sumValue])
        (.object (.heap added.nextLocation))
        (naturalAllocationBytes sum + constructorAllocationBytes productInfo) := by
  cases encoded with
  | none =>
    refine ⟨fallbackValue, .caseOf ⟨_, 0, rfl, rfl, rfl⟩ ?_⟩
    exact .add (target := pairAddDecl) rfl (evalTwo rfl rfl) pairAddDecl.findDecl rfl rfl
      fallbackNat fallbackNat
      (.call (target := makePairDecl) (calleeBytes := constructorAllocationBytes productInfo) (bytes := 0)
        rfl (evalTwo rfl rfl) makePairDecl.findDecl rfl (by decide) rfl
        (pairHelperBody _ _ _) (.ret (lookup_bind_self ..)))
  | some tag field natural =>
    rename_i value n
    refine ⟨value, .caseOf ⟨_, 1, rfl, tag, rfl⟩ (.proj rfl rfl field ?_)⟩
    exact .add (target := pairAddDecl) rfl (evalTwo rfl rfl) pairAddDecl.findDecl rfl rfl
      natural natural
      (.call (target := makePairDecl) (calleeBytes := constructorAllocationBytes productInfo) (bytes := 0)
        rfl (evalTwo rfl rfl) makePairDecl.findDecl rfl (by decide) rfl
        (pairHelperBody _ _ _) (.ret (lookup_bind_self ..)))

/-- The two branches return (fallback, fallback + fallback) for none
and (fallback, n + n) for some n, with the exact sum and pair allocation
charges. Both natural fields are decoded in the returned runtime. -/
theorem capturedOptionPair_preservation :
    ∃ symbolic target hosts,
      lowerSupported capturedOptionPair = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
        {option : Option Nat} {fallback : Nat} {input fallbackValue : Value} {word fallbackWord : Word32},
        EncodedNatOption runtime input option →
        NatArgument runtime fallbackValue fallback →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        AllObjectFields runtime →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        ValueRel witness .tobject (.word32 word) input →
        ValueRel witness .tobject (.word32 fallbackWord) fallbackValue →
        initial.host.runtime.heap.AddressSpaceBudget
          (naturalAllocationBytes (option.getD fallback + option.getD fallback) +
            constructorAllocationBytes productInfo) →
        ∃ final result, EncodedNatProd final result (sourceOptionPair option fallback) ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule (``sourceOptionPair).toString
            initial [physicalOfLane (.word32 fallbackWord), physicalOfLane (.word32 word)]
            (RefinedReturnPost final result .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    objectFamilyCoreUniversalPreservation capturedOptionPair_core capturedOptionPair_objectFamily
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial witness option fallback input fallbackValue word fallbackWord
    encoded natural related fields installed clear operand fallbackOperand budget
  obtain ⟨value, execution⟩ := optionPairSourceBody encoded natural
  let sum := option.getD fallback + option.getD fallback
  let lit := literal runtime (.nat sum)
  let added := NatFragment.additionRuntime runtime value value sum
  have pairEq : sourceOptionPair option fallback = (fallback, sum) := by
    cases option <;> rfl
  refine ⟨_, _, ?_, preserves related fields installed clear
    (.cons operand (.cons fallbackOperand .nil)) budget optionPairDecl.findDecl rfl rfl execution⟩
  rw [pairEq]
  exact encodedFreshPair (runtime := added) (right := lit.2)
    (nextAfterLiteral runtime sum related.heap.locationsBeforeNext)
    (NatFragment.NatArgument.transportHeap
      (NatFragment.NatArgument.afterLiteral related.heap.locationsBeforeNext natural sum) rfl)
    (NatFragment.NatArgument.transportHeap (NatFragment.literalNatArgument runtime sum) rfl)

/-- An empty tag, a single natural field, or a reference to a nested pair. -/
inductive EncodedChoice (runtime : RuntimeState) : Value → Choice → Prop where
  | empty : EncodedChoice runtime (.object (.tagged 0)) .empty
  | single (tag : getTag runtime input = .ok 1) (field : getObjectField runtime input 0 = .ok value)
      (natural : NatArgument runtime value n) : EncodedChoice runtime input (.single n)
  | paired (tag : getTag runtime input = .ok 2) (field : getObjectField runtime input 0 = .ok value)
      (product : EncodedNatProd runtime value pair) : EncodedChoice runtime input (.paired pair)

private def singleInfo : LCNF.CtorInfo :=
  { name := ``Choice.single, cidx := 1, size := 1, usize := 0, ssize := 0 }

private def pairedInfo : LCNF.CtorInfo :=
  { name := ``Choice.paired, cidx := 2, size := 1, usize := 0, ssize := 0 }

private def buildBytes : Option Nat → Nat
  | none => constructorAllocationBytes singleInfo
  | some _ => constructorAllocationBytes productInfo + constructorAllocationBytes pairedInfo

private theorem builtPair (runtime : RuntimeState) (fallbackValue : Value)
    {fallback : Nat} (natural : NatArgument runtime fallbackValue fallback)
    (fresh : LocationsBeforeNext runtime) :
    let seven : Value := .object (.tagged 7)
    let pair := semanticConstructorResult runtime productInfo #[fallbackValue, seven]
    let pairValue := Value.object (.heap runtime.nextLocation)
    let final := semanticConstructorResult pair pairedInfo #[pairValue]
    EncodedChoice final (.object (.heap pair.nextLocation)) (.paired (fallback, 7)) := by
  dsimp only
  let fields : Array Value := #[fallbackValue, .object (.tagged 7)]
  let pair := semanticConstructorResult runtime productInfo fields
  let pairValue := Value.object (.heap runtime.nextLocation)
  let final := semanticConstructorResult pair pairedInfo #[pairValue]
  have finalPair : getConstructor final pairValue =
      .ok (runtime.nextLocation, semanticConstructorCell productInfo fields,
        semanticConstructorObject productInfo fields) := by
    simp [final, pairValue, getConstructor, getLiveCell, semanticConstructorResult, findCell?, pair, semanticConstructorCell, Bind.bind, Except.bind, pure, Except.pure]
  refine .paired (freshCtorTag ..) (freshCtorField _ _ _ _ rfl) ⟨?_, ?_⟩
  · change getTag final pairValue = .ok 0
    simp [final, pair, pairValue, getTag, getLiveCell, findCell?, semanticConstructorResult,
      semanticConstructorCell, semanticConstructorObject, productInfo,
      Bind.bind, Except.bind, pure, Except.pure]
  · have fallbackInPair := naturalAfterCtor natural fresh productInfo fields
    have pairFresh := nextAfterCtor runtime productInfo fields fresh
    refine ⟨fallbackValue, .object (.tagged 7), ?_, ?_,
      naturalAfterCtor fallbackInPair pairFresh pairedInfo #[pairValue], .tagged 7⟩
    · change getObjectField final pairValue 0 = .ok fallbackValue
      unfold getObjectField
      rw [finalPair]
      rfl
    · change getObjectField final pairValue 1 = .ok (.object (.tagged 7))
      unfold getObjectField
      rw [finalPair]
      rfl

private theorem buildChoiceSource {runtime : RuntimeState} {input fallbackValue : Value}
    {option : Option Nat} {fallback : Nat} (encoded : EncodedNatOption runtime input option)
    (natural : NatArgument runtime fallbackValue fallback) (fresh : LocationsBeforeNext runtime) :
    ∃ final result, EncodedChoice final result (sourceBuildChoice option fallback) ∧
      CoreExecutionBudget capturedBuildChoice runtime
        (bind (bind [] buildDecl.params[0].fvarId input) buildDecl.params[1].fvarId fallbackValue)
        (codeOf buildDecl) final result (buildBytes option) := by
  cases encoded with
  | none =>
    refine ⟨semanticConstructorResult runtime singleInfo #[fallbackValue],
      .object (.heap runtime.nextLocation), ?_, .caseOf ⟨_, 0, rfl, rfl, rfl⟩ ?_⟩
    · exact .single (freshCtorTag ..) (freshCtorField _ _ _ _ rfl) (naturalAfterCtor natural fresh _ _)
    · exact .ctor rfl (evalOne rfl)
        (allocCtor_nonempty_eq runtime singleInfo #[fallbackValue] rfl (by decide)) (.ret (lookup_bind_self ..))
  | some tag _ _ =>
    let seven : Value := .object (.tagged 7)
    let pair := semanticConstructorResult runtime productInfo #[fallbackValue, seven]
    let pairValue := Value.object (.heap runtime.nextLocation)
    refine ⟨semanticConstructorResult pair pairedInfo #[pairValue], .object (.heap pair.nextLocation),
      builtPair runtime fallbackValue natural fresh, .caseOf ⟨_, 1, rfl, tag, rfl⟩ ?_⟩
    refine .literal (n := 7)
      (bytes := constructorAllocationBytes productInfo + constructorAllocationBytes pairedInfo) rfl ?_
    exact .ctor rfl (evalTwo rfl rfl)
      (allocCtor_nonempty_eq runtime productInfo #[fallbackValue, seven] rfl (by decide))
      (.ctor rfl (evalOne rfl) (allocCtor_nonempty_eq pair pairedInfo #[pairValue] rfl (by decide))
        (.ret (lookup_bind_self ..)))

theorem capturedBuildChoice_preservation :
    ∃ symbolic target hosts,
      lowerSupported capturedBuildChoice = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
        {option : Option Nat} {fallback : Nat} {input fallbackValue : Value} {word fallbackWord : Word32},
        EncodedNatOption runtime input option →
        NatArgument runtime fallbackValue fallback →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        AllObjectFields runtime →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        ValueRel witness .tobject (.word32 word) input →
        ValueRel witness .tobject (.word32 fallbackWord) fallbackValue →
        initial.host.runtime.heap.AddressSpaceBudget (buildBytes option) →
        ∃ final result, EncodedChoice final result (sourceBuildChoice option fallback) ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule (``sourceBuildChoice).toString
            initial [physicalOfLane (.word32 fallbackWord), physicalOfLane (.word32 word)]
            (RefinedReturnPost final result .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    objectFamilyCoreUniversalPreservation capturedBuildChoice_core capturedBuildChoice_objectFamily
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial witness option fallback input fallbackValue word fallbackWord
    encoded natural related fields installed clear operand fallbackOperand budget
  obtain ⟨final, result, decoded, execution⟩ :=
    buildChoiceSource encoded natural related.heap.locationsBeforeNext
  exact ⟨final, result, decoded, preserves related fields installed clear
    (.cons operand (.cons fallbackOperand .nil)) budget buildDecl.findDecl rfl rfl execution⟩

private theorem matchChoiceSource {runtime : RuntimeState} {input : Value} {choice : Choice}
    (encoded : EncodedChoice runtime input choice) :
    ∃ final result, NatArgument final result (sourceMatchChoice choice) ∧
      CoreExecutionBudget capturedMatchChoice runtime [(matchDecl.params[0].fvarId, input)]
        (codeOf matchDecl) final result (naturalAllocationBytes (sourceMatchChoice choice)) := by
  cases encoded with
  | empty =>
    exact ⟨runtime, .object (.tagged 7), .tagged 7, .caseOf ⟨_, 0, rfl, rfl, rfl⟩
      (.literal (n := 7) rfl (.ret (lookup_bind_self ..)))⟩
  | single tag field natural =>
    rename_i value n
    refine ⟨NatFragment.additionRuntime runtime value value (n + n), (literal runtime (.nat (n + n))).2,
      ?_, .caseOf ⟨_, 1, rfl, tag, rfl⟩ (.proj rfl rfl field ?_)⟩
    · exact NatFragment.NatArgument.transportHeap (NatFragment.literalNatArgument _ _) rfl
    · exact .add (target := matchAddDecl) rfl (evalTwo rfl rfl) matchAddDecl.findDecl rfl rfl natural natural
        (.ret (lookup_bind_self ..))
  | paired tag field product =>
    rename_i pairValue pair
    obtain ⟨_, left, right, first, second, leftNat, rightNat⟩ := product
    let sum := pair.1 + pair.2
    refine ⟨NatFragment.additionRuntime runtime left right sum, (literal runtime (.nat sum)).2,
      ?_, .caseOf ⟨_, 2, rfl, tag, rfl⟩
      (.proj rfl rfl field (.proj rfl rfl first (.proj rfl rfl second ?_)))⟩
    · exact NatFragment.NatArgument.transportHeap (NatFragment.literalNatArgument _ _) rfl
    · exact .add (target := matchAddDecl) rfl (evalTwo rfl rfl) matchAddDecl.findDecl rfl rfl leftNat rightNat
        (.ret (lookup_bind_self ..))

/-- The captured matcher returns 7 for the empty tag, doubles a single
field, and adds the projected components of the nested pair. -/
theorem capturedMatchChoice_preservation :
    ∃ symbolic target hosts,
      lowerSupported capturedMatchChoice = .ok symbolic ∧ validateModule symbolic = .ok () ∧
      FirTalos.adapt symbolic = .ok target ∧ resolveHosts symbolic = .ok hosts ∧
      ∀ {runtime : RuntimeState} {initial : Wasm.Store Host} {witness : RefinementWitness}
        {choice : Choice} {input : Value} {word : Word32},
        EncodedChoice runtime input choice →
        ConcreteRuntimeRel initial.host.runtime witness runtime →
        AllObjectFields runtime →
        initial.host.externals = natAddProvider →
        initial.host.failure? = none →
        ValueRel witness .tobject (.word32 word) input →
        initial.host.runtime.heap.AddressSpaceBudget (naturalAllocationBytes (sourceMatchChoice choice)) →
        ∃ final result, NatArgument final result (sourceMatchChoice choice) ∧
          ConcreteExportTerminatesWith hosts.env target.wasmModule (``sourceMatchChoice).toString
            initial [physicalOfLane (.word32 word)] (RefinedReturnPost final result .tobject []) := by
  obtain ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, preserves⟩ :=
    objectFamilyCoreUniversalPreservation capturedMatchChoice_core capturedMatchChoice_objectFamily
  refine ⟨symbolic, target, hosts, lowered, validated, adapted, resolved, ?_⟩
  intro runtime initial witness choice input word encoded related fields installed clear operand budget
  obtain ⟨final, result, natural, execution⟩ := matchChoiceSource encoded
  exact ⟨final, result, natural, preserves related fields installed clear (.cons operand .nil)
    budget matchDecl.findDecl rfl rfl execution⟩

end FirBlueprint.Targets.CapturedObjectFamilyPrograms
