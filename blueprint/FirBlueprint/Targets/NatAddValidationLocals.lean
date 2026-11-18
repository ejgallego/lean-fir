import FirBlueprint.Targets.NatAddGeneratedModule
import Fir.Wasm.Validate
import Std.Data.HashMap.Lemmas

/-!
# Actual generated local rows for Nat-add validation

Successful production lowering exposes its selected parameter and local kinds.
The row identities are fixed even while type classification remains abstract.
-/

open Lean Lean.Compiler Fir.Wasm FirTalos.Concrete
open private natAddFunctionRowOfLowering from FirBlueprint.Targets.NatAddGeneratedModule
open private replaceLocalKind from Fir.Wasm.Lower
open private letReturnInstructionsOfCompileCode from FirBlueprint.Targets.NatAddGeneratedBody

namespace FirBlueprint.Targets

private theorem natAddEffectiveLocalKindOfCanonicalAbi
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    effectiveLetValueKind natAddProgram natAddCall = .ok .tobject := by
  have raw : letValueKind natAddCall = .ok .tobject := by
    simp only [letValueKind, natAddCaptureBody.2.1, natAddCaptureBody.2.2.1,
      checkedAbiKind, abiKind, canonical, Bind.bind, Except.bind, pure, Except.pure]
  simp only [effectiveLetValueKind, raw, Bind.bind, Except.bind,
    natAddCaptureBody.2.1, natAddExternalLookup,
    natAddExternalResultKindOfCanonicalAbi canonical]
  rfl

theorem natAddGeneratedLocalRowsOfLowerSupported
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source) :
    ∃ function leftKind rightKind resultKind,
      source.functions = #[function] ∧
      function.params = #[(natAddLeftParameter.fvarId, leftKind),
        (natAddRightParameter.fvarId, rightKind)] ∧
      function.locals = #[(natAddCall.fvarId, resultKind)] ∧
      checkedDeclarationParamKind natAddProgram natAddDeclaration natAddLeftParameter =
        .ok leftKind ∧
      checkedDeclarationParamKind natAddProgram natAddDeclaration natAddRightParameter =
        .ok rightKind ∧
      effectiveLetValueKind natAddProgram natAddCall = .ok resultKind ∧
      (match effectiveDeclarationResultKind? natAddDeclaration with
      | some kind => function.results = #[kind]
      | none => resultKinds natAddDeclaration.type = .ok function.results) := by
  have ordinary := LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  obtain ⟨function, functions, ⟨row⟩⟩ := natAddFunctionRowOfLowering ordinary
  have params := row.paramsAdded
  obtain ⟨_, _, _, parameters, _⟩ := natAddCaptureSignatures
  cases left : checkedDeclarationParamKind natAddProgram natAddDeclaration
      natAddLeftParameter with
  | error error =>
    simp [addDeclarationParams, parameters, left, Bind.bind, Except.bind] at params
  | ok leftKind =>
    cases right : checkedDeclarationParamKind natAddProgram natAddDeclaration
        natAddRightParameter with
    | error error =>
      simp [addDeclarationParams, parameters, left, right, Bind.bind, Except.bind,
        pure, Except.pure] at params
    | ok rightKind =>
      have paramsEq : row.paramLocals =
          [(natAddRightParameter.fvarId, rightKind), (natAddLeftParameter.fvarId, leftKind)] := by
        simpa [addDeclarationParams, parameters, left, right, Bind.bind, Except.bind,
          pure, Except.pure, insertLocal, Ne.symm natAddCaptureDistinct.1] using params.symm
      have collected := row.localsCollected
      cases raw : letValueKind natAddCall with
      | error error =>
        simp [collectLocals, collectLocalKindInsertions, raw,
          Bind.bind, Except.bind] at collected
      | ok rawKind =>
        have rawEq : row.rawBodyLocals = [(natAddCall.fvarId, rawKind)] := by
          simpa [collectLocals, collectLocalKindInsertions, raw,
            Bind.bind, Except.bind, pure, Except.pure,
            applyLocalKindInsertions, insertLocal] using collected.symm
        have refined := row.localsRefined
        cases effective : effectiveLetValueKind natAddProgram natAddCall with
        | error error =>
          simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
            effective, Bind.bind, Except.bind] at refined
        | ok resultKind =>
          have refinedEq : row.bodyLocals = [(natAddCall.fvarId, resultKind)] := by
            simpa [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
              effective, rawEq, Bind.bind, Except.bind, pure, Except.pure,
              applyEffectiveLocalKindUpdates, replaceLocalKind, sameFVar] using refined.symm
          refine ⟨function, leftKind, rightKind, resultKind, functions, ?_, ?_,
            rfl, rfl, rfl, ?_⟩
          · simp [row.sourceFunctionEq, paramsEq]
          · simp [row.sourceFunctionEq, refinedEq]
          · cases selected : effectiveDeclarationResultKind? natAddDeclaration <;>
              simpa [row.sourceFunctionEq, selected] using row.resultsSelected

private theorem natAddArgumentKindCompatibilityOfCompilation
    (context : Context) (program : context.program = natAddProgram)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject))
    {leftKind rightKind : AbiKind}
    (leftFound : findLocalKind? context.localKinds natAddLeftParameter.fvarId = some leftKind)
    (rightFound : findLocalKind? context.localKinds natAddRightParameter.fvarId = some rightKind)
    {arguments : List Instruction} {kinds : Array AbiKind}
    (compiled : compileDeclarationArguments context natAddExternalDeclaration
      #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] =
        .ok (arguments, kinds)) :
    leftKind.leanCompatible .tobject = true ∧ rightKind.leanCompatible .tobject = true := by
  obtain ⟨_, _, _, _, params, _, _, _, _, leftType, rightType⟩ := natAddCaptureSignatures
  simp [compileDeclarationArguments, params, checkedDeclarationParamKind,
    program, leftType, rightType, checkedAbiKind?, canonical,
    natAddExternalParameterRetention.1, natAddExternalParameterRetention.2,
    compileDeclarationArgument, compileArg, leftFound, rightFound,
    Bind.bind, Except.bind, pure, Except.pure] at compiled
  split_ifs at compiled
  all_goals simp_all

theorem natAddValidatorLocalRowsOfCanonicalAbi
    {source : Fir.Wasm.Module}
    (lowered : lowerSupported natAddProgram = .ok source)
    (canonical : abiKind? LCNF.ImpureType.tobject = .ok (some .tobject)) :
    ∃ function returnKind, source.functions = #[function] ∧
      function.params = #[(natAddLeftParameter.fvarId, .tobject),
        (natAddRightParameter.fvarId, .tobject)] ∧
      function.locals = #[(natAddCall.fvarId, .tobject)] ∧
      function.results = #[returnKind] ∧ AbiKind.tobject.leanCompatible returnKind = true := by
  obtain ⟨function, leftKind, rightKind, resultKind, functions, params, locals,
    leftChecked, rightChecked, effective, results⟩ :=
      natAddGeneratedLocalRowsOfLowerSupported lowered
  have resultKindEq : resultKind = .tobject :=
    Except.ok.inj (effective.symm.trans (natAddEffectiveLocalKindOfCanonicalAbi canonical))
  subst resultKind
  have ordinary := LazyCacheGeneratedEnvironment.lower_of_lowerSupported lowered
  obtain ⟨actual, actualFunctions, ⟨row⟩⟩ := natAddFunctionRowOfLowering ordinary
  have functionEq : actual = function := by
    simpa using congrArg Array.toList (actualFunctions.symm.trans functions)
  subst actual
  have contextLocals : row.context.localKinds =
      [(natAddLeftParameter.fvarId, leftKind),
        (natAddRightParameter.fvarId, rightKind), (natAddCall.fvarId, .tobject)] := by
    have same : row.context.localKinds = (function.params ++ function.locals).toList := by
      simp [LoweredInternalDeclaration.context, LoweredInternalDeclaration.localKinds,
        row.sourceFunctionEq]
    simpa [params, locals] using same
  have leftFound : findLocalKind? row.context.localKinds natAddLeftParameter.fvarId =
      some leftKind := by simp [contextLocals, findLocalKind?]
  have rightFound : findLocalKind? row.context.localKinds natAddRightParameter.fvarId =
      some rightKind := by
    simp [contextLocals, findLocalKind?, Ne.symm natAddCaptureDistinct.1]
  obtain ⟨valueCode, valueCompiled, _⟩ :=
    letReturnInstructionsOfCompileCode row.context natAddCall row.compileCode
  have raw : letValueKind natAddCall = .ok .tobject := by
    simp only [letValueKind, natAddCaptureBody.2.1, natAddCaptureBody.2.2.1,
      checkedAbiKind, abiKind, canonical, Bind.bind, Except.bind, pure, Except.pure]
  have compat : leftKind.leanCompatible .tobject = true ∧
      rightKind.leanCompatible .tobject = true := by
    cases arguments : compileDeclarationArguments row.context natAddExternalDeclaration
        #[.fvar natAddLeftParameter.fvarId, .fvar natAddRightParameter.fvarId] with
    | error error =>
      simp only [compileLetValue, raw, natAddCaptureBody.2.1,
        show row.context.program = natAddProgram from rfl, natAddExternalLookup,
        arguments, Bind.bind, Except.bind] at valueCompiled
      contradiction
    | ok pair =>
      exact natAddArgumentKindCompatibilityOfCompilation row.context rfl canonical
        leftFound rightFound arguments
  obtain ⟨_, _, _, _, _, resultType, _, leftType, rightType, _, _⟩ := natAddCaptureSignatures
  have leftEq : leftKind = .tobject := by
    cases erased : erasedOnlyParameter natAddProgram natAddDeclaration natAddLeftParameter <;>
      simp [checkedDeclarationParamKind, checkedAbiKind?, leftType, canonical, erased,
        Bind.bind, Except.bind, pure, Except.pure] at leftChecked <;>
      subst leftKind <;> first | rfl | (cases compat.1)
  have rightEq : rightKind = .tobject := by
    cases erased : erasedOnlyParameter natAddProgram natAddDeclaration natAddRightParameter <;>
      simp [checkedDeclarationParamKind, checkedAbiKind?, rightType, canonical, erased,
        Bind.bind, Except.bind, pure, Except.pure] at rightChecked <;>
      subst rightKind <;> first | rfl | (cases compat.2)
  have returned := tobjectResultCompatible natAddDeclaration
    (by simpa only [resultType] using canonical)
  cases selected : effectiveDeclarationResultKind? natAddDeclaration with
  | none => simp [selected, resultKindCompatible] at returned
  | some returnKind =>
    refine ⟨function, returnKind, functions, ?_, locals, ?_, ?_⟩
    · simpa [leftEq, rightEq] using params
    · simpa [selected] using results
    · simpa [selected, resultKindCompatible] using returned

/-- The exact local index built by production whole-function validation finds
the two captured inputs and fresh bound result at their generated kinds. -/
theorem natAddValidatorLocalIndexOfRows (function : Fir.Wasm.Function)
    (params : function.params = #[(natAddLeftParameter.fvarId, .tobject),
      (natAddRightParameter.fvarId, .tobject)])
    (locals : function.locals = #[(natAddCall.fvarId, .tobject)]) :
    let rows := function.params ++ function.locals
    let index := rows.foldl (init := Std.HashMap.emptyWithCapacity rows.size)
      fun localIndex (fvarId, kind) => localIndex.insert fvarId.name kind
    index.get? natAddLeftParameter.fvarId.name = some .tobject ∧
    index.get? natAddRightParameter.fvarId.name = some .tobject ∧
    index.get? natAddCall.fvarId.name = some .tobject := by
  simp [params, locals, natAddCaptureDistinct.1, natAddCaptureDistinct.2.1,
    natAddCaptureDistinct.2.2, Ne.symm natAddCaptureDistinct.1,
    Ne.symm natAddCaptureDistinct.2.1, Ne.symm natAddCaptureDistinct.2.2,
    Std.HashMap.getElem_insert, Std.HashMap.getElem_insert_self]

end FirBlueprint.Targets
