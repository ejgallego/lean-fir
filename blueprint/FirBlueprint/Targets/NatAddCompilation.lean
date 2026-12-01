import FirBlueprint.Targets.NatAddRetention
import FirBlueprint.Targets.NatAddValidationCache

/-! The static compiler equations for the retained binary Nat.add capture. -/

open Lean Lean.Compiler Fir.Wasm

namespace FirBlueprint.Targets

open private replaceLocalKind from Fir.Wasm.Lower

theorem natAddCacheEmpty : cachedDeclarationNames natAddProgram = #[] :=
  natAddCachedDeclarationNamesEmptyOfCollectorEquations
    collectCachedCallsCode_nonemptyFap collectCachedCallsCode_return

theorem natAddObjectScoped (scope : List FVarId) :
    Fir.LeanIR.ImpureHygiene.exprScoped scope LCNF.ImpureType.tobject = true :=
  Fir.LeanIR.ImpureHygiene.exprScoped_const _ _ _

theorem natAddOperandsRetained :
    erasedOnlyParameter natAddProgram natAddDeclaration natAddLeftParameter = false ∧
    erasedOnlyParameter natAddProgram natAddDeclaration natAddRightParameter = false :=
  natAddOperandsRetainedOfDirectExternalUseRule
    (fun call lookup external paired notSink =>
      directExternalUseBlocksUniversalErasure call lookup external paired notSink)
    erasedParameterSinkType_tobject

/-- Production lowering selects an actual symbolic module for the capture. -/
theorem natAddSupportedLowering :
    WasmSupported natAddProgram ∧ ∃ source, lowerSupported natAddProgram = .ok source := by
  obtain ⟨declarations, _, _, params, externalParams, resultType, _, leftType,
    rightType, externalLeftType, externalRightType⟩ := natAddCaptureSignatures
  obtain ⟨body, call, callType, externalBody⟩ := natAddCaptureBody
  have rightLeft := natAddCaptureDistinct.1
  obtain ⟨leftRetained, rightRetained⟩ := natAddOperandsRetained
  have supported := natAddWasmSupportedOfCanonicalAbiScopeAndRetention
    abiKind?_tobject (natAddObjectScoped []) leftRetained rightRetained
  refine ⟨supported, ?_⟩
  simp only [WasmSupported, supportedProgram, Bool.and_eq_true] at supported
  have entrySupported := Array.all_eq_true'.mp supported.1.1 natAddDeclaration
    (by simp [declarations])
  have externalSupported := natAddExternalSupportedOfCanonicalAbiAndScope
    abiKind?_tobject (natAddObjectScoped [])
  have validated : validateSupported natAddProgram = .ok () := by
    unfold validateSupported
    rw [declarations]
    simp [validateSupportedDecl, body, externalBody, entrySupported, externalSupported,
      reuseCapacitySafeCode]
    rfl
  let context : Context := {
    program := natAddProgram
    localKinds := [(natAddLeftParameter.fvarId, .tobject),
      (natAddRightParameter.fvarId, .tobject), (natAddCall.fvarId, .tobject)]
    cachedDeclarations := #[] }
  have valueCompiled : compileLetValue context natAddCall =
      .ok [.localGet natAddLeftParameter.fvarId, .localGet natAddRightParameter.fvarId,
        .call (.declaration ``Nat.add)] := by
    simp [compileLetValue, letValueKind, checkedAbiKind, abiKind, checkedAbiKind?,
      call, callType, context, natAddExternalLookup, compileDeclarationArguments,
      externalParams, checkedDeclarationParamKind, externalLeftType, externalRightType,
      abiKind?_tobject, natAddExternalParameterRetention.1,
      natAddExternalParameterRetention.2, compileDeclarationArgument, compileArg,
      findLocalKind?, Ne.symm rightLeft, AbiKind.leanCompatible, AbiKind.refines,
      Bind.bind, Except.bind, pure, Except.pure]
  have returnCompiled : compileCode context (.return natAddCall.fvarId) =
      .ok [.localGet natAddCall.fvarId, .ret] := by
    apply compileCode_return (kind := .tobject)
    simp [getLocal, context, findLocalKind?]
  have compiled : compileCode
      { program := natAddProgram
        localKinds := [(natAddLeftParameter.fvarId, .tobject),
          (natAddRightParameter.fvarId, .tobject), (natAddCall.fvarId, .tobject)] }
      (.let natAddCall (.return natAddCall.fvarId)) =
      .ok natAddSymbolicBody := by
    simpa [natAddSymbolicBody] using compileCode_let valueCompiled returnCompiled
  have imported := natAddExternalImportOfCanonicalAbi abiKind?_tobject
  unfold lowerSupported lower lowerWithClosureTargetFilter
  rw [validated, declarations, natAddCacheEmpty]
  cases result : effectiveDeclarationResultKind? natAddDeclaration <;>
    simp [lowerDeclWithClosureCandidates, body, externalBody, addDeclarationParams,
      params, checkedDeclarationParamKind, checkedAbiKind, abiKind, checkedAbiKind?,
      leftType, rightType, abiKind?_tobject, leftRetained, rightRetained,
      insertLocal, Ne.symm rightLeft,
      collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
      refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
      applyEffectiveLocalKindUpdates, replaceLocalKind, effectiveLetValueKind, letValueKind, call,
      callType, natAddExternalLookup, natAddExternalResultKindOfCanonicalAbi abiKind?_tobject,
      AbiKind.leanCompatible, AbiKind.refines, result, resultKinds, resultType,
      compiled, natAddSymbolicBody, imported,
      collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
      collectClosureDispatch, collectClosureDescriptors,
      Bind.bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

end FirBlueprint.Targets
