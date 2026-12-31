import Lean.Elab.Command
import Fir.Compiler.EncodeCoverage
import Fir.Wasm.InstructionLaws
import Fir.Wasm.Emit.ResidentPanicReport
import Fir.Wasm.Emit.ResidentLinker
import Fir.Wasm.Emit.ResidentDeadCode
import Fir.Wasm.Emit.ResidentCallSite
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.Iterators.Lemmas.Consumers.Loop

/-! Names for private emitter declarations, and instances for the linker proofs. -/

namespace Fir.Compiler.LinkCoverage

open Lean
open Lean.Compiler
open Fir.LeanIR
open Fir.Wasm
open Fir.Wasm.Emit
open Fir.Wasm.Symbol
open Fir.Compiler.Contract
open Fir.Compiler.GeneralCoverage
open Fir.Compiler.RoutedCoverage
open Fir.Compiler.EncodeCoverage

/-! ## Local private-declaration aliases (no extra axioms, no edits to `Fir/Wasm/*`) -/

section PrivateAliases

open Lean Elab Command in

local elab "open_priv " mod:ident decl:ident " as " localName:ident : command => do
  let env ← getEnv
  let hidden := mkPrivateNameCore mod.getId decl.getId
  let full := if env.contains hidden then hidden else decl.getId
  unless env.contains full do
    throwError "declaration not found: {full}"
  let ns ← getCurrNamespace
  modifyEnv fun e => addAlias e (ns ++ localName.getId) full

namespace Internal

open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.rewrite as bnRewrite
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.installPanic as rprInstallPanic
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.validateInput as rprValidateInput
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.validateOutput as rprValidateOutput
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.allocatorGlobals? as rprAllocatorGlobals?
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.AllocatorGlobals as rprAllocatorGlobals
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.AllocatorGlobals.mk as rprAllocatorGlobalsMk
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.heapStartGlobal as rprHeapStartGlobal
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.boundedRewind as rprBoundedRewind
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.segmentEnd as rprSegmentEnd

-- `ResidentLinker` private helpers
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.addUnique as rlAddUnique
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.hasDuplicates as rlHasDuplicates
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.incompatiblePair as rlIncompatiblePair
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.validatePolicy as rlValidatePolicy
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.transform as rlTransform
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.applyStep as rlApplyStep
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.applySteps as rlApplySteps
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.RewritePlan.mk as rlRewritePlanMk
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteFunctionBatch as rlRewriteFunctionBatch
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.requiresMaterializedBodies as rlRequiresMaterializedBodies
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteProbeName as rlRewriteProbeName
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteProbeLabel as rlRewriteProbeLabel
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.callSiteRewritesForStep as rlCallSiteRewritesForStep
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.availableCallSiteRewrites as rlAvailableCallSiteRewrites
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.applyPersistentPlan as rlApplyPersistentPlan
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.isTailCallStep as rlIsTailCallStep
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.helperTailCalls as rlHelperTailCalls
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.applyStepsPlanned as rlApplyStepsPlanned
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.checkPostconditions as rlCheckPostconditions
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.sourceTailCalls as rlSourceTailCalls

-- `ResidentDeadCode` private helpers
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.instructionCalls as rdcInstructionCalls
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.functionCalls as rdcFunctionCalls
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.reachableNames as rdcReachableNames
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.remapGlobalIndex as rdcRemapGlobalIndex
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.remapInstruction as rdcRemapInstruction
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.remapFunction as rdcRemapFunction

-- `Fir.Wasm.Validate` & `EncodeCoverage` private helpers
open_priv Fir.Wasm.Validate Fir.Wasm.validateModuleShapeWithIndex as valModuleShapeWithIndex
open_priv Fir.Wasm.Validate Fir.Wasm.validateLazyCacheInitializers as valLazyCacheInitializers
open_priv Fir.Wasm.Validate Fir.Wasm.validateFunctionWithIndex as valFunctionWithIndex
open_priv Fir.Wasm.Validate Fir.Wasm.firstDuplicateIndexed? as valFirstDup?
open_priv Fir.Wasm.Validate Fir.Wasm.duplicateScan as valDupScan
open_priv Fir.Wasm.Validate Fir.Wasm.duplicatePassStep as valDupPassStep
open_priv Fir.Wasm.Validate Fir.Wasm.duplicatePass_absent_of_nodup as valDupPassAbsent
open_priv Fir.Wasm.Validate Fir.Wasm.firstDuplicateIndexed?_none_nodup as valFirstDupNoneNodup
open_priv Fir.Wasm.Validate Fir.Wasm.hashSetOfArray as valHashSetOfArray
open_priv Fir.Wasm.Validate Fir.Wasm.insertDeclarationCall as valInsertDeclCall
open_priv Fir.Wasm.Validate Fir.Wasm.checkUnaryPhysical as valCheckUnaryPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkBinaryPhysical as valCheckBinaryPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkLoadPhysical as valCheckLoadPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkStorePhysical as valCheckStorePhysical
open_priv Fir.Wasm.Validate Fir.Wasm.representativeKind as valRepKind
open_priv Fir.Compiler.EncodeCoverage Fir.Compiler.EncodeCoverage.exports_in_functions_of_validateModuleShape as ecExportsInFunctions
open_priv Fir.Compiler.EncodeCoverage Fir.Compiler.EncodeCoverage.validateModule_parts as ecValidateModuleParts
open_priv Fir.Compiler.EncodeCoverage Fir.Compiler.EncodeCoverage.valHashSetOfArray_contains_iff as ecHashSetContainsIff
open_priv Fir.Compiler.EncodeCoverage Fir.Compiler.EncodeCoverage.array_filterMapM_except_inv as ecArrayFilterMapMInv

-- `ResidentCallSite`, `ResidentRelease`, `TailCall` private helpers
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.refineFunctionLocalsOnce as rcsRefineOnce
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.RefinementState.function as rcsStateFn
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.RefinementState.facts as rcsStateFacts
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.refinedResultLocals as rcsRefinedResultLocals
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.occurrenceCount as rcsOccurrenceCount
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.assignedLocals as rcsAssignedLocals
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.readsAsObject as rcsReadsAsObject
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrementInstructions as rrSpecDecInstrs
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.containsDirectSelfTailCall as tcContainsSelf
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.instructionContainsDirectSelfTailCall as tcInstrContainsSelf
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.rewriteInstructions as tcRewriteInstrs
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.rewriteInstruction as tcRewriteInstr
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.zeroValue as tcZeroValue
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.parameterAssignments as tcParamAssigns
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.localInitializations as tcLocalInits
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.restartInstructions as tcRestartInstrs
open_priv Fir.Wasm.Emit.TailCall Fir.Wasm.Emit.TailCall.freshLoopLabel as tcFreshLoopLabel

-- `Fir.Wasm.Symbol` & `Init.Data.ToString.Name` private helpers
open_priv Fir.Wasm.Symbol Fir.Wasm.Symbol.readOrdinary as symReadOrdinary
open_priv Fir.Wasm.Symbol Fir.Wasm.Symbol.escapedName as symEscapedName
open_priv Init.Data.ToString.Name Lean.Name.escape as nameEscape
open_priv Init.Data.ToString.Name Lean.Name.needsNoEscape as nameNeedsNoEscape
open_priv Init.Data.ToString.Name Lean.Name.toStringWithSep.maybeEscape as nameMaybeEscape

-- `GeneralCoverage` lowering helper
open_priv Fir.Compiler.GeneralCoverage Fir.Compiler.GeneralCoverage.lowerDecl_code_eq as gcLowerDeclCodeEq

-- `ResidentRuntime` private helper
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.RuntimeBinding as rrRuntimeBinding
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.validateInput as rrValidateInput
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.validateOutput as rrValidateOutput
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.internalizeOperationsUnchecked as rrInternalizeOpsUnchecked
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.isClosureApplicationOperation as rrIsClosureAppOp

-- `CachedExport` private helper
open_priv Fir.Wasm.Emit.CachedExport Fir.Wasm.Emit.CachedExport.routeOne as ceRouteOne

-- `BinaryNames` private helper
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.table as bnTable
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.register as bnRegister
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.functionLocalsPlain as bnFunctionLocalsPlain
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.instructionsLocalsPlain as bnInstrsLocalsPlain
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.instructions as bnInstructions
open_priv Fir.Wasm.Emit.BinaryNames Fir.Wasm.Emit.BinaryNames.rewrite as bnRewrite

-- `ResidentPanicReport` private helpers for validating `appendFunction` / `resetFunction`
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.u32 as rprU32
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.requireField as rprRequireField
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.appendLocals as rprAppendLocals
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.appendRecord as rprAppendRecord
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.appendRecord.header as rprAppendHeader
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.appendRecord.overflowWhen as rprAppendOverflowWhen
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.messageParam as rprMessageParam
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.usedLocal as rprUsedLocal
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.remainingLocal as rprRemainingLocal
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.lengthLocal as rprLengthLocal
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.recordLocal as rprRecordLocal
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.indexLocal as rprIndexLocal
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.copyLoop as rprCopyLoop
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.panicDefaultParam as rprPanicDefaultParam
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.panicMessageParam as rprPanicMessageParam

-- Plan 1 & Plan 2 step private helpers
open_priv Fir.Wasm.Emit.ResidentFloat Fir.Wasm.Emit.ResidentFloat.runtimeName? as rfRuntimeName?
open_priv Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.runtimeName? as rsbRuntimeName?
open_priv Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.rewriteInstruction as rsbRewriteInstr
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.incrementOnceFunction as rrcIncOnceFn
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.rewriteInstruction as rrcRewriteInstr
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.rewriteFunction as rctorRewriteFn
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.rewriteInstruction as rctorRewriteInstr
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.internalizeMatching as rlitInternalizeMatching
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.rewriteFunction as rlitRewriteFn
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.rewriteInstruction as rlitRewriteInstr
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.collectHelperKeys as rcaCollectHelperKeys
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.RewriteBinding as rcaRewriteBinding
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.rewriteInstruction as rcaRewriteInstr
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.rewriteInstructions as rcaRewriteInstrs
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.internalizeBindings as rmutInternalizeBindings
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.rewriteInstruction as rmutRewriteInstr
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.rewriteFunction as rrelRewriteFn
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.rewriteInstruction as rrelRewriteInstr
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.reserved as rrelReserved
open_priv Fir.Wasm.Emit.ResidentNumeric Fir.Wasm.Emit.ResidentNumeric.rewriteFunction as rnumRewriteFn
open_priv Fir.Wasm.Emit.ResidentNumeric Fir.Wasm.Emit.ResidentNumeric.rewriteInstruction as rnumRewriteInstr
open_priv Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.internalCallSiteRewrites as rbnIntRew
open_priv Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.replacementNames as rbnReplNames
open_priv Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.rewriteFunction as rbnRewriteFn
open_priv Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.rewriteInstruction as rbnRewriteInstr
open_priv Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentArray.internalizeSelected as rarrInternalizeSelected
open_priv Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentArray.rewriteInstruction as rarrRewriteInstr
open_priv Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentArray.functionsFor as rarrFunctionsFor
open_priv Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentArray.trustedCalls as rarrTrustedCalls
open_priv Fir.Wasm.Emit.ResidentUSize Fir.Wasm.Emit.ResidentUSize.rewriteInstruction as rusizeRewriteInstr
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.instructionCalls as rcsInstrCalls
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.rewriteInstructions as rcsRewriteInstrs
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.rewriteInstruction as rcsRewriteInstr
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.rewriteFunction as rcsRewriteFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.internalizeOperationWithCallSiteRewrites as rrInternalizeOpCS
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.internalizeOperationUnchecked as rrInternalizeOpUnchecked
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.instructionCallsGetTag as rrInstrCallsGetTag
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.getTagCallSiteRewrite as rrGetTagCS
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.getTagCallSiteBody as rrGetTagBody
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.rewriteRuntimeInstructionBatch as rrRewriteRtInstrBatch
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.rewriteRuntimeFunction as rrRewriteRtFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.rewriteRuntimeInstruction as rrRewriteRtInstr
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.Binding.mk as rctorBindingMk
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.Binding.operation as rctorBindingOp
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.Binding.name as rctorBindingName
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.Binding.function as rctorBindingFn
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.installBinding as rctorInstallBinding
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteInstructionsBatch as rlRewriteInstrsBatch
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteInstructionBatch as rlRewriteInstrBatch
open_priv Fir.Wasm.Lower Fir.Wasm.fvarUsesOnlyAtErasedParametersAux as lwFvarUsesOnlyAux

open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.wordProjection as rrWordProjection
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.readProjectionFunction as rrReadProjectionFunction
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.objectProjectionFunction as rrObjectProjectionFunction
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.usizeProjectionFunction as rrUsizeProjectionFunction
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.scalarProjectionFunction as rrScalarProjectionFunction
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.checkedProjectionOffset as rrCheckedProjectionOffset
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.objectSetFunction as rmObjectSetFunction
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.usizeSetFunction as rmUsizeSetFunction
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.scalarSetFunction as rmScalarSetFunction
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.checkedOffset as rmCheckedOffset
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.scalarBytes as rmScalarBytes
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.scalarStore as rmScalarStore

end Internal

end PrivateAliases

open Internal

local instance : ReflBEq FVarId where
  rfl := by
    intro x
    cases x with
    | mk n =>
        change (n == n) = true
        exact beq_self_eq_true n

local instance : LawfulBEq FVarId where
  eq_of_beq := by
    rintro ⟨a⟩ ⟨b⟩ h
    change (a == b) = true at h
    exact congrArg FVarId.mk (beq_iff_eq.mp h)

local instance : ReflBEq Signature where
  rfl := by
    rintro ⟨p, r⟩
    change (p == p && r == r) = true
    simp

local instance : LawfulBEq Signature where
  eq_of_beq := by
    rintro ⟨p1, r1⟩ ⟨p2, r2⟩ h
    change (p1 == p2 && r1 == r2) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, h.2]

local instance : DecidableEq FVarId := fun a b =>
  match a, b with
  | ⟨n1⟩, ⟨n2⟩ =>
      if h : n1 = n2 then isTrue (h ▸ rfl)
      else isFalse (fun hEq => h (congrArg FVarId.name hEq))

local instance : LawfulHashable FVarId where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulHashable AbiKind where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulHashable (Array AbiKind) where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulHashable CallTarget where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulBEq ImportKey where
  rfl := by
    intro a
    cases a with
    | runtime op =>
        change Fir.Wasm.instBEqImportKey.beq (.runtime op) (.runtime op) = true
        unfold Fir.Wasm.instBEqImportKey.beq
        exact beq_self_eq_true op
    | external n =>
        change Fir.Wasm.instBEqImportKey.beq (.external n) (.external n) = true
        unfold Fir.Wasm.instBEqImportKey.beq
        exact beq_self_eq_true n
  eq_of_beq := by
    intro a b h
    cases a with
    | runtime op1 =>
        cases b with
        | runtime op2 =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            exact congrArg ImportKey.runtime (LawfulBEq.eq_of_beq h)
        | external _ =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            cases h
    | external n1 =>
        cases b with
        | runtime _ =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            cases h
        | external n2 =>
            change Fir.Wasm.instBEqImportKey.beq _ _ = true at h
            unfold Fir.Wasm.instBEqImportKey.beq at h
            exact congrArg ImportKey.external (beq_iff_eq.mp h)

local instance : LawfulHashable ImportKey where
  hash_eq _ _ h := by cases LawfulBEq.eq_of_beq h; rfl

local instance : LawfulBEq ValueType where
  rfl := by intro a; cases a <;> rfl
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | cases h

local instance : DecidableEq AbiKind := fun a b =>
  if h : a == b then isTrue (LawfulBEq.eq_of_beq h)
  else isFalse (fun hEq => h (hEq ▸ beq_self_eq_true a))

local instance : LawfulBEq MemoryDecl where
  rfl := by
    intro a
    cases a with
    | mk pMin pMax exp =>
        change (pMin == pMin && (pMax == pMax && exp == exp)) = true
        simp
  eq_of_beq := by
    intro a b h
    cases a with
    | mk pMin1 pMax1 exp1 =>
      cases b with
      | mk pMin2 pMax2 exp2 =>
        change (pMin1 == pMin2 && (pMax1 == pMax2 && exp1 == exp2)) = true at h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rfl

end Fir.Compiler.LinkCoverage
