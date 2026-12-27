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

/-!
# Stage 4 of `Covers (binaryBackend)`: Resident Linker, Panic-Report & Dead-Code Coverage

This module audits and proves the resident-linking stage of
`Fir.Compiler.Contract.compileBinaryArtifact` (`ResidentPanicReport.link`,
`ResidentLinker.linkModule`, `ResidentDeadCode.pruneToExports`,
`ResidentPanicReport.installFunctions` / `installBounds` / `reserveRange`)
purely within `Fir/` (zero `FirTalos` imports):

1. **Part 1 — Formal Counterexamples & Regressions for `Covers (binaryBackend)`:**
   Proves minimal `Accepted ∧ binaryBackend.Supported` counterexamples
   (satisfying `NoErasedCachedCalls`, `DirectErasedJumpsProgram`, and
   `NoApplyNameCollision`) where `ResidentPanicReport.link` and
   `compileBinaryArtifact` fail closed, plus positive regression theorems for
   fixed gaps:
   - `probeNameCounterexample_fixed` (FIXED regression for
     `bugs/FIR-BUG-wasm-none-binary-linker-rewrite-probe-name.md`):
     `Symbol.binaryPlain` now escapes `"_fir_"` names, so
     `_fir_resident_link_rewrite_probe` links and compiles cleanly;
   - `bigOprojCounterexample_rejected`, `bigSprojCounterexample_rejected`,
     `bigOsetCounterexample_rejected`, & `bigSsetCounterexample_rejected`
     (FIXED regressions for `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
     `WasmSupported` now rejects `.oproj`/`.sproj`/`.oset`/`.sset` byte offsets
     `≥ UInt32.size`;
   - `reserveLocals_ok_of_prepared`, `reserveLocals_available_ok_of_prepared`, &
     `reservedLocalCounterexample_fixed` (FIXED regressions for
     `bugs/FIR-BUG-wasm-none-binary-linker-callsite-reserved-local.md`):
     `BinaryNames.prepare` now escapes `_fir_` and `inline` local `FVarId`s so
     `ResidentCallSite.reserveLocals` never fails with `Error.reservedLocal`;
   - `uprojCounterexample_gap` & `usetCounterexample_gap`
     (`bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`):
     `RuntimeOp.usizeProj` and `RuntimeOp.usizeSet` have no linking step in
     `closedApplicationAvailablePolicy`.
2. **Part 2 — General Link-Boundary & Pre-Step Coverage:**
   Proves `place_floorReportBytes_empty`, `validatePolicy_closedApplicationAvailable_ok`,
   `sourceTailCalls_closedApplicationAvailable_ok`, `linkModule_postconditions_of_ok`,
   `link_postconditions_of_ok`, `compileBinaryArtifact_of_link_ok`,
   `installFunctions_ok_of_prepared`, `route_after_installFunctions_ok`, and
   `validateRewrites_closedApplicationAvailable_ok`.
3. **Part 3 — General Dead-Code Pruning & Panic-Report Finalization Coverage:**
   Proves `pruneToExports_ok_of_closed_noInit_valid` and
   `reserveRange_ok_of_linked_noBounds`.
4. **Part 4 — Constructive End-to-End `compileBinaryArtifact` Coverage:**
   Proves `compileBinaryArtifact_ok_of_closed_scalar_accepted` constructively
   through the entire `lowerWithTailCalls → BinaryNames.prepare →
   ResidentPanicReport.link → encode → compileBinaryArtifact` pipeline for every
   multi-function, recursive, runtime-op-free `Accepted ∧ binaryBackend.Supported`
   program (discharging `validateModule = .ok ()`, `memory.isSome`,
   `runtimeOperations.isEmpty`, `imports = #[]`, and export/definition readiness).
-/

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
  let full := mkPrivateNameCore mod.getId decl.getId
  unless env.contains full do
    throwError "private declaration not found: {full}"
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

/-! ## Shared definitions and helpers -/

/-- The exact panic-report descriptor placed by `compileBinaryArtifact` on any
lowered module (whose `dataSegments` is empty). -/
def floorReportDescriptor : ResidentPanicReport.Descriptor :=
  { start := 1024, byteLength := 65544 }

/-- `ResidentPanicReport.place` on empty `dataSegments` with `floorReportBytes`
always produces `floorReportDescriptor`. -/
theorem place_floorReportBytes_empty :
    ResidentPanicReport.place { capacity := floorReportBytes } #[] =
      .ok floorReportDescriptor := rfl

/-- The exact policy constructed by `ResidentPanicReport.link` from
`ResidentLinker.closedApplicationAvailablePolicy`. -/
def closedReportPolicy (m : Fir.Wasm.Module) (entries : Array Name) : ResidentLinker.Policy :=
  let base := ResidentLinker.closedApplicationAvailablePolicy m (entries.map binaryName)
  { base with publicExports := base.publicExports.map (·.push ResidentPanicReport.resetName) }

private theorem bindersUnique_go_nil (seen : Std.HashSet Name) :
    ImpureHygiene.bindersUnique.go seen [] = true := by
  unfold ImpureHygiene.bindersUnique.go; rfl

private theorem bindersUnique_go_cons (seen : Std.HashSet Name) (x : FVarId) (xs : List FVarId) :
    ImpureHygiene.bindersUnique.go seen (x :: xs) =
      (!seen.contains x.name && ImpureHygiene.bindersUnique.go (seen.insert x.name) xs) := by
  conv => lhs; unfold ImpureHygiene.bindersUnique.go

private theorem array_contains_iff_mem [BEq α] [LawfulBEq α] {xs : Array α} {x : α} :
    xs.contains x = true ↔ x ∈ xs := by
  rw [← Array.mem_toList_iff, ← Array.contains_toList, List.contains_iff_mem]

private theorem rlFoldl_addUnique_eq_size_of_nodup [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (acc : Array α),
      xs.Nodup → (∀ x ∈ xs, ¬ (x ∈ acc)) →
      (xs.foldl rlAddUnique acc).size = acc.size + xs.length
  | [], acc, _, _ => by simp
  | x :: rest, acc, hNd, hDisj => by
      simp only [List.nodup_cons] at hNd
      have hNotIn : acc.contains x = false := by
        cases hC : acc.contains x with
        | false => rfl
        | true => exact absurd (array_contains_iff_mem.mp hC) (hDisj x List.mem_cons_self)
      simp only [List.foldl_cons, rlAddUnique, hNotIn, Bool.false_eq_true, ↓reduceIte]
      rw [rlFoldl_addUnique_eq_size_of_nodup rest (acc.push x) hNd.2]
      · simp; omega
      · intro y hy hyAcc
        simp only [Array.mem_push] at hyAcc
        rcases hyAcc with hyA | rfl
        · exact hDisj y (List.mem_cons_of_mem _ hy) hyA
        · exact hNd.1 hy

private theorem rlHasDuplicates_false_of_nodup [BEq α] [LawfulBEq α] {xs : Array α}
    (hNd : xs.toList.Nodup) :
    rlHasDuplicates xs = false := by
  unfold rlHasDuplicates
  have hSz := rlFoldl_addUnique_eq_size_of_nodup xs.toList #[] hNd (by intro _ _ h; simp at h)
  simp only [← Array.foldl_toList, hSz, Array.size_empty, Nat.zero_add, Array.length_toList,
    beq_self_eq_true, Bool.not_true]

private theorem binaryName_ne_of_startsWith_fir (n m : Name)
    (hFir : m.toString.startsWith "fir_" = true) :
    binaryName n ≠ m := by
  intro hEq
  have hSep := (Fir.Wasm.Symbol.binaryName_separate n).2
  rw [hEq, hFir] at hSep
  cases hSep

private theorem splitOnAux_length_ge (s sep : String) (b i j : String.Pos.Raw) (r : List String) :
    r.length + 1 ≤ (String.splitOnAux s sep b i j r).length := by
  fun_induction String.splitOnAux s sep b i j r with
  | case1 b i j r hEnd r' => simp [r']
  | case2 b i j r _ _ i' j' _ ih =>
      have := ih
      simp only [List.length_cons] at this
      omega
  | case3 _ _ _ _ _ _ _ _ _ ih => exact ih
  | case4 _ _ _ _ _ _ ih => exact ih

private theorem splitOnAux_singleton_first_char {s sep t : String} {c : Char} {cs : List Char}
    (hs : s.toList = c :: cs) :
    ∀ (i j : String.Pos.Raw),
      String.splitOnAux s sep 0 i j [] = [t] →
      ∃ rest, t.toList = c :: rest := by
  intro i j h
  have go : ∀ (b i j : String.Pos.Raw) (r : List String),
      b = 0 → r = [] → String.splitOnAux s sep b i j r = [t] →
      ∃ rest, t.toList = c :: rest := by
    intro b i j r hb hr hEq
    fun_induction String.splitOnAux s sep b i j r with
    | case1 b i j r hEnd r' =>
        subst hb; subst hr
        simp only [r', List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq,
          and_true] at hEq
        subst hEq
        have hPos : 0 < s.utf8ByteSize := by
          have hNe0 : s ≠ "" := by intro h0; subst h0; simp at hs
          cases hZ : s.utf8ByteSize with
          | zero => exact absurd (String.utf8ByteSize_eq_zero_iff.mp hZ) hNe0
          | succ _ => omega
        have hI : 0 < i.byteIdx := by
          simp only [String.Pos.Raw.atEnd, ge_iff_le, decide_eq_true_eq] at hEnd
          omega
        have hNe : (0 : String.Pos.Raw) ≠ i := by
          intro h0; subst h0; simp at hI
        refine ⟨String.Pos.Raw.extract.go₂ cs ((0 : String.Pos.Raw) + c) i, ?_⟩
        unfold String.Pos.Raw.extract
        dsimp only
        rw [ite_eq_right (by simpa using Nat.pos_iff_ne_zero.mp hI), String.toList_ofList, hs]
        simp only [String.Pos.Raw.extract.go₁, ite_true, String.Pos.Raw.extract.go₂,
          ite_eq_right hNe]
    | case2 b i j r _ _ i' j' _ _ =>
        subst hr
        have hLen := splitOnAux_length_ge s sep i' i' 0 [String.Pos.Raw.extract s b (i'.unoffsetBy j')]
        rw [hEq] at hLen
        simp at hLen
    | case3 _ _ _ _ _ _ _ _ _ ih => exact ih hb hr hEq
    | case4 _ _ _ _ _ _ ih => exact ih hb hr hEq
  exact go 0 i j [] rfl rfl h

private theorem simple_fir_name_ne_binaryName (e : Name) (suffix : String) :
    binaryName e ≠ Name.mkSimple ("fir_" ++ suffix) := by
  intro hEq
  unfold binaryName at hEq
  split at hEq
  · rename_i hPlain
    subst hEq
    simp only [Fir.Wasm.Symbol.binaryPlain, Fir.Wasm.Symbol.ordinary, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true'] at hPlain
    let s : String := "fir_" ++ suffix
    have hPrints : (Name.mkSimple s).toString = s ∨ (Name.mkSimple s).toString = nameEscape s := by
      unfold Name.toString Name.toStringWithToken Name.mkSimple
      simp only [Name.toStringWithSep, nameMaybeEscape]
      split
      · unfold Name.escapePart
        split
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · exact Or.inr rfl
        · exact Or.inr rfl
      · exact Or.inl rfl
    have hToStr : (Name.mkSimple s).toString = s := by
      refine hPrints.resolve_right fun hEsc => ?_
      have hReads := hPlain.1.1.1.1
      rw [hEsc] at hReads
      unfold symReadOrdinary String.splitOn at hReads
      rw [ite_eq_right (by decide)] at hReads
      generalize hParts : String.splitOnAux (nameEscape s) "." 0 0 0 [] = ps at hReads
      have hSingle : ps = [s] := by
        rcases List.eq_nil_or_concat ps with rfl | ⟨before, last, rfl⟩
        · cases hReads
        · rw [List.concat_eq_append, List.foldl_append] at hReads
          simp only [List.foldl_cons, List.foldl_nil] at hReads
          split at hReads
          · cases hReads
          · injection hReads with hParent hLast
            subst hLast
            rcases List.eq_nil_or_concat before with rfl | ⟨b, l, rfl⟩
            · rfl
            · rw [List.concat_eq_append, List.foldl_append] at hParent
              simp only [List.foldl_cons, List.foldl_nil] at hParent
              split at hParent <;> cases hParent
      subst hSingle
      have hEscList : (nameEscape s).toList = '«' :: (s.toList ++ ['»']) := by
        simp [nameEscape, Lean.idBeginEscape, Lean.idEndEscape, String.toList_append]
      obtain ⟨_, hFirst⟩ := splitOnAux_singleton_first_char hEscList 0 0 hParts
      have hSList : s.toList = 'f' :: ('i' :: 'r' :: '_' :: suffix.toList) := by
        simp [s, String.toList_append]
      rw [hSList] at hFirst
      injection hFirst with hChar
      exact absurd hChar (by decide)
    have hBad := hPlain.1.2
    rw [hToStr] at hBad
    have hStarts : s.startsWith "fir_" = true := by simp [s]
    rw [hStarts] at hBad
    cases hBad
  · unfold symEscapedName at hEq
    cases hEq

private theorem publicExports_nodup {entries : Array Name} (hNd : entries.toList.Nodup) :
    ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName).toList.Nodup := by
  have hMap : (entries.map binaryName).toList.Nodup := by
    rw [Array.toList_map, List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp
      (fun ne h => ne (Fir.Wasm.Symbol.binaryName_inj (congrArg Name.toString h))) hNd
  have hSuffix : (ResidentLinker.allocatorExports.push ResidentPanicReport.resetName).toList.Nodup := by
    decide
  have hList :
      ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName).toList =
      (entries.map binaryName).toList ++
        (ResidentLinker.allocatorExports.push ResidentPanicReport.resetName).toList := by
    simp [Array.toList_push, Array.toList_append]
  rw [hList, List.nodup_append]
  refine ⟨hMap, hSuffix, ?_⟩
  intro a ha b hb hEq
  subst hEq
  rw [Array.toList_map] at ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  simp only [ResidentLinker.allocatorExports, Array.toList_push, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with (h | h | h | h) | h
  · exact simple_fir_name_ne_binaryName e "heap_frontier" h
  · exact simple_fir_name_ne_binaryName e "heap_set_frontier" h
  · exact simple_fir_name_ne_binaryName e "heap_rewind" h
  · exact simple_fir_name_ne_binaryName e "heap_alloc" h
  · exact simple_fir_name_ne_binaryName e "panic_report_reset" h

/-! ## Part 2A: Policy, Source-Tail-Call, & Postcondition Closure Theorems -/

/-- `ResidentLinker.validatePolicy` succeeds unconditionally on
`closedReportPolicy m entries` whenever `entries.toList.Nodup`. -/
theorem validatePolicy_closedApplicationAvailable_ok
    (m : Fir.Wasm.Module) {entries : Array Name} (hNd : entries.toList.Nodup) :
    rlValidatePolicy (closedReportPolicy m entries) = .ok () := by
  have hSteps :
      rlHasDuplicates (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps) = false ∧
      rlIncompatiblePair (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps)
        .numericStrict .numericAvailable = false ∧
      rlIncompatiblePair (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps)
        .floatStrict .floatAvailable = false ∧
      ¬ (((ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).filter
        fun step => step == .arraysStrict || step == .arraysAvailable ||
          step == .arraysTrustedStrict || step == .arraysTrustedAvailable).size > 1) ∧
      ¬ (((ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps).filter
        fun step => step == .byteArraysAvailable || step == .byteArraysTrustedAvailable).size > 1) ∧
      rlIncompatiblePair (ResidentLinker.availableCommonSteps m ++ ResidentLinker.closedApplicationFamilySteps)
        .natModStrict .natModAvailable = false := by
    unfold ResidentLinker.availableCommonSteps
    generalize m.runtimeOperations.contains .getTag = b1
    generalize m.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> decide +kernel
  have hPubNd := rlHasDuplicates_false_of_nodup (publicExports_nodup hNd)
  have hNonEmpty :
      ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName).isEmpty = false := by
    simp [Array.isEmpty]
  unfold rlValidatePolicy closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
  dsimp only [Option.map]
  simp only [hSteps.1, hSteps.2.1, hSteps.2.2.1, hSteps.2.2.2.2.2, hPubNd, hNonEmpty,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right hSteps.2.2.2.1, ite_eq_right hSteps.2.2.2.2.1]

/-- `ResidentLinker.sourceTailCalls` always succeeds on
`closedReportPolicy m entries` (it uses `.directSelfTailCallsAvailable`, not
`.directSelfTailCallsRequired`). -/
theorem sourceTailCalls_closedApplicationAvailable_ok
    (src mod : Fir.Wasm.Module) (entries : Array Name) :
    rlSourceTailCalls (closedReportPolicy src entries).steps mod =
      .ok { mod with functions := mod.functions.map fun f => (TailCall.rewriteFunction f).1 } := by
  have hAny : (closedReportPolicy src entries).steps.any rlIsTailCallStep = true := by
    unfold closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
      ResidentLinker.availableCommonSteps
    dsimp only
    generalize src.runtimeOperations.contains .getTag = b1
    generalize src.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> decide +kernel
  have hNoReq : (closedReportPolicy src entries).steps.contains .directSelfTailCallsRequired = false := by
    unfold closedReportPolicy ResidentLinker.closedApplicationAvailablePolicy
      ResidentLinker.availableCommonSteps
    dsimp only
    generalize src.runtimeOperations.contains .getTag = b1
    generalize src.runtimeOperations.contains .isShared = b2
    cases b1 <;> cases b2 <;> decide +kernel
  unfold rlSourceTailCalls
  simp only [hAny, hNoReq, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    TailCall.eliminateDirectSelfCalls, Bind.bind, Except.bind, Except.mapError,
    pure, Except.pure, TailCall.rewriteFold]

private theorem checkPostconditions_all
    {policy : ResidentLinker.Policy} {m : Fir.Wasm.Module}
    (hOk : rlCheckPostconditions policy m = .ok ()) :
    Fir.Wasm.validateModule m = .ok () ∧
    (policy.requireResidentMemory = true → m.memory = some ResidentRuntime.residentMemory) ∧
    (policy.requireZeroImports = true → m.imports = #[]) ∧
    (policy.requireNoRuntimeOperations = true → m.runtimeOperations = #[]) ∧
    (∀ exps, policy.publicExports = some exps → m.exports = exps) := by
  unfold rlCheckPostconditions at hOk
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at hOk
  cases hVal : Fir.Wasm.validateModule m with
  | error e => simp [hVal] at hOk
  | ok u =>
      cases u
      simp only [hVal] at hOk
      split at hOk; · cases hOk
      rename_i hMem
      split at hOk; · cases hOk
      rename_i hImp
      have hRest : ∀ (hX :
          (if (policy.requireNoRuntimeOperations && !m.runtimeOperations.isEmpty) = true then
            Except.error (Source.CompileError.manifest
              s!"resident linker left {m.runtimeOperations.size} runtime operation(s)")
          else
            match policy.publicExports with
            | some exports =>
                if (m.exports == exports) = true then Except.ok ()
                else Except.error (Source.CompileError.manifest
                  s!"resident linker produced exports {repr m.exports}, expected {repr exports}")
            | _ => Except.ok ()) = .ok ()),
          (policy.requireNoRuntimeOperations = true → m.runtimeOperations = #[]) ∧
          (∀ exps, policy.publicExports = some exps → m.exports = exps) := by
        intro hX
        split at hX; · cases hX
        rename_i hOps
        refine ⟨?_, ?_⟩
        · intro hReq
          have hNE : m.runtimeOperations.isEmpty = true := by
            cases hE : m.runtimeOperations.isEmpty with
            | true => rfl
            | false => simp [hReq, hE] at hOps
          exact Array.isEmpty_iff.mp hNE
        · intro exps hExp
          simp only [hExp] at hX
          split at hX
          · exact eq_of_beq ‹_›
          · cases hX
      have hMem' : policy.requireResidentMemory = true → m.memory = some ResidentRuntime.residentMemory := by
        intro hReq
        have hEq : (m.memory == some ResidentRuntime.residentMemory) = true := by
          cases hB : (m.memory == some ResidentRuntime.residentMemory) with
          | true => rfl
          | false => simp [hReq, bne, hB] at hMem
        exact eq_of_beq hEq
      have hImp' : policy.requireZeroImports = true → m.imports = #[] := by
        intro hReq
        have hNE : m.imports.isEmpty = true := by
          cases hE : m.imports.isEmpty with
          | true => rfl
          | false => simp [hReq, hE] at hImp
        exact Array.isEmpty_iff.mp hNE
      cases hAl : policy.allowedExternalImports with
      | none =>
          simp only [hAl] at hOk
          obtain ⟨hOps', hExp'⟩ := hRest hOk
          exact ⟨rfl, hMem', hImp', hOps', hExp'⟩
      | some decls =>
          simp only [hAl] at hOk
          split at hOk; · cases hOk
          obtain ⟨hOps', hExp'⟩ := hRest hOk
          exact ⟨rfl, hMem', hImp', hOps', hExp'⟩

/-- Any successful `ResidentLinker.linkModule` under `closedReportPolicy`
guarantees symbolic validation, resident memory, zero imports, zero runtime
operations, and exact export/definition readiness for every `e ∈ entries`. -/
theorem linkModule_postconditions_of_ok
    {src m linked : Fir.Wasm.Module} {entries : Array Name}
    (hLink : ResidentLinker.linkModule (closedReportPolicy src entries) m = .ok linked) :
    Fir.Wasm.validateModule linked = .ok () ∧
    linked.memory = some ResidentRuntime.residentMemory ∧
    linked.imports = #[] ∧
    linked.runtimeOperations = #[] ∧
    linked.exports =
      (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName ∧
    (∀ e ∈ entries,
      binaryName e ∈ linked.exports ∧
      ∃ fn ∈ linked.functions, fn.name = binaryName e) := by
  have hPost : rlCheckPostconditions (closedReportPolicy src entries) linked = .ok () := by
    unfold ResidentLinker.linkModule at hLink
    simp only [Bind.bind, Except.bind, Except.mapError, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw] at hLink
    repeat' first
      | split at hLink
      | cases hLink
    all_goals assumption
  obtain ⟨hVal, hMem, hImp, hOps, hExp⟩ := checkPostconditions_all hPost
  have hMemEq := hMem rfl
  have hImpEq := hImp rfl
  have hOpsEq := hOps rfl
  have hExpEq := hExp _ rfl
  refine ⟨hVal, hMemEq, hImpEq, hOpsEq, hExpEq, ?_⟩
  intro e he
  have hInExp : binaryName e ∈ linked.exports := by
    rw [hExpEq]
    exact Array.mem_push.mpr (Or.inl (Array.mem_append.mpr (Or.inl (Array.mem_map_of_mem he))))
  have ⟨hShape, _, _⟩ := ecValidateModuleParts hVal
  have hDef := ecExportsInFunctions hShape (binaryName e) hInExp
  obtain ⟨fn, hFn, hName⟩ := Array.mem_map.mp hDef
  exact ⟨hInExp, fn, hFn, hName⟩

private theorem rprValidateOutput_inv {m out : Fir.Wasm.Module}
    (h : rprValidateOutput m = .ok out) :
    Fir.Wasm.validateModule m = .ok () ∧ out = m := by
  unfold rprValidateOutput at h
  cases hV : Fir.Wasm.validateModule m with
  | error e => simp [hV, Except.map, Except.mapError] at h
  | ok u =>
      cases u
      simp only [hV, Except.map, Except.mapError, Except.ok.injEq] at h
      exact ⟨rfl, h.symm⟩

private theorem installBounds_preserves_metadata
    (desc : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module) :
    (ResidentPanicReport.installBounds desc m).imports = m.imports ∧
    (ResidentPanicReport.installBounds desc m).exports = m.exports ∧
    (ResidentPanicReport.installBounds desc m).runtimeOperations = m.runtimeOperations ∧
    (ResidentPanicReport.installBounds desc m).memory = m.memory := by
  unfold ResidentPanicReport.installBounds
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem reserveRange_postconditions
    {desc : ResidentPanicReport.Descriptor} {m final : Fir.Wasm.Module}
    (h : ResidentPanicReport.reserveRange desc m = .ok final) :
    Fir.Wasm.validateModule final = .ok () ∧
    final.memory.isSome = true ∧
    final.imports = m.imports ∧
    final.runtimeOperations = m.runtimeOperations ∧
    final.exports = m.exports := by
  unfold ResidentPanicReport.reserveRange at h
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  repeat' first
    | split at h
    | cases h
  all_goals
    obtain ⟨hV, rfl⟩ := rprValidateOutput_inv h
    exact ⟨hV, rfl, rfl, rfl, rfl⟩

/-- Any successful `ResidentPanicReport.link` under
`closedApplicationAvailablePolicy` guarantees all postconditions required by
`compileBinaryArtifact`: symbolic validation, `memory.isSome = true`,
`runtimeOperations = #[]`, `imports = #[]`, and export/definition readiness for
every `e ∈ entries`. -/
theorem link_postconditions_of_ok
    {prepared linked : Fir.Wasm.Module} {entries : Array Name}
    {desc : ResidentPanicReport.Descriptor}
    (hLink : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy prepared (entries.map binaryName))
      prepared = .ok (linked, desc)) :
    Fir.Wasm.validateModule linked = .ok () ∧
    linked.memory.isSome = true ∧
    linked.runtimeOperations = #[] ∧
    linked.imports = #[] ∧
    linked.exports =
      (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName ∧
    (∀ e ∈ entries,
      binaryName e ∈ linked.exports ∧
      ∃ fn ∈ linked.functions, fn.name = binaryName e) := by
  unfold ResidentPanicReport.link at hLink
  simp only [Bind.bind, Except.bind, Except.mapError, pure, Except.pure] at hLink
  cases hInst : ResidentPanicReport.installFunctions { capacity := floorReportBytes } prepared with
  | error e => simp [hInst] at hLink
  | ok pInst =>
      obtain ⟨installed, desc'⟩ := pInst
      simp only [hInst] at hLink
      have hPolEq :
          { ResidentLinker.closedApplicationAvailablePolicy prepared (entries.map binaryName) with
            publicExports :=
              (ResidentLinker.closedApplicationAvailablePolicy prepared (entries.map binaryName)).publicExports.map
                (·.push ResidentPanicReport.resetName) } =
          closedReportPolicy prepared entries := rfl
      rw [hPolEq] at hLink
      cases hRL : ResidentLinker.linkModule (closedReportPolicy prepared entries) installed with
      | error e => simp [hRL] at hLink
      | ok mid =>
          simp only [hRL] at hLink
          cases hRR : ResidentPanicReport.reserveRange desc' (ResidentPanicReport.installBounds desc' mid) with
          | error e => simp [hRR] at hLink
          | ok fin =>
              simp only [hRR, Except.ok.injEq, Prod.mk.injEq] at hLink
              obtain ⟨rfl, rfl⟩ := hLink
              obtain ⟨_, _, hMidImp, hMidOps, hMidExp, _⟩ := linkModule_postconditions_of_ok hRL
              have hIB := installBounds_preserves_metadata desc' mid
              obtain ⟨hFinVal, hFinMem, hFinImp, hFinOps, hFinExp⟩ := reserveRange_postconditions hRR
              have hImpEmpty : fin.imports = #[] := by rw [hFinImp, hIB.1, hMidImp]
              have hOpsEmpty : fin.runtimeOperations = #[] := by rw [hFinOps, hIB.2.2.1, hMidOps]
              have hExpEq : fin.exports =
                  (entries.map binaryName ++ ResidentLinker.allocatorExports).push
                    ResidentPanicReport.resetName := by
                rw [hFinExp, hIB.2.1, hMidExp]
              refine ⟨hFinVal, hFinMem, hOpsEmpty, hImpEmpty, hExpEq, ?_⟩
              intro e he
              have hInExp : binaryName e ∈ fin.exports := by
                rw [hExpEq]
                exact Array.mem_push.mpr (Or.inl (Array.mem_append.mpr (Or.inl (Array.mem_map_of_mem he))))
              have ⟨hShape, _, _⟩ := ecValidateModuleParts hFinVal
              have hDef := ecExportsInFunctions hShape (binaryName e) hInExp
              obtain ⟨fn, hFn, hName⟩ := Array.mem_map.mp hDef
              exact ⟨hInExp, fn, hFn, hName⟩

/-- Composes `link_postconditions_of_ok` with
`EncodeCoverage.compileBinaryArtifact_of_linked_valid`: once
`lowerWithTailCalls` and `ResidentPanicReport.link` succeed,
`compileBinaryArtifact` NEVER fails in its closure checks or binary encoder —
it either produces a `BinaryArtifact` (within `maxBinaryBytes`, with every
`binaryName e` exported and defined) or returns `binaryTooLargeError`. -/
theorem compileBinaryArtifact_of_link_ok
    {program : ImpureProgram} {entries : Array Name}
    {source linked : Fir.Wasm.Module} {desc : ResidentPanicReport.Descriptor}
    (hTail : Fir.Compiler.Contract.lowerWithTailCalls program = .ok source)
    (hLink : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy
        (BinaryNames.prepare source) (entries.map binaryName))
      (BinaryNames.prepare source) = .ok (linked, desc)) :
    (∃ art : BinaryArtifact,
      compileBinaryArtifact program entries = .ok art ∧
      art.linked = linked ∧
      art.source = source ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries,
        binaryName e ∈ art.linked.exports ∧
        ∃ fn ∈ art.linked.functions, fn.name = binaryName e)) ∨
    compileBinaryArtifact program entries = .error binaryTooLargeError := by
  obtain ⟨hVal, hMem, hOps, hImp, _, hAllE⟩ := link_postconditions_of_ok hLink
  have hOpsEmpty : linked.runtimeOperations.isEmpty = true := by simp [hOps]
  have hImpsAll : linked.imports.all (·.operation?.isNone) = true := by simp [hImp]
  rcases EncodeCoverage.compileBinaryArtifact_of_linked_valid
      hTail hLink hVal hMem hOpsEmpty hImpsAll with ⟨art, hArt, hL, hS, hSz⟩ | hLarge
  · left
    exact ⟨art, hArt, hL, hS, hSz, hL ▸ hAllE⟩
  · right
    exact hLarge

/-! ## Part 1: Formal Counterexamples to `Covers (binaryBackend)` (4 Genuine Linker Gaps) -/

private theorem compileBinaryArtifact_error_of_link_error
    {program : ImpureProgram} {entries : Array Name} {source : Fir.Wasm.Module}
    {err : ResidentPanicReport.Error}
    (hTail : lowerWithTailCalls program = .ok source)
    (hLink : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy
        (BinaryNames.prepare source) (entries.map binaryName))
      (BinaryNames.prepare source) = .error err) :
    compileBinaryArtifact program entries = .error (reprStr err) := by
  unfold compileBinaryArtifact
  simp only [hTail, hLink, Except.mapError, Bind.bind, Except.bind]

private theorem route_empty_initializers {m : Fir.Wasm.Module} {entries : Array Name}
    (hInit : m.initializers = #[]) :
    CachedExport.route m entries = .ok m := by
  unfold CachedExport.route
  rw [← Array.foldlM_toList]
  have hOne : ∀ e, ceRouteOne m e = .ok m := by
    intro e
    unfold ceRouteOne
    simp only [hInit]
    have hFind : (#[] : Array Name).findIdx? (fun x => x == e) = none := by
      unfold Array.findIdx? Array.findIdx?.loop
      simp
    rw [hFind]
    rfl
  induction entries.toList with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldlM_cons, hOne x, Bind.bind, Except.bind]
      exact ih

private theorem utf8GetAux_ne_dot :
    ∀ (cs : List Char) (p i : String.Pos.Raw),
      (∀ c ∈ cs, c ≠ '.') → String.Pos.Raw.utf8GetAux cs p i ≠ '.'
  | [], _, _, _ => by simp [String.Pos.Raw.utf8GetAux]
  | c :: cs, p, i, h => by
      unfold String.Pos.Raw.utf8GetAux
      split
      · exact h c List.mem_cons_self
      · exact utf8GetAux_ne_dot cs _ i (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem extract_go2_eq_self :
    ∀ (cs : List Char) (p i : String.Pos.Raw),
      p.byteIdx + (cs.map Char.utf8Size).sum ≤ i.byteIdx →
      String.Pos.Raw.extract.go₂ cs p i = cs
  | [], _, _, _ => by unfold String.Pos.Raw.extract.go₂; rfl
  | c :: cs, p, i, h => by
      unfold String.Pos.Raw.extract.go₂
      have hc := Char.utf8Size_pos c
      simp only [List.map_cons, List.sum_cons] at h
      have hNe : p ≠ i := by
        intro hEq; subst hEq; omega
      rw [ite_eq_right hNe]
      congr 1
      apply extract_go2_eq_self
      simp only [String.Pos.Raw.byteIdx_add_char]
      omega

private theorem utf8ByteSize_ofList :
    ∀ (cs : List Char), (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum
  | [] => rfl
  | c :: cs => by
      have hApp : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
        rw [← String.toList_inj, String.toList_append, String.toList_singleton,
          String.toList_ofList, String.toList_ofList]
        rfl
      rw [hApp, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
        utf8ByteSize_ofList cs]
      simp

private theorem extract_zero_of_rawEndPos_le {s : String} {i : String.Pos.Raw}
    (hEnd : s.rawEndPos ≤ i) :
    String.Pos.Raw.extract s 0 i = s := by
  unfold String.Pos.Raw.extract
  dsimp only
  by_cases h0 : (0 : String.Pos.Raw).byteIdx ≥ i.byteIdx
  · rw [ite_eq_left h0]
    have hSz0 : s.utf8ByteSize = 0 := by
      simp only [String.Pos.Raw.le_iff, String.rawEndPos, String.Pos.Raw.byteIdx_zero] at hEnd h0
      omega
    exact (String.utf8ByteSize_eq_zero_iff.mp hSz0).symm
  · rw [ite_eq_right h0]
    cases hList : s.toList with
    | nil =>
        have : s = "" := by
          have := String.ofList_toList (s := s)
          rw [hList] at this; exact this.symm
        subst this; rfl
    | cons c cs =>
        unfold String.Pos.Raw.extract.go₁
        rw [ite_eq_left rfl]
        have hSum : ((c :: cs).map Char.utf8Size).sum = s.utf8ByteSize := by
          have hOf := utf8ByteSize_ofList s.toList
          rw [String.ofList_toList, hList] at hOf
          exact hOf.symm
        have hLe : (0 : String.Pos.Raw).byteIdx + ((c :: cs).map Char.utf8Size).sum ≤ i.byteIdx := by
          rw [hSum]
          simp only [String.Pos.Raw.le_iff, String.rawEndPos, String.Pos.Raw.byteIdx_zero] at hEnd ⊢
          omega
        rw [extract_go2_eq_self (c :: cs) 0 i hLe, ← hList, String.ofList_toList]

private theorem splitOnAux_no_dot {s : String} (hNoDot : ∀ c ∈ s.toList, c ≠ '.') :
    ∀ (i : String.Pos.Raw),
      String.splitOnAux s "." 0 i 0 [] = [s] := by
  intro i
  have go : ∀ (b i j : String.Pos.Raw) (r : List String),
      b = 0 → j = 0 → r = [] → String.splitOnAux s "." b i j r = [s] := by
    intro b i j r hb hj hr
    fun_induction String.splitOnAux s "." b i j r with
    | case1 b i j r hEnd r' =>
        subst hb; subst hr
        simp only [r', List.reverse_cons, List.reverse_nil, List.nil_append, List.cons.injEq,
          and_true]
        have hGe : s.rawEndPos ≤ i := by
          unfold String.Pos.Raw.atEnd at hEnd
          exact decide_eq_true_eq.mp hEnd
        exact extract_zero_of_rawEndPos_le hGe
    | case2 b i j r _ hEq _ _ _ _ =>
        subst hj
        exfalso
        have hDot : String.Pos.Raw.get "." 0 = '.' := rfl
        rw [hDot] at hEq
        exact utf8GetAux_ne_dot s.toList 0 i hNoDot (beq_iff_eq.mp hEq)
    | case3 b i j r _ hEq _ _ _ _ =>
        subst hj
        exfalso
        have hDot : String.Pos.Raw.get "." 0 = '.' := rfl
        rw [hDot] at hEq
        exact utf8GetAux_ne_dot s.toList 0 i hNoDot (beq_iff_eq.mp hEq)
    | case4 _ _ _ _ _ _ ih => exact ih hb rfl hr
  exact go 0 i 0 [] rfl rfl rfl

private theorem probe_toString :
    rlRewriteProbeName.toString = "_fir_resident_link_rewrite_probe" := by
  have hNoEsc : nameNeedsNoEscape "_fir_resident_link_rewrite_probe" (by decide +kernel) = true := by
    unfold nameNeedsNoEscape
    have h2 : (Lean.isIdFirst ("_fir_resident_link_rewrite_probe").front &&
        (("_fir_resident_link_rewrite_probe").toRawSubstring.drop 1).all Lean.isIdRest) = true := by
      simp only [Bool.and_eq_true]
      refine ⟨by decide +kernel, ?_⟩
      simp only [Substring.Raw.all]
      have hList : (("_fir_resident_link_rewrite_probe").toRawSubstring.drop 1).toSlice?.get!.copy.toList =
          "fir_resident_link_rewrite_probe".toList := by decide +kernel
      simp [hList]; decide
    rw [h2, Bool.or_true]
  have hEscPart : Name.escapePart "_fir_resident_link_rewrite_probe" false =
      some "_fir_resident_link_rewrite_probe" := by
    unfold Name.escapePart
    rw [dite_eq_left (by decide +kernel)]
    simp only [hNoEsc, Bool.not_false, Bool.true_and, ↓reduceIte]
  unfold rlRewriteProbeName Name.toString Name.toStringWithToken Name.toStringWithSep
  simp only [nameMaybeEscape]
  split
  · rw [hEscPart]; rfl
  · rfl

private theorem binaryName_ne_probe (n : Name) :
    binaryName n ≠ rlRewriteProbeName := by
  intro hEq
  have hNo := Fir.Wasm.Symbol.binaryName_not_underscore_fir n
  rw [hEq, probe_toString] at hNo
  exact absurd hNo (by decide +kernel)

private theorem availableCallSiteRewrites_empty_of_empty
    {steps : Array ResidentLinker.Step} {m : Fir.Wasm.Module}
    (hImp : m.imports = #[]) (hOps : m.runtimeOperations = #[]) :
    rlAvailableCallSiteRewrites steps m = #[] := by
  unfold rlAvailableCallSiteRewrites
  simp only [hImp, hOps]
  have hFilt : ∀ (xs : Array ResidentCallSite.Rewrite),
      xs.filter (fun rewrite =>
        match rewrite.target with
        | .declaration declaration => ((#[] : Array Fir.Wasm.Import).filterMap (·.declaration?)).contains declaration
        | .runtime operation => (#[] : Array RuntimeOp).contains operation) = #[] := by
    intro xs
    apply Array.ext'
    simp only [Array.toList_filter, List.filter_eq_nil_iff]
    intro r _
    cases r.target with
    | declaration d => simp
    | runtime op => simp
  exact hFilt _

private theorem firstDuplicateIndexed?_none_of_nodup_gen {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α)
    (unique : values.toList.Nodup) : valFirstDup? values = none := by
  let initial : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  have hAbsent := valDupPassAbsent values.toList initial initial unique
    (fun _ _ => by simp [initial]) (fun _ => by simp [initial])
  rw [valDupScan, Array.find?_eq_none]
  intro q hq
  rw [← Array.foldl_toList]
  have hq' := hAbsent q
  simp [initial] at hq' ⊢
  exact hq'

private theorem checkInstructions_mono
    {ctx1 ctx2 : CheckContext} {stack : Option OperandStack} {code : List Instruction}
    {flow : Flow}
    (hFn : ctx1.function = ctx2.function)
    (hLocs : ctx1.locals = ctx2.locals ∧ ctx1.localIndex? = ctx2.localIndex?)
    (hLabels : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlobs : ∀ (i : Nat) (k : AbiKind),
      ctx1.globalKinds[i]? = some k → ctx2.globalKinds[i]? = some k)
    (hCalls : ∀ t s, ctx1.callSignature? t = some s → ctx2.callSignature? t = some s)
    (hOk : checkInstructions ctx1 stack code = .ok flow) :
    checkInstructions ctx2 stack code = .ok flow := by
  cases code with
  | nil => exact hOk
  | cons op rest =>
      rw [checkInstructions_cons] at hOk ⊢
      cases hFirst : checkInstruction ctx1 stack op with
      | error e => simp [hFirst, Bind.bind, Except.bind] at hOk
      | ok f =>
          simp only [hFirst, Bind.bind, Except.bind] at hOk
          cases hTail : checkInstructions ctx1 f.fallthrough rest with
          | error e => simp [hTail] at hOk
          | ok g =>
              simp only [hTail, pure, Except.pure, Except.ok.injEq] at hOk
              have hOne : checkInstruction ctx2 stack op = .ok f := by
                have hLocalEq : ∀ x, ctx1.localKind? x = ctx2.localKind? x := by
                  intro x; unfold CheckContext.localKind?; rw [hLocs.1, hLocs.2]
                have hLabelEq : ∀ l, ctx1.findLabel? l = ctx2.findLabel? l := by
                  intro l; unfold CheckContext.findLabel?; rw [hLabels]
                have hLoadMono : ∀ k, valCheckLoadPhysical ctx1 stack k = .ok f →
                    valCheckLoadPhysical ctx2 stack k = .ok f := by
                  intro k hL
                  unfold valCheckLoadPhysical at hL ⊢
                  cases hM1 : ctx1.module.memory.isSome with
                  | false =>
                      simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hL
                  | true =>
                      rw [hM1, hFn] at hL
                      rw [hMem hM1]
                      exact hL
                have hStoreMono : ∀ k, valCheckStorePhysical ctx1 stack k = .ok f →
                    valCheckStorePhysical ctx2 stack k = .ok f := by
                  intro k hS
                  unfold valCheckStorePhysical at hS ⊢
                  cases hM1 : ctx1.module.memory.isSome with
                  | false =>
                      simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hS
                  | true =>
                      rw [hM1, hFn] at hS
                      rw [hMem hM1]
                      exact hS
                have hUnaryMono : ∀ vt k, valCheckUnaryPhysical ctx1 stack vt k = .ok f →
                    valCheckUnaryPhysical ctx2 stack vt k = .ok f := by
                  intro vt k hU
                  unfold valCheckUnaryPhysical at hU ⊢
                  rw [hFn] at hU; exact hU
                have hBinaryMono : ∀ vt k, valCheckBinaryPhysical ctx1 stack vt k = .ok f →
                    valCheckBinaryPhysical ctx2 stack vt k = .ok f := by
                  intro vt k hB
                  unfold valCheckBinaryPhysical at hB ⊢
                  rw [hFn] at hB; exact hB
                cases op with
                | localGet x =>
                    simp only [checkInstruction, hLocalEq x, hFn] at hFirst ⊢; exact hFirst
                | localGetObject x =>
                    simp only [checkInstruction, hLocalEq x, hFn] at hFirst ⊢; exact hFirst
                | localSet x =>
                    simp only [checkInstruction, hLocalEq x, hFn] at hFirst ⊢; exact hFirst
                | globalGet i k =>
                    simp only [checkInstruction] at hFirst ⊢
                    cases hG : ctx1.globalKinds[i]? with
                    | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at hFirst
                    | some ek =>
                        rw [hG, hFn] at hFirst
                        rw [hGlobs i ek hG]
                        exact hFirst
                | globalSet i k =>
                    simp only [checkInstruction] at hFirst ⊢
                    cases hG : ctx1.globalKinds[i]? with
                    | none => simp [hG, throw, throwThe, MonadExceptOf.throw] at hFirst
                    | some ek =>
                        rw [hG, hFn] at hFirst
                        rw [hGlobs i ek hG]
                        exact hFirst
                | call t =>
                    simp only [checkInstruction] at hFirst ⊢
                    cases hC : ctx1.callSignature? t with
                    | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hFirst
                    | some sig =>
                        rw [hC, hFn] at hFirst
                        rw [hCalls t sig hC]
                        exact hFirst
                | i32Load k _ | i32Load8U k _ | i32Load8S k _ | i32Load16U k _ | i32Load16S k _
                | i64Load k _ | i64Load8S k _ | i64Load8U k _ | i64Load16S k _ | i64Load16U k _
                | i64Load32S k _ | i64Load32U k _ =>
                    simp only [checkInstruction] at hFirst ⊢
                    split at hFirst
                    · next hvt => rw [ite_eq_left hvt]; exact hLoadMono k hFirst
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                | f32Load _ =>
                    simp only [checkInstruction] at hFirst ⊢
                    exact hLoadMono .float32 hFirst
                | f64Load _ =>
                    simp only [checkInstruction] at hFirst ⊢
                    exact hLoadMono .float hFirst
                | i32Store k _ | i32Store8 k _ | i32Store16 k _
                | i64Store k _ | i64Store8 k _ | i64Store16 k _ | i64Store32 k _ =>
                    simp only [checkInstruction] at hFirst ⊢
                    split at hFirst
                    · next hvt => rw [ite_eq_left hvt]; exact hStoreMono k hFirst
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                | f32Store _ =>
                    simp only [checkInstruction] at hFirst ⊢
                    exact hStoreMono .float32 hFirst
                | f64Store _ =>
                    simp only [checkInstruction] at hFirst ⊢
                    exact hStoreMono .float hFirst
                | memorySize =>
                    simp only [checkInstruction] at hFirst ⊢
                    cases hM1 : ctx1.module.memory.isSome with
                    | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                    | true =>
                        rw [hM1] at hFirst
                        rw [hMem hM1]
                        exact hFirst
                | memoryGrow =>
                    simp only [checkInstruction] at hFirst ⊢
                    cases hM1 : ctx1.module.memory.isSome with
                    | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                    | true =>
                        rw [hM1, hFn] at hFirst
                        rw [hMem hM1]
                        exact hFirst
                | block label body =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } stack body with
                    | error e => simp [hB] at hFirst
                    | ok bf =>
                        have hB2 := checkInstructions_mono
                          (ctx1 := { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels })
                          (ctx2 := { ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels })
                          hFn hLocs (by simp [hLabels]) hMem hGlobs hCalls hB
                        rw [hB] at hFirst
                        rw [hFn] at hFirst
                        rw [hB2]
                        exact hFirst
                | loop label body =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } stack body with
                    | error e => simp [hB] at hFirst
                    | ok bf =>
                        have hB2 := checkInstructions_mono
                          (ctx1 := { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels })
                          (ctx2 := { ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels })
                          hFn hLocs (by simp [hLabels]) hMem hGlobs hCalls hB
                        rw [hB] at hFirst
                        rw [hFn] at hFirst
                        rw [hB2]
                        exact hFirst
                | ifElse thenBody elseBody =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst ⊢
                    cases hIn : stack.mapM (fun s => popKinds ctx1.function.name s [.uint32]) with
                    | error e => simp [hIn] at hFirst
                    | ok bIn =>
                        simp only [hIn] at hFirst
                        cases hT : checkInstructions ctx1 bIn thenBody with
                        | error e => simp [hT] at hFirst
                        | ok tf =>
                            simp only [hT] at hFirst
                            cases hE : checkInstructions ctx1 bIn elseBody with
                            | error e => simp [hE] at hFirst
                            | ok ef =>
                                have hT2 := checkInstructions_mono hFn hLocs hLabels hMem hGlobs hCalls hT
                                have hE2 := checkInstructions_mono hFn hLocs hLabels hMem hGlobs hCalls hE
                                simp only [hE] at hFirst
                                rw [← hFn, hIn]
                                simp only [hT2, hE2]
                                exact hFirst
                | br label =>
                    simp only [checkInstruction, hLabelEq label, hFn] at hFirst ⊢; exact hFirst
                | ret =>
                    simp only [checkInstruction, hFn] at hFirst ⊢; exact hFirst
                | unreachable => exact hFirst
                | _ =>
                    simp only [checkInstruction, valCheckUnaryPhysical, valCheckBinaryPhysical,
                      hFn] at hFirst ⊢
                    exact hFirst
              have hRest2 := checkInstructions_mono hFn hLocs hLabels hMem hGlobs hCalls hTail
              simp only [hOne, hRest2, Bind.bind, Except.bind, pure, Except.pure]
              exact congrArg Except.ok hOk
termination_by sizeOf code
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem validateFunction_mono
    {m1 m2 : Fir.Wasm.Module} {fn : Function}
    (hMem : m1.memory.isSome = true → m2.memory.isSome = true)
    (hGlobs : ∀ (i : Nat) (k : AbiKind),
      (validationContext m1.checkIndex m1 fn).globalKinds[i]? = some k →
      (validationContext m2.checkIndex m2 fn).globalKinds[i]? = some k)
    (hCalls : ∀ t s, (validationContext m1.checkIndex m1 fn).callSignature? t = some s →
      (validationContext m2.checkIndex m2 fn).callSignature? t = some s)
    (hOk : Fir.Wasm.validateFunction m1 fn = .ok ()) :
    Fir.Wasm.validateFunction m2 fn = .ok () := by
  obtain ⟨hLocNd, hLabNd, flow, hChk, hBr, hFall⟩ := validateFunction_facts hOk
  refine validateFunction_ok_of_nodup m2 fn hLocNd hLabNd flow ?_ (by simp [hBr]) hFall
  exact checkInstructions_mono
    (ctx1 := validationContext m1.checkIndex m1 fn)
    (ctx2 := validationContext m2.checkIndex m2 fn)
    rfl ⟨rfl, rfl⟩ rfl hMem hGlobs hCalls hChk

private theorem validateFunction_resetFunction
    {m : Fir.Wasm.Module} (hMem : m.memory.isSome = true) :
    Fir.Wasm.validateFunction m (ResidentPanicReport.resetFunction floorReportDescriptor) = .ok () := by
  refine validateFunction_ok_of_nodup m (ResidentPanicReport.resetFunction floorReportDescriptor)
    (by simp [ResidentPanicReport.resetFunction])
    (by simp [ResidentPanicReport.resetFunction, collectLabels, collectLabelsInstruction])
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  simp only [ResidentPanicReport.resetFunction, validationContext, checkInstructions_cons,
    checkInstructions_nil, checkInstruction, valCheckStorePhysical, hMem,
    Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
  rfl

private theorem checkInstructions_append (ctx : CheckContext) :
    ∀ (xs ys : List Instruction) (stack : Option OperandStack),
      checkInstructions ctx stack (xs ++ ys) =
        (checkInstructions ctx stack xs >>= fun first =>
          checkInstructions ctx first.fallthrough ys >>= fun tail =>
            pure { fallthrough := tail.fallthrough, branches := first.branches ++ tail.branches })
  | [], ys, stack => by
      simp only [List.nil_append, checkInstructions_nil, Bind.bind, Except.bind, pure, Except.pure]
      cases h : checkInstructions ctx stack ys with
      | error e => rfl
      | ok g => rfl
  | x :: xs, ys, stack => by
      simp only [List.cons_append, checkInstructions_cons, Bind.bind, Except.bind, pure, Except.pure]
      cases h1 : checkInstruction ctx stack x with
      | error e => rfl
      | ok f1 =>
          dsimp only
          rw [checkInstructions_append ctx xs ys f1.fallthrough]
          cases h2 : checkInstructions ctx f1.fallthrough xs with
          | error e => rfl
          | ok f2 =>
              simp only [Bind.bind, Except.bind, pure, Except.pure]
              cases h3 : checkInstructions ctx f2.fallthrough ys with
              | error e => rfl
              | ok f3 => simp [List.append_assoc]

private theorem validateFunction_appendFunction
    {m : Fir.Wasm.Module} (hMem : m.memory.isSome = true) :
    Fir.Wasm.validateFunction m (ResidentPanicReport.appendFunction floorReportDescriptor) = .ok () := by
  let fn := ResidentPanicReport.appendFunction floorReportDescriptor
  have hLocNd : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup := by
    simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals, rprMessageParam,
      rprUsedLocal, rprRemainingLocal, rprRecordLocal, rprLengthLocal, rprIndexLocal]
  have hNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by
    simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals, rprMessageParam,
      rprUsedLocal, rprRemainingLocal, rprRecordLocal, rprLengthLocal, rprIndexLocal]
  have hLabNd : (collectLabels fn.body).Nodup := by
    simp [fn, ResidentPanicReport.appendFunction, rprRequireField, rprAppendRecord,
      rprAppendOverflowWhen, rprAppendHeader, collectLabels, collectLabelsInstruction]
  let ctx0 : CheckContext := validationContext m.checkIndex m fn
  have hLk : ∀ (ls : List LabelTarget) (p : FVarId × AbiKind),
      p ∈ (fn.params ++ fn.locals).toList →
      ({ ctx0 with labels := ls }).localKind? p.1 = some p.2 :=
    fun ls p hp => validationContext_localKind_of_nodup m.checkIndex m fn ls hNameNd p hp
  have hMsg : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprMessageParam = some .object :=
    fun ls => hLk ls (rprMessageParam, .object) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hUsed : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprUsedLocal = some .uint32 :=
    fun ls => hLk ls (rprUsedLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hRem : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprRemainingLocal = some .uint32 :=
    fun ls => hLk ls (rprRemainingLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hRec : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprRecordLocal = some .uint32 :=
    fun ls => hLk ls (rprRecordLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hLen : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprLengthLocal = some .uint32 :=
    fun ls => hLk ls (rprLengthLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hIdx : ∀ ls, ({ ctx0 with labels := ls }).localKind? rprIndexLocal = some .uint32 :=
    fun ls => hLk ls (rprIndexLocal, .uint32) (by simp [fn, ResidentPanicReport.appendFunction, rprAppendLocals])
  have hCtxMem : ∀ ls, ({ ctx0 with labels := ls }).module.memory.isSome = true := fun _ => hMem
  have hCtxFn : ∀ ls, ({ ctx0 with labels := ls }).function = fn := fun _ => rfl
  let ctx : CheckContext := { ctx0 with labels := [] }
  have hStepReq : ∀ off exp,
      checkInstructions ctx (some []) (rprRequireField off exp) = .ok { fallthrough := some [], branches := [] } := by
    intro off exp
    simp only [rprRequireField, ctx, checkInstructions_cons, checkInstructions_nil,
      checkInstruction, valCheckLoadPhysical, valCheckBinaryPhysical, valRepKind,
      mergeFallthrough, hCtxMem, hMsg, Bind.bind, Except.bind, pure, Except.pure,
      Option.mapM, Option.map]
    rfl
  have hStepLen : checkInstructions ctx (some [])
      [.localGet rprMessageParam, .i32Load .uint32 (rprU32 Concrete.headerAux1Offset),
       .localSet rprLengthLocal] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckLoadPhysical, hCtxMem, hMsg, hLen, Bind.bind, Except.bind, pure,
      Except.pure, Option.mapM, Option.map]
    rfl
  have hStepRecHead : checkInstructions ctx (some []) [
      rprAppendHeader floorReportDescriptor,
      .i32Load .uint32 (rprU32 ResidentPanicReport.overflowOffset),
      .ifElse [.ret] [],
      rprAppendHeader floorReportDescriptor,
      .i32Load .uint32 (rprU32 ResidentPanicReport.usedOffset),
      .localSet rprUsedLocal,
      .i32Const .uint32 (rprU32 floorReportDescriptor.capacity),
      .localGet rprUsedLocal,
      .i32Sub,
      .localSet rprRemainingLocal] = .ok { fallthrough := some [], branches := [] } := by
    simp only [rprAppendHeader, ctx, checkInstructions_cons, checkInstructions_nil,
      checkInstruction, valCheckLoadPhysical, valCheckBinaryPhysical, valRepKind,
      mergeFallthrough, hCtxMem, hUsed, hRem, Bind.bind, Except.bind, pure,
      Except.pure, Option.mapM, Option.map]
    rfl
  have hStepOv1 : checkInstructions ctx (some []) (rprAppendOverflowWhen floorReportDescriptor [
      .localGet rprRemainingLocal,
      .i32Const .uint32 (rprU32 ResidentPanicReport.recordHeaderBytes),
      .i32LtU]) = .ok { fallthrough := some [], branches := [] } := by
    simp only [rprAppendOverflowWhen, rprAppendHeader, List.cons_append, List.nil_append,
      ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckStorePhysical, valCheckBinaryPhysical, valRepKind, mergeFallthrough,
      hCtxMem, hRem, Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hStepOv2 : checkInstructions ctx (some []) (rprAppendOverflowWhen floorReportDescriptor [
      .localGet rprRemainingLocal,
      .i32Const .uint32 (rprU32 ResidentPanicReport.recordHeaderBytes),
      .i32Sub,
      .localGet rprLengthLocal,
      .i32LtU]) = .ok { fallthrough := some [], branches := [] } := by
    simp only [rprAppendOverflowWhen, rprAppendHeader, List.cons_append, List.nil_append,
      ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckStorePhysical, valCheckBinaryPhysical, valRepKind, mergeFallthrough,
      hCtxMem, hRem, hLen, Bind.bind, Except.bind, pure, Except.pure,
      Option.mapM, Option.map]
    rfl
  have hStepSetRec : checkInstructions ctx (some []) [
      .localGet rprUsedLocal,
      .i32Const .uint32 (rprU32 (floorReportDescriptor.start + ResidentPanicReport.reportHeaderBytes)),
      .i32Add,
      .localSet rprRecordLocal] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, hUsed, hRec, Bind.bind, Except.bind, pure,
      Except.pure, Option.mapM, Option.map]
    rfl
  have hStepCopy : checkInstructions ctx (some []) [
      .i32Const .uint32 0,
      .localSet rprIndexLocal,
      .loop rprCopyLoop [
        .localGet rprIndexLocal,
        .localGet rprLengthLocal,
        .i32LtU,
        .ifElse [
          .localGet rprRecordLocal,
          .localGet rprIndexLocal,
          .i32Add,
          .localGet rprMessageParam,
          .localGet rprIndexLocal,
          .i32Add,
          .i32Load8U .uint32 (rprU32 Concrete.headerBytes),
          .i32Store8 .uint32 (rprU32 ResidentPanicReport.recordHeaderBytes),
          .localGet rprIndexLocal,
          .i32Const .uint32 1,
          .i32Add,
          .localSet rprIndexLocal,
          .br rprCopyLoop] []]] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckLoadPhysical, valCheckStorePhysical, valCheckBinaryPhysical, valRepKind,
      mergeFallthrough, CheckContext.findLabel?, hCtxMem, hMsg, hRec, hLen, hIdx,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hStepTail : checkInstructions ctx (some []) [
      .localGet rprRecordLocal,
      .localGet rprLengthLocal,
      .i32Store .uint32 0,
      rprAppendHeader floorReportDescriptor,
      .localGet rprUsedLocal,
      .i32Const .uint32 (rprU32 ResidentPanicReport.recordHeaderBytes),
      .i32Add,
      .localGet rprLengthLocal,
      .i32Add,
      .i32Store .uint32 (rprU32 ResidentPanicReport.usedOffset),
      .ret] = .ok { fallthrough := none, branches := [] } := by
    simp only [rprAppendHeader, ctx, checkInstructions_cons, checkInstructions_nil,
      checkInstruction, valCheckStorePhysical, valCheckBinaryPhysical, valRepKind,
      hCtxMem, hUsed, hRec, hLen, Bind.bind, Except.bind, pure, Except.pure,
      Option.mapM, Option.map]
    rfl
  refine validateFunction_ok_of_nodup m fn hLocNd hLabNd { fallthrough := none, branches := [] }
    ?_ rfl (fun _ h => by cases h)
  change checkInstructions ctx (some []) fn.body = _
  simp only [fn, ResidentPanicReport.appendFunction, rprAppendRecord, checkInstructions_append,
    hStepReq, hStepLen, hStepRecHead, hStepOv1, hStepOv2, hStepSetRec, hStepCopy, hStepTail,
    Bind.bind, Except.bind, pure, Except.pure, List.append_nil]

private theorem refineFunctionLocals_empty (fn : Function) :
    ResidentCallSite.refineFunctionLocals #[] fn = fn := by
  have hOnce : ∀ s, rcsStateFn (rcsRefineOnce #[] s) = rcsStateFn s := by
    intro s
    unfold rcsRefineOnce
    dsimp only
    cases hf : rcsStateFn s with
    | mk nm ps rs ls bd =>
        congr 1
        apply Array.ext'
        simp only [Array.toList_map]
        exact List.map_id _
  have hLoop : ∀ n s, rcsStateFn (ResidentCallSite.refineFunctionLocals.loop #[] n s) = rcsStateFn s := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ k ih =>
        intro s
        unfold ResidentCallSite.refineFunctionLocals.loop
        dsimp only
        split
        · exact hOnce s
        · rw [ih]; exact hOnce s
  unfold ResidentCallSite.refineFunctionLocals
  exact hLoop _ _

@[simp] private def NoCheckedDecInstr : Instruction → Prop
  | .call (.runtime (.dec _ true _)) => False
  | .block _ body | .loop _ body => ∀ i ∈ body, NoCheckedDecInstr i
  | .ifElse t e => (∀ i ∈ t, NoCheckedDecInstr i) ∧ (∀ i ∈ e, NoCheckedDecInstr i)
  | _ => True

private theorem specializeCheckedDecrementInstructions_no_dec (locals : LocalKinds) :
    ∀ (instrs : List Instruction),
      (∀ i ∈ instrs, NoCheckedDecInstr i) →
      rrSpecDecInstrs locals instrs = instrs
  | [], _ => by unfold rrSpecDecInstrs; rfl
  | .localGet value :: .call (.runtime (.dec amount true objF)) :: rest, hNo =>
      False.elim (by simpa [NoCheckedDecInstr] using hNo _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | instr :: rest, hNo => by
      have hNot1 : ¬ (∃ value amount objF tail,
          instr = .localGet value ∧ rest = .call (.runtime (.dec amount true objF)) :: tail) := by
        rintro ⟨_, _, _, _, _, hEq⟩
        have hBad := hNo _ (List.mem_cons_of_mem _ (hEq ▸ List.mem_cons_self))
        simp [NoCheckedDecInstr] at hBad
      have hHead := hNo instr List.mem_cons_self
      have hRest := specializeCheckedDecrementInstructions_no_dec locals rest
        (fun i hi => hNo i (List.mem_cons_of_mem _ hi))
      have hStep : rrSpecDecInstrs locals (instr :: rest) =
          (match instr with
          | .block label body => .block label (rrSpecDecInstrs locals body)
          | .loop label body => .loop label (rrSpecDecInstrs locals body)
          | .ifElse thenBody elseBody =>
              .ifElse (rrSpecDecInstrs locals thenBody) (rrSpecDecInstrs locals elseBody)
          | other => other) :: rrSpecDecInstrs locals rest := by
        cases instr with
        | localGet v =>
            cases rest with
            | nil => conv => lhs; unfold rrSpecDecInstrs
            | cons i2 r2 =>
                cases i2 with
                | call t =>
                    cases t with
                    | declaration _ => conv => lhs; unfold rrSpecDecInstrs
                    | runtime op =>
                        cases op with
                        | dec a ck o =>
                            cases ck with
                            | false => conv => lhs; unfold rrSpecDecInstrs
                            | true => exact absurd ⟨v, a, o, r2, rfl, rfl⟩ hNot1
                        | _ => conv => lhs; unfold rrSpecDecInstrs
                | _ => conv => lhs; unfold rrSpecDecInstrs
        | _ => conv => lhs; unfold rrSpecDecInstrs
      rw [hStep, hRest]
      congr 1
      cases instr with
      | block label body =>
          dsimp only
          rw [specializeCheckedDecrementInstructions_no_dec locals body (by simpa using hHead)]
      | loop label body =>
          dsimp only
          rw [specializeCheckedDecrementInstructions_no_dec locals body (by simpa using hHead)]
      | ifElse t e =>
          simp only [NoCheckedDecInstr] at hHead
          dsimp only
          rw [specializeCheckedDecrementInstructions_no_dec locals t hHead.1,
            specializeCheckedDecrementInstructions_no_dec locals e hHead.2]
      | _ => rfl
termination_by instrs => sizeOf instrs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

@[simp] private def NoDirectSelfCall (fnName : Name) : Instruction → Prop
  | .call (.declaration callee) => callee ≠ fnName
  | .block _ body | .loop _ body => ∀ i ∈ body, NoDirectSelfCall fnName i
  | .ifElse t e => (∀ i ∈ t, NoDirectSelfCall fnName i) ∧ (∀ i ∈ e, NoDirectSelfCall fnName i)
  | _ => True

private theorem containsDirectSelfTailCall_false_of_no_self (fn : Function) :
    ∀ (instrs : List Instruction),
      (∀ i ∈ instrs, NoDirectSelfCall fn.name i) →
      tcContainsSelf fn instrs = false
  | [], _ => rfl
  | [.call (.declaration callee), .ret], h => by
      have hNe : callee ≠ fn.name := by simpa using h _ List.mem_cons_self
      simp [tcContainsSelf, hNe]
  | [.call (.declaration callee), .localSet result, .localGet returned, .ret], h => by
      have hNe : callee ≠ fn.name := by simpa using h _ List.mem_cons_self
      simp [tcContainsSelf, hNe]
  | instr :: rest, h => by
      have hHead := h instr List.mem_cons_self
      have hRest := containsDirectSelfTailCall_false_of_no_self fn rest
        (fun i hi => h i (List.mem_cons_of_mem _ hi))
      have hInstr : tcInstrContainsSelf fn instr = false := by
        cases instr with
        | block _ body => exact containsDirectSelfTailCall_false_of_no_self fn body (by simpa using hHead)
        | loop _ body => exact containsDirectSelfTailCall_false_of_no_self fn body (by simpa using hHead)
        | ifElse t e =>
            simp only [NoDirectSelfCall] at hHead
            simp only [tcInstrContainsSelf,
              containsDirectSelfTailCall_false_of_no_self fn t hHead.1,
              containsDirectSelfTailCall_false_of_no_self fn e hHead.2]
            rfl
        | _ => rfl
      cases instr with
      | call t =>
          cases t with
          | declaration callee =>
              have hNe : callee ≠ fn.name := by simpa using hHead
              cases rest with
              | nil =>
                  conv => lhs; unfold tcContainsSelf
                  rw [hInstr, hRest]; rfl
              | cons i2 r2 =>
                  cases i2 with
                  | ret =>
                      cases r2 with
                      | nil =>
                          conv => lhs; unfold tcContainsSelf
                          simp [hNe]
                      | cons _ _ =>
                          conv => lhs; unfold tcContainsSelf
                          rw [hInstr, hRest]; rfl
                  | localSet _ =>
                      cases r2 with
                      | nil =>
                          conv => lhs; unfold tcContainsSelf
                          rw [hInstr, hRest]; rfl
                      | cons i3 r3 =>
                          cases i3 with
                          | localGet _ =>
                              cases r3 with
                              | nil =>
                                  conv => lhs; unfold tcContainsSelf
                                  rw [hInstr, hRest]; rfl
                              | cons i4 r4 =>
                                  cases i4 with
                                  | ret =>
                                      cases r4 with
                                      | nil =>
                                          conv => lhs; unfold tcContainsSelf
                                          simp [hNe]
                                      | cons _ _ =>
                                          conv => lhs; unfold tcContainsSelf
                                          rw [hInstr, hRest]; rfl
                                  | _ =>
                                      conv => lhs; unfold tcContainsSelf
                                      rw [hInstr, hRest]; rfl
                          | _ =>
                              conv => lhs; unfold tcContainsSelf
                              rw [hInstr, hRest]; rfl
                  | _ =>
                      conv => lhs; unfold tcContainsSelf
                      rw [hInstr, hRest]; rfl
          | runtime _ =>
              conv => lhs; unfold tcContainsSelf
              rw [hInstr, hRest]; rfl
      | _ =>
          conv => lhs; unfold tcContainsSelf
          rw [hInstr, hRest]; rfl
termination_by instrs => sizeOf instrs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

@[simp] private def NoRuntimeOpInstr : Instruction → Prop
  | .call (.runtime _) => False
  | .block _ body | .loop _ body => ∀ i ∈ body, NoRuntimeOpInstr i
  | .ifElse t e => (∀ i ∈ t, NoRuntimeOpInstr i) ∧ (∀ i ∈ e, NoRuntimeOpInstr i)
  | _ => True

private theorem collectRuntimeOpsFromInstrs_no_ops :
    ∀ (instrs : List Instruction) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ i ∈ instrs, NoRuntimeOpInstr i) →
      instrs.foldl collectRuntimeOpsFrom.collectInstruction acc = acc
  | [], acc, _ => rfl
  | instr :: rest, acc, h => by
      have hHead := h instr List.mem_cons_self
      have hOne : collectRuntimeOpsFrom.collectInstruction acc instr = acc := by
        cases instr with
        | call t =>
            cases t with
            | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
            | runtime _ => simp at hHead
        | block _ body =>
            unfold collectRuntimeOpsFrom.collectInstruction
            exact collectRuntimeOpsFromInstrs_no_ops body acc (by simpa using hHead)
        | loop _ body =>
            unfold collectRuntimeOpsFrom.collectInstruction
            exact collectRuntimeOpsFromInstrs_no_ops body acc (by simpa using hHead)
        | ifElse t e =>
            simp only [NoRuntimeOpInstr] at hHead
            unfold collectRuntimeOpsFrom.collectInstruction
            rw [collectRuntimeOpsFromInstrs_no_ops t acc hHead.1,
              collectRuntimeOpsFromInstrs_no_ops e acc hHead.2]
        | _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
      simp only [List.foldl_cons, hOne]
      exact collectRuntimeOpsFromInstrs_no_ops rest acc (fun i hi => h i (List.mem_cons_of_mem _ hi))
termination_by instrs => sizeOf instrs
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

private theorem collectRuntimeOpsFrom_no_ops (ops : Array RuntimeOp) (fns : Array Function)
    (h : ∀ f ∈ fns, ∀ i ∈ f.body, NoRuntimeOpInstr i) :
    collectRuntimeOpsFrom ops fns = ops := by
  unfold collectRuntimeOpsFrom
  dsimp only
  rw [← Array.foldl_toList]
  have go : ∀ (fs : List Function) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, ∀ i ∈ f.body, NoRuntimeOpInstr i) →
      fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) acc = acc := by
    intro fs acc hfs
    induction fs generalizing acc with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.foldl_cons,
          collectRuntimeOpsFromInstrs_no_ops f.body acc (hfs f List.mem_cons_self)]
        exact ih acc (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
  rw [go fns.toList _ (fun f hf => h f (Array.mem_toList_iff.mp hf))]

private theorem collectRuntimeOps_eq_empty_of_no_ops (fns : Array Function)
    (h : ∀ f ∈ fns, ∀ i ∈ f.body, NoRuntimeOpInstr i) :
    collectRuntimeOps fns = #[] :=
  collectRuntimeOpsFrom_no_ops #[] fns h

private theorem list_map_eq_self_of_forall {α : Type} (l : List α) (f : α → α)
    (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private def instrNoCheckedDec : Instruction → Bool
  | .call (.runtime (.dec _ true _)) => false
  | .block _ body | .loop _ body => body.all instrNoCheckedDec
  | .ifElse t e => t.all instrNoCheckedDec && e.all instrNoCheckedDec
  | _ => true
termination_by i => sizeOf i

private theorem noCheckedDecInstr_of_bool :
    ∀ (i : Instruction), instrNoCheckedDec i = true → NoCheckedDecInstr i := by
  intro i h
  cases hi : i with
  | call t =>
      cases t with
      | declaration _ => simp [NoCheckedDecInstr]
      | runtime op =>
          cases op with
          | dec _ ck _ =>
              cases ck with
              | true => subst hi; simp [instrNoCheckedDec] at h
              | false => simp [NoCheckedDecInstr]
          | _ => simp [NoCheckedDecInstr]
  | block _ body =>
      simp only [NoCheckedDecInstr]
      intro x hx
      have hAll : body.all instrNoCheckedDec = true := by subst hi; simpa [instrNoCheckedDec] using h
      exact noCheckedDecInstr_of_bool x (List.all_eq_true.mp hAll x hx)
  | loop _ body =>
      simp only [NoCheckedDecInstr]
      intro x hx
      have hAll : body.all instrNoCheckedDec = true := by subst hi; simpa [instrNoCheckedDec] using h
      exact noCheckedDecInstr_of_bool x (List.all_eq_true.mp hAll x hx)
  | ifElse t e =>
      simp only [NoCheckedDecInstr]
      have hAnd : t.all instrNoCheckedDec = true ∧ e.all instrNoCheckedDec = true := by
        subst hi; simpa [instrNoCheckedDec, Bool.and_eq_true] using h
      exact ⟨fun x hx => noCheckedDecInstr_of_bool x (List.all_eq_true.mp hAnd.1 x hx),
             fun x hx => noCheckedDecInstr_of_bool x (List.all_eq_true.mp hAnd.2 x hx)⟩
  | _ => simp [NoCheckedDecInstr]
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    have hSz := List.sizeOf_lt_of_mem hx
    simp_wf
    omega

private def instrNoDirectSelfCall (fnName : Name) : Instruction → Bool
  | .call (.declaration callee) => callee != fnName
  | .block _ body | .loop _ body => body.all (instrNoDirectSelfCall fnName)
  | .ifElse t e => t.all (instrNoDirectSelfCall fnName) && e.all (instrNoDirectSelfCall fnName)
  | _ => true
termination_by i => sizeOf i

private theorem noDirectSelfCall_of_bool (fnName : Name) :
    ∀ (i : Instruction), instrNoDirectSelfCall fnName i = true → NoDirectSelfCall fnName i := by
  intro i h
  cases hi : i with
  | call t =>
      cases t with
      | declaration callee =>
          simp only [NoDirectSelfCall]
          subst hi; simpa [instrNoDirectSelfCall, bne_iff_ne] using h
      | runtime _ => simp [NoDirectSelfCall]
  | block _ body =>
      simp only [NoDirectSelfCall]
      intro x hx
      have hAll : body.all (instrNoDirectSelfCall fnName) = true := by
        subst hi; simpa [instrNoDirectSelfCall] using h
      exact noDirectSelfCall_of_bool fnName x (List.all_eq_true.mp hAll x hx)
  | loop _ body =>
      simp only [NoDirectSelfCall]
      intro x hx
      have hAll : body.all (instrNoDirectSelfCall fnName) = true := by
        subst hi; simpa [instrNoDirectSelfCall] using h
      exact noDirectSelfCall_of_bool fnName x (List.all_eq_true.mp hAll x hx)
  | ifElse t e =>
      simp only [NoDirectSelfCall]
      have hAnd : t.all (instrNoDirectSelfCall fnName) = true ∧
          e.all (instrNoDirectSelfCall fnName) = true := by
        subst hi; simpa [instrNoDirectSelfCall, Bool.and_eq_true] using h
      exact ⟨fun x hx => noDirectSelfCall_of_bool fnName x (List.all_eq_true.mp hAnd.1 x hx),
             fun x hx => noDirectSelfCall_of_bool fnName x (List.all_eq_true.mp hAnd.2 x hx)⟩
  | _ => simp [NoDirectSelfCall]
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    have hSz := List.sizeOf_lt_of_mem hx
    simp_wf
    omega

private def instrNoRuntimeOp : Instruction → Bool
  | .call (.runtime _) => false
  | .block _ body | .loop _ body => body.all instrNoRuntimeOp
  | .ifElse t e => t.all instrNoRuntimeOp && e.all instrNoRuntimeOp
  | _ => true
termination_by i => sizeOf i

private theorem noRuntimeOpInstr_of_bool :
    ∀ (i : Instruction), instrNoRuntimeOp i = true → NoRuntimeOpInstr i := by
  intro i h
  cases hi : i with
  | call t =>
      cases t with
      | declaration _ => simp [NoRuntimeOpInstr]
      | runtime _ => subst hi; simp [instrNoRuntimeOp] at h
  | block _ body =>
      simp only [NoRuntimeOpInstr]
      intro x hx
      have hAll : body.all instrNoRuntimeOp = true := by subst hi; simpa [instrNoRuntimeOp] using h
      exact noRuntimeOpInstr_of_bool x (List.all_eq_true.mp hAll x hx)
  | loop _ body =>
      simp only [NoRuntimeOpInstr]
      intro x hx
      have hAll : body.all instrNoRuntimeOp = true := by subst hi; simpa [instrNoRuntimeOp] using h
      exact noRuntimeOpInstr_of_bool x (List.all_eq_true.mp hAll x hx)
  | ifElse t e =>
      simp only [NoRuntimeOpInstr]
      have hAnd : t.all instrNoRuntimeOp = true ∧ e.all instrNoRuntimeOp = true := by
        subst hi; simpa [instrNoRuntimeOp, Bool.and_eq_true] using h
      exact ⟨fun x hx => noRuntimeOpInstr_of_bool x (List.all_eq_true.mp hAnd.1 x hx),
             fun x hx => noRuntimeOpInstr_of_bool x (List.all_eq_true.mp hAnd.2 x hx)⟩
  | _ => simp [NoRuntimeOpInstr]
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    have hSz := List.sizeOf_lt_of_mem hx
    simp_wf
    omega

private theorem appendFunction_no_runtime_ops :
    ∀ i ∈ (ResidentPanicReport.appendFunction floorReportDescriptor).body, NoRuntimeOpInstr i := by
  have hAll : (ResidentPanicReport.appendFunction floorReportDescriptor).body.all instrNoRuntimeOp = true := by
    decide +kernel
  exact fun i hi => noRuntimeOpInstr_of_bool i (List.all_eq_true.mp hAll i hi)

private theorem resetFunction_no_runtime_ops :
    ∀ i ∈ (ResidentPanicReport.resetFunction floorReportDescriptor).body, NoRuntimeOpInstr i := by
  have hAll : (ResidentPanicReport.resetFunction floorReportDescriptor).body.all instrNoRuntimeOp = true := by
    decide +kernel
  exact fun i hi => noRuntimeOpInstr_of_bool i (List.all_eq_true.mp hAll i hi)

private theorem appendFunction_no_checked_dec :
    ∀ i ∈ (ResidentPanicReport.appendFunction floorReportDescriptor).body, NoCheckedDecInstr i := by
  have hAll : (ResidentPanicReport.appendFunction floorReportDescriptor).body.all instrNoCheckedDec = true := by
    decide +kernel
  exact fun i hi => noCheckedDecInstr_of_bool i (List.all_eq_true.mp hAll i hi)

private theorem resetFunction_no_checked_dec :
    ∀ i ∈ (ResidentPanicReport.resetFunction floorReportDescriptor).body, NoCheckedDecInstr i := by
  have hAll : (ResidentPanicReport.resetFunction floorReportDescriptor).body.all instrNoCheckedDec = true := by
    decide +kernel
  exact fun i hi => noCheckedDecInstr_of_bool i (List.all_eq_true.mp hAll i hi)

private theorem appendFunction_no_self_call :
    ∀ i ∈ (ResidentPanicReport.appendFunction floorReportDescriptor).body,
      NoDirectSelfCall (ResidentPanicReport.appendFunction floorReportDescriptor).name i := by
  have hAll : (ResidentPanicReport.appendFunction floorReportDescriptor).body.all
      (instrNoDirectSelfCall (ResidentPanicReport.appendFunction floorReportDescriptor).name) = true := by
    decide +kernel
  exact fun i hi => noDirectSelfCall_of_bool _ i (List.all_eq_true.mp hAll i hi)

private theorem resetFunction_no_self_call :
    ∀ i ∈ (ResidentPanicReport.resetFunction floorReportDescriptor).body,
      NoDirectSelfCall (ResidentPanicReport.resetFunction floorReportDescriptor).name i := by
  have hAll : (ResidentPanicReport.resetFunction floorReportDescriptor).body.all
      (instrNoDirectSelfCall (ResidentPanicReport.resetFunction floorReportDescriptor).name) = true := by
    decide +kernel
  exact fun i hi => noDirectSelfCall_of_bool _ i (List.all_eq_true.mp hAll i hi)

private theorem tailCall_rewriteFunction_eq_of_no_self (fn : Function)
    (hNo : ∀ i ∈ fn.body, NoDirectSelfCall fn.name i) :
    (TailCall.rewriteFunction fn).1 = fn := by
  unfold TailCall.rewriteFunction
  rw [containsDirectSelfTailCall_false_of_no_self fn fn.body hNo]
  rfl

private theorem validateOperations_ok_of_all :
    ∀ (ops : List RuntimeOp) (idx : Nat),
      (∀ op ∈ ops, op.abiWellFormed = true) →
      (∀ op ∈ ops, op.isClosure = false) →
      validateOperations ops idx = .ok ()
  | [], _, _, _ => rfl
  | op :: rest, idx, hWF, hNoClo => by
      simp only [validateOperations, hWF op List.mem_cons_self,
        hNoClo op List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      exact validateOperations_ok_of_all rest (idx + 1)
        (fun o ho => hWF o (List.mem_cons_of_mem _ ho))
        (fun o ho => hNoClo o (List.mem_cons_of_mem _ ho))

private theorem mem_of_mem_zipIdx {α : Type} :
    ∀ (xs : List α) (n : Nat) (x : α) (i : Nat), (x, i) ∈ xs.zipIdx n → x ∈ xs
  | [], _, _, _, h => by simp at h
  | y :: ys, n, x, i, h => by
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩ | hRest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx ys (n + 1) x i hRest)

private theorem forIn_list_except_ok {α ε : Type} (xs : List α)
    (f : α → Unit → Except ε (ForInStep Unit))
    (h : ∀ x ∈ xs, f x () = .ok (.yield ())) :
    (forIn xs () f) = .ok () := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.forIn_cons, h x List.mem_cons_self, Bind.bind, Except.bind]
      exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem forIn_array_except_ok {α ε : Type} (xs : Array α)
    (f : α → Unit → Except ε (ForInStep Unit))
    (h : ∀ x ∈ xs, f x () = .ok (.yield ())) :
    (forIn xs () f) = .ok () := by
  rw [← Array.forIn_toList]
  exact forIn_list_except_ok xs.toList f (fun x hx => h x (Array.mem_toList_iff.mp hx))

private theorem forM_array_except_ok {α ε : Type} (xs : Array α)
    (f : α → Except ε Unit)
    (h : ∀ x ∈ xs, f x = .ok ()) :
    xs.forM f = .ok () := by
  simp only [Array.forM, ← Array.foldlM_toList]
  have go : ∀ (ys : List α), (∀ x ∈ ys, f x = .ok ()) →
      ys.foldlM (fun _ x => f x) () = .ok () := by
    intro ys hys
    induction ys with
    | nil => rfl
    | cons y rest ih =>
        simp only [List.foldlM_cons, hys y List.mem_cons_self, Bind.bind, Except.bind]
        exact ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))
  exact go xs.toList (fun x hx => h x (Array.mem_toList_iff.mp hx))

private theorem validateModule_ok_of_parts (m : Fir.Wasm.Module)
    (hFnNd : (m.functions.map (·.name)).toList.Nodup)
    (hCdNd : m.closureDispatch.toList.Nodup)
    (hDescNd : m.closureDescriptors.toList.Nodup)
    (hOpsClosure : ∀ op ∈ m.runtimeOperations,
      (∀ n, op.closureTarget? = some n → n ∈ m.closureDispatch) ∧
      (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors))
    (hCover : runtimeOperationsCover m.runtimeOperations (collectRuntimeOps m.functions) = true)
    (hOpsWF : ∀ op ∈ m.runtimeOperations, op.abiWellFormed = true)
    (hOpsNoClo : ∀ op ∈ m.runtimeOperations, op.isClosure = false)
    (hImpPre : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 = .ok ())
    (hImpKeyNd : (m.imports.map (·.key)).toList.Nodup)
    (hImpNameNd : (m.imports.map fun i => (i.moduleName, i.itemName)).toList.Nodup)
    (hDeclNd : ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)).toList.Nodup)
    (hExpNd : m.exports.toList.Nodup)
    (hExpIn : ∀ e ∈ m.exports, e ∈ m.functions.map (·.name))
    (hMemOk : match m.memory with
      | some mem =>
          mem.pagesMin.toNat ≤ 65536 ∧
          (∀ pMax, mem.pagesMax = some pMax → mem.pagesMin.toNat ≤ pMax.toNat ∧ pMax.toNat ≤ 65536) ∧
          (∀ expName, mem.exportName = some expName → ∀ e ∈ m.exports, e.toString ≠ expName) ∧
          (∀ seg ∈ m.dataSegments, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536)
      | none => m.dataSegments.isEmpty = true)
    (hInitNd : m.initializers.toList.Nodup)
    (hInitSig : ∀ init ∈ m.initializers,
      ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
        sig.params.isEmpty = true ∧ sig.results.size = 1)
    (hLazyOk : m.lazyCacheInitializersValid = true)
    (hGlobOk : ∀ g ∈ m.globals, g.kind.valueType = g.init.valueType)
    (hFnsOk : ∀ fn ∈ m.functions, Fir.Wasm.validateFunction m fn = .ok ()) :
    Fir.Wasm.validateModule m = .ok () := by
  have hShape : valModuleShapeWithIndex m.checkIndex m = .ok () := by
    unfold valModuleShapeWithIndex
    dsimp only
    have hD1 := firstDuplicateIndexed?_none_of_nodup_gen (m.functions.map (·.name)) hFnNd
    have hD2 := firstDuplicateIndexed?_none_of_nodup_gen m.closureDispatch hCdNd
    have hD3 := firstDuplicateIndexed?_none_of_nodup_gen m.closureDescriptors hDescNd
    have hD4 := firstDuplicateIndexed?_none_of_nodup_gen (m.imports.map (·.key)) hImpKeyNd
    have hD5 := firstDuplicateIndexed?_none_of_nodup_gen (m.imports.map fun i => (i.moduleName, i.itemName)) hImpNameNd
    have hD6 := firstDuplicateIndexed?_none_of_nodup_gen
      ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)) hDeclNd
    have hD7 := firstDuplicateIndexed?_none_of_nodup_gen m.exports hExpNd
    have hD8 := firstDuplicateIndexed?_none_of_nodup_gen m.initializers hInitNd
    have hValOps := validateOperations_ok_of_all m.runtimeOperations.toList 0
      (fun op hop => hOpsWF op (Array.mem_toList_iff.mp hop))
      (fun op hop => hOpsNoClo op (Array.mem_toList_iff.mp hop))
    rw [hD1, hD2, hD3]
    dsimp only [Bind.bind, Except.bind]
    rw [forIn_array_except_ok (h := by
      intro op hop
      have ⟨hCT, hCD⟩ := hOpsClosure op hop
      cases h1 : op.closureTarget? with
      | none =>
          cases h2 : op.closureDescriptor? with
          | none => rfl
          | some d =>
              have hIn := (ecHashSetContainsIff m.closureDescriptors d).mpr (hCD d h2)
              simp [hIn, pure, Except.pure]
      | some n =>
          have hIn1 := (ecHashSetContainsIff m.closureDispatch n).mpr (hCT n h1)
          simp only [hIn1, ↓reduceIte]
          cases h2 : op.closureDescriptor? with
          | none => rfl
          | some d =>
              have hIn2 := (ecHashSetContainsIff m.closureDescriptors d).mpr (hCD d h2)
              simp [hIn2, pure, Except.pure])]
    rw [hCover, hValOps, hImpPre, hD4, hD5, hD6, hD7]
    simp only [↓reduceIte, pure, Except.pure]
    rw [forIn_array_except_ok (h := by
      intro e he
      have hIn := (ecHashSetContainsIff (m.functions.map (·.name)) e).mpr (hExpIn e he)
      simp [hIn])]
    dsimp only
    have hTailFinish : ∀ (r : Except SymbolicError Unit),
        r = (do
          if (valFirstDup? m.initializers).isSome then
            throw (SymbolicError.invalidInitializer m.initializers[0]!)
          for initializer in m.initializers do
            let some signature := m.checkIndex.callSignature? (.declaration initializer) |
              throw (SymbolicError.invalidInitializer initializer)
            unless signature.params.isEmpty && signature.results.size == 1 do
              throw (SymbolicError.invalidInitializer initializer)
          for (global, index) in m.globals.toList.zipIdx do
            unless global.kind.valueType == global.init.valueType do
              throw (SymbolicError.invalidGlobalInitializer index)) →
        r = .ok () := by
      intro r hr; rw [hr]
      rw [hD8]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        pure, Except.pure]
      rw [forIn_array_except_ok (h := by
        intro init hinit
        obtain ⟨sig, hSig, hP, hR⟩ := hInitSig init hinit
        simp [hSig, hP, hR])]
      dsimp only
      rw [forIn_list_except_ok (h := by
        intro ⟨g, idx⟩ hMem
        have hg : g ∈ m.globals := Array.mem_toList_iff.mp (mem_of_mem_zipIdx m.globals.toList 0 g idx hMem)
        simp [hGlobOk g hg])]
    cases hM : m.memory with
    | none =>
        rw [hM] at hMemOk
        simp only [hMemOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hTailFinish _ rfl
    | some mem =>
        rw [hM] at hMemOk
        obtain ⟨hMin, hMax, hExpCol, hData⟩ := hMemOk
        have hExpAny : ∀ expName, mem.exportName = some expName →
            m.exports.any (·.toString == expName) = false := by
          intro expName hEN
          cases hAny : m.exports.any (·.toString == expName) with
          | false => rfl
          | true =>
              obtain ⟨i, hi, hEq⟩ := Array.any_iff_exists.mp hAny
              exact absurd (beq_iff_eq.mp hEq.2.2) (hExpCol expName hEN m.exports[i] (Array.getElem_mem hEq.2.1))
        simp only [hMin, ↓reduceIte]
        have hFinishData : ∀ (r : Except SymbolicError Unit),
            r = (do
              for (segment, index) in m.dataSegments.toList.zipIdx do
                unless segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 do
                  throw (SymbolicError.dataSegmentOutOfBounds index)
              if (valFirstDup? m.initializers).isSome then
                throw (SymbolicError.invalidInitializer m.initializers[0]!)
              for initializer in m.initializers do
                let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                  throw (SymbolicError.invalidInitializer initializer)
                unless signature.params.isEmpty && signature.results.size == 1 do
                  throw (SymbolicError.invalidInitializer initializer)
              for (global, index) in m.globals.toList.zipIdx do
                unless global.kind.valueType == global.init.valueType do
                  throw (SymbolicError.invalidGlobalInitializer index)) →
            r = .ok () := by
          intro r hr; rw [hr]
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          rw [forIn_list_except_ok (h := by
            intro ⟨seg, idx⟩ hMem
            have hs : seg ∈ m.dataSegments := Array.mem_toList_iff.mp (mem_of_mem_zipIdx m.dataSegments.toList 0 seg idx hMem)
            simp [hData seg hs])]
          dsimp only
          exact hTailFinish _ rfl
        cases hPM : mem.pagesMax with
        | none =>
            cases hEN : mem.exportName with
            | none => exact hFinishData _ rfl
            | some en =>
                simp only [hExpAny en hEN, Bool.false_eq_true, ↓reduceIte]
                exact hFinishData _ rfl
        | some pMax =>
            obtain ⟨h1, h2⟩ := hMax pMax hPM
            simp only [h1, h2, decide_true, Bool.and_true, ↓reduceIte]
            cases hEN : mem.exportName with
            | none => exact hFinishData _ rfl
            | some en =>
                simp only [hExpAny en hEN, Bool.false_eq_true, ↓reduceIte]
                exact hFinishData _ rfl
  have hLazy : valLazyCacheInitializers m = .ok () := by
    unfold valLazyCacheInitializers
    simp [hLazyOk, pure, Except.pure]
  have hFns : m.functions.forM (valFunctionWithIndex m.checkIndex m) = .ok () :=
    forM_array_except_ok m.functions (valFunctionWithIndex m.checkIndex m) hFnsOk
  unfold Fir.Wasm.validateModule
  simp only [hShape, hLazy, hFns, Bind.bind, Except.bind]

/-- Counterexample 1 (`bugs/FIR-BUG-wasm-none-binary-linker-rewrite-probe-name.md`):
a single-declaration module named `_fir_resident_link_rewrite_probe` that passes
`Accepted` and `binaryBackend.Supported` yet fails `ResidentPanicReport.link`
and `compileBinaryArtifact`. -/
def probeNameCounterexampleDecl : LCNF.Decl .impure := {
  name := `_fir_resident_link_rewrite_probe
  levelParams := []
  type := LCNF.ImpureType.uint32
  params := #[{ fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.uint32, borrow := false }]
  value := .code (.return ⟨`u⟩)
  inlineAttr? := none
}

def probeNameCounterexampleProgram : ImpureProgram :=
  { decls := #[probeNameCounterexampleDecl] }

def probeNameCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram probeNameCounterexampleProgram

private theorem probeNameCounterexample_hygienic :
    ImpureHygiene.declHygienic probeNameCounterexampleDecl = true := by
  simp [ImpureHygiene.declHygienic, probeNameCounterexampleDecl, ImpureHygiene.paramIds,
    ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
    bindersUnique_go_nil, ImpureHygiene.codeScoped, LCNF.ImpureType.uint32]

private theorem probeNameCounterexample_accepted :
    Accepted probeNameCounterexampleModule `_fir_resident_link_rewrite_probe := by
  unfold Accepted Spec.checkTier1Ownership Spec.checkWith
  have hMod : Spec.checkModule .bits32 probeNameCounterexampleModule = true := by
    have hHyg := probeNameCounterexample_hygienic
    have hChk : (Spec.Check.declaration .bits32 .leanC probeNameCounterexampleProgram
        probeNameCounterexampleDecl).isOk = true := by decide +kernel
    have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC probeNameCounterexampleProgram = true := by
      simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
      refine ⟨⟨by decide, ?_⟩, ?_⟩
      · rw [Array.all_eq_true']
        intro d hd
        simp only [probeNameCounterexampleProgram, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; exact hHyg
      · rw [Array.all_eq_true']
        intro d hd
        simp only [probeNameCounterexampleProgram, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hd
        subst hd; exact hChk
    simp only [Spec.checkModule, probeNameCounterexampleModule, Spec.Module.ofProgram, hTyped,
      Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
    rw [Array.all_eq_true']
    intro d hd
    simp only [probeNameCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    subst hd; decide +kernel
  rw [hMod]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hCert : (Spec.RC.certify true .bits32 probeNameCounterexampleModule
      `_fir_resident_link_rewrite_probe).isOk = true := by decide +kernel
  cases hC : Spec.RC.certify true .bits32 probeNameCounterexampleModule
      `_fir_resident_link_rewrite_probe with
  | ok _ => rfl
  | error e => simp [hC, Except.isOk, Except.toBool] at hCert

private theorem probeNameCounterexample_supported :
    WasmSupported probeNameCounterexampleProgram := by
  have hHyg := probeNameCounterexample_hygienic
  unfold WasmSupported supportedProgram
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
  rw [Array.all_eq_true']
  intro d hd
  simp only [probeNameCounterexampleProgram, List.mem_toArray,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  simp only [supportedDecl, hHyg]
  decide +kernel

/-! ## Part 2B: General `ResidentPanicReport.installFunctions` & Post-Install Routing Coverage -/

private theorem binaryName_ne_memory_str (n : Name) :
    (binaryName n).toString ≠ "memory" := by
  intro hEq
  have hEsc : binaryPlain n = true → n.toString ≠ "memory" := by
    intro hP hM
    unfold binaryPlain at hP
    rw [hM] at hP
    simp at hP
  unfold binaryName at hEq
  by_cases hP : binaryPlain n = true
  · rw [ite_eq_left hP] at hEq
    exact hEsc hP hEq
  · rw [ite_eq_right hP] at hEq
    have hDot : '.' ∈ (symEscapedName n).toString.toList := by
      unfold symEscapedName Name.toString Name.toStringWithToken Name.toStringWithSep
      split <;>
        (simp only [String.toList_append, List.mem_append];
         exact Or.inl (Or.inr (show '.' ∈ ".".toList by decide)))
    rw [hEq] at hDot
    exact absurd hDot (by decide)

private theorem simple_name_toString_ne_memory (s : String) (hNe : s ≠ "memory") :
    (Name.mkSimple s).toString ≠ "memory" := by
  intro hMemEq
  have hStr : (Name.mkSimple s).toString = s ∨ (Name.mkSimple s).toString = nameEscape s := by
    unfold Name.mkSimple Name.toString Name.toStringWithToken
    simp only [Name.toStringWithSep, nameMaybeEscape]
    split
    · unfold Name.escapePart
      split
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · exact Or.inr rfl
      · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hStr with hS | hS
  · exact hNe (hS.symm.trans hMemEq)
  · rw [hS] at hMemEq
    have hL := congrArg String.toList hMemEq
    simp [nameEscape, Lean.idBeginEscape, Lean.idEndEscape] at hL

private theorem resetName_toString_ne_memory :
    ResidentPanicReport.resetName.toString ≠ "memory" :=
  simple_name_toString_ne_memory "fir_panic_report_reset" (by decide)

private theorem prepare_preserves_memory_data_globals (m : Fir.Wasm.Module) :
    (BinaryNames.prepare m).memory = m.memory ∧
    (BinaryNames.prepare m).dataSegments = m.dataSegments ∧
    (BinaryNames.prepare m).globals = m.globals := by
  unfold BinaryNames.prepare
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem lowerWithTailCalls_memory_data_globals
    {program : ImpureProgram} {lowered : Fir.Wasm.Module}
    (hTail : lowerWithTailCalls program = .ok lowered) :
    lowered.memory = none ∧ lowered.dataSegments = #[] ∧ lowered.globals = #[] := by
  unfold lowerWithTailCalls at hTail
  cases hLow : Fir.Wasm.lower program with
  | error e => simp [hLow, Except.mapError, Bind.bind, Except.bind] at hTail
  | ok raw =>
      simp only [hLow, Except.mapError, Bind.bind, Except.bind] at hTail
      obtain ⟨_, _, _, _, _, _, hRawMod⟩ := Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
      have hRawFields : raw.memory = none ∧ raw.dataSegments = #[] ∧ raw.globals = #[] := by
        rw [hRawMod]; exact ⟨rfl, rfl, rfl⟩
      unfold TailCall.eliminateDirectSelfCalls at hTail
      simp only [↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hTail
      cases hV1 : Fir.Wasm.validateModule raw with
      | error e => simp [hV1] at hTail
      | ok _ =>
          rw [hV1] at hTail
          dsimp only at hTail
          cases hV2 : Fir.Wasm.validateModule { raw with functions := (raw.functions.foldl (fun x function =>
              match x with
              | (output, count) =>
                match TailCall.rewriteFunction function with
                | (rewritten, rewrittenCount) => (output.push rewritten, count + rewrittenCount))
              (#[], 0)).1 } with
          | error e => rw [hV2] at hTail; cases hTail
          | ok _ =>
              rw [hV2] at hTail
              simp only [Except.ok.injEq] at hTail
              subst hTail
              exact hRawFields

private theorem foldl_insertDeclarationCall_mono
    (fns : List Function) (acc : Std.HashMap Name Signature) (n : Name) (s : Signature)
    (hGet : acc[n]? = some s) :
    (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) acc)[n]? = some s := by
  induction fns generalizing acc with
  | nil => exact hGet
  | cons fn rest ih =>
      simp only [List.foldl_cons]
      apply ih
      unfold valInsertDeclCall
      by_cases hC : acc.contains fn.name = true
      · rw [ite_eq_left hC]; exact hGet
      · rw [ite_eq_right hC]
        have hNe : fn.name ≠ n := by
          intro hEq; subst hEq
          have hIn : acc.contains fn.name = true := by
            rw [Std.HashMap.contains_eq_isSome_getElem?]; simp [hGet]
          exact hC hIn
        rw [Std.HashMap.getElem?_insert]
        have hBeq : (fn.name == n) = false := beq_false_of_ne hNe
        rw [hBeq]; exact hGet

private theorem hashMap_ext_getElem?_foldl_imports
    (imps : List Fir.Wasm.Import) (a b : Std.HashMap Name Signature)
    (hEq : ∀ (k : Name), a[k]? = b[k]?) :
    ∀ (k : Name), (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => valInsertDeclCall calls name imp.signature
        | none => calls) a)[k]? =
      (imps.foldl (fun calls imp =>
        match imp.declaration? with
        | some name => valInsertDeclCall calls name imp.signature
        | none => calls) b)[k]? := by
  induction imps generalizing a b with
  | nil => exact hEq
  | cons imp rest ih =>
      simp only [List.foldl_cons]
      apply ih
      intro k
      cases hD : imp.declaration? with
      | none => simp only []; exact hEq k
      | some nm =>
          simp only []
          unfold valInsertDeclCall
          have hC : a.contains nm = b.contains nm := by
            simp only [Std.HashMap.contains_eq_isSome_getElem?, hEq nm]
          rw [hC]
          split
          · exact hEq k
          · simp only [Std.HashMap.getElem?_insert, hEq k]

private theorem hashMap_ext_getElem?_foldl_fns
    (fns : List Function) (a b : Std.HashMap Name Signature)
    (hEq : ∀ (k : Name), a[k]? = b[k]?) :
    ∀ (k : Name), (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) a)[k]? =
      (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) b)[k]? := by
  induction fns generalizing a b with
  | nil => exact hEq
  | cons fn rest ih =>
      simp only [List.foldl_cons]
      apply ih
      intro k
      unfold valInsertDeclCall
      have hC : a.contains fn.name = b.contains fn.name := by
        simp only [Std.HashMap.contains_eq_isSome_getElem?, hEq fn.name]
      rw [hC]
      split
      · exact hEq k
      · simp only [Std.HashMap.getElem?_insert, hEq k]

private theorem checkIndex_callSignature?_append_functions
    (m m2 : Fir.Wasm.Module) (extra : Array Function)
    (hImp : m2.imports = m.imports)
    (hFns : m2.functions = m.functions ++ extra)
    (t : CallTarget) (s : Signature)
    (hSig : m.checkIndex.callSignature? t = some s) :
    m2.checkIndex.callSignature? t = some s := by
  cases t with
  | runtime op =>
      simp only [CheckIndex.callSignature?, Module.checkIndex, hImp, ← Array.foldl_toList] at hSig ⊢
      have hSetExt : ∀ (imps : List Fir.Wasm.Import) (a b : Std.HashSet RuntimeOp),
          (∀ q, a.contains q = b.contains q) →
          ∀ q, (imps.foldl (fun calls imp =>
              match imp.operation? with | some op => calls.insert op | none => calls) a).contains q =
            (imps.foldl (fun calls imp =>
              match imp.operation? with | some op => calls.insert op | none => calls) b).contains q := by
        intro imps
        induction imps with
        | nil => intro a b h q; exact h q
        | cons imp rest ih =>
            intro a b h q
            simp only [List.foldl_cons]
            apply ih
            intro r
            cases imp.operation? with
            | none => exact h r
            | some ro => simp only [Std.HashSet.contains_insert, h r]
      have hEq := hSetExt m.imports.toList
        (Std.HashSet.emptyWithCapacity m2.runtimeOperations.size)
        (Std.HashSet.emptyWithCapacity m.runtimeOperations.size)
        (fun q => by simp) op
      change (if (List.foldl (fun calls import_ => match import_.operation? with | some operation => calls.insert operation | none => calls)
          (Std.HashSet.emptyWithCapacity m2.runtimeOperations.size) m.imports.toList).contains op = true
        then some op.signature else none) = some s
      rw [hEq]
      exact hSig
  | declaration n =>
      simp only [CheckIndex.callSignature?, Module.checkIndex, hImp, hFns,
        ← Array.foldl_toList, Array.toList_append, List.foldl_append,
        Std.HashMap.get?_eq_getElem?] at hSig ⊢
      apply foldl_insertDeclarationCall_mono extra.toList _ n s
      have hEquiv := hashMap_ext_getElem?_foldl_fns m.functions.toList _ _
        (hashMap_ext_getElem?_foldl_imports m.imports.toList
          (Std.HashMap.emptyWithCapacity (m.imports.size + (m.functions ++ extra).size))
          (Std.HashMap.emptyWithCapacity (m.imports.size + m.functions.size))
          (fun k => by simp))
      exact (hEquiv n).trans hSig

private theorem callSignature?_append_functions
    (m m2 : Fir.Wasm.Module) (extra : Array Function)
    (hImp : m2.imports = m.imports)
    (hFns : m2.functions = m.functions ++ extra)
    (t : CallTarget) (s : Signature)
    (hSig : m.callSignature? t = some s) :
    m2.callSignature? t = some s := by
  cases t with
  | runtime op =>
      simp only [Module.callSignature?, hImp] at hSig ⊢
      exact hSig
  | declaration n =>
      simp only [Module.callSignature?, hImp, hFns] at hSig ⊢
      cases hFind : m.imports.find? (·.declaration? == some n) with
      | some imp => simp only [hFind] at hSig ⊢; exact hSig
      | none =>
          simp only [hFind] at hSig ⊢
          cases hF1 : m.functions.find? (·.name == n) with
          | none => simp [hF1] at hSig
          | some fn =>
              simp only [hF1, Option.map_some, Option.some.injEq] at hSig
              have hApp : (m.functions ++ extra).find? (·.name == n) = some fn := by
                rw [Array.find?_append, hF1]; rfl
              simp [hApp, hSig]

private theorem cacheGlobalKinds_append_functions
    (m m2 : Fir.Wasm.Module) (extra : Array Function)
    (hImp : m2.imports = m.imports)
    (hFns : m2.functions = m.functions ++ extra)
    (hInit : m2.initializers = m.initializers)
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    m2.cacheGlobalKinds = m.cacheGlobalKinds := by
  have ⟨_, hLV, _⟩ := ecValidateModuleParts hValid
  unfold Module.lazyCacheInitializersValid at hLV
  simp only [Bool.and_eq_true] at hLV
  have hAllInit := Array.all_eq_true'.mp hLV.2
  unfold Module.cacheGlobalKinds
  rw [hInit, ← Array.foldl_toList, ← Array.foldl_toList]
  have go : ∀ (xs : List Name) (acc : Array AbiKind),
      (∀ name ∈ xs, (match m.callSignature? (.declaration name) with
        | some sig => sig.params.isEmpty && sig.results.size == 1
        | none => false) = true) →
      xs.foldl (fun kinds name =>
        match m2.callSignature? (.declaration name) with
        | some sig => match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds
        | none => kinds) acc =
      xs.foldl (fun kinds name =>
        match m.callSignature? (.declaration name) with
        | some sig => match sig.results[0]? with | some r => (kinds.push .uint32).push r | none => kinds
        | none => kinds) acc := by
    intro xs acc hxs
    induction xs generalizing acc with
    | nil => rfl
    | cons x rest ih =>
        have hx := hxs x List.mem_cons_self
        cases hS : m.callSignature? (.declaration x) with
        | none => simp [hS] at hx
        | some sig =>
            have hS2 := callSignature?_append_functions m m2 extra hImp hFns (.declaration x) sig hS
            simp only [List.foldl_cons, hS, hS2]
            exact ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  exact go m.initializers.toList #[] (fun x hx => hAllInit x (Array.mem_toList_iff.mp hx))

private theorem collectInstruction_ext_seen :
    ∀ (instr : Instruction) (ops : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
      (∀ op, s1.contains op = s2.contains op) →
      (collectRuntimeOpsFrom.collectInstruction (ops, s1) instr).1 =
        (collectRuntimeOpsFrom.collectInstruction (ops, s2) instr).1 ∧
      ∀ op, (collectRuntimeOpsFrom.collectInstruction (ops, s1) instr).2.contains op =
        (collectRuntimeOpsFrom.collectInstruction (ops, s2) instr).2.contains op := by
  intro instr ops s1 s2 hEq
  cases hi : instr with
  | call t =>
      cases t with
      | declaration _ =>
          unfold collectRuntimeOpsFrom.collectInstruction
          exact ⟨rfl, hEq⟩
      | runtime op =>
          unfold collectRuntimeOpsFrom.collectInstruction
          dsimp only
          rw [hEq op]
          split
          · exact ⟨rfl, hEq⟩
          · exact ⟨rfl, fun q => by simp [Std.HashSet.contains_insert, hEq q]⟩
  | block label body =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block label body)) →
          (∀ op, a.contains op = b.contains op) →
          (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1 =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).1 ∧
          ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2.contains op =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2.contains op := by
        intro xs
        induction xs with
        | nil => intro o a b _ h; exact ⟨rfl, h⟩
        | cons x rest ih =>
            intro o a b hSz h
            have h1 := collectInstruction_ext_seen x o a b h
            simp only [List.foldl_cons]
            have hPair1 : collectRuntimeOpsFrom.collectInstruction (o, a) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, a) x).2) := rfl
            have hPair2 : collectRuntimeOpsFrom.collectInstruction (o, b) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, b) x).2) := by
              rw [h1.1]
            rw [hPair1, hPair2]
            exact ih _ _ _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy)) h1.2
      exact go body ops s1 s2 (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega) hEq
  | loop label body =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop label body)) →
          (∀ op, a.contains op = b.contains op) →
          (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1 =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).1 ∧
          ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2.contains op =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2.contains op := by
        intro xs
        induction xs with
        | nil => intro o a b _ h; exact ⟨rfl, h⟩
        | cons x rest ih =>
            intro o a b hSz h
            have h1 := collectInstruction_ext_seen x o a b h
            simp only [List.foldl_cons]
            have hPair1 : collectRuntimeOpsFrom.collectInstruction (o, a) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, a) x).2) := rfl
            have hPair2 : collectRuntimeOpsFrom.collectInstruction (o, b) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, b) x).2) := by
              rw [h1.1]
            rw [hPair1, hPair2]
            exact ih _ _ _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy)) h1.2
      exact go body ops s1 s2 (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega) hEq
  | ifElse t e =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          (∀ op, a.contains op = b.contains op) →
          (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1 =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).1 ∧
          ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2.contains op =
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2.contains op := by
        intro xs
        induction xs with
        | nil => intro o a b _ h; exact ⟨rfl, h⟩
        | cons x rest ih =>
            intro o a b hSz h
            have h1 := collectInstruction_ext_seen x o a b h
            simp only [List.foldl_cons]
            have hPair1 : collectRuntimeOpsFrom.collectInstruction (o, a) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, a) x).2) := rfl
            have hPair2 : collectRuntimeOpsFrom.collectInstruction (o, b) x =
                ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                 (collectRuntimeOpsFrom.collectInstruction (o, b) x).2) := by
              rw [h1.1]
            rw [hPair1, hPair2]
            exact ih _ _ _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy)) h1.2
      have hT := go t ops s1 s2 (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega) hEq
      have hPair1 : t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s1) =
          ((t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s1)).1,
           (t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s1)).2) := rfl
      have hPair2 : t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s2) =
          ((t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s1)).1,
           (t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s2)).2) := by
        rw [hT.1]
      rw [hPair1, hPair2]
      exact go e _ _ _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega) hT.2
  | _ =>
      unfold collectRuntimeOpsFrom.collectInstruction
      exact ⟨rfl, hEq⟩
termination_by instr => sizeOf instr
decreasing_by
  all_goals
    subst hi
    exact hSz x List.mem_cons_self

private theorem collectRuntimeOps_append_no_ops (fns extra : Array Function)
    (hExtra : ∀ f ∈ extra, ∀ i ∈ f.body, NoRuntimeOpInstr i) :
    collectRuntimeOps (fns ++ extra) = collectRuntimeOps fns := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [Array.foldl_append, ← Array.foldl_toList]
  have go : ∀ (fs : List Function) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, ∀ i ∈ f.body, NoRuntimeOpInstr i) →
      fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) acc = acc := by
    intro fs acc hfs
    induction fs generalizing acc with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.foldl_cons,
          collectRuntimeOpsFromInstrs_no_ops f.body acc (hfs f List.mem_cons_self)]
        exact ih acc (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
  rw [go extra.toList _ (fun f hf => hExtra f (Array.mem_toList_iff.mp hf))]
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hFns : ∀ (fs : List Function) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
      (∀ op, a.contains op = b.contains op) →
      (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, a)).1 =
        (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, b)).1 := by
    intro fs
    induction fs with
    | nil => intro o a b _; rfl
    | cons f rest ih =>
        intro o a b h
        have hBody : ∀ (xs : List Instruction) (o : Array RuntimeOp) (a b : Std.HashSet RuntimeOp),
            (∀ op, a.contains op = b.contains op) →
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1 =
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).1 ∧
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2.contains op =
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2.contains op := by
          intro xs
          induction xs with
          | nil => intro o a b h; exact ⟨rfl, h⟩
          | cons x tail ihx =>
              intro o a b h
              have h1 := collectInstruction_ext_seen x o a b h
              simp only [List.foldl_cons]
              have hP1 : collectRuntimeOpsFrom.collectInstruction (o, a) x =
                  ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                   (collectRuntimeOpsFrom.collectInstruction (o, a) x).2) := rfl
              have hP2 : collectRuntimeOpsFrom.collectInstruction (o, b) x =
                  ((collectRuntimeOpsFrom.collectInstruction (o, a) x).1,
                   (collectRuntimeOpsFrom.collectInstruction (o, b) x).2) := by rw [h1.1]
              rw [hP1, hP2]
              exact ihx _ _ _ h1.2
        have hF := hBody f.body o a b h
        simp only [List.foldl_cons]
        have hP1 : f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, a) =
            ((f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1,
             (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).2) := rfl
        have hP2 : f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, b) =
            ((f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, a)).1,
             (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, b)).2) := by rw [hF.1]
        rw [hP1, hP2]
        exact ih _ _ _ hF.2
  simp only [← Array.foldl_toList, List.foldl_nil]
  exact hFns fns.toList #[]
    (Std.HashSet.emptyWithCapacity (#[].size + (fns ++ extra).size))
    (Std.HashSet.emptyWithCapacity (#[].size + fns.size))
    (fun op => by simp)

private theorem exists_dup_split_of_not_nodup {α : Type} :
    ∀ (xs : List α), ¬ xs.Nodup → ∃ pre x post, xs = pre ++ x :: post ∧ x ∈ post
  | [], h => absurd List.nodup_nil h
  | x :: rest, h => by
      by_cases hMem : x ∈ rest
      · exact ⟨[], x, rest, rfl, hMem⟩
      · have hNotRest : ¬ rest.Nodup := fun hR => h (List.nodup_cons.mpr ⟨hMem, hR⟩)
        obtain ⟨pre, y, post, hEq, hIn⟩ := exists_dup_split_of_not_nodup rest hNotRest
        exact ⟨x :: pre, y, post, by rw [hEq]; rfl, hIn⟩

private theorem nodup_of_firstDuplicateIndexed?_none {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α)
    (h : valFirstDup? values = none) : values.toList.Nodup := by
  apply Classical.byContradiction
  intro hNotNd
  obtain ⟨pre, x, post, hSplit, hInPost⟩ := exists_dup_split_of_not_nodup values.toList hNotNd
  have hMem : x ∈ values := Array.mem_toList_iff.mp (by rw [hSplit]; simp)
  rw [valDupScan, Array.find?_eq_none] at h
  have hNotDup := h x hMem
  have hIsDup : (values.foldl valDupPassStep
      (Std.HashSet.emptyWithCapacity values.size, Std.HashSet.emptyWithCapacity values.size)).2.contains
      x = true := by
    rw [← Array.foldl_toList, hSplit, List.foldl_append, List.foldl_cons]
    let st := pre.foldl valDupPassStep
      (Std.HashSet.emptyWithCapacity values.size, Std.HashSet.emptyWithCapacity values.size)
    change (List.foldl valDupPassStep (valDupPassStep st x) post).2.contains x = true
    have hSeen : (valDupPassStep st x).1.contains x = true ∨
        (valDupPassStep st x).2.contains x = true := by
      simp only [valDupPassStep]
      by_cases hC : st.1.contains x = true
      · rw [ite_eq_left hC]; right; simp [Std.HashSet.contains_insert]
      · rw [ite_eq_right hC]; left; simp [Std.HashSet.contains_insert]
    have hStep : ∀ (s d : Std.HashSet α) (a : α),
        valDupPassStep (s, d) a =
          if s.contains a then (s, d.insert a) else (s.insert a, d) := fun _ _ _ => rfl
    have hPres : ∀ (xs : List α) (s d : Std.HashSet α) (q : α),
        d.contains q = true → (xs.foldl valDupPassStep (s, d)).2.contains q = true := by
      intro xs s d q hq
      induction xs generalizing s d with
      | nil => exact hq
      | cons a rest ih =>
          rw [List.foldl_cons, hStep]
          by_cases hA : s.contains a = true
          · rw [ite_eq_left hA]; apply ih; simp [Std.HashSet.contains_insert, hq]
          · rw [ite_eq_right hA]; exact ih _ _ hq
    have hFromSeen : ∀ (xs : List α) (s d : Std.HashSet α) (q : α),
        q ∈ xs → s.contains q = true → (xs.foldl valDupPassStep (s, d)).2.contains q = true := by
      intro xs s d q hq hs
      induction xs generalizing s d with
      | nil => cases hq
      | cons a rest ih =>
          rw [List.foldl_cons, hStep]
          rcases List.mem_cons.mp hq with rfl | hRest
          · rw [ite_eq_left hs]
            apply hPres
            simp [Std.HashSet.contains_insert]
          · by_cases hA : s.contains a = true
            · rw [ite_eq_left hA]; exact ih _ _ hRest hs
            · rw [ite_eq_right hA]; apply ih _ _ hRest; simp [Std.HashSet.contains_insert, hs]
    rcases hSeen with hS | hD
    · exact hFromSeen _ _ _ _ hInPost hS
    · exact hPres _ _ _ _ hD
  exact hNotDup hIsDup

private theorem validateModuleShape_facts {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    (m.functions.map (·.name)).toList.Nodup ∧
    m.closureDispatch.toList.Nodup ∧
    m.closureDescriptors.toList.Nodup ∧
    (∀ op ∈ m.runtimeOperations,
      (∀ n, op.closureTarget? = some n → n ∈ m.closureDispatch) ∧
      (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors)) ∧
    runtimeOperationsCover m.runtimeOperations (collectRuntimeOps m.functions) = true ∧
    (∀ op ∈ m.runtimeOperations, op.abiWellFormed = true) ∧
    (∀ op ∈ m.runtimeOperations, op.isClosure = false) ∧
    validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 = .ok () ∧
    (m.imports.map (·.key)).toList.Nodup ∧
    (m.imports.map fun i => (i.moduleName, i.itemName)).toList.Nodup ∧
    ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)).toList.Nodup ∧
    m.exports.toList.Nodup ∧
    (∀ e ∈ m.exports, e ∈ m.functions.map (·.name)) ∧
    m.initializers.toList.Nodup ∧
    (∀ init ∈ m.initializers,
      ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
        sig.params.isEmpty = true ∧ sig.results.size = 1) ∧
    m.lazyCacheInitializersValid = true ∧
    (∀ g ∈ m.globals, g.kind.valueType = g.init.valueType) ∧
    (∀ fn ∈ m.functions, Fir.Wasm.validateFunction m fn = .ok ()) := by
  have ⟨hShape, hLV, hFns⟩ := ecValidateModuleParts hValid
  unfold validateModuleShape valModuleShapeWithIndex at hShape
  dsimp only at hShape
  cases hD1 : valFirstDup? (m.functions.map (·.name)) with
  | some _ => simp [hD1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hShape
  | none =>
  simp only [hD1, Bind.bind, Except.bind] at hShape
  cases hD2 : valFirstDup? m.closureDispatch with
  | some _ => simp [hD2, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD2] at hShape
  cases hD3 : valFirstDup? m.closureDescriptors with
  | some _ => simp [hD3, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD3] at hShape
  have hForInArrayInv : ∀ {α : Type} {xs : Array α} {f : α → PUnit → Except SymbolicError (ForInStep PUnit)},
      forIn xs PUnit.unit f = .ok () →
      (∀ x ∈ xs, ∀ u, f x u ≠ .ok (.done ())) →
      ∀ x ∈ xs, f x () = .ok (.yield ()) := by
    intro α xs f hOk hNoDone
    rw [← Array.forIn_toList] at hOk
    have go : ∀ (ys : List α), (∀ x ∈ ys, f x () ≠ .ok (.done ())) →
        forIn ys PUnit.unit f = .ok () → ∀ x ∈ ys, f x () = .ok (.yield ()) := by
      intro ys hND hys
      induction ys with
      | nil => intro _ hx; cases hx
      | cons y rest ih =>
          rw [List.forIn_cons] at hys
          cases hy : f y () with
          | error e => simp [hy, Bind.bind, Except.bind] at hys
          | ok step =>
              cases step with
              | done u => cases u; exact absurd hy (hND y List.mem_cons_self)
              | yield u =>
                  cases u
                  simp only [hy, Bind.bind, Except.bind] at hys
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hR
                  · exact hy
                  · exact ih (fun z hz => hND z (List.mem_cons_of_mem _ hz)) hys x hR
    intro x hx
    exact go xs.toList (fun z hz => hNoDone z (Array.mem_toList_iff.mp hz) ()) hOk x (Array.mem_toList_iff.mpr hx)
  have hForInListInv : ∀ {α : Type} {xs : List α} {f : α → PUnit → Except SymbolicError (ForInStep PUnit)},
      forIn xs PUnit.unit f = .ok () →
      (∀ x ∈ xs, ∀ u, f x u ≠ .ok (.done ())) →
      ∀ x ∈ xs, f x () = .ok (.yield ()) := by
    intro α xs f hOk hND
    induction xs with
    | nil => intro _ hx; cases hx
    | cons y rest ih =>
        rw [List.forIn_cons] at hOk
        cases hy : f y () with
        | error e => simp [hy, Bind.bind, Except.bind] at hOk
        | ok step =>
            cases step with
            | done u => cases u; exact absurd hy (hND y List.mem_cons_self ())
            | yield u =>
                cases u
                simp only [hy, Bind.bind, Except.bind] at hOk
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hR
                · exact hy
                · exact ih hOk (fun z hz => hND z (List.mem_cons_of_mem _ hz)) x hR
  have hBindOk : ∀ {α : Type} {x : Except SymbolicError α} {f : α → Except SymbolicError Unit},
      (x >>= f) = .ok () → ∃ a, x = .ok a ∧ f a = .ok () := by
    intro α x f h
    cases x with
    | error e => cases h
    | ok a => exact ⟨a, rfl, h⟩
  have ⟨u1, hOpsL, hShape⟩ := hBindOk hShape
  cases u1
  cases hCov : runtimeOperationsCover m.runtimeOperations (collectRuntimeOps m.functions) with
  | false => simp [hCov, throw, throwThe, MonadExceptOf.throw] at hShape
  | true =>
  simp only [hCov, ↓reduceIte] at hShape
  have ⟨u2, hValOps, hShape⟩ := hBindOk hShape
  cases u2
  have ⟨u3, hImpP, hShape⟩ := hBindOk hShape
  cases u3
  cases hD4 : valFirstDup? (m.imports.map (·.key)) with
  | some _ => simp [hD4, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD4] at hShape
  cases hD5 : valFirstDup? (m.imports.map fun i => (i.moduleName, i.itemName)) with
  | some _ => simp [hD5, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD5] at hShape
  cases hD6 : valFirstDup? ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)) with
  | some _ => simp [hD6, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD6] at hShape
  cases hD7 : valFirstDup? m.exports with
  | some _ => simp [hD7, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD7] at hShape
  have ⟨u4, hExpL, hShape⟩ := hBindOk hShape
  cases u4
  have hOpsWF : ∀ (ops : List RuntimeOp) (idx : Nat), validateOperations ops idx = .ok () →
      (∀ op ∈ ops, op.abiWellFormed = true) ∧ (∀ op ∈ ops, op.isClosure = false) := by
    intro ops
    induction ops with
    | nil => intro _ _; exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | cons op rest ih =>
        intro idx hV
        unfold validateOperations at hV
        cases h1 : op.abiWellFormed with
        | false => simp [h1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hV
        | true =>
            cases h2 : op.isClosure with
            | true => simp [h1, h2, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hV
            | false =>
                simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hV
                have ⟨hA, hB⟩ := ih (idx + 1) hV
                refine ⟨fun o ho => ?_, fun o ho => ?_⟩
                · rcases List.mem_cons.mp ho with rfl | hR
                  · exact h1
                  · exact hA o hR
                · rcases List.mem_cons.mp ho with rfl | hR
                  · exact h2
                  · exact hB o hR
  have hOpsClosure : ∀ op ∈ m.runtimeOperations,
      (∀ n, op.closureTarget? = some n → n ∈ m.closureDispatch) ∧
      (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors) := by
    intro op hop
    have hOne := hForInArrayInv hOpsL (by
      intro x _ _ h
      cases hCT : x.closureTarget? <;> cases hCD : x.closureDescriptor? <;>
        simp only [hCT, hCD] at h
      · simp [pure, Except.pure] at h
      · split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
      · split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
      · split at h
        · split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h) op hop
    constructor
    · intro n hn
      rw [hn] at hOne
      cases hC : (valHashSetOfArray m.closureDispatch).contains n with
      | true => exact (ecHashSetContainsIff m.closureDispatch n).mp hC
      | false => simp [hC, throw, throwThe, MonadExceptOf.throw] at hOne
    · intro d hd
      cases hCT : op.closureTarget? with
      | none =>
          rw [hCT, hd] at hOne
          cases hC : (valHashSetOfArray m.closureDescriptors).contains d with
          | true => exact (ecHashSetContainsIff m.closureDescriptors d).mp hC
          | false => simp [hC, throw, throwThe, MonadExceptOf.throw] at hOne
      | some n =>
          rw [hCT] at hOne
          cases hC1 : (valHashSetOfArray m.closureDispatch).contains n with
          | false => simp [hC1, throw, throwThe, MonadExceptOf.throw] at hOne
          | true =>
              simp only [hC1, ↓reduceIte, hd] at hOne
              cases hC2 : (valHashSetOfArray m.closureDescriptors).contains d with
              | true => exact (ecHashSetContainsIff m.closureDescriptors d).mp hC2
              | false => simp [hC2, throw, throwThe, MonadExceptOf.throw] at hOne
  have hExpIn : ∀ e ∈ m.exports, e ∈ m.functions.map (·.name) :=
    ecExportsInFunctions (ecValidateModuleParts hValid).1
  have hTailExtract : ∀ (r : Except SymbolicError Unit),
      r = .ok () →
      r = (do
        if (valFirstDup? m.initializers).isSome then
          throw (SymbolicError.invalidInitializer m.initializers[0]!)
        for initializer in m.initializers do
          let some signature := m.checkIndex.callSignature? (.declaration initializer) |
            throw (SymbolicError.invalidInitializer initializer)
          unless signature.params.isEmpty && signature.results.size == 1 do
            throw (SymbolicError.invalidInitializer initializer)
        for (global, index) in m.globals.toList.zipIdx do
          unless global.kind.valueType == global.init.valueType do
            throw (SymbolicError.invalidGlobalInitializer index)) →
      m.initializers.toList.Nodup ∧
      (∀ init ∈ m.initializers,
        ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
          sig.params.isEmpty = true ∧ sig.results.size = 1) ∧
      (∀ g ∈ m.globals, g.kind.valueType = g.init.valueType) := by
    intro r hOk hr
    rw [hr] at hOk
    simp only [Bind.bind, Except.bind] at hOk
    cases hD8 : valFirstDup? m.initializers with
    | some _ => simp [hD8, throw, throwThe, MonadExceptOf.throw] at hOk
    | none =>
        simp only [hD8, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hOk
        have ⟨u5, hInitL, hOk⟩ := hBindOk hOk
        cases u5
        refine ⟨nodup_of_firstDuplicateIndexed?_none m.initializers hD8, ?_, ?_⟩
        · intro init hinit
          have hOne := hForInArrayInv hInitL (by
            intro x _ _ h
            cases hS : m.checkIndex.callSignature? (.declaration x) with
            | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at h
            | some _ =>
                simp only [hS] at h
                split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h) init hinit
          cases hSig : m.checkIndex.callSignature? (.declaration init) with
          | none => simp [hSig, throw, throwThe, MonadExceptOf.throw] at hOne
          | some sig =>
              rw [hSig] at hOne
              cases hC : (sig.params.isEmpty && sig.results.size == 1) with
              | false => simp [hC, throw, throwThe, MonadExceptOf.throw] at hOne
              | true =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hC
                  exact ⟨sig, rfl, hC.1, hC.2⟩
        · intro g hg
          obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hg
          have hLen : idx < m.globals.toList.length := by simpa using hIdx
          have hZipLen : idx < (m.globals.toList.zipIdx).length := by simp [hIdx]
          have hMemZip : (g, idx) ∈ m.globals.toList.zipIdx := by
            have hZipAt : (m.globals.toList.zipIdx)[idx]'hZipLen = (g, idx) := by
              simp [List.getElem_zipIdx, hAt]
            rw [← hZipAt]
            exact List.getElem_mem hZipLen
          have ⟨u6, hGlobL, _⟩ := hBindOk hOk
          have hOne := hForInListInv hGlobL (by
            intro x _ _ h
            split at h <;> simp [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h) (g, idx) hMemZip
          cases hV : (g.kind.valueType == g.init.valueType) with
          | true => exact LawfulBEq.eq_of_beq hV
          | false => simp [hV, throw, throwThe, MonadExceptOf.throw] at hOne
  have hTailAll : m.initializers.toList.Nodup ∧
      (∀ init ∈ m.initializers,
        ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
          sig.params.isEmpty = true ∧ sig.results.size = 1) ∧
      (∀ g ∈ m.globals, g.kind.valueType = g.init.valueType) := by
    cases hM : m.memory with
    | none =>
        rw [hM] at hShape
        cases hDS : m.dataSegments.isEmpty with
        | false => simp [hDS, throw, throwThe, MonadExceptOf.throw] at hShape
        | true =>
            simp only [hDS, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hShape
            exact hTailExtract _ hShape rfl
    | some mem =>
        rw [hM] at hShape
        by_cases hMin : mem.pagesMin.toNat ≤ 65536
        · simp only [hMin, ↓reduceIte] at hShape
          have hFinish : ∀ (r : Except SymbolicError Unit), r = .ok () →
              r = (do
                for (segment, index) in m.dataSegments.toList.zipIdx do
                  unless segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 do
                    throw (SymbolicError.dataSegmentOutOfBounds index)
                if (valFirstDup? m.initializers).isSome then
                  throw (SymbolicError.invalidInitializer m.initializers[0]!)
                for initializer in m.initializers do
                  let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                    throw (SymbolicError.invalidInitializer initializer)
                  unless signature.params.isEmpty && signature.results.size == 1 do
                    throw (SymbolicError.invalidInitializer initializer)
                for (global, index) in m.globals.toList.zipIdx do
                  unless global.kind.valueType == global.init.valueType do
                    throw (SymbolicError.invalidGlobalInitializer index)) →
              m.initializers.toList.Nodup ∧
              (∀ init ∈ m.initializers,
                ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
                  sig.params.isEmpty = true ∧ sig.results.size = 1) ∧
              (∀ g ∈ m.globals, g.kind.valueType = g.init.valueType) := by
            intro r hOk hr
            rw [hr] at hOk
            have ⟨uD, _, hOk⟩ := hBindOk hOk
            cases uD
            exact hTailExtract _ hOk rfl
          cases hPM : mem.pagesMax with
          | none =>
              rw [hPM] at hShape
              cases hEN : mem.exportName with
              | none => rw [hEN] at hShape; exact hFinish _ hShape rfl
              | some en =>
                  rw [hEN] at hShape
                  cases hA : m.exports.any (·.toString == en) with
                  | true => simp [hA, throw, throwThe, MonadExceptOf.throw] at hShape
                  | false => simp only [hA, Bool.false_eq_true, ↓reduceIte] at hShape; exact hFinish _ hShape rfl
          | some pMax =>
              rw [hPM] at hShape
              by_cases hLim : (decide (mem.pagesMin.toNat ≤ pMax.toNat) && decide (pMax.toNat ≤ 65536)) = true
              · simp only [hLim, ↓reduceIte] at hShape
                cases hEN : mem.exportName with
                | none => rw [hEN] at hShape; exact hFinish _ hShape rfl
                | some en =>
                    rw [hEN] at hShape
                    cases hA : m.exports.any (·.toString == en) with
                    | true => simp [hA, throw, throwThe, MonadExceptOf.throw] at hShape
                    | false => simp only [hA, Bool.false_eq_true, ↓reduceIte] at hShape; exact hFinish _ hShape rfl
              · simp [hLim, throw, throwThe, MonadExceptOf.throw] at hShape
        · simp [hMin, throw, throwThe, MonadExceptOf.throw] at hShape
  have ⟨hWF, hNoClo⟩ := hOpsWF m.runtimeOperations.toList 0 hValOps
  exact ⟨nodup_of_firstDuplicateIndexed?_none _ hD1,
    nodup_of_firstDuplicateIndexed?_none _ hD2,
    nodup_of_firstDuplicateIndexed?_none _ hD3,
    hOpsClosure, rfl,
    fun op hop => hWF op (Array.mem_toList_iff.mpr hop),
    fun op hop => hNoClo op (Array.mem_toList_iff.mpr hop),
    hImpP,
    nodup_of_firstDuplicateIndexed?_none _ hD4,
    nodup_of_firstDuplicateIndexed?_none _ hD5,
    nodup_of_firstDuplicateIndexed?_none _ hD6,
    nodup_of_firstDuplicateIndexed?_none _ hD7,
    hExpIn,
    hTailAll.1, hTailAll.2.1, hLV, hTailAll.2.2, hFns⟩

/-- **Part 2B (`ResidentPanicReport.installFunctions` General Coverage):**
For ANY symbolically validated module `m` with no pre-installed memory, no data
segments, no `panicCore` external import, no collisions with the 3 panic-report
declarations (`fir_panic_report_append`, `fir_panic_report_append_bounds`,
`fir_panic_report_reset`), and no export named `"memory"`:
`ResidentPanicReport.installFunctions { capacity := floorReportBytes } m`
succeeds with `floorReportDescriptor`, producing a symbolically validated module
`installed` that preserves `imports`, `runtimeOperations`, `initializers`,
`globals`, `dataSegments`, `AllInitializersHaveCacheGuard`, appends
`appendFunction` and `resetFunction`, exports `resetName`, and installs
`ResidentRuntime.residentMemory`. -/
theorem installFunctions_ok_of_valid_no_panic
    {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hMemNone : m.memory = none)
    (hDataEmpty : m.dataSegments = #[])
    (hNoPanic : ∀ imp ∈ m.imports, imp.declaration? ≠ some `panicCore)
    (hNoResImp : ∀ imp ∈ m.imports,
      imp.declaration? ≠ some ResidentPanicReport.appendName ∧
      imp.declaration? ≠ some ResidentPanicReport.appendBoundsName ∧
      imp.declaration? ≠ some ResidentPanicReport.resetName)
    (hNoResFn : ∀ fn ∈ m.functions,
      fn.name ≠ ResidentPanicReport.appendName ∧
      fn.name ≠ ResidentPanicReport.appendBoundsName ∧
      fn.name ≠ ResidentPanicReport.resetName)
    (hNoMemExp : ∀ e ∈ m.exports, e.toString ≠ "memory") :
    let installed : Fir.Wasm.Module := {
      m with
      functions := m.functions ++
        #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor]
      exports := m.exports.push ResidentPanicReport.resetName
      memory := some ResidentRuntime.residentMemory }
    ResidentPanicReport.installFunctions { capacity := floorReportBytes } m =
      .ok (installed, floorReportDescriptor) ∧
    Fir.Wasm.validateModule installed = .ok () ∧
    (AllInitializersHaveCacheGuard m → AllInitializersHaveCacheGuard installed) := by
  dsimp only
  let installed : Fir.Wasm.Module := {
    m with
    functions := m.functions ++
      #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := m.exports.push ResidentPanicReport.resetName
    memory := some ResidentRuntime.residentMemory }
  obtain ⟨hFnNd, hCdNd, hDescNd, hOpsClosure, hCov, hOpsWF, hOpsNoClo,
    hImpPre, hImpKeyNd, hImpNameNd, hDeclNd, hExpNd, hExpIn,
    hInitNd, hInitSig, hLazyOk, hGlobOk, hFnsOk⟩ := validateModuleShape_facts hValid
  have hAppendNotInFns : ResidentPanicReport.appendName ∉ m.functions.map (·.name) := by
    intro h; obtain ⟨f, hf, hEq⟩ := Array.mem_map.mp h; exact (hNoResFn f hf).1 hEq
  have hResetNotInFns : ResidentPanicReport.resetName ∉ m.functions.map (·.name) := by
    intro h; obtain ⟨f, hf, hEq⟩ := Array.mem_map.mp h; exact (hNoResFn f hf).2.2 hEq
  have hAppendNotInImps : ResidentPanicReport.appendName ∉ m.imports.filterMap (·.declaration?) := by
    intro h; obtain ⟨imp, himp, hEq⟩ := Array.mem_filterMap.mp h; exact (hNoResImp imp himp).1 hEq
  have hResetNotInImps : ResidentPanicReport.resetName ∉ m.imports.filterMap (·.declaration?) := by
    intro h; obtain ⟨imp, himp, hEq⟩ := Array.mem_filterMap.mp h; exact (hNoResImp imp himp).2.2 hEq
  have hAppNeReset : ResidentPanicReport.appendName ≠ ResidentPanicReport.resetName := by decide
  have hValI : Fir.Wasm.validateModule installed = .ok () := by
    apply validateModule_ok_of_parts
    · show ((m.functions ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor]).map (·.name)).toList.Nodup
      simp only [Array.map_append, Array.toList_append, List.nodup_append]
      refine ⟨hFnNd, ?_, ?_⟩
      · simp [ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction, hAppNeReset]
      · intro a ha b hb hEq
        subst hEq
        simp only [Array.toList_map, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, ResidentPanicReport.appendFunction,
          ResidentPanicReport.resetFunction] at hb
        rcases hb with rfl | rfl
        · exact hAppendNotInFns (Array.mem_toList_iff.mp ha)
        · exact hResetNotInFns (Array.mem_toList_iff.mp ha)
    · exact hCdNd
    · exact hDescNd
    · exact hOpsClosure
    · show runtimeOperationsCover m.runtimeOperations
        (collectRuntimeOps (m.functions ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor])) = true
      rw [collectRuntimeOps_append_no_ops]
      · exact hCov
      · intro f hf
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact appendFunction_no_runtime_ops
        · exact resetFunction_no_runtime_ops
    · exact hOpsWF
    · exact hOpsNoClo
    · exact hImpPre
    · exact hImpKeyNd
    · exact hImpNameNd
    · show ((m.imports.filterMap (·.declaration?)) ++
        (m.functions ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor]).map (·.name)).toList.Nodup
      simp only [Array.map_append, Array.toList_append, ← List.append_assoc]
      rw [List.nodup_append]
      refine ⟨by simpa only [Array.toList_append] using hDeclNd, ?_, ?_⟩
      · simp [ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction, hAppNeReset]
      · intro a ha b hb hEq
        subst hEq
        simp only [Array.toList_map, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false, ResidentPanicReport.appendFunction,
          ResidentPanicReport.resetFunction] at hb
        simp only [List.mem_append] at ha
        rcases hb with rfl | rfl
        · rcases ha with h1 | h2
          · exact hAppendNotInImps (Array.mem_toList_iff.mp h1)
          · exact hAppendNotInFns (Array.mem_toList_iff.mp h2)
        · rcases ha with h1 | h2
          · exact hResetNotInImps (Array.mem_toList_iff.mp h1)
          · exact hResetNotInFns (Array.mem_toList_iff.mp h2)
    · show (m.exports.push ResidentPanicReport.resetName).toList.Nodup
      rw [Array.toList_push, List.nodup_append]
      refine ⟨hExpNd, by simp, ?_⟩
      intro a ha b hb hEq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb; subst hEq
      exact hResetNotInFns (hExpIn _ (Array.mem_toList_iff.mp ha))
    · intro e he
      simp only [installed, Array.mem_push] at he
      simp only [installed, Array.map_append, Array.mem_append]
      rcases he with hOld | rfl
      · exact Or.inl (hExpIn e hOld)
      · right
        simp [ResidentPanicReport.resetFunction]
    · show ResidentRuntime.residentMemory.pagesMin.toNat ≤ 65536 ∧ _
      refine ⟨by decide, fun _ h => by simp [ResidentRuntime.residentMemory] at h, ?_,
        fun _ h => by simp [installed, hDataEmpty] at h⟩
      intro expName hEN e he
      simp only [ResidentRuntime.residentMemory, Option.some.injEq] at hEN
      subst hEN
      simp only [installed, Array.mem_push] at he
      rcases he with hOld | rfl
      · exact hNoMemExp e hOld
      · exact resetName_toString_ne_memory
    · exact hInitNd
    · intro init hinit
      obtain ⟨sig, hSig, hP, hR⟩ := hInitSig init hinit
      exact ⟨sig, checkIndex_callSignature?_append_functions m installed _ rfl rfl _ _ hSig, hP, hR⟩
    · show installed.lazyCacheInitializersValid = true
      unfold Module.lazyCacheInitializersValid at hLazyOk ⊢
      simp only [Bool.and_eq_true] at hLazyOk ⊢
      refine ⟨hLazyOk.1, ?_⟩
      rw [Array.all_eq_true']
      have hOldAll := Array.all_eq_true'.mp hLazyOk.2
      intro init hinit
      have hOld := hOldAll init hinit
      cases hS : m.callSignature? (.declaration init) with
      | none => simp [hS] at hOld
      | some sig =>
          rw [hS] at hOld
          rw [callSignature?_append_functions m installed _ rfl rfl (.declaration init) sig hS]
          exact hOld
    · exact hGlobOk
    · intro f hf
      simp only [installed, Array.mem_append, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at hf
      rcases hf with hOld | rfl | rfl
      · have hCG := cacheGlobalKinds_append_functions m installed _ rfl rfl rfl hValid
        exact validateFunction_mono (m1 := m) (m2 := installed) (fun _ => rfl)
          (fun i k hk => by
            simp only [validationContext, Module.checkIndex, CheckContext.globalKinds,
              Module.globalKinds] at hk ⊢
            change (installed.cacheGlobalKinds ++ installed.globals.map (·.kind))[i]? = some k
            rw [hCG]; exact hk)
          (fun t s hs => checkIndex_callSignature?_append_functions m installed _ rfl rfl t s hs)
          (hFnsOk f hOld)
      · exact validateFunction_appendFunction (m := installed) rfl
      · exact validateFunction_resetFunction (m := installed) rfl
  have hInst : ResidentPanicReport.installFunctions { capacity := floorReportBytes } m =
      .ok (installed, floorReportDescriptor) := by
    unfold ResidentPanicReport.installFunctions rprValidateInput rprValidateOutput
    rw [hValid, hDataEmpty, place_floorReportBytes_empty]
    have hMemAll : m.memory.all (· == ResidentRuntime.residentMemory) = true := by
      rw [hMemNone]; rfl
    have hNoPanicStep : rprInstallPanic m = .ok m := by
      unfold rprInstallPanic
      have hFind : m.imports.find? (·.declaration? == some ResidentPanicReport.panicFunction.name) = none := by
        rw [Array.find?_eq_none]
        intro imp himp hEq
        exact hNoPanic imp himp (beq_iff_eq.mp hEq)
      simp [hFind, pure, Except.pure]
    rw [hMemAll]
    dsimp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
    simp only [↓reduceIte]
    rw [forIn_list_except_ok (h := by
      intro nm hnm
      have hNoI : m.imports.any (·.declaration? == some nm) = false := by
        cases hA : m.imports.any (·.declaration? == some nm) with
        | false => rfl
        | true =>
            obtain ⟨i, _, hi, hEq⟩ := Array.any_iff_exists.mp hA
            have hDecl := beq_iff_eq.mp hEq.2
            have hMemI := Array.getElem_mem hEq.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
            rcases hnm with rfl | rfl | rfl
            · exact absurd hDecl (hNoResImp _ hMemI).1
            · exact absurd hDecl (hNoResImp _ hMemI).2.1
            · exact absurd hDecl (hNoResImp _ hMemI).2.2
      have hNoF : m.functions.any (·.name == nm) = false := by
        cases hA : m.functions.any (·.name == nm) with
        | false => rfl
        | true =>
            obtain ⟨i, _, hi, hEq⟩ := Array.any_iff_exists.mp hA
            have hName := beq_iff_eq.mp hEq.2
            have hMemF := Array.getElem_mem hEq.1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
            rcases hnm with rfl | rfl | rfl
            · exact absurd hName (hNoResFn _ hMemF).1
            · exact absurd hName (hNoResFn _ hMemF).2.1
            · exact absurd hName (hNoResFn _ hMemF).2.2
      simp [hNoI, hNoF])]
    dsimp only
    rw [hNoPanicStep]
    change (Except.map (fun _ => installed)
      ((Fir.Wasm.validateModule installed).mapError ResidentPanicReport.Error.invalidOutput) >>=
      fun v => Except.ok (v, floorReportDescriptor)) = .ok (installed, floorReportDescriptor)
    rw [hValI]
    rfl
  refine ⟨hInst, hValI, ?_⟩
  intro hGuard name hInit fn hFn hFnName
  simp only [Array.mem_append, List.mem_toArray, List.mem_cons,
    List.not_mem_nil, or_false] at hFn
  rcases hFn with hOld | rfl | rfl
  · exact hGuard name hInit fn hOld hFnName
  · exfalso
    have hIn : name ∈ m.functions.map (·.name) ∨ name ∈ m.imports.filterMap (·.declaration?) := by
      obtain ⟨sig, hSig, _, _⟩ := hInitSig name hInit
      by_cases h1 : name ∈ m.imports.filterMap (·.declaration?)
      · exact Or.inr h1
      · left
        have hNoImp : m.imports.find? (·.declaration? == some name) = none := by
          rw [Array.find?_eq_none]
          intro imp himp hEq
          exact h1 (Array.mem_filterMap.mpr ⟨imp, himp, beq_iff_eq.mp hEq⟩)
        have hOldAll : ∀ x ∈ m.initializers, (m.callSignature? (.declaration x)).isSome = true := by
          unfold Module.lazyCacheInitializersValid at hLazyOk
          simp only [Bool.and_eq_true] at hLazyOk
          intro x hx
          have h := Array.all_eq_true'.mp hLazyOk.2 x hx
          cases hC : m.callSignature? (.declaration x) with
          | none => simp [hC] at h
          | some _ => rfl
        have hSome := hOldAll name hInit
        simp only [Module.callSignature?, hNoImp] at hSome
        cases hF : m.functions.find? (·.name == name) with
        | none => simp [hF] at hSome
        | some f0 =>
            have hMemF0 := Array.mem_of_find?_eq_some hF
            have hEqF0 : f0.name = name := beq_iff_eq.mp (Array.find?_some (p := fun (x : Function) => x.name == name) hF)
            exact Array.mem_map.mpr ⟨f0, hMemF0, hEqF0⟩
    rw [← hFnName] at hIn
    rcases hIn with hF | hI
    · exact hAppendNotInFns hF
    · exact hAppendNotInImps hI
  · exfalso
    have hIn : name ∈ m.functions.map (·.name) ∨ name ∈ m.imports.filterMap (·.declaration?) := by
      by_cases h1 : name ∈ m.imports.filterMap (·.declaration?)
      · exact Or.inr h1
      · left
        have hNoImp : m.imports.find? (·.declaration? == some name) = none := by
          rw [Array.find?_eq_none]
          intro imp himp hEq
          exact h1 (Array.mem_filterMap.mpr ⟨imp, himp, beq_iff_eq.mp hEq⟩)
        have hOldAll : ∀ x ∈ m.initializers, (m.callSignature? (.declaration x)).isSome = true := by
          unfold Module.lazyCacheInitializersValid at hLazyOk
          simp only [Bool.and_eq_true] at hLazyOk
          intro x hx
          have h := Array.all_eq_true'.mp hLazyOk.2 x hx
          cases hC : m.callSignature? (.declaration x) with
          | none => simp [hC] at h
          | some _ => rfl
        have hSome := hOldAll name hInit
        simp only [Module.callSignature?, hNoImp] at hSome
        cases hF : m.functions.find? (·.name == name) with
        | none => simp [hF] at hSome
        | some f0 =>
            have hMemF0 := Array.mem_of_find?_eq_some hF
            have hEqF0 : f0.name = name := beq_iff_eq.mp (Array.find?_some (p := fun (x : Function) => x.name == name) hF)
            exact Array.mem_map.mpr ⟨f0, hMemF0, hEqF0⟩
    rw [← hFnName] at hIn
    rcases hIn with hF | hI
    · exact hResetNotInFns hF
    · exact hResetNotInImps hI

private theorem prepare_fn_names_and_exports_binary (m : Fir.Wasm.Module)
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    (∀ fn ∈ (BinaryNames.prepare m).functions, ∃ fn0 ∈ m.functions, fn.name = binaryName fn0.name) ∧
    (∀ e ∈ (BinaryNames.prepare m).exports, ∃ n, e = binaryName n) ∧
    (∀ imp ∈ (BinaryNames.prepare m).imports, ∀ n, imp.declaration? = some n →
      ∃ imp0 ∈ m.imports, imp0.declaration? = some n) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hExpIn, _, _, _, _, _⟩ := validateModuleShape_facts hValid
  have hReg : ∀ (fns : List Function) (acc : Std.HashMap Name Name) (fn : Function),
      fn ∈ fns →
      (∀ k v, acc[k]? = some v → v = binaryName k) →
      let tbl := fns.foldl bnRegister acc
      (tbl[fn.name]?.getD fn.name) = binaryName fn.name := by
    intro fns acc fn hfn hAcc
    have hPres : ∀ (xs : List Function) (t : Std.HashMap Name Name) (k : Name),
        (∀ x v, t[x]? = some v → v = binaryName x) →
        (t[k]?.getD k = binaryName k → ((xs.foldl bnRegister t)[k]?.getD k) = binaryName k) := by
      intro xs t k ht hk
      induction xs generalizing t with
      | nil => exact hk
      | cons g rest ih =>
          simp only [List.foldl_cons]
          apply ih
          · intro x v hv
            unfold bnRegister at hv
            split at hv
            · exact ht x v hv
            · rw [Std.HashMap.getElem?_insert] at hv
              split at hv
              · next heq =>
                  have := beq_iff_eq.mp heq
                  subst this; exact (Option.some.inj hv).symm
              · exact ht x v hv
          · unfold bnRegister
            by_cases hP : binaryPlain g.name = true
            · rw [ite_eq_left hP]; exact hk
            · rw [ite_eq_right hP, Std.HashMap.getElem?_insert]
              split
              · next heq =>
                  have := beq_iff_eq.mp heq
                  subst this; rfl
              · exact hk
    induction fns generalizing acc with
    | nil => cases hfn
    | cons g rest ih =>
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hfn with rfl | hR
        · apply hPres rest (bnRegister acc fn) fn.name
          · intro x v hv
            unfold bnRegister at hv
            split at hv
            · exact hAcc x v hv
            · rw [Std.HashMap.getElem?_insert] at hv
              split at hv
              · next heq => have := beq_iff_eq.mp heq; subst this; exact (Option.some.inj hv).symm
              · exact hAcc x v hv
          · unfold bnRegister binaryName
            by_cases hP : binaryPlain fn.name = true
            · rw [ite_eq_left hP, ite_eq_left hP]
              cases hGet : acc[fn.name]? with
              | none => rfl
              | some v =>
                  have hv := hAcc fn.name v hGet
                  rw [hv]; unfold binaryName; rw [ite_eq_left hP]; rfl
            · rw [ite_eq_right hP, ite_eq_right hP, Std.HashMap.getElem?_insert_self]
              rfl
        · apply ih (bnRegister acc g) hR
          intro x v hv
          unfold bnRegister at hv
          split at hv
          · exact hAcc x v hv
          · rw [Std.HashMap.getElem?_insert] at hv
            split at hv
            · next heq => have := beq_iff_eq.mp heq; subst this; exact (Option.some.inj hv).symm
            · exact hAcc x v hv
  have hPlainOfEmpty : (bnTable m).isEmpty = true → ∀ fn ∈ m.functions, binaryPlain fn.name = true := by
    intro hEmp fn hfn
    have hTbl : ∀ (fns : List Function) (acc : Std.HashMap Name Name),
        (fns.foldl bnRegister acc).isEmpty = true →
        acc.isEmpty = true ∧ ∀ g ∈ fns, binaryPlain g.name = true := by
      intro fns
      induction fns with
      | nil => intro acc h; exact ⟨h, fun _ hMem => by cases hMem⟩
      | cons g rest ih =>
          intro acc h
          simp only [List.foldl_cons] at h
          have ⟨h1, h2⟩ := ih (bnRegister acc g) h
          unfold bnRegister at h1
          by_cases hP : binaryPlain g.name = true
          · rw [ite_eq_left hP] at h1
            refine ⟨h1, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hR
            · exact hP
            · exact h2 x hR
          · rw [ite_eq_right hP] at h1
            simp [Std.HashMap.isEmpty_insert] at h1
    unfold bnTable at hEmp
    rw [← Array.foldl_toList] at hEmp
    exact (hTbl m.functions.toList {} hEmp).2 fn (Array.mem_toList_iff.mpr hfn)
  unfold BinaryNames.prepare
  by_cases hE : ((bnTable m).isEmpty && m.functions.all bnFunctionLocalsPlain) = true
  · rw [ite_eq_left hE]
    have hPl := hPlainOfEmpty (Bool.and_eq_true _ _ |>.mp hE).1
    refine ⟨?_, ?_, fun imp himp _ _ => ⟨imp, himp, ‹_›⟩⟩
    · intro fn hfn
      exact ⟨fn, hfn, by unfold binaryName; rw [ite_eq_left (hPl fn hfn)]⟩
    · intro e he
      obtain ⟨fn, hfn, hName⟩ := Array.mem_map.mp (hExpIn e he)
      subst hName
      exact ⟨fn.name, by unfold binaryName; rw [ite_eq_left (hPl fn hfn)]⟩
  · rw [ite_eq_right hE]
    refine ⟨?_, ?_, ?_⟩
    · intro fn hfn
      obtain ⟨fn0, hfn0, rfl⟩ := Array.mem_map.mp hfn
      refine ⟨fn0, hfn0, ?_⟩
      unfold bnTable
      rw [← Array.foldl_toList]
      exact hReg m.functions.toList {} fn0 (Array.mem_toList_iff.mpr hfn0) (fun _ _ h => by simp at h)
    · intro e he
      obtain ⟨e0, he0, rfl⟩ := Array.mem_map.mp he
      obtain ⟨fn0, hfn0, hName⟩ := Array.mem_map.mp (hExpIn e0 he0)
      subst hName
      refine ⟨fn0.name, ?_⟩
      unfold bnTable
      rw [← Array.foldl_toList]
      exact hReg m.functions.toList {} fn0 (Array.mem_toList_iff.mpr hfn0) (fun _ _ h => by simp at h)
    · intro imp himp n hn
      obtain ⟨imp0, himp0, rfl⟩ := Array.mem_map.mp himp
      cases hK : imp0.key with
      | runtime op =>
          simp [hK, Import.declaration?] at hn
      | external ext =>
          simp only [Import.declaration?, hK] at hn
          exact ⟨imp0, himp0, by simp [Import.declaration?, hK]; exact Option.some.inj hn⟩

private theorem residentFamilies_none_panic_report :
    (ResidentLinker.residentFamilies.all fun (names, _) =>
      names.toList.all fun n =>
        n != ResidentPanicReport.appendName &&
        n != ResidentPanicReport.appendBoundsName &&
        n != ResidentPanicReport.resetName) = true := by
  decide

private theorem residentExtern_ne_panic_report_names {d : Spec.Decl}
    (hRes : Fir.Compiler.Contract.residentExtern d = true) :
    d.name ≠ ResidentPanicReport.appendName ∧
    d.name ≠ ResidentPanicReport.appendBoundsName ∧
    d.name ≠ ResidentPanicReport.resetName := by
  unfold Fir.Compiler.Contract.residentExtern at hRes
  cases hImp : Fir.Wasm.externalImport d with
  | error _ => simp [hImp] at hRes
  | ok imp =>
      simp only [hImp] at hRes
      have hMem : ∃ family ∈ ResidentLinker.residentFamilies, d.name ∈ family.1.toList := by
        unfold ResidentLinker.implements at hRes
        cases hRS : ResidentLinker.residentSignature? d.name with
        | none => rw [hRS] at hRes; cases hRes
        | some s =>
            unfold ResidentLinker.residentSignature? at hRS
            cases hMath : ExternalRuntime.mathDeclarations.contains d.name with
            | true => rw [hMath] at hRS; cases hRS
            | false =>
                rw [hMath] at hRS
                simp only [Bool.false_eq_true, ↓reduceIte] at hRS
                have go : ∀ (xs : List (Array Name × (Name → Option Signature))),
                    (xs.findSome? fun (names, signature?) =>
                      if names.contains d.name then signature? d.name else none) = some s →
                    ∃ x ∈ xs, (if x.1.contains d.name then x.2 d.name else none) = some s := by
                  intro xs
                  induction xs with
                  | nil => intro h; cases h
                  | cons x rest ih =>
                      intro h
                      simp only [List.findSome?_cons] at h
                      cases hx : (if x.1.contains d.name then x.2 d.name else none) with
                      | some s' => rw [hx] at h; cases h; exact ⟨x, List.mem_cons_self, hx⟩
                      | none =>
                          rw [hx] at h
                          obtain ⟨y, hy, hys⟩ := ih h
                          exact ⟨y, List.mem_cons_of_mem _ hy, hys⟩
                obtain ⟨fam, hFamMem, hFamSig⟩ := go ResidentLinker.residentFamilies hRS
                cases hc : fam.1.contains d.name with
                | false => rw [hc] at hFamSig; cases hFamSig
                | true => exact ⟨fam, hFamMem, Array.mem_toList_iff.mpr (Array.mem_of_contains_eq_true hc)⟩
      obtain ⟨fam, hFamMem, hInFam⟩ := hMem
      have hAllFam := List.all_eq_true.mp residentFamilies_none_panic_report fam hFamMem
      have hOne := List.all_eq_true.mp hAllFam d.name hInFam
      simp only [Bool.and_eq_true, bne_iff_ne] at hOne
      exact ⟨hOne.1.1, hOne.1.2, hOne.2⟩

/-- **Part 2B (`installFunctions` + `CachedExport.route` for every `Accepted ∧ binaryBackend.Supported` program):**
Composes `EncodeCoverage.prepared_then_routed_ok_of_accepted`,
`installFunctions_ok_of_valid_no_panic`, and `RoutedCoverage.route_ok_of_valid_and_guard`:
for EVERY `Accepted`, `binaryBackend.Supported` module (without a `panicCore`
external import, and with `NoErasedCachedCalls`, `DirectErasedJumpsProgram`,
`NoApplyNameCollision`), the first two stages of `ResidentPanicReport.link`
(`installFunctions` and `CachedExport.route`) ALWAYS succeed and preserve
symbolic validation and export readiness! -/
theorem installFunctions_and_route_ok_of_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true)
    (hNoPanicDecl : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → d.name ≠ `panicCore)
    (_hNoErased : NoErasedCachedCalls m.program)
    (_hDirect : DirectErasedJumpsProgram m.program)
    (_hNoApply : NoApplyNameCollision m.program) :
    ∃ raw lowered installed routed,
      Fir.Wasm.lower m.program = .ok raw ∧
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok lowered ∧
      let prepared := BinaryNames.prepare lowered
      ResidentPanicReport.installFunctions { capacity := floorReportBytes } prepared =
        .ok (installed, floorReportDescriptor) ∧
      Fir.Wasm.validateModule installed = .ok () ∧
      AllInitializersHaveCacheGuard installed ∧
      CachedExport.route installed
        ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
          ResidentPanicReport.resetName) = .ok routed ∧
      Fir.Wasm.validateModule routed = .ok () ∧
      (∀ e ∈ entries,
        binaryName e ∈ routed.exports ∧
        ∃ fn ∈ routed.functions, fn.name = binaryName e) := by
  obtain ⟨raw, lowered, preRouted, hLow, hTail, hValP, hGuardP, hPreRoute, _, hPreExp, _⟩ :=
    EncodeCoverage.prepared_then_routed_ok_of_accepted hAcc hSup hResExt
  have hValLow : Fir.Wasm.validateModule lowered = .ok () := by
    have hNames := Coverage.accepted_program_names_unique hAcc
    obtain ⟨_, l', _, _, hT', hVL'⟩ :=
      GeneralCoverage.lowerWithTailCalls_ok_of_supported hSup.1 hNames
    have : l' = lowered := Except.ok.inj (hT'.symm.trans hTail)
    subst this; exact hVL'
  have ⟨hLowMem, hLowData, _⟩ := lowerWithTailCalls_memory_data_globals hTail
  have ⟨hPrepMem, hPrepData, _⟩ := prepare_preserves_memory_data_globals lowered
  have ⟨hPrepFnsBin, hPrepExpsBin, hPrepImpsBack⟩ := prepare_fn_names_and_exports_binary lowered hValLow
  have ⟨raw', hLow', hTailImp, _, _, _, _⟩ := Coverage.lowerWithTailCalls_preserves_module_tables hTail
  have hRawEq : raw' = raw := Except.ok.inj (hLow'.symm.trans hLow)
  subst raw'
  obtain ⟨_, extRows, _, hExtRowsOk, _, _, hRawMod⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  have hImpSource : ∀ imp0 ∈ lowered.imports, ∀ n, imp0.declaration? = some n →
      ∃ d ∈ m.program.decls, ∃ attr, d.value = .extern attr ∧ d.name = n := by
    intro imp0 himp0 n hn
    rw [hTailImp, hRawMod] at himp0
    simp only [Fir.Wasm.loweredModule, Array.mem_append] at himp0
    rcases himp0 with hRt | hExt
    · obtain ⟨_, _, rfl⟩ := Array.mem_mapIdx.mp hRt
      simp [Fir.Wasm.runtimeImport, Import.declaration?] at hn
    · have ⟨hRev, _⟩ := ecArrayFilterMapMInv hExtRowsOk
      obtain ⟨d, hdMem, hRowOk⟩ := hRev imp0 hExt
      unfold Fir.Wasm.externalDeclarationRow at hRowOk
      cases hVal : d.value with
      | code _ => simp [hVal, pure, Except.pure] at hRowOk
      | extern attr =>
          simp only [hVal, pure, Except.pure] at hRowOk
          cases hEI : Fir.Wasm.externalImport d with
          | error _ => simp [hEI] at hRowOk
          | ok eimp =>
              simp only [hEI, Except.ok.injEq, Option.some.injEq] at hRowOk
              subst hRowOk
              unfold Fir.Wasm.externalImport at hEI
              simp only [Bind.bind, Except.bind, pure, Except.pure] at hEI
              cases hSig : ({ params := d.params.map (·.type), result := d.type } : Fir.Wasm.ExternalTypes).signature with
              | error _ => simp [hSig] at hEI
              | ok sig =>
                  simp only [hSig, Except.ok.injEq] at hEI
                  subst hEI
                  simp only [Import.declaration?, Option.some.injEq] at hn
                  exact ⟨d, hdMem, attr, hVal, hn⟩
  have hInstAll := installFunctions_ok_of_valid_no_panic
    (m := BinaryNames.prepare lowered)
    hValP (hPrepMem.trans hLowMem) (hPrepData.trans hLowData)
    (fun imp himp hEq => by
      obtain ⟨imp0, himp0, hDecl0⟩ := hPrepImpsBack imp himp `panicCore hEq
      obtain ⟨d, hd, attr, hVal, hNm⟩ := hImpSource imp0 himp0 `panicCore hDecl0
      exact hNoPanicDecl d hd attr hVal hNm)
    (fun imp himp => by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨imp0, himp0, hD⟩ := hPrepImpsBack imp himp _ h
        obtain ⟨d, hd, attr, hVal, hNm⟩ := hImpSource imp0 himp0 _ hD
        exact (residentExtern_ne_panic_report_names (hResExt d hd attr hVal)).1 hNm
      · obtain ⟨imp0, himp0, hD⟩ := hPrepImpsBack imp himp _ h
        obtain ⟨d, hd, attr, hVal, hNm⟩ := hImpSource imp0 himp0 _ hD
        exact (residentExtern_ne_panic_report_names (hResExt d hd attr hVal)).2.1 hNm
      · obtain ⟨imp0, himp0, hD⟩ := hPrepImpsBack imp himp _ h
        obtain ⟨d, hd, attr, hVal, hNm⟩ := hImpSource imp0 himp0 _ hD
        exact (residentExtern_ne_panic_report_names (hResExt d hd attr hVal)).2.2 hNm)
    (fun fn hfn => by
      obtain ⟨fn0, _, hEq⟩ := hPrepFnsBin fn hfn
      rw [hEq]
      refine ⟨fun h => simple_fir_name_ne_binaryName fn0.name "panic_report_append" h,
              fun h => simple_fir_name_ne_binaryName fn0.name "panic_report_append_bounds" h,
              fun h => simple_fir_name_ne_binaryName fn0.name "panic_report_reset" h⟩)
    (fun e he => by
      obtain ⟨n, rfl⟩ := hPrepExpsBin e he
      exact binaryName_ne_memory_str n)
  let installed : Fir.Wasm.Module := {
    BinaryNames.prepare lowered with
    functions := (BinaryNames.prepare lowered).functions ++
      #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := (BinaryNames.prepare lowered).exports.push ResidentPanicReport.resetName
    memory := some ResidentRuntime.residentMemory }
  have hInst : ResidentPanicReport.installFunctions { capacity := floorReportBytes }
      (BinaryNames.prepare lowered) = .ok (installed, floorReportDescriptor) := hInstAll.1
  have hValI : Fir.Wasm.validateModule installed = .ok () := hInstAll.2.1
  have hGuardI : AllInitializersHaveCacheGuard installed := hInstAll.2.2 hGuardP
  obtain ⟨routed, hRoute, hValR⟩ :=
    RoutedCoverage.route_ok_of_valid_and_guard
      (entries := (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName)
      hValI hGuardI
  have hPreMeta := RoutedCoverage.route_preserves_metadata hPreRoute
  have hRouteMeta := RoutedCoverage.route_preserves_metadata hRoute
  refine ⟨raw, lowered, installed, routed, hLow, hTail, hInst, hValI, hGuardI, hRoute, hValR, ?_⟩
  intro e he
  obtain ⟨hBEPreExp, fPre, hFPre, hFPreName⟩ := hPreExp e he
  have hBEPrepExp : binaryName e ∈ (BinaryNames.prepare lowered).exports := by
    rw [hPreMeta.2.1] at hBEPreExp; exact hBEPreExp
  have hBEInstExp : binaryName e ∈ installed.exports := by
    simp [installed, Array.mem_push, hBEPrepExp]
  have hBERoutedExp : binaryName e ∈ routed.exports := by
    rw [hRouteMeta.2.1]; exact hBEInstExp
  have hBEInstFn : ∃ fn ∈ installed.functions, fn.name = binaryName e := by
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hExpInI, _, _, _, _, _⟩ := validateModuleShape_facts hValI
    obtain ⟨fn, hfn, hNm⟩ := Array.mem_map.mp (hExpInI (binaryName e) hBEInstExp)
    exact ⟨fn, hfn, hNm⟩
  obtain ⟨fnI, hFnI, hFnIName⟩ := hBEInstFn
  obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hFnI
  obtain ⟨hIdx', hRName, _, _⟩ := hRouteMeta.2.2.2.2.2 idx hIdx
  exact ⟨hBERoutedExp, routed.functions[idx]'hIdx', Array.getElem_mem hIdx', by rw [hRName, hAt, hFnIName]⟩

/-! ## Part 1B: Fixed Regressions for Gap 2 (`projectionOffsetOverflow`) -/

/-- Regression program for Gap 2a (`bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
`main (p : object, borrow := true) : uint32 := let v : tobject := .oproj (2^30) p; let r : uint32 := .lit (.uint32 0); return r`.
Rejected by `WasmSupported` because `headerBytes + objectSlotBytes * 2^30 = 4294967328 ≥ UInt32.size`. -/
def bigOprojCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let v : FVarId := ⟨`v⟩
  let r : FVarId := ⟨`r⟩
  let letV : LCNF.LetDecl .impure :=
    { fvarId := v, binderName := `v, type := LCNF.ImpureType.tobject, value := .oproj (2 ^ 30) p }
  let letR : LCNF.LetDecl .impure :=
    { fvarId := r, binderName := `r, type := LCNF.ImpureType.uint32, value := .lit (.uint32 0) }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint32
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := true }]
    value := .code (.let letV (.let letR (.return r)))
    inlineAttr? := none }

def bigOprojCounterexampleProgram : ImpureProgram :=
  { decls := #[bigOprojCounterexampleDecl] }

def bigOprojCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram bigOprojCounterexampleProgram

/-- Regression program for Gap 2b (`bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
`main (p : object, borrow := true) : uint8 := let b : uint8 := .sproj (2^30) 0 p; return b`.
Rejected by `WasmSupported` because `headerBytes + objectSlotBytes * 2^30 + 0 = 4294967328 ≥ UInt32.size`. -/
def bigSprojCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let b : FVarId := ⟨`b⟩
  let letB : LCNF.LetDecl .impure :=
    { fvarId := b, binderName := `b, type := LCNF.ImpureType.uint8, value := .sproj (2 ^ 30) 0 p }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint8
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := true }]
    value := .code (.let letB (.return b))
    inlineAttr? := none }

def bigSprojCounterexampleProgram : ImpureProgram :=
  { decls := #[bigSprojCounterexampleDecl] }

def bigSprojCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram bigSprojCounterexampleProgram

/-- Regression program for Gap 2c (`bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
`.oset` with index `2^30` (`headerBytes + objectSlotBytes * 2^30 = 4294967328 ≥ UInt32.size`). -/
def bigOsetCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let r : FVarId := ⟨`r⟩
  let letR : LCNF.LetDecl .impure :=
    { fvarId := r, binderName := `r, type := LCNF.ImpureType.uint32, value := .lit (.uint32 0) }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint32
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := false }]
    value := .code (.oset p (2 ^ 30) .erased (.let letR (.return r)))
    inlineAttr? := none }

def bigOsetCounterexampleProgram : ImpureProgram :=
  { decls := #[bigOsetCounterexampleDecl] }

def bigOsetCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram bigOsetCounterexampleProgram

/-- Regression program for Gap 2d (`bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):
`.sset` with width `2^30` and offset `0` (`headerBytes + objectSlotBytes * 2^30 + 0 = 4294967328 ≥ UInt32.size`). -/
def bigSsetCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let b : FVarId := ⟨`b⟩
  let letB : LCNF.LetDecl .impure :=
    { fvarId := b, binderName := `b, type := LCNF.ImpureType.uint8, value := .lit (.uint8 0) }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint8
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := false }]
    value := .code (.let letB (.sset p (2 ^ 30) 0 b LCNF.ImpureType.uint8 (.return b)))
    inlineAttr? := none }

def bigSsetCounterexampleProgram : ImpureProgram :=
  { decls := #[bigSsetCounterexampleDecl] }

def bigSsetCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram bigSsetCounterexampleProgram

private theorem main_toString : (`main : Name).toString = "main" := by
  have hNoEsc : nameNeedsNoEscape "main" (by decide +kernel) = true := by
    unfold nameNeedsNoEscape
    have h2 : (Lean.isIdFirst ("main").front &&
        (("main").toRawSubstring.drop 1).all Lean.isIdRest) = true := by
      simp only [Bool.and_eq_true]
      refine ⟨by decide +kernel, ?_⟩
      simp only [Substring.Raw.all]
      have hList : (("main").toRawSubstring.drop 1).toSlice?.get!.copy.toList =
          "ain".toList := by decide +kernel
      simp [hList]; decide
    rw [h2, Bool.or_true]
  have hEscPart : Name.escapePart "main" false = some "main" := by
    unfold Name.escapePart
    rw [dite_eq_left (by decide +kernel)]
    simp only [hNoEsc, Bool.not_false, Bool.true_and, ↓reduceIte]
  unfold Name.toString Name.toStringWithToken Name.toStringWithSep
  simp only [nameMaybeEscape]
  split
  · rw [hEscPart]; rfl
  · rfl

private theorem main_binaryPlain : binaryPlain `main = true := by
  unfold binaryPlain ordinary
  rw [main_toString]
  have hNoDot : ∀ c ∈ ("main").toList, c ≠ '.' := by decide +kernel
  have hRead : symReadOrdinary "main" = `main := by
    unfold symReadOrdinary String.splitOn
    rw [ite_eq_right (by decide)]
    rw [splitOnAux_no_dot hNoDot 0]
    have hNat : ("main").toNat? = none := by
      simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat]
    simp [hNat]
  have h1 : "main".startsWith "#fir$" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide +kernel
  have h2 : "main".startsWith "fir_" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide +kernel
  have h3 : "main".startsWith "_fir_" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide +kernel
  simp [hRead, h1, h2, h3]

private theorem simple_id_toString (s : String) (hNE : s.utf8ByteSize > 0)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList).all Lean.isIdRest = true) :
    (Name.mkSimple s).toString = s := by
  have hNoEsc : nameNeedsNoEscape s hNE = true := by
    unfold nameNeedsNoEscape
    have h2 : (Lean.isIdFirst s.front && (s.toRawSubstring.drop 1).all Lean.isIdRest) = true := by
      simp only [Bool.and_eq_true, hFirst, true_and]
      simp only [Substring.Raw.all]
      simpa using hRest
    rw [h2, Bool.or_true]
  have hEscPart : Name.escapePart s false = some s := by
    unfold Name.escapePart
    rw [dite_eq_left hNE]
    simp only [hNoEsc, Bool.not_false, Bool.true_and, ↓reduceIte]
  unfold Name.mkSimple Name.toString Name.toStringWithToken Name.toStringWithSep
  simp only [nameMaybeEscape]
  split
  · rw [hEscPart]; rfl
  · rfl

private theorem simple_binaryLocalPlain (s : String)
    (hToStr : (Name.mkSimple s).toString = s)
    (hNoDot : ∀ c ∈ s.toList, c ≠ '.')
    (hNotNat : s.toNat? = none)
    (hNotEsc : s.startsWith "#fir$" = false)
    (hNotFir : s.startsWith "_fir_" = false)
    (hNotInl : s.startsWith "inline" = false) :
    binaryLocalPlain (Name.mkSimple s) = true := by
  unfold binaryLocalPlain ordinary
  rw [hToStr]
  have hRead : symReadOrdinary s = Name.mkSimple s := by
    unfold symReadOrdinary String.splitOn
    rw [ite_eq_right (by decide)]
    rw [splitOnAux_no_dot hNoDot 0]
    simp [hNotNat, Name.mkSimple]
  simp [hRead, hNotEsc, hNotFir, hNotInl]

private theorem p_binaryLocalPlain : binaryLocalPlain `p = true :=
  simple_binaryLocalPlain "p"
    (simple_id_toString "p" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem u_binaryLocalPlain : binaryLocalPlain `u = true :=
  simple_binaryLocalPlain "u"
    (simple_id_toString "u" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem v_binaryLocalPlain : binaryLocalPlain `v = true :=
  simple_binaryLocalPlain "v"
    (simple_id_toString "v" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem r_binaryLocalPlain : binaryLocalPlain `r = true :=
  simple_binaryLocalPlain "r"
    (simple_id_toString "r" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem r0_binaryLocalPlain : binaryLocalPlain `r0 = true :=
  simple_binaryLocalPlain "r0"
    (simple_id_toString "r0" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem r1_binaryLocalPlain : binaryLocalPlain `r1 = true :=
  simple_binaryLocalPlain "r1"
    (simple_id_toString "r1" (by decide) (by decide) (by decide +kernel))
    (by decide +kernel) (by simp [String.toNat?, String.Slice.toNat?, String.Slice.isNat])
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)
    (by rw [String.startsWith_string_eq_false_iff]; decide +kernel)

private theorem callSiteRewritesForStep_runtime_getTag (s : ResidentLinker.Step) :
    (rlCallSiteRewritesForStep s).all (fun r =>
      match r.target with | .runtime ro => ro == .getTag | .declaration _ => true) = true := by
  cases s <;> (unfold rlCallSiteRewritesForStep; decide +kernel)

/-- **Positive Regression (Gap 2a FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):**
`WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`) rejects
`.oproj (2^30)` whose byte offset `4294967328 ≥ UInt32.size`. -/
theorem bigOprojCounterexample_rejected {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    ¬ WasmSupported bigOprojCounterexampleProgram ∧
    ¬ (binaryBackend lookupExport).Supported bigOprojCounterexampleModule.program #[`main] := by
  have hNotSup : ¬ WasmSupported bigOprojCounterexampleProgram := by
    intro hSup
    have hDecl : supportedDecl bigOprojCounterexampleProgram bigOprojCounterexampleDecl = true := by
      unfold WasmSupported supportedProgram at hSup
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hSup
      exact hSup.1.1 bigOprojCounterexampleDecl (by simp [bigOprojCounterexampleProgram])
    cases hHyg : ImpureHygiene.declHygienic bigOprojCounterexampleDecl with
    | false => simp [supportedDecl, hHyg] at hDecl
    | true =>
        have hF : supportedDecl bigOprojCounterexampleProgram bigOprojCounterexampleDecl = false := by
          simp only [supportedDecl, hHyg]
          decide +kernel
        rw [hF] at hDecl; cases hDecl
  exact ⟨hNotSup, fun h => hNotSup h.1.1⟩

/-- **Positive Regression (Gap 2b FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):**
`WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`) rejects
`.sproj (2^30) 0` whose byte offset `4294967328 ≥ UInt32.size`. -/
theorem bigSprojCounterexample_rejected {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    ¬ WasmSupported bigSprojCounterexampleProgram ∧
    ¬ (binaryBackend lookupExport).Supported bigSprojCounterexampleModule.program #[`main] := by
  have hNotSup : ¬ WasmSupported bigSprojCounterexampleProgram := by
    intro hSup
    have hDecl : supportedDecl bigSprojCounterexampleProgram bigSprojCounterexampleDecl = true := by
      unfold WasmSupported supportedProgram at hSup
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hSup
      exact hSup.1.1 bigSprojCounterexampleDecl (by simp [bigSprojCounterexampleProgram])
    cases hHyg : ImpureHygiene.declHygienic bigSprojCounterexampleDecl with
    | false => simp [supportedDecl, hHyg] at hDecl
    | true =>
        have hF : supportedDecl bigSprojCounterexampleProgram bigSprojCounterexampleDecl = false := by
          simp only [supportedDecl, hHyg]
          decide +kernel
        rw [hF] at hDecl; cases hDecl
  exact ⟨hNotSup, fun h => hNotSup h.1.1⟩

/-- **Positive Regression (Gap 2c FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):**
`WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`) rejects
`.oset _ (2^30)` whose byte offset `4294967328 ≥ UInt32.size`. -/
theorem bigOsetCounterexample_rejected {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    ¬ WasmSupported bigOsetCounterexampleProgram ∧
    ¬ (binaryBackend lookupExport).Supported bigOsetCounterexampleModule.program #[`main] := by
  have hNotSup : ¬ WasmSupported bigOsetCounterexampleProgram := by
    intro hSup
    have hDecl : supportedDecl bigOsetCounterexampleProgram bigOsetCounterexampleDecl = true := by
      unfold WasmSupported supportedProgram at hSup
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hSup
      exact hSup.1.1 bigOsetCounterexampleDecl (by simp [bigOsetCounterexampleProgram])
    cases hHyg : ImpureHygiene.declHygienic bigOsetCounterexampleDecl with
    | false => simp [supportedDecl, hHyg] at hDecl
    | true =>
        have hF : supportedDecl bigOsetCounterexampleProgram bigOsetCounterexampleDecl = false := by
          simp only [supportedDecl, hHyg]
          decide +kernel
        rw [hF] at hDecl; cases hDecl
  exact ⟨hNotSup, fun h => hNotSup h.1.1⟩

/-- **Positive Regression (Gap 2d FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-field-offset-overflow.md`):**
`WasmSupported` (and therefore `(binaryBackend lookupExport).Supported`) rejects
`.sset _ (2^30) 0` whose byte offset `4294967328 ≥ UInt32.size`. -/
theorem bigSsetCounterexample_rejected {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    ¬ WasmSupported bigSsetCounterexampleProgram ∧
    ¬ (binaryBackend lookupExport).Supported bigSsetCounterexampleModule.program #[`main] := by
  have hNotSup : ¬ WasmSupported bigSsetCounterexampleProgram := by
    intro hSup
    have hDecl : supportedDecl bigSsetCounterexampleProgram bigSsetCounterexampleDecl = true := by
      unfold WasmSupported supportedProgram at hSup
      simp only [Bool.and_eq_true, Array.all_eq_true'] at hSup
      exact hSup.1.1 bigSsetCounterexampleDecl (by simp [bigSsetCounterexampleProgram])
    cases hHyg : ImpureHygiene.declHygienic bigSsetCounterexampleDecl with
    | false => simp [supportedDecl, hHyg] at hDecl
    | true =>
        have hF : supportedDecl bigSsetCounterexampleProgram bigSsetCounterexampleDecl = false := by
          simp only [supportedDecl, hHyg]
          decide +kernel
        rw [hF] at hDecl; cases hDecl
  exact ⟨hNotSup, fun h => hNotSup h.1.1⟩

/-! ## Part 3: General Dead-Code Pruning & Panic-Report Finalization Coverage -/

private theorem rdcInstructionCalls_eq_append :
    ∀ (i : Instruction) (p : List Name),
      rdcInstructionCalls p i = rdcInstructionCalls [] i ++ p := by
  intro i p
  cases hi : i with
  | call t =>
      cases t with
      | runtime _ => unfold rdcInstructionCalls; rfl
      | declaration nm => unfold rdcInstructionCalls; rfl
  | block label body =>
      unfold rdcInstructionCalls
      have go : ∀ (xs : List Instruction) (acc : List Name),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block label body)) →
          xs.foldl rdcInstructionCalls acc = xs.foldl rdcInstructionCalls [] ++ acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons x rest ih =>
            intro acc hSz
            simp only [List.foldl_cons]
            rw [ih _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [ih (rdcInstructionCalls [] x) (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [rdcInstructionCalls_eq_append x acc, List.append_assoc]
      exact go body p (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | loop label body =>
      unfold rdcInstructionCalls
      have go : ∀ (xs : List Instruction) (acc : List Name),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop label body)) →
          xs.foldl rdcInstructionCalls acc = xs.foldl rdcInstructionCalls [] ++ acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons x rest ih =>
            intro acc hSz
            simp only [List.foldl_cons]
            rw [ih _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [ih (rdcInstructionCalls [] x) (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [rdcInstructionCalls_eq_append x acc, List.append_assoc]
      exact go body p (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | ifElse t e =>
      unfold rdcInstructionCalls
      have go : ∀ (xs : List Instruction) (acc : List Name),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          xs.foldl rdcInstructionCalls acc = xs.foldl rdcInstructionCalls [] ++ acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons x rest ih =>
            intro acc hSz
            simp only [List.foldl_cons]
            rw [ih _ (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [ih (rdcInstructionCalls [] x) (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rw [rdcInstructionCalls_eq_append x acc, List.append_assoc]
      rw [go e _ (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)]
      rw [go e (t.foldl rdcInstructionCalls []) (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)]
      rw [go t p (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)]
      rw [List.append_assoc]
  | _ => unfold rdcInstructionCalls; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    exact hSz x List.mem_cons_self

private theorem rdcFunctionCalls_eq_append (fn : Function) (p : List Name) :
    rdcFunctionCalls fn p = rdcFunctionCalls fn [] ++ p := by
  unfold rdcFunctionCalls
  have go : ∀ (xs : List Instruction) (acc : List Name),
      xs.foldl rdcInstructionCalls acc = xs.foldl rdcInstructionCalls [] ++ acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih, ih (rdcInstructionCalls [] x), rdcInstructionCalls_eq_append x acc, List.append_assoc]
  exact go fn.body p

private theorem rdcRemapInstruction_id_zero (oldInits : Array Name)
    (newIdx : Std.HashMap Name Nat) :
    ∀ (i : Instruction), rdcRemapInstruction oldInits newIdx 0 0 i = .ok i := by
  intro i
  cases hi : i with
  | globalGet idx kind =>
      unfold rdcRemapInstruction rdcRemapGlobalIndex
      simp [pure, Except.pure, Bind.bind, Except.bind]
  | globalSet idx kind =>
      unfold rdcRemapInstruction rdcRemapGlobalIndex
      simp [pure, Except.pure, Bind.bind, Except.bind]
  | block label body =>
      unfold rdcRemapInstruction
      have go : ∀ (xs : List Instruction),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block label body)) →
          xs.mapM (rdcRemapInstruction oldInits newIdx 0 0) = .ok xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            simp only [List.mapM_cons, rdcRemapInstruction_id_zero oldInits newIdx x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind,
              pure, Except.pure]
      simp [go body (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega),
        Bind.bind, Except.bind, pure, Except.pure]
  | loop label body =>
      unfold rdcRemapInstruction
      have go : ∀ (xs : List Instruction),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop label body)) →
          xs.mapM (rdcRemapInstruction oldInits newIdx 0 0) = .ok xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            simp only [List.mapM_cons, rdcRemapInstruction_id_zero oldInits newIdx x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind,
              pure, Except.pure]
      simp [go body (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega),
        Bind.bind, Except.bind, pure, Except.pure]
  | ifElse t e =>
      unfold rdcRemapInstruction
      have go : ∀ (xs : List Instruction),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          xs.mapM (rdcRemapInstruction oldInits newIdx 0 0) = .ok xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            simp only [List.mapM_cons, rdcRemapInstruction_id_zero oldInits newIdx x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind,
              pure, Except.pure]
      simp [go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega),
        go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega),
        Bind.bind, Except.bind, pure, Except.pure]
  | _ => unfold rdcRemapInstruction; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    exact hSz x List.mem_cons_self

private theorem rdcRemapFunction_id_zero (oldInits : Array Name)
    (newIdx : Std.HashMap Name Nat) (fn : Function) :
    rdcRemapFunction oldInits newIdx 0 0 fn = .ok fn := by
  unfold rdcRemapFunction
  have hBody : fn.body.mapM (rdcRemapInstruction oldInits newIdx 0 0) = .ok fn.body := by
    induction fn.body with
    | nil => rfl
    | cons i rest ih =>
        simp only [List.mapM_cons, rdcRemapInstruction_id_zero, ih, Bind.bind, Except.bind,
          pure, Except.pure]
  simp [hBody, Bind.bind, Except.bind, pure, Except.pure]

private theorem rdcReachableNames_ok_of_closed
    (functions : Std.HashMap Name Function) (imports : Std.HashSet Name)
    (pending : List Name) (seen : Std.HashSet Name)
    (S : Name → Prop)
    (hDisj : ∀ x, seen.contains x = true → functions.contains x = false)
    (hClosedPending : ∀ nm ∈ pending,
      functions.contains nm = true ∨ seen.contains nm = true ∨ imports.contains nm = true)
    (hClosedFns : ∀ (nm : Name) fn, functions[nm]? = some fn →
      ∀ c ∈ rdcFunctionCalls fn [],
        functions.contains c = true ∨ seen.contains c = true ∨ imports.contains c = true)
    (hSPending : ∀ nm ∈ pending, S nm)
    (hSSeen : ∀ nm, seen.contains nm = true → S nm)
    (hSFns : ∀ (nm : Name) fn, functions[nm]? = some fn → S nm → ∀ c ∈ rdcFunctionCalls fn [], S c) :
    ∃ reach, rdcReachableNames functions imports pending seen = .ok reach ∧
      (∀ x, seen.contains x = true → reach.contains x = true) ∧
      (∀ x ∈ pending, reach.contains x = true) ∧
      (∀ x, reach.contains x = true → S x) ∧
      (∀ (nm : Name) fn, functions[nm]? = some fn → reach.contains nm = true →
        ∀ c ∈ rdcFunctionCalls fn [], reach.contains c = true) := by
  have hStrong : ∀ (n : Nat) (functions : Std.HashMap Name Function) (pending : List Name)
      (seen : Std.HashSet Name),
      functions.size ≤ n →
      (∀ x, seen.contains x = true → functions.contains x = false) →
      (∀ nm ∈ pending,
        functions.contains nm = true ∨ seen.contains nm = true ∨ imports.contains nm = true) →
      (∀ (nm : Name) fn, functions[nm]? = some fn →
        ∀ c ∈ rdcFunctionCalls fn [],
          functions.contains c = true ∨ seen.contains c = true ∨ imports.contains c = true) →
      (∀ nm ∈ pending, S nm) →
      (∀ nm, seen.contains nm = true → S nm) →
      (∀ (nm : Name) fn, functions[nm]? = some fn → S nm → ∀ c ∈ rdcFunctionCalls fn [], S c) →
      ∃ reach, rdcReachableNames functions imports pending seen = .ok reach ∧
        (∀ x, seen.contains x = true → reach.contains x = true) ∧
        (∀ x ∈ pending, reach.contains x = true) ∧
        (∀ x, reach.contains x = true → S x) ∧
        (∀ (nm : Name) fn, functions[nm]? = some fn → reach.contains nm = true →
          ∀ c ∈ rdcFunctionCalls fn [], reach.contains c = true) := by
    intro n
    induction n with
    | zero =>
        intro functions pending
        induction pending with
        | nil =>
            intro seen _ hDisj _ _ _ hSSeen _
            unfold rdcReachableNames
            refine ⟨seen, rfl, (fun x hx => hx), (fun _ h => by cases h), hSSeen, ?_⟩
            intro nm fn hGet hSeen
            have hCont : functions.contains nm = true := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, hGet]; rfl
            rw [hDisj nm hSeen] at hCont; cases hCont
        | cons name rest ihP =>
            intro seen hSz hDisj hCP hCF hSP hSS hSF
            unfold rdcReachableNames
            by_cases hSeen : seen.contains name = true
            · rw [ite_eq_left hSeen]
              obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                ihP seen hSz hDisj
                  (fun nm hnm => hCP nm (List.mem_cons_of_mem _ hnm)) hCF
                  (fun nm hnm => hSP nm (List.mem_cons_of_mem _ hnm)) hSS hSF
              refine ⟨reach, hOk, hSub, ?_, hS, hClosed⟩
              intro x hx
              rcases List.mem_cons.mp hx with hEq | hR
              · rw [hEq]; exact hSub name hSeen
              · exact hPend x hR
            · rw [ite_eq_right hSeen]
              have hFound : functions[name]? = none := by
                cases hF : functions[name]? with
                | none => rfl
                | some fn =>
                    have hMem : name ∈ functions := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hF])
                    have hEmp : functions.isEmpty = true := by
                      rw [Std.HashMap.isEmpty_eq_size_eq_zero]
                      exact beq_iff_eq.mpr (Nat.eq_zero_of_le_zero hSz)
                    exact absurd hMem (Std.HashMap.not_mem_of_isEmpty hEmp)
              rw [hFound]
              have hInImp : imports.contains name = true := by
                rcases hCP name List.mem_cons_self with hF | hSn | hI
                · rw [Std.HashMap.contains_eq_isSome_getElem?, hFound] at hF; cases hF
                · exact absurd hSn hSeen
                · exact hI
              rw [ite_eq_left hInImp]
              obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                ihP (seen.insert name) hSz
                  (fun x hx => by
                    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
                    rcases hx with rfl | hOld
                    · rw [Std.HashMap.contains_eq_isSome_getElem?, hFound]; rfl
                    · exact hDisj x hOld)
                  (fun nm hnm => by
                    rcases hCP nm (List.mem_cons_of_mem _ hnm) with h1 | h2 | h3
                    · exact Or.inl h1
                    · exact Or.inr (Or.inl (by simp [Std.HashSet.contains_insert, h2]))
                    · exact Or.inr (Or.inr h3))
                  (fun nm fn' hGet' c hc => by
                    rcases hCF nm fn' hGet' c hc with h1 | h2 | h3
                    · exact Or.inl h1
                    · exact Or.inr (Or.inl (by simp [Std.HashSet.contains_insert, h2]))
                    · exact Or.inr (Or.inr h3))
                  (fun nm hnm => hSP nm (List.mem_cons_of_mem _ hnm))
                  (fun nm hnm => by
                    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hnm
                    rcases hnm with rfl | hOld
                    · exact hSP name List.mem_cons_self
                    · exact hSS nm hOld)
                  hSF
              refine ⟨reach, hOk,
                fun x hx => hSub x (by simp [Std.HashSet.contains_insert, hx]),
                fun x hx => ?_, hS, hClosed⟩
              rcases List.mem_cons.mp hx with hEq | hR
              · rw [hEq]; exact hSub name (by simp [Std.HashSet.contains_insert])
              · exact hPend x hR
    | succ n ihN =>
        intro functions pending
        induction pending with
        | nil =>
            intro seen _ hDisj _ _ _ hSSeen _
            unfold rdcReachableNames
            refine ⟨seen, rfl, (fun x hx => hx), (fun _ h => by cases h), hSSeen, ?_⟩
            intro nm fn hGet hSeen
            have hCont : functions.contains nm = true := by
              rw [Std.HashMap.contains_eq_isSome_getElem?, hGet]; rfl
            rw [hDisj nm hSeen] at hCont; cases hCont
        | cons name rest ihP =>
            intro seen hSz hDisj hCP hCF hSP hSS hSF
            unfold rdcReachableNames
            by_cases hSeen : seen.contains name = true
            · rw [ite_eq_left hSeen]
              obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                ihP seen hSz hDisj
                  (fun nm hnm => hCP nm (List.mem_cons_of_mem _ hnm)) hCF
                  (fun nm hnm => hSP nm (List.mem_cons_of_mem _ hnm)) hSS hSF
              refine ⟨reach, hOk, hSub, ?_, hS, hClosed⟩
              intro x hx
              rcases List.mem_cons.mp hx with hEq | hR
              · rw [hEq]; exact hSub name hSeen
              · exact hPend x hR
            · rw [ite_eq_right hSeen]
              cases hFound : functions[name]? with
              | some fn =>
                  have hMem : name ∈ functions := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hFound])
                  have hEraseSz : (functions.erase name).size ≤ n := by
                    have hNZ : functions.size ≠ 0 := by
                      intro hZ
                      have hEmp : functions.isEmpty = true := by
                        rw [Std.HashMap.isEmpty_eq_size_eq_zero]
                        exact beq_iff_eq.mpr hZ
                      exact Std.HashMap.not_mem_of_isEmpty hEmp hMem
                    rw [Std.HashMap.size_erase, ite_eq_left hMem]; omega
                  have hSubDom : ∀ x,
                      (functions.contains x = true ∨ seen.contains x = true ∨ imports.contains x = true) →
                      ((functions.erase name).contains x = true ∨
                        (seen.insert name).contains x = true ∨ imports.contains x = true) := by
                    intro x hx
                    by_cases hEq : x = name
                    · subst hEq; right; left; simp [Std.HashSet.contains_insert]
                    · rcases hx with h1 | h2 | h3
                      · left; simp [Std.HashMap.contains_erase, Ne.symm hEq, h1]
                      · right; left; simp [Std.HashSet.contains_insert, h2]
                      · exact Or.inr (Or.inr h3)
                  obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                    ihN (functions.erase name) (rdcFunctionCalls fn rest) (seen.insert name) hEraseSz
                      (fun x hx => by
                        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
                        rcases hx with rfl | hOld
                        · simp [Std.HashMap.contains_erase]
                        · by_cases hEq : name = x
                          · subst hEq; simp [Std.HashMap.contains_erase]
                          · simp [Std.HashMap.contains_erase, hDisj x hOld])
                      (fun nm hnm => by
                        rw [rdcFunctionCalls_eq_append, List.mem_append] at hnm
                        rcases hnm with hC | hR
                        · exact hSubDom nm (hCF name fn hFound nm hC)
                        · exact hSubDom nm (hCP nm (List.mem_cons_of_mem _ hR)))
                      (fun nm fn' hGet' c hc => by
                        by_cases hEq : name = nm
                        · subst hEq; simp at hGet'
                        · simp [Std.HashMap.getElem?_erase, hEq] at hGet'
                          exact hSubDom c (hCF nm fn' hGet' c hc))
                      (fun nm hnm => by
                        rw [rdcFunctionCalls_eq_append, List.mem_append] at hnm
                        rcases hnm with hC | hR
                        · exact hSF name fn hFound (hSP name List.mem_cons_self) nm hC
                        · exact hSP nm (List.mem_cons_of_mem _ hR))
                      (fun nm hnm => by
                        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hnm
                        rcases hnm with rfl | hOld
                        · exact hSP name List.mem_cons_self
                        · exact hSS nm hOld)
                      (fun nm fn' hGet' hSnm c hc => by
                        by_cases hEq : name = nm
                        · subst hEq; simp at hGet'
                        · simp [Std.HashMap.getElem?_erase, hEq] at hGet'
                          exact hSF nm fn' hGet' hSnm c hc)
                  refine ⟨reach, hOk,
                    fun x hx => hSub x (by simp [Std.HashSet.contains_insert, hx]),
                    fun x hx => ?_, hS, ?_⟩
                  · rcases List.mem_cons.mp hx with hEq | hR
                    · rw [hEq]; exact hSub name (by simp [Std.HashSet.contains_insert])
                    · exact hPend x (by rw [rdcFunctionCalls_eq_append, List.mem_append]; exact Or.inr hR)
                  · intro nm fn' hGet' hIn c hc
                    by_cases hEq : name = nm
                    · subst hEq
                      have : fn' = fn := Option.some.inj (hGet'.symm.trans hFound)
                      subst this
                      exact hPend c (by rw [rdcFunctionCalls_eq_append, List.mem_append]; exact Or.inl hc)
                    · exact hClosed nm fn' (by simp [Std.HashMap.getElem?_erase, hEq, hGet']) hIn c hc
              | none =>
                  have hInImp : imports.contains name = true := by
                    rcases hCP name List.mem_cons_self with hF | hSn | hI
                    · rw [Std.HashMap.contains_eq_isSome_getElem?, hFound] at hF; cases hF
                    · exact absurd hSn hSeen
                    · exact hI
                  rw [ite_eq_left hInImp]
                  obtain ⟨reach, hOk, hSub, hPend, hS, hClosed⟩ :=
                    ihP (seen.insert name) hSz
                      (fun x hx => by
                        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hx
                        rcases hx with rfl | hOld
                        · rw [Std.HashMap.contains_eq_isSome_getElem?, hFound]; rfl
                        · exact hDisj x hOld)
                      (fun nm hnm => by
                        rcases hCP nm (List.mem_cons_of_mem _ hnm) with h1 | h2 | h3
                        · exact Or.inl h1
                        · exact Or.inr (Or.inl (by simp [Std.HashSet.contains_insert, h2]))
                        · exact Or.inr (Or.inr h3))
                      (fun nm fn' hGet' c hc => by
                        rcases hCF nm fn' hGet' c hc with h1 | h2 | h3
                        · exact Or.inl h1
                        · exact Or.inr (Or.inl (by simp [Std.HashSet.contains_insert, h2]))
                        · exact Or.inr (Or.inr h3))
                      (fun nm hnm => hSP nm (List.mem_cons_of_mem _ hnm))
                      (fun nm hnm => by
                        simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hnm
                        rcases hnm with rfl | hOld
                        · exact hSP name List.mem_cons_self
                        · exact hSS nm hOld)
                      hSF
                  refine ⟨reach, hOk,
                    fun x hx => hSub x (by simp [Std.HashSet.contains_insert, hx]),
                    fun x hx => ?_, hS, hClosed⟩
                  rcases List.mem_cons.mp hx with hEq | hR
                  · rw [hEq]; exact hSub name (by simp [Std.HashSet.contains_insert])
                  · exact hPend x hR
  exact hStrong functions.size functions pending seen (Nat.le_refl _)
    hDisj hClosedPending hClosedFns hSPending hSSeen hSFns

private theorem rdcInstructionCalls_foldl_append :
    ∀ (ys : List Instruction) (p : List Name),
      ys.foldl rdcInstructionCalls p = ys.foldl rdcInstructionCalls [] ++ p
  | [], _ => rfl
  | y :: rest, p => by
      simp only [List.foldl_cons]
      rw [rdcInstructionCalls_foldl_append rest, rdcInstructionCalls_foldl_append rest (rdcInstructionCalls [] y),
        rdcInstructionCalls_eq_append y p, List.append_assoc]

private theorem checkInstructions_mono_used
    {m1 m2 : Fir.Wasm.Module} {fn : Function}
    (hMem : m1.memory.isSome = true → m2.memory.isSome = true)
    (hGlob : ∀ (i : Nat) k, (validationContext m1.checkIndex m1 fn).globalKinds[i]? = some k →
      (validationContext m2.checkIndex m2 fn).globalKinds[i]? = some k)
    (hRtCall : ∀ op s, m1.checkIndex.callSignature? (.runtime op) = some s →
      m2.checkIndex.callSignature? (.runtime op) = some s) :
    ∀ (instrs : List Instruction) (labels : List LabelTarget) (stack : Option OperandStack)
      (flow : Flow),
      (∀ c ∈ instrs.foldl rdcInstructionCalls [],
        ∀ s, m1.checkIndex.callSignature? (.declaration c) = some s →
          m2.checkIndex.callSignature? (.declaration c) = some s) →
      checkInstructions { validationContext m1.checkIndex m1 fn with labels } stack instrs = .ok flow →
      checkInstructions { validationContext m2.checkIndex m2 fn with labels } stack instrs = .ok flow
  | [], _, _, _, _, hOk => hOk
  | op :: rest, labels, stack, flow, hCalls, hOk => by
      rw [checkInstructions_cons] at hOk ⊢
      let ctx1 : CheckContext := { validationContext m1.checkIndex m1 fn with labels }
      let ctx2 : CheckContext := { validationContext m2.checkIndex m2 fn with labels }
      change (checkInstruction ctx1 stack op >>= fun f =>
        checkInstructions ctx1 f.fallthrough rest >>= fun g =>
          pure { fallthrough := g.fallthrough, branches := f.branches ++ g.branches }) = .ok flow at hOk
      change (checkInstruction ctx2 stack op >>= fun f =>
        checkInstructions ctx2 f.fallthrough rest >>= fun g =>
          pure { fallthrough := g.fallthrough, branches := f.branches ++ g.branches }) = .ok flow
      have hCallOp : ∀ c ∈ rdcInstructionCalls [] op,
          ∀ s, m1.checkIndex.callSignature? (.declaration c) = some s →
            m2.checkIndex.callSignature? (.declaration c) = some s := by
        intro c hc; apply hCalls c
        rw [List.foldl_cons, rdcInstructionCalls_foldl_append, List.mem_append]; exact Or.inr hc
      have hCallRest : ∀ c ∈ rest.foldl rdcInstructionCalls [],
          ∀ s, m1.checkIndex.callSignature? (.declaration c) = some s →
            m2.checkIndex.callSignature? (.declaration c) = some s := by
        intro c hc; apply hCalls c
        rw [List.foldl_cons, rdcInstructionCalls_foldl_append, List.mem_append]; exact Or.inl hc
      cases hFirst : checkInstruction ctx1 stack op with
      | error e => simp [hFirst, Bind.bind, Except.bind] at hOk
      | ok f =>
          simp only [hFirst, Bind.bind, Except.bind] at hOk
          cases hTail : checkInstructions ctx1 f.fallthrough rest with
          | error e => simp [hTail] at hOk
          | ok g =>
              simp only [hTail, pure, Except.pure, Except.ok.injEq] at hOk
              have hLoadMono : ∀ k, valCheckLoadPhysical ctx1 stack k = .ok f →
                  valCheckLoadPhysical ctx2 stack k = .ok f := by
                intro k hk
                unfold valCheckLoadPhysical at hk ⊢
                cases hM1 : m1.memory.isSome with
                | false => simp [ctx1, validationContext, hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hk
                | true =>
                    simp only [ctx1, ctx2, validationContext, hM1, hMem hM1] at hk ⊢
                    exact hk
              have hStoreMono : ∀ k, valCheckStorePhysical ctx1 stack k = .ok f →
                  valCheckStorePhysical ctx2 stack k = .ok f := by
                intro k hk
                unfold valCheckStorePhysical at hk ⊢
                cases hM1 : m1.memory.isSome with
                | false => simp [ctx1, validationContext, hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hk
                | true =>
                    simp only [ctx1, ctx2, validationContext, hM1, hMem hM1] at hk ⊢
                    exact hk
              have hOne : ∀ (op' : Instruction), sizeOf op' < sizeOf (op :: rest) →
                  (∀ c ∈ rdcInstructionCalls [] op',
                    ∀ s, m1.checkIndex.callSignature? (.declaration c) = some s →
                      m2.checkIndex.callSignature? (.declaration c) = some s) →
                  checkInstruction ctx1 stack op' = .ok f →
                  checkInstruction ctx2 stack op' = .ok f := by
                intro op' hOpLt hCallOp' hFirst'
                cases op' with
                | globalGet idx k =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hG : (validationContext m1.checkIndex m1 fn).globalKinds[idx]? with
                    | none =>
                        have hG1 : ctx1.globalKinds[idx]? = none := hG
                        simp [hG1, throw, throwThe, MonadExceptOf.throw] at hFirst'
                    | some gk =>
                        have hG1 : ctx1.globalKinds[idx]? = some gk := hG
                        have hG2 : ctx2.globalKinds[idx]? = some gk := hGlob idx gk hG
                        rw [hG1] at hFirst'; rw [hG2]; exact hFirst'
                | globalSet idx k =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hG : (validationContext m1.checkIndex m1 fn).globalKinds[idx]? with
                    | none =>
                        have hG1 : ctx1.globalKinds[idx]? = none := hG
                        simp [hG1, throw, throwThe, MonadExceptOf.throw] at hFirst'
                    | some gk =>
                        have hG1 : ctx1.globalKinds[idx]? = some gk := hG
                        have hG2 : ctx2.globalKinds[idx]? = some gk := hGlob idx gk hG
                        rw [hG1] at hFirst'; rw [hG2]; exact hFirst'
                | call t =>
                    cases t with
                    | runtime ro =>
                        simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                        cases hC : m1.checkIndex.callSignature? (.runtime ro) with
                        | none => simp [ctx1, validationContext, CheckContext.callSignature?, hC, throw, throwThe, MonadExceptOf.throw] at hFirst'
                        | some sig =>
                            simp only [ctx1, ctx2, validationContext, CheckContext.callSignature?, hC, hRtCall ro sig hC] at hFirst' ⊢
                            exact hFirst'
                    | declaration nm =>
                        simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                        cases hC : m1.checkIndex.callSignature? (.declaration nm) with
                        | none => simp [ctx1, validationContext, CheckContext.callSignature?, hC, throw, throwThe, MonadExceptOf.throw] at hFirst'
                        | some sig =>
                            have hIn : nm ∈ rdcInstructionCalls [] (.call (.declaration nm)) := by
                              unfold rdcInstructionCalls; exact List.mem_cons_self
                            simp only [ctx1, ctx2, validationContext, CheckContext.callSignature?, hC, hCallOp' nm hIn sig hC] at hFirst' ⊢
                            exact hFirst'
                | i32Load k _ | i32Load8U k _ | i32Load8S k _ | i32Load16U k _ | i32Load16S k _
                | i64Load k _ | i64Load8S k _ | i64Load8U k _ | i64Load16S k _ | i64Load16U k _
                | i64Load32S k _ | i64Load32U k _ =>
                    simp only [checkInstruction] at hFirst' ⊢
                    split at hFirst'
                    · next hvt => rw [ite_eq_left hvt]; exact hLoadMono k hFirst'
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst'
                | f32Load _ => simp only [checkInstruction] at hFirst' ⊢; exact hLoadMono .float32 hFirst'
                | f64Load _ => simp only [checkInstruction] at hFirst' ⊢; exact hLoadMono .float hFirst'
                | i32Store k _ | i32Store8 k _ | i32Store16 k _
                | i64Store k _ | i64Store8 k _ | i64Store16 k _ | i64Store32 k _ =>
                    simp only [checkInstruction] at hFirst' ⊢
                    split at hFirst'
                    · next hvt => rw [ite_eq_left hvt]; exact hStoreMono k hFirst'
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst'
                | f32Store _ => simp only [checkInstruction] at hFirst' ⊢; exact hStoreMono .float32 hFirst'
                | f64Store _ => simp only [checkInstruction] at hFirst' ⊢; exact hStoreMono .float hFirst'
                | memorySize =>
                    simp only [checkInstruction] at hFirst' ⊢
                    cases hM1 : m1.memory.isSome with
                    | false => simp [ctx1, validationContext, hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst'
                    | true => simp only [ctx1, ctx2, validationContext, hM1, hMem hM1] at hFirst' ⊢; exact hFirst'
                | memoryGrow =>
                    simp only [checkInstruction] at hFirst' ⊢
                    cases hM1 : m1.memory.isSome with
                    | false => simp [ctx1, validationContext, hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst'
                    | true => simp only [ctx1, ctx2, validationContext, hM1, hMem hM1] at hFirst' ⊢; exact hFirst'
                | block label body =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: labels } stack body with
                    | error e => simp [ctx1, hB] at hFirst'
                    | ok bf =>
                        have hB2 := checkInstructions_mono_used hMem hGlob hRtCall body
                          (⟨label, stack⟩ :: labels) stack bf
                          (fun c hc => hCallOp' c (by unfold rdcInstructionCalls; exact hc)) hB
                        rw [hB] at hFirst'; rw [hB2]; exact hFirst'
                | loop label body =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: labels } stack body with
                    | error e => simp [ctx1, hB] at hFirst'
                    | ok bf =>
                        have hB2 := checkInstructions_mono_used hMem hGlob hRtCall body
                          (⟨label, stack⟩ :: labels) stack bf
                          (fun c hc => hCallOp' c (by unfold rdcInstructionCalls; exact hc)) hB
                        rw [hB] at hFirst'; rw [hB2]; exact hFirst'
                | ifElse t e =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst' ⊢
                    cases hIn : stack.mapM (fun s => popKinds fn.name s [.uint32]) with
                    | error err =>
                        have hIn1 : stack.mapM (fun s => popKinds ctx1.function.name s [.uint32]) = .error err := hIn
                        rw [hIn1] at hFirst'; cases hFirst'
                    | ok bIn =>
                        have hIn1 : stack.mapM (fun s => popKinds ctx1.function.name s [.uint32]) = .ok bIn := hIn
                        have hIn2 : stack.mapM (fun s => popKinds ctx2.function.name s [.uint32]) = .ok bIn := hIn
                        rw [hIn1] at hFirst'; rw [hIn2]
                        dsimp only at hFirst' ⊢
                        cases hT : checkInstructions ctx1 bIn t with
                        | error err => rw [hT] at hFirst'; cases hFirst'
                        | ok tf =>
                            rw [hT] at hFirst'; dsimp only at hFirst'
                            cases hE : checkInstructions ctx1 bIn e with
                            | error err => rw [hE] at hFirst'; cases hFirst'
                            | ok ef =>
                                have hT2 := checkInstructions_mono_used hMem hGlob hRtCall t labels bIn tf
                                  (fun c hc => hCallOp' c (by unfold rdcInstructionCalls; rw [rdcInstructionCalls_foldl_append, List.mem_append]; exact Or.inr hc)) hT
                                have hE2 := checkInstructions_mono_used hMem hGlob hRtCall e labels bIn ef
                                  (fun c hc => hCallOp' c (by unfold rdcInstructionCalls; rw [rdcInstructionCalls_foldl_append, List.mem_append]; exact Or.inl hc)) hE
                                rw [hE] at hFirst'; rw [hT2, hE2]; exact hFirst'
                | _ => exact hFirst'
              have hRest2 := checkInstructions_mono_used hMem hGlob hRtCall rest labels f.fallthrough g hCallRest hTail
              rw [hOne op (by simp_wf; omega) hCallOp hFirst]
              simp only [Bind.bind, Except.bind]
              rw [hRest2]
              simp only [pure, Except.pure, hOk]
termination_by instrs => sizeOf instrs
decreasing_by
  all_goals
    (try simp only [Instruction.block.sizeOf_spec, Instruction.loop.sizeOf_spec,
      Instruction.ifElse.sizeOf_spec, List.cons.sizeOf_spec] at hOpLt)
    simp_wf; omega

private theorem foldl_insert_fn_getElem? (fns : List Function) (acc : Std.HashMap Name Function)
    (hNd : fns.map (·.name) |>.Nodup)
    (hDisj : ∀ f ∈ fns, acc[f.name]? = none) :
    ∀ k, (fns.foldl (fun m f => m.insert f.name f) acc)[k]? =
      match fns.find? (·.name == k) with
      | some f => some f
      | none => acc[k]? := by
  induction fns generalizing acc with
  | nil => intro k; rfl
  | cons f rest ih =>
      intro k
      have hNotInRest : f.name ∉ rest.map (·.name) := (List.nodup_cons.mp hNd).1
      have hRestNd : (rest.map (·.name)).Nodup := (List.nodup_cons.mp hNd).2
      simp only [List.foldl_cons, List.find?_cons]
      rw [ih (acc.insert f.name f) hRestNd (fun g hg => by
        have hNe : f.name ≠ g.name := fun hEq => hNotInRest (List.mem_map.mpr ⟨g, hg, hEq.symm⟩)
        rw [Std.HashMap.getElem?_insert, beq_false_of_ne hNe]
        exact hDisj g (List.mem_cons_of_mem _ hg))]
      by_cases hEq : f.name = k
      · subst hEq
        have hNone : rest.find? (·.name == f.name) = none := by
          rw [List.find?_eq_none]
          intro g hg hB
          exact hNotInRest (List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hB⟩)
        simp [hNone]
      · have hB : (f.name == k) = false := beq_false_of_ne hEq
        rw [hB]
        cases rest.find? (·.name == k) with
        | some g => rfl
        | none => simp [Std.HashMap.getElem?_insert, hB]

private theorem nodup_getElem_inj {α : Type} {xs : List α} (hNd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hEq : xs[i]'hi = xs[j]'hj) :
    i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
      have ⟨hNotIn, hRest⟩ := List.nodup_cons.mp hNd
      cases i with
      | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
              have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
              exact absurd (hEq ▸ List.getElem_mem hj') hNotIn
      | succ i' =>
          cases j with
          | zero =>
              have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
              exact absurd (hEq.symm ▸ List.getElem_mem hi') hNotIn
          | succ j' =>
              have hi' : i' < rest.length := by simp only [List.length_cons] at hi; omega
              have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
              simp only [List.getElem_cons_succ] at hEq
              exact congrArg Nat.succ (ih hRest hi' hj' hEq)

private theorem array_contains_of_mem {α : Type} [BEq α] [LawfulBEq α] {xs : Array α} {x : α}
    (hx : x ∈ xs) : xs.contains x = true := by
  rw [← Array.contains_toList, List.contains_iff_exists_mem_beq]
  exact ⟨x, Array.mem_toList_iff.mpr hx, by simp⟩

private theorem array_mapM_except_eq_ok {ε α β : Type} (xs : Array α) (f : α → Except ε β)
    (g : α → β) (hf : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  have go : ∀ (k i : Nat) (acc : Array β), i + k = xs.size →
      Array.mapM.map f xs i acc = .ok (acc ++ (xs.extract i xs.size).map g) := by
    intro k
    induction k with
    | zero =>
        intro i acc hEq
        unfold Array.mapM.map
        have hNotLt : ¬ i < xs.size := by omega
        simp only [hNotLt, ↓reduceDIte]
        have hExt : xs.extract i xs.size = #[] := by
          apply Array.ext
          · simp; omega
          · intro j hj _; simp at hj; omega
        rw [hExt]; simp [pure, Except.pure]
    | succ k ih =>
        intro i acc hEq
        unfold Array.mapM.map
        have hLt : i < xs.size := by omega
        simp only [hLt, ↓reduceDIte]
        have hMem : xs[i]'hLt ∈ xs := Array.getElem_mem hLt
        rw [hf _ hMem]
        simp only [Bind.bind, Except.bind]
        rw [ih (i + 1) (acc.push (g (xs[i]'hLt))) (by omega)]
        congr 1
        apply Array.ext'
        have hSplit : xs.extract i xs.size = #[xs[i]'hLt] ++ xs.extract (i + 1) xs.size := by
          apply Array.ext
          · simp; omega
          · intro j hj1 hj2
            simp only [Array.getElem_extract]
            cases j with
            | zero => simp
            | succ j' =>
                rw [Array.getElem_append_right (by simp)]
                simp only [List.size_toArray, List.length_cons, List.length_nil,
                  Array.getElem_extract, Nat.add_sub_cancel]
                congr 1; omega
        rw [hSplit, Array.map_append]
        simp
  unfold Array.mapM
  rw [go xs.size 0 (Array.emptyWithCapacity xs.size) (by omega)]
  congr 1
  apply Array.ext
  · simp
  · intro j hj1 hj2
    simp

private theorem validateModule_memory_ok_of_valid {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ()) :
    match m.memory with
    | none => m.dataSegments.isEmpty = true
    | some mem =>
        mem.pagesMin.toNat ≤ 65536 ∧
        (∀ pMax, mem.pagesMax = some pMax → mem.pagesMin.toNat ≤ pMax.toNat ∧ pMax.toNat ≤ 65536) ∧
        (∀ expName, mem.exportName = some expName → ∀ e ∈ m.exports, e.toString ≠ expName) ∧
        (∀ seg ∈ m.dataSegments, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536) := by
  have ⟨hShape, _, _⟩ := ecValidateModuleParts hValid
  unfold validateModuleShape valModuleShapeWithIndex at hShape
  dsimp only at hShape
  have hBindOk : ∀ {α : Type} {x : Except SymbolicError α} {f : α → Except SymbolicError Unit},
      (x >>= f) = .ok () → ∃ a, x = .ok a ∧ f a = .ok () := by
    intro α x f h; cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩
  cases hD1 : valFirstDup? (m.functions.map (·.name)) with
  | some _ => simp [hD1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hShape
  | none =>
  simp only [hD1, Bind.bind, Except.bind] at hShape
  cases hD2 : valFirstDup? m.closureDispatch with
  | some _ => simp [hD2, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD2] at hShape
  cases hD3 : valFirstDup? m.closureDescriptors with
  | some _ => simp [hD3, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD3] at hShape
  have ⟨u1, _, hShape⟩ := hBindOk hShape; cases u1
  cases hCov : runtimeOperationsCover m.runtimeOperations (collectRuntimeOps m.functions) with
  | false => simp [hCov, throw, throwThe, MonadExceptOf.throw] at hShape
  | true =>
  simp only [hCov, ↓reduceIte] at hShape
  have ⟨u2, _, hShape⟩ := hBindOk hShape; cases u2
  have ⟨u3, _, hShape⟩ := hBindOk hShape; cases u3
  cases hD4 : valFirstDup? (m.imports.map (·.key)) with
  | some _ => simp [hD4, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD4] at hShape
  cases hD5 : valFirstDup? (m.imports.map fun i => (i.moduleName, i.itemName)) with
  | some _ => simp [hD5, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD5] at hShape
  cases hD6 : valFirstDup? ((m.imports.filterMap (·.declaration?)) ++ m.functions.map (·.name)) with
  | some _ => simp [hD6, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD6] at hShape
  cases hD7 : valFirstDup? m.exports with
  | some _ => simp [hD7, throw, throwThe, MonadExceptOf.throw] at hShape
  | none =>
  simp only [hD7] at hShape
  have ⟨u4, _, hShape⟩ := hBindOk hShape; cases u4
  cases hM : m.memory with
  | none =>
      rw [hM] at hShape
      cases hDS : m.dataSegments.isEmpty with
      | true => rfl
      | false => simp [hDS, throw, throwThe, MonadExceptOf.throw] at hShape
  | some mem =>
      rw [hM] at hShape
      by_cases hMin : mem.pagesMin.toNat ≤ 65536
      · simp only [hMin, ↓reduceIte] at hShape
        have hDataOk : ∀ (r : Except SymbolicError Unit), r = .ok () →
            r = (do
              for (segment, index) in m.dataSegments.toList.zipIdx do
                unless segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 do
                  throw (SymbolicError.dataSegmentOutOfBounds index)
              if (valFirstDup? m.initializers).isSome then
                throw (SymbolicError.invalidInitializer m.initializers[0]!)
              for initializer in m.initializers do
                let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                  throw (SymbolicError.invalidInitializer initializer)
                unless signature.params.isEmpty && signature.results.size == 1 do
                  throw (SymbolicError.invalidInitializer initializer)
              for (global, index) in m.globals.toList.zipIdx do
                unless global.kind.valueType == global.init.valueType do
                  throw (SymbolicError.invalidGlobalInitializer index)) →
            ∀ seg ∈ m.dataSegments, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536 := by
          intro r hOk hr seg hseg
          rw [hr] at hOk
          have ⟨uD, hDL, _⟩ := hBindOk hOk
          cases uD
          obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hseg
          have hZipLen : idx < (m.dataSegments.toList.zipIdx).length := by simp [hIdx]
          have hMemZip : (seg, idx) ∈ m.dataSegments.toList.zipIdx := by
            have hZipAt : (m.dataSegments.toList.zipIdx)[idx]'hZipLen = (seg, idx) := by
              simp [List.getElem_zipIdx, hAt]
            rw [← hZipAt]; exact List.getElem_mem hZipLen
          have hGo : ∀ (ys : List (DataSegment × Nat)),
              (forIn ys PUnit.unit (fun (segment, index) _ =>
                if segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 then
                  pure (ForInStep.yield PUnit.unit)
                else throw (SymbolicError.dataSegmentOutOfBounds index)) : Except SymbolicError PUnit) = .ok () →
              ∀ p ∈ ys, p.1.offset.toNat + p.1.bytes.size ≤ mem.pagesMin.toNat * 65536 := by
            intro ys
            induction ys with
            | nil => intro _ _ h; cases h
            | cons y rest ih =>
                intro hys p hp
                rw [List.forIn_cons] at hys
                by_cases hB : y.1.offset.toNat + y.1.bytes.size ≤ mem.pagesMin.toNat * 65536
                · simp only [hB, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure] at hys
                  rcases List.mem_cons.mp hp with rfl | hR
                  · exact hB
                  · exact ih hys p hR
                · simp [hB, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hys
          exact hGo m.dataSegments.toList.zipIdx hDL (seg, idx) hMemZip
        have hCheckExpAndData : ∀ (r : Except SymbolicError Unit), r = .ok () →
            r = (do
              if let some exportName := mem.exportName then
                if m.exports.any (fun name => name.toString == exportName) then
                  throw (SymbolicError.duplicateExport (Name.mkSimple exportName))
              for (segment, index) in m.dataSegments.toList.zipIdx do
                unless segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 do
                  throw (SymbolicError.dataSegmentOutOfBounds index)
              if (valFirstDup? m.initializers).isSome then
                throw (SymbolicError.invalidInitializer m.initializers[0]!)
              for initializer in m.initializers do
                let some signature := m.checkIndex.callSignature? (.declaration initializer) |
                  throw (SymbolicError.invalidInitializer initializer)
                unless signature.params.isEmpty && signature.results.size == 1 do
                  throw (SymbolicError.invalidInitializer initializer)
              for (global, index) in m.globals.toList.zipIdx do
                unless global.kind.valueType == global.init.valueType do
                  throw (SymbolicError.invalidGlobalInitializer index)) →
            (∀ expName, mem.exportName = some expName → ∀ e ∈ m.exports, e.toString ≠ expName) ∧
            (∀ seg ∈ m.dataSegments, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536) := by
          intro r hOk hr
          rw [hr] at hOk
          cases hEN : mem.exportName with
          | none =>
              rw [hEN] at hOk
              exact ⟨(fun _ h => by cases h), hDataOk _ hOk rfl⟩
          | some en =>
              rw [hEN] at hOk
              cases hA : m.exports.any (·.toString == en) with
              | true => simp [hA, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOk
              | false =>
                  simp only [hA, Bool.false_eq_true, ↓reduceIte] at hOk
                  refine ⟨fun expName hEq e he hStr => ?_, hDataOk _ hOk rfl⟩
                  have hEnEq : expName = en := Option.some.inj hEq.symm
                  subst hEnEq
                  have hAny : m.exports.any (·.toString == expName) = true :=
                    Array.any_eq_true.mpr (by
                      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp he
                      exact ⟨i, hi, by simp [hAt, hStr]⟩)
                  rw [hAny] at hA; cases hA
        cases hPM : mem.pagesMax with
        | none =>
            rw [hPM] at hShape
            have ⟨h1, h2⟩ := hCheckExpAndData _ hShape rfl
            exact ⟨hMin, (fun _ h => by simp [hPM] at h), h1, h2⟩
        | some pMax =>
            rw [hPM] at hShape
            by_cases hLim : (decide (mem.pagesMin.toNat ≤ pMax.toNat) && decide (pMax.toNat ≤ 65536)) = true
            · simp only [hLim, ↓reduceIte] at hShape
              have ⟨h1, h2⟩ := hCheckExpAndData _ hShape rfl
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hLim
              exact ⟨hMin, (fun p h => by rw [hPM] at h; cases Option.some.inj h; exact hLim), h1, h2⟩
            · simp [hLim, throw, throwThe, MonadExceptOf.throw] at hShape
      · simp [hMin, throw, throwThe, MonadExceptOf.throw] at hShape

private theorem checkIndex_decl_of_empty_imports (m : Fir.Wasm.Module)
    (hImp : m.imports = #[])
    (hNd : (m.functions.map (·.name)).toList.Nodup) :
    ∀ nm, m.checkIndex.callSignature? (.declaration nm) =
      (m.functions.toList.find? (·.name == nm)).map (·.signature) := by
  intro nm
  simp only [CheckIndex.callSignature?, Module.checkIndex, hImp, ← Array.foldl_toList,
    List.foldl_nil, Std.HashMap.get?_eq_getElem?]
  have go : ∀ (fns : List Function) (acc : Std.HashMap Name Signature),
      (fns.map (·.name)).Nodup →
      (∀ f ∈ fns, acc[f.name]? = none) →
      (fns.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) acc)[nm]? =
        match fns.find? (·.name == nm) with
        | some f => some f.signature
        | none => acc[nm]? := by
    intro fns
    induction fns with
    | nil => intro acc _ _; rfl
    | cons f rest ih =>
        intro acc hN hD
        have hNotIn : f.name ∉ rest.map (·.name) := (List.nodup_cons.mp hN).1
        have hRN : (rest.map (·.name)).Nodup := (List.nodup_cons.mp hN).2
        simp only [List.foldl_cons, List.find?_cons]
        have hAbsent : acc.contains f.name = false := by
          rw [Std.HashMap.contains_eq_isSome_getElem?, hD f List.mem_cons_self]; rfl
        have hStep : valInsertDeclCall acc f.name f.signature = acc.insert f.name f.signature := by
          unfold valInsertDeclCall; simp [hAbsent]
        rw [hStep, ih _ hRN (fun g hg => by
          have hNe : f.name ≠ g.name := fun hEq => hNotIn (List.mem_map.mpr ⟨g, hg, hEq.symm⟩)
          rw [Std.HashMap.getElem?_insert, beq_false_of_ne hNe]
          exact hD g (List.mem_cons_of_mem _ hg))]
        by_cases hEq : f.name = nm
        · subst hEq
          have hNone : rest.find? (·.name == f.name) = none := by
            rw [List.find?_eq_none]
            intro g hg hB
            exact hNotIn (List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hB⟩)
          simp [hNone]
        · have hB : (f.name == nm) = false := beq_false_of_ne hEq
          rw [hB]
          cases rest.find? (·.name == nm) with
          | some g => rfl
          | none => simp [Std.HashMap.getElem?_insert, hB]
  rw [go m.functions.toList _ (by simpa [Array.toList_map] using hNd) (fun _ _ => by simp)]
  cases m.functions.toList.find? (·.name == nm) with
  | some _ => rfl
  | none => simp

/-- **Part 3A (General `ResidentDeadCode.pruneToExports` Coverage):**
For ANY closed, initializer-free module `m` (`m.imports = #[]`, `m.initializers = #[]`)
with distinct function names, where every requested export in `exports` is already
in `m.exports` and defined in `m.functions`, and every call target reachable from
`exports` is defined in `m.functions`:
1. `ResidentDeadCode.pruneToExports m exports false` ALWAYS succeeds;
2. `pruned.exports = exports`, `pruned.imports = #[]`, `pruned.runtimeOperations = #[]`,
   `pruned.initializers = #[]`, `pruned.memory = m.memory`, `pruned.globals = m.globals`,
   `pruned.dataSegments = m.dataSegments`;
3. Every `e ∈ exports` survives in `pruned.functions`, and every surviving function
   satisfies any call-closed upper bound `S` containing `exports`;
4. When `Fir.Wasm.validateModule m = .ok ()` and `exports.toList.Nodup`, `pruned` is
   also symbolically valid (`Fir.Wasm.validateModule pruned = .ok ()`) and
   `ResidentDeadCode.pruneToExports m exports true = .ok pruned`. -/
theorem pruneToExports_ok_of_closed_noInit
    {m : Fir.Wasm.Module} {exports : Array Name} (S : Name → Prop)
    (hImpEmpty : m.imports = #[])
    (hInitEmpty : m.initializers = #[])
    (hFnNd : (m.functions.map (·.name)).toList.Nodup)
    (hNoOps : ∀ f ∈ m.functions, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (hExpSub : ∀ e ∈ exports, e ∈ m.exports)
    (hExpDef : ∀ e ∈ exports, e ∈ m.functions.map (·.name))
    (hCallsDef : ∀ f ∈ m.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m.functions.map (·.name))
    (hSExp : ∀ e ∈ exports, S e)
    (hSFn : ∀ f ∈ m.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c) :
    ∃ pruned,
      ResidentDeadCode.pruneToExports m exports false = .ok pruned ∧
      pruned.exports = exports ∧
      pruned.imports = #[] ∧
      pruned.runtimeOperations = #[] ∧
      pruned.initializers = #[] ∧
      pruned.memory = m.memory ∧
      pruned.globals = m.globals ∧
      pruned.dataSegments = m.dataSegments ∧
      (∀ f ∈ pruned.functions, f ∈ m.functions ∧ S f.name) ∧
      (∀ e ∈ exports, ∃ f ∈ pruned.functions, f.name = e) ∧
      (∀ f ∈ pruned.functions, ∀ c ∈ rdcFunctionCalls f [], ∃ g ∈ pruned.functions, g.name = c) ∧
      (pruned.functions.map (·.name)).toList.Nodup ∧
      pruned.closureDescriptors = m.closureDescriptors ∧
      pruned.closureDispatch = m.closureDispatch ∧
      (Fir.Wasm.validateModule m = .ok () → exports.toList.Nodup →
        Fir.Wasm.validateModule pruned = .ok () ∧
        ResidentDeadCode.pruneToExports m exports true = .ok pruned) := by
  let fnsByName : Std.HashMap Name Function :=
    m.functions.foldl (init := Std.HashMap.emptyWithCapacity m.functions.size)
      fun acc fn => acc.insert fn.name fn
  have hFnsMap : ∀ k, fnsByName[k]? = m.functions.toList.find? (·.name == k) := by
    intro k
    change (m.functions.foldl (fun acc fn => acc.insert fn.name fn)
      (Std.HashMap.emptyWithCapacity m.functions.size))[k]? = _
    rw [← Array.foldl_toList]
    have hEq := foldl_insert_fn_getElem? m.functions.toList
      (Std.HashMap.emptyWithCapacity m.functions.size)
      (by simpa [Array.toList_map] using hFnNd)
      (fun _ _ => by simp) k
    rw [hEq]
    cases m.functions.toList.find? (·.name == k) <;> simp
  have hContFn : ∀ nm, fnsByName.contains nm = true ↔ nm ∈ m.functions.map (·.name) := by
    intro nm
    rw [Std.HashMap.contains_eq_isSome_getElem?, hFnsMap nm]
    constructor
    · intro hSome
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => simp [hF] at hSome
      | some f =>
          exact Array.mem_map.mpr ⟨f, Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF),
            beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hF)⟩
    · intro hMem
      obtain ⟨f, hf, hEq⟩ := Array.mem_map.mp hMem
      have hNE : m.functions.toList.find? (·.name == nm) ≠ none := by
        intro hN
        have := List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hf)
        exact this (beq_iff_eq.mpr hEq)
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => exact absurd hF hNE
      | some _ => rfl
  let impSet : Std.HashSet Name :=
    m.imports.foldl (init := Std.HashSet.emptyWithCapacity m.imports.size)
      fun declarations import_ =>
        match import_.declaration? with | some name => declarations.insert name | none => declarations
  obtain ⟨reach, hReachOk, _, hReachPend, hReachS, hReachClosed⟩ :=
    rdcReachableNames_ok_of_closed fnsByName impSet exports.toList
      (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) S
      (fun x hx => by simp at hx)
      (fun nm hnm => Or.inl ((hContFn nm).mpr (hExpDef nm (Array.mem_toList_iff.mp hnm))))
      (fun nm fn hGet c hc => by
        rw [hFnsMap nm] at hGet
        have hMemFn : fn ∈ m.functions := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hGet)
        exact Or.inl ((hContFn c).mpr (hCallsDef fn hMemFn c hc)))
      (fun nm hnm => hSExp nm (Array.mem_toList_iff.mp hnm))
      (fun nm hnm => by simp at hnm)
      (fun nm fn hGet hSnm c hc => by
        rw [hFnsMap nm] at hGet
        have hMemFn : fn ∈ m.functions := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hGet)
        have hEqNm : fn.name = nm :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hGet)
        exact hSFn fn hMemFn (hEqNm.symm ▸ hSnm) c hc)
  let keptFns := m.functions.filter fun fn => reach.contains fn.name
  have hOpsEmpty : collectRuntimeOps keptFns = #[] :=
    collectRuntimeOps_eq_empty_of_no_ops keptFns (fun f hf =>
      hNoOps f (Array.mem_filter.mp hf).1)
  let pruned : Fir.Wasm.Module := {
    m with
    exports := exports
    functions := keptFns
    initializers := #[]
    runtimeOperations := #[]
    imports := #[] }
  have hMapId : ∀ (newIdx : Std.HashMap Name Nat),
      keptFns.mapM (rdcRemapFunction #[] newIdx 0 0) = .ok keptFns := by
    intro newIdx
    rw [array_mapM_except_eq_ok keptFns (rdcRemapFunction #[] newIdx 0 0) id
      (fun f _ => rdcRemapFunction_id_zero #[] newIdx f)]
    simp
  have hFalse : ResidentDeadCode.pruneToExports m exports false = .ok pruned := by
    unfold ResidentDeadCode.pruneToExports
    simp only [Bind.bind, Except.bind]
    rw [forIn_array_except_ok (h := fun e he => by
      rw [ite_eq_left (array_contains_of_mem (hExpSub e he))]; rfl)]
    unfold ResidentDeadCode.prune
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    rw [forIn_array_except_ok (h := fun e he => by
      rw [ite_eq_left ((hContFn e).mpr (hExpDef e he))])]
    simp only []
    change (rdcReachableNames fnsByName impSet exports.toList
        (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) >>= fun _ => _) = _
    rw [hReachOk]
    simp only [Bind.bind, Except.bind]
    have hCacheZero : ∀ (mod : Fir.Wasm.Module), mod.initializers = #[] → mod.cacheGlobalCount = 0 := by
      intro mod hI; simp [Module.cacheGlobalCount, hI]
    simp only [hInitEmpty, Array.filter_empty]
    rw [hCacheZero _ rfl, hCacheZero _ rfl, hMapId]
    dsimp only
    have hExtFilt : m.imports.filter (fun import_ =>
        match import_.declaration? with | some declaration => reach.contains declaration | none => false) = #[] := by
      rw [hImpEmpty]; rfl
    simp only [hOpsEmpty, hImpEmpty, Array.filter_empty, Array.mapIdx_empty, Array.append_empty]
    rfl
  have hKeptMem : ∀ f ∈ pruned.functions, f ∈ m.functions ∧ S f.name := by
    intro f hf
    have hF := Array.mem_filter.mp hf
    exact ⟨hF.1, hReachS f.name hF.2⟩
  have hExpSurv : ∀ e ∈ exports, ∃ f ∈ pruned.functions, f.name = e := by
    intro e he
    obtain ⟨f, hf, hNm⟩ := Array.mem_map.mp (hExpDef e he)
    refine ⟨f, Array.mem_filter.mpr ⟨hf, ?_⟩, hNm⟩
    rw [hNm]
    exact hReachPend e (Array.mem_toList_iff.mpr he)
  have hKeptClosed : ∀ f ∈ pruned.functions, ∀ c ∈ rdcFunctionCalls f [],
      ∃ g ∈ pruned.functions, g.name = c := by
    intro f hf c hc
    have hFM := Array.mem_filter.mp hf
    have hFGet : fnsByName[f.name]? = some f := by
      rw [hFnsMap f.name]
      have hNE : m.functions.toList.find? (·.name == f.name) ≠ none := by
        intro hN
        exact List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hFM.1) (by simp)
      cases hFF : m.functions.toList.find? (·.name == f.name) with
      | none => exact absurd hFF hNE
      | some f' =>
          have hMem' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFF)
          have hEqNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == f.name) hFF)
          have hEq : f' = f := by
            obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMem'
            obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hFM.1
            have h1 : (m.functions.map (·.name)).toList[i1]'(by simpa using hi1) = f'.name := by
              simp [hAt1]
            have h2 : (m.functions.map (·.name)).toList[i2]'(by simpa using hi2) = f.name := by
              simp [hAt2]
            have hI : i1 = i2 :=
              nodup_getElem_inj hFnNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqNm'])
            subst hI; rw [← hAt1, hAt2]
          rw [hEq]
    have hReachC : reach.contains c = true := hReachClosed f.name f hFGet hFM.2 c hc
    obtain ⟨g, hg, hNmG⟩ := Array.mem_map.mp (hCallsDef f hFM.1 c hc)
    exact ⟨g, Array.mem_filter.mpr ⟨hg, hNmG ▸ hReachC⟩, hNmG⟩
  have hKeptNdOuter : (pruned.functions.map (·.name)).toList.Nodup := by
    have hSub : (keptFns.map (·.name)).toList.Sublist (m.functions.map (·.name)).toList := by
      simp only [keptFns, Array.toList_map, Array.toList_filter]
      exact (List.filter_sublist).map Function.name
    exact hFnNd.sublist hSub
  refine ⟨pruned, hFalse, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hKeptMem, hExpSurv, hKeptClosed,
    hKeptNdOuter, rfl, rfl, ?_⟩
  intro hValid hExpNd
  have ⟨_, hCDNd, hCDsNd, _, _, _, _, _, _, _, _, _, _, _, _, _, hGlobOk, hFnsOk⟩ :=
    validateModuleShape_facts hValid
  have hMemFacts := validateModule_memory_ok_of_valid hValid
  have hKeptNd : (keptFns.map (·.name)).toList.Nodup := by
    have hSub : (keptFns.map (·.name)).toList.Sublist (m.functions.map (·.name)).toList := by
      simp only [keptFns, Array.toList_map, Array.toList_filter]
      exact (List.filter_sublist).map Function.name
    exact hFnNd.sublist hSub
  have hValPruned : Fir.Wasm.validateModule pruned = .ok () := by
    apply validateModule_ok_of_parts
    · exact hKeptNd
    · exact hCDNd
    · exact hCDsNd
    · intro op hop; simp [pruned] at hop
    · simp [pruned, hOpsEmpty, runtimeOperationsCover]
    · intro op hop; simp [pruned] at hop
    · intro op hop; simp [pruned] at hop
    · rfl
    · simp [pruned]
    · simp [pruned]
    · simpa [pruned] using hKeptNd
    · exact hExpNd
    · intro e he
      obtain ⟨f, hf, hNm⟩ := hExpSurv e he
      exact Array.mem_map.mpr ⟨f, hf, hNm⟩
    · cases hM : m.memory with
      | none =>
          rw [hM] at hMemFacts
          simpa [pruned, hM] using hMemFacts
      | some mem =>
          rw [hM] at hMemFacts
          refine ⟨hMemFacts.1, hMemFacts.2.1, ?_, hMemFacts.2.2.2⟩
          intro expName hEN e he
          exact hMemFacts.2.2.1 expName hEN e (hExpSub e he)
    · simp [pruned]
    · intro init hinit; simp [pruned] at hinit
    · simp [pruned, Module.lazyCacheInitializersValid, listAllUnique]
    · exact hGlobOk
    · intro f hf
      have hFM := Array.mem_filter.mp hf
      have hOkOld := hFnsOk f hFM.1
      unfold Fir.Wasm.validateFunction valFunctionWithIndex at hOkOld ⊢
      cases hLD : valFirstDup? ((f.params ++ f.locals).map (·.1)) with
      | some p =>
          dsimp only at hOkOld
          rw [hLD] at hOkOld
          simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hOkOld
      | none =>
          dsimp only at hOkOld ⊢
          rw [hLD] at hOkOld ⊢
          simp only [Bind.bind, Except.bind] at hOkOld ⊢
          cases hLbD : valFirstDup? (collectLabels f.body).toArray with
          | some p =>
              rw [hLbD] at hOkOld
              simp [throw, throwThe, MonadExceptOf.throw] at hOkOld
          | none =>
              rw [hLbD] at hOkOld
              simp only [] at hOkOld ⊢
              cases hChk : checkInstructions (validationContext m.checkIndex m f) (some []) f.body with
              | error _ => simp [hChk] at hOkOld
              | ok outcome =>
                  rw [hChk] at hOkOld
                  have hChkNew : checkInstructions (validationContext pruned.checkIndex pruned f)
                      (some []) f.body = .ok outcome := by
                    have hCtxEq2 : (validationContext pruned.checkIndex pruned f) =
                        { validationContext pruned.checkIndex pruned f with labels := [] } := rfl
                    rw [hCtxEq2]
                    apply checkInstructions_mono_used (m1 := m) (m2 := pruned)
                      (fun h => h)
                      (fun i k hk => by
                        simp only [validationContext, CheckContext.globalKinds, Module.checkIndex,
                          Module.globalKinds, Module.cacheGlobalKinds, hInitEmpty, pruned] at hk ⊢
                        exact hk)
                      (fun op s hs => by
                        simp [CheckIndex.callSignature?, Module.checkIndex, hImpEmpty] at hs)
                      f.body [] (some []) outcome _ hChk
                    intro c hc s hs
                    rw [checkIndex_decl_of_empty_imports m hImpEmpty hFnNd c] at hs
                    rw [checkIndex_decl_of_empty_imports pruned rfl hKeptNd c]
                    cases hFind : m.functions.toList.find? (·.name == c) with
                    | none => simp [hFind] at hs
                    | some g =>
                        simp only [hFind, Option.map_some, Option.some.injEq] at hs
                        have hMemG : g ∈ m.functions :=
                          Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFind)
                        have hEqG : g.name = c :=
                          beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == c) hFind)
                        have hFGet : fnsByName[f.name]? = some f := by
                          rw [hFnsMap f.name]
                          have hNE : m.functions.toList.find? (·.name == f.name) ≠ none := by
                            intro hN
                            exact List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hFM.1) (by simp)
                          cases hFF : m.functions.toList.find? (·.name == f.name) with
                          | none => exact absurd hFF hNE
                          | some f' =>
                              have hMemF' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFF)
                              have hEqF' : f'.name = f.name :=
                                beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == f.name) hFF)
                              have hSame : f' = f := by
                                obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMemF'
                                obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hFM.1
                                have hIdxEq : i1 = i2 := by
                                  have h1 : (m.functions.map (·.name)).toList[i1]'(by simpa using hi1) = f'.name := by simp [hAt1]
                                  have h2 : (m.functions.map (·.name)).toList[i2]'(by simpa using hi2) = f.name := by simp [hAt2]
                                  exact nodup_getElem_inj hFnNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqF'])
                                subst hIdxEq; rw [← hAt1, hAt2]
                              subst hSame; rfl
                        have hReachC : reach.contains c = true :=
                          hReachClosed f.name f hFGet hFM.2 c hc
                        have hInKept : g ∈ keptFns := Array.mem_filter.mpr ⟨hMemG, hEqG.symm ▸ hReachC⟩
                        have hFindK : keptFns.toList.find? (·.name == c) = some g := by
                          have hNE : keptFns.toList.find? (·.name == c) ≠ none := by
                            intro hN
                            exact List.find?_eq_none.mp hN g (Array.mem_toList_iff.mpr hInKept) (beq_iff_eq.mpr hEqG)
                          cases hFK : keptFns.toList.find? (·.name == c) with
                          | none => exact absurd hFK hNE
                          | some g' =>
                              have hMemG' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFK)
                              have hEqG' : g'.name = c :=
                                beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == c) hFK)
                              have hSame : g' = g := by
                                obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMemG'
                                obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hInKept
                                have hIdxEq : i1 = i2 := by
                                  have h1 : (keptFns.map (·.name)).toList[i1]'(by simpa using hi1) = g'.name := by simp [hAt1]
                                  have h2 : (keptFns.map (·.name)).toList[i2]'(by simpa using hi2) = g.name := by simp [hAt2]
                                  exact nodup_getElem_inj hKeptNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqG', hEqG])
                                subst hIdxEq; rw [← hAt1, hAt2]
                              subst hSame; rfl
                        change (keptFns.toList.find? (·.name == c)).map Function.signature = some s
                        rw [hFindK]; simp [hs]
                  rw [hChkNew]
                  exact hOkOld
  have hValWithExp : Fir.Wasm.validateModule { m with exports := exports } = .ok () := by
    have ⟨hFN, hCD, hCDs, hOC, hCov, hOWF, hONC, hIP, hIK, hIN, hDN, _, _, hINd, hIS, hLV, hGO, hFO⟩ :=
      validateModuleShape_facts hValid
    apply validateModule_ok_of_parts
    · exact hFN
    · exact hCD
    · exact hCDs
    · exact hOC
    · exact hCov
    · exact hOWF
    · exact hONC
    · exact hIP
    · exact hIK
    · exact hIN
    · exact hDN
    · exact hExpNd
    · exact hExpDef
    · cases hM : m.memory with
      | none => rw [hM] at hMemFacts; exact hMemFacts
      | some mem =>
          rw [hM] at hMemFacts
          exact ⟨hMemFacts.1, hMemFacts.2.1, fun expName hEN e he => hMemFacts.2.2.1 expName hEN e (hExpSub e he), hMemFacts.2.2.2⟩
    · exact hINd
    · exact hIS
    · exact hLV
    · exact hGO
    · intro fn hfn
      exact validateFunction_mono (m1 := m) (m2 := { m with exports := exports })
        (fun h => h) (fun _ _ hk => hk) (fun _ _ hs => hs) (hFO fn hfn)
  refine ⟨hValPruned, ?_⟩
  unfold ResidentDeadCode.pruneToExports
  simp only [Bind.bind, Except.bind]
  rw [forIn_array_except_ok (h := fun e he => by
    rw [ite_eq_left (array_contains_of_mem (hExpSub e he))]; rfl)]
  unfold ResidentDeadCode.prune
  simp only [↓reduceIte, hValWithExp, Bind.bind, Except.bind, pure, Except.pure]
  rw [forIn_array_except_ok (h := fun e he => by
    rw [ite_eq_left ((hContFn e).mpr (hExpDef e he))])]
  simp only []
  change (rdcReachableNames fnsByName impSet exports.toList
      (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) >>= fun _ => _) = _
  rw [hReachOk]
  simp only [Bind.bind, Except.bind]
  have hCacheZero : ∀ (mod : Fir.Wasm.Module), mod.initializers = #[] → mod.cacheGlobalCount = 0 := by
    intro mod hI; simp [Module.cacheGlobalCount, hI]
  simp only [hInitEmpty, Array.filter_empty]
  rw [hCacheZero _ rfl, hCacheZero _ rfl, hMapId]
  dsimp only
  have hExtFilt : m.imports.filter (fun import_ =>
      match import_.declaration? with | some declaration => reach.contains declaration | none => false) = #[] := by
    rw [hImpEmpty]; rfl
  simp only [hOpsEmpty, hImpEmpty, Array.filter_empty, Array.mapIdx_empty, Array.append_empty]
  change (match Fir.Wasm.validateModule pruned with
    | .ok () => pure pruned
    | .error error => throw (ResidentDeadCode.PruneError.invalidOutput error)) =
    Except.ok (ε := ResidentDeadCode.PruneError) pruned
  rw [hValPruned]
  rfl

/-- Runtime-op-aware variant of `pruneToExports_ok_of_closed_noInit` (`validate := false`):
for any external-import-free, initializer-free module whose declarations are unique and closed,
`ResidentDeadCode.pruneToExports m exports false` succeeds and retains only functions in a
call-closed superset `S` of `exports`, recomputing `runtimeOperations` and `imports` from the
retained functions. Used by `uprojCounterexample_gap` and `usetCounterexample_gap`. -/
private theorem pruneToExports_false_ok_of_runtime_only
    {m : Fir.Wasm.Module} {exports : Array Name} (S : Name → Prop)
    (_hNoExt : m.imports.filter (·.operation?.isNone) = #[])
    (hNoExtDecl : m.imports.filterMap (·.declaration?) = #[])
    (hInitEmpty : m.initializers = #[])
    (hFnNd : (m.functions.map (·.name)).toList.Nodup)
    (hExpSub : ∀ e ∈ exports, e ∈ m.exports)
    (hExpDef : ∀ e ∈ exports, e ∈ m.functions.map (·.name))
    (hCallsDef : ∀ f ∈ m.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m.functions.map (·.name))
    (hSExp : ∀ e ∈ exports, S e)
    (hSFn : ∀ f ∈ m.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c) :
    ∃ pruned,
      ResidentDeadCode.pruneToExports m exports false = .ok pruned ∧
      pruned.exports = exports ∧
      pruned.runtimeOperations = collectRuntimeOps pruned.functions ∧
      pruned.imports = (collectRuntimeOps pruned.functions).mapIdx Fir.Wasm.runtimeImport ∧
      pruned.initializers = #[] ∧
      pruned.memory = m.memory ∧
      pruned.globals = m.globals ∧
      pruned.dataSegments = m.dataSegments ∧
      (∀ f ∈ pruned.functions, f ∈ m.functions ∧ S f.name) ∧
      (∀ e ∈ exports, ∃ f ∈ pruned.functions, f.name = e) ∧
      (∀ f ∈ pruned.functions, ∀ c ∈ rdcFunctionCalls f [], ∃ g ∈ pruned.functions, g.name = c) ∧
      (pruned.functions.map (·.name)).toList.Nodup ∧
      pruned.closureDescriptors = m.closureDescriptors ∧
      pruned.closureDispatch = m.closureDispatch := by
  let fnsByName : Std.HashMap Name Function :=
    m.functions.foldl (init := Std.HashMap.emptyWithCapacity m.functions.size)
      fun acc fn => acc.insert fn.name fn
  have hFnsMap : ∀ k, fnsByName[k]? = m.functions.toList.find? (·.name == k) := by
    intro k
    change (m.functions.foldl (fun acc fn => acc.insert fn.name fn)
      (Std.HashMap.emptyWithCapacity m.functions.size))[k]? = _
    rw [← Array.foldl_toList]
    have hEq := foldl_insert_fn_getElem? m.functions.toList
      (Std.HashMap.emptyWithCapacity m.functions.size)
      (by simpa [Array.toList_map] using hFnNd)
      (fun _ _ => by simp) k
    rw [hEq]
    cases m.functions.toList.find? (·.name == k) <;> simp
  have hContFn : ∀ nm, fnsByName.contains nm = true ↔ nm ∈ m.functions.map (·.name) := by
    intro nm
    rw [Std.HashMap.contains_eq_isSome_getElem?, hFnsMap nm]
    constructor
    · intro h
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => simp [hF] at h
      | some f =>
          exact Array.mem_map.mpr ⟨f, Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF),
            beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hF)⟩
    · intro h
      obtain ⟨f, hf, hNm⟩ := Array.mem_map.mp h
      have hNE : m.functions.toList.find? (·.name == nm) ≠ none := by
        intro hN
        exact List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hf) (beq_iff_eq.mpr hNm)
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => exact absurd hF hNE
      | some _ => rfl
  let impSet : Std.HashSet Name :=
    m.imports.foldl (init := Std.HashSet.emptyWithCapacity m.imports.size)
      fun declarations import_ =>
        match import_.declaration? with | some name => declarations.insert name | none => declarations
  obtain ⟨reach, hReachOk, _, hReachPend, hReachSub, hReachClosed⟩ :=
    rdcReachableNames_ok_of_closed fnsByName impSet exports.toList
      (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) S
      (fun x hx => by simp at hx)
      (fun nm hnm => Or.inl ((hContFn nm).mpr (hExpDef nm (Array.mem_toList_iff.mp hnm))))
      (fun nm fn hGet c hc => by
        rw [hFnsMap nm] at hGet
        have hMemFn : fn ∈ m.functions := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hGet)
        exact Or.inl ((hContFn c).mpr (hCallsDef fn hMemFn c hc)))
      (fun nm hnm => hSExp nm (Array.mem_toList_iff.mp hnm))
      (fun nm hnm => by simp at hnm)
      (fun nm fn hGet hSnm c hc => by
        rw [hFnsMap nm] at hGet
        have hMemFn : fn ∈ m.functions := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hGet)
        have hEqNm : fn.name = nm :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hGet)
        exact hSFn fn hMemFn (hEqNm.symm ▸ hSnm) c hc)
  let keptFns := m.functions.filter fun fn => reach.contains fn.name
  let keptOps := collectRuntimeOps keptFns
  let pruned : Fir.Wasm.Module := {
    m with
    imports := keptOps.mapIdx Fir.Wasm.runtimeImport
    functions := keptFns
    exports := exports
    initializers := #[]
    runtimeOperations := keptOps }
  have hMapId : ∀ (newIdx : Std.HashMap Name Nat),
      keptFns.mapM (rdcRemapFunction #[] newIdx 0 0) = .ok keptFns := by
    intro newIdx
    rw [array_mapM_except_eq_ok keptFns (rdcRemapFunction #[] newIdx 0 0) id
      (fun f _ => rdcRemapFunction_id_zero #[] newIdx f)]
    simp
  have hExtFilt : m.imports.filter (fun import_ =>
      match import_.declaration? with | some declaration => reach.contains declaration | none => false) = #[] := by
    rw [Array.filter_eq_empty_iff]
    intro imp himp
    have hNone : imp.declaration? = none := by
      cases hD : imp.declaration? with
      | none => rfl
      | some d =>
          have hIn : d ∈ m.imports.filterMap (·.declaration?) :=
            Array.mem_filterMap.mpr ⟨imp, himp, hD⟩
          rw [hNoExtDecl] at hIn; simp at hIn
    simp [hNone]
  have hFalse : ResidentDeadCode.pruneToExports m exports false = .ok pruned := by
    unfold ResidentDeadCode.pruneToExports
    simp only [Bind.bind, Except.bind]
    rw [forIn_array_except_ok (h := fun e he => by
      rw [ite_eq_left (array_contains_of_mem (hExpSub e he))]; rfl)]
    unfold ResidentDeadCode.prune
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    rw [forIn_array_except_ok (h := fun e he => by
      rw [ite_eq_left ((hContFn e).mpr (hExpDef e he))])]
    simp only []
    change (rdcReachableNames fnsByName impSet exports.toList
        (Std.HashSet.emptyWithCapacity (m.functions.size + impSet.size)) >>= fun _ => _) = _
    rw [hReachOk]
    simp only [Bind.bind, Except.bind]
    have hCacheZero : ∀ (mod : Fir.Wasm.Module), mod.initializers = #[] → mod.cacheGlobalCount = 0 := by
      intro mod hI; simp [Module.cacheGlobalCount, hI]
    simp only [hInitEmpty, Array.filter_empty]
    rw [hCacheZero _ rfl, hCacheZero _ rfl, hMapId]
    dsimp only
    congr 1
    simp only [pruned, keptOps]
    congr 1
    have hEF : m.imports.filter (fun import_ =>
        match import_.declaration? with | some declaration => reach.contains declaration | none => false) = #[] :=
      hExtFilt
    change _ ++ m.imports.filter (fun import_ =>
        match import_.declaration? with | some declaration => reach.contains declaration | none => false) = _
    rw [hEF, Array.append_empty]
  have hKeptMem : ∀ f ∈ pruned.functions, f ∈ m.functions ∧ S f.name := by
    intro f hf
    have hFM := Array.mem_filter.mp hf
    exact ⟨hFM.1, hReachSub f.name hFM.2⟩
  have hExpSurv : ∀ e ∈ exports, ∃ f ∈ pruned.functions, f.name = e := by
    intro e he
    obtain ⟨f, hf, hNm⟩ := Array.mem_map.mp (hExpDef e he)
    refine ⟨f, Array.mem_filter.mpr ⟨hf, ?_⟩, hNm⟩
    rw [hNm]
    exact hReachPend e (Array.mem_toList_iff.mpr he)
  have hKeptClosed : ∀ f ∈ pruned.functions, ∀ c ∈ rdcFunctionCalls f [],
      ∃ g ∈ pruned.functions, g.name = c := by
    intro f hf c hc
    have hFM := Array.mem_filter.mp hf
    have hFGet : fnsByName[f.name]? = some f := by
      rw [hFnsMap f.name]
      have hNE : m.functions.toList.find? (·.name == f.name) ≠ none := by
        intro hN
        exact List.find?_eq_none.mp hN f (Array.mem_toList_iff.mpr hFM.1) (by simp)
      cases hFF : m.functions.toList.find? (·.name == f.name) with
      | none => exact absurd hFF hNE
      | some f' =>
          have hMem' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hFF)
          have hEqNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == f.name) hFF)
          have hEq : f' = f := by
            obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMem'
            obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hFM.1
            have h1 : (m.functions.map (·.name)).toList[i1]'(by simpa using hi1) = f'.name := by
              simp [hAt1]
            have h2 : (m.functions.map (·.name)).toList[i2]'(by simpa using hi2) = f.name := by
              simp [hAt2]
            have hI : i1 = i2 :=
              nodup_getElem_inj hFnNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqNm'])
            subst hI; rw [← hAt1, hAt2]
          rw [hEq]
    have hReachC : reach.contains c = true := hReachClosed f.name f hFGet hFM.2 c hc
    obtain ⟨g, hg, hNmG⟩ := Array.mem_map.mp (hCallsDef f hFM.1 c hc)
    exact ⟨g, Array.mem_filter.mpr ⟨hg, hNmG ▸ hReachC⟩, hNmG⟩
  have hKeptNdOuter : (pruned.functions.map (·.name)).toList.Nodup := by
    have hSub : (keptFns.map (·.name)).toList.Sublist (m.functions.map (·.name)).toList := by
      simp only [keptFns, Array.toList_map, Array.toList_filter]
      exact (List.filter_sublist).map Function.name
    exact hFnNd.sublist hSub
  exact ⟨pruned, hFalse, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hKeptMem, hExpSurv, hKeptClosed,
    hKeptNdOuter, rfl, rfl⟩

/-! ### Part 3B: Symbolic validation of the 4 public allocator functions & `boundedRewind` -/

private theorem validateFunction_frontierFunction {m : Fir.Wasm.Module}
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (ResidentAllocator.frontierFunction 0) = .ok () := by
  let fn := ResidentAllocator.frontierFunction 0
  refine validateFunction_ok_of_nodup m fn
    (by simp [fn, ResidentAllocator.frontierFunction])
    (by simp [fn, ResidentAllocator.frontierFunction, collectLabels, collectLabelsInstruction])
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  let ctx0 := validationContext m.checkIndex m fn
  have hG0 : ctx0.globalKinds[0]? = some .uint32 := hGlob0
  have hFn : ctx0.function = fn := rfl
  change checkInstructions ctx0 (some []) fn.body = .ok { fallthrough := none, branches := [] }
  simp only [fn, ResidentAllocator.frontierFunction, checkInstructions_cons, checkInstructions_nil,
    checkInstruction, hG0, hFn, Bind.bind, Except.bind, pure, Except.pure, Option.map]
  rfl

private theorem validateFunction_setFrontierFunction {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (ResidentAllocator.setFrontierFunction 0) = .ok () := by
  let fn := ResidentAllocator.setFrontierFunction 0
  have hLocNd : ((fn.params ++ fn.locals).map (·.1)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by decide +kernel
  have hBodyEq : fn.body =
      ([.globalGet 0 .uint32, .localSet ⟨`current⟩,
        .localGet ⟨`address⟩, .localGet ⟨`current⟩, .i32LtU, .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
        .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
        .i32And, .ifElse [.unreachable] []] ++
       [.localGet ⟨`address⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
        .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
        .memorySize, .localSet ⟨`currentPages⟩,
        .localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU, .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .globalSet 0 .uint32, .ret]) := rfl
  have hLblNd : (collectLabels fn.body).Nodup := by
    rw [hBodyEq]; simp [collectLabels, collectLabelsInstruction]
  refine validateFunction_ok_of_nodup m fn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  let ctx0 := validationContext m.checkIndex m fn
  have hCtxMem : ctx0.module.memory.isSome = true := hMem
  have hG0 : ctx0.globalKinds[0]? = some .uint32 := hGlob0
  have hFn : ctx0.function = fn := rfl
  have hL : ∀ p ∈ (fn.params ++ fn.locals).toList, ctx0.localKind? p.1 = some p.2 :=
    fun p hp => validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd p hp
  have hAddr : ctx0.localKind? ⟨`address⟩ = some .uint32 := hL (⟨`address⟩, .uint32) (by decide)
  have hCur : ctx0.localKind? ⟨`current⟩ = some .uint32 := hL (⟨`current⟩, .uint32) (by decide)
  have hReq : ctx0.localKind? ⟨`requiredPages⟩ = some .uint32 := hL (⟨`requiredPages⟩, .uint32) (by decide)
  have hCP : ctx0.localKind? ⟨`currentPages⟩ = some .uint32 := hL (⟨`currentPages⟩, .uint32) (by decide)
  change checkInstructions ctx0 (some []) fn.body = _
  rw [hBodyEq, checkInstructions_append]
  have h1 : checkInstructions ctx0 (some [])
      [.globalGet 0 .uint32, .localSet ⟨`current⟩,
       .localGet ⟨`address⟩, .localGet ⟨`current⟩, .i32LtU, .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
       .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
       .i32And, .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hG0, hAddr, hCur,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h2 : checkInstructions ctx0 (some [])
      [.localGet ⟨`address⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
       .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
       .memorySize, .localSet ⟨`currentPages⟩,
       .localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU, .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .globalSet 0 .uint32, .ret] = .ok { fallthrough := none, branches := [] } := by
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hG0, hFn, hAddr, hReq, hCP,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  rw [h1]; simp only [Bind.bind, Except.bind]; rw [h2]; rfl

private theorem validateFunction_rewindBody {m : Fir.Wasm.Module} {fn : Function}
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32)
    (hRes : fn.results = #[])
    (hAddr : (validationContext m.checkIndex m fn).localKind? ⟨`address⟩ = some .uint32)
    (hCur : (validationContext m.checkIndex m fn).localKind? ⟨`current⟩ = some .uint32)
    (hFLC : (validationContext m.checkIndex m fn).localKind? ⟨`freeListCursor⟩ = some .uint32) :
    checkInstructions (validationContext m.checkIndex m fn) (some [])
      (ResidentAllocator.rewindFunction 0).body = .ok { fallthrough := none, branches := [] } := by
  let ctx0 := validationContext m.checkIndex m fn
  let ctx : List LabelTarget → CheckContext := fun ls => { ctx0 with labels := ls }
  have hCtxMem : ∀ ls, (ctx ls).module.memory.isSome = true := fun _ => hMem
  have hG0 : ∀ ls, (ctx ls).globalKinds[0]? = some .uint32 := fun _ => hGlob0
  have hFnRes : ∀ ls, (ctx ls).function.results = #[] := fun _ => hRes
  have hA : ∀ ls, (ctx ls).localKind? ⟨`address⟩ = some .uint32 := fun _ => hAddr
  have hC : ∀ ls, (ctx ls).localKind? ⟨`current⟩ = some .uint32 := fun _ => hCur
  have hF : ∀ ls, (ctx ls).localKind? ⟨`freeListCursor⟩ = some .uint32 := fun _ => hFLC
  have hClearEq : ResidentAllocator.clearFreeListsBody =
      [.i32Const .uint32 0,
       .localSet ⟨`freeListCursor⟩,
       .loop ⟨`freeListClearLoop⟩ [
         .localGet ⟨`freeListCursor⟩,
         .i32Const .uint32 (UInt32.ofNat Concrete.heapBase),
         .i32LtU,
         .ifElse [
           .localGet ⟨`freeListCursor⟩,
           .i32Const .uint32 0,
           .i32Store .uint32 0,
           .localGet ⟨`freeListCursor⟩,
           .i32Const .uint32 4,
           .i32Add,
           .localSet ⟨`freeListCursor⟩,
           .br ⟨`freeListClearLoop⟩] []]] := rfl
  have hBodyEq : (ResidentAllocator.rewindFunction 0).body =
      ([.globalGet 0 .uint32, .localSet ⟨`current⟩,
        .localGet ⟨`current⟩, .localGet ⟨`address⟩, .i32LtU, .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
        .ifElse [.unreachable] [],
        .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
        .i32And, .ifElse [.unreachable] []] ++
       [.memorySize,
        .localGet ⟨`address⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
        .i32Const .uint32 1, .i32Add, .i32LtU, .ifElse [.unreachable] []] ++
       (ResidentAllocator.clearFreeListsBody ++
        [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret])) := rfl
  change checkInstructions (ctx []) (some []) (ResidentAllocator.rewindFunction 0).body = _
  rw [hBodyEq, checkInstructions_append, checkInstructions_append]
  have h1 : checkInstructions (ctx []) (some [])
      [.globalGet 0 .uint32, .localSet ⟨`current⟩,
       .localGet ⟨`current⟩, .localGet ⟨`address⟩, .i32LtU, .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
       .ifElse [.unreachable] [],
       .localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
       .i32And, .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hG0, hA, hC,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h2 : checkInstructions (ctx []) (some [])
      [.memorySize,
       .localGet ⟨`address⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
       .i32Const .uint32 1, .i32Add, .i32LtU, .ifElse [.unreachable] []] =
      .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hA,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h3a : checkInstructions (ctx []) (some [])
      [.i32Const .uint32 0, .localSet ⟨`freeListCursor⟩] =
      .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction, hF,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h3b : checkInstructions (ctx []) (some [])
      [.loop ⟨`freeListClearLoop⟩ [
        .localGet ⟨`freeListCursor⟩,
        .i32Const .uint32 (UInt32.ofNat Concrete.heapBase),
        .i32LtU,
        .ifElse [
          .localGet ⟨`freeListCursor⟩,
          .i32Const .uint32 0,
          .i32Store .uint32 0,
          .localGet ⟨`freeListCursor⟩,
          .i32Const .uint32 4,
          .i32Add,
          .localSet ⟨`freeListCursor⟩,
          .br ⟨`freeListClearLoop⟩] []]] =
      .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckStorePhysical, valCheckBinaryPhysical, valRepKind, mergeFallthrough,
      CheckContext.findLabel?, hCtxMem, hF,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have h3c : checkInstructions (ctx []) (some [])
      [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret] =
      .ok { fallthrough := none, branches := [] } := by
    have hPopU32 : popKinds (ctx []).function.name [.uint32] [.uint32] = .ok [] := by
      have hSM : stackMatches [.uint32] [.uint32] = true := rfl
      unfold popKinds
      simp only [List.length_cons, List.length_nil, Nat.lt_irrefl, ↓reduceIte,
        Nat.sub_self, List.take_zero, List.drop_zero, hSM,         pure, Except.pure]
    have hPopEmpty : popKinds (ctx []).function.name [] [] = .ok [] := by
      have hSM : stackMatches [] [] = true := rfl
      unfold popKinds
      simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.take_zero,
        List.drop_zero, hSM, pure, Except.pure]
    have hRes0 : ctx0.function.results = #[] := hRes
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      hG0, hRes0, hA, Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map,
      Array.toList_empty, List.nil_append, beq_self_eq_true, ↓reduceIte]
    have hMap1 : (some <$> popKinds (ctx []).function.name [.uint32] [.uint32]) = .ok (some []) := by
      rw [hPopU32]; rfl
    have hMap2 : (some <$> popKinds (ctx []).function.name [] []) = .ok (some []) := by
      rw [hPopEmpty]; rfl
    rw [hMap1]
    have hSM0 : stackMatches [] [] = true := rfl
    simp only [hSM0, ↓reduceIte]
    rfl
  have h3 : checkInstructions (ctx []) (some [])
      (ResidentAllocator.clearFreeListsBody ++ [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret]) =
      .ok { fallthrough := none, branches := [] } := by
    rw [hClearEq]
    have hSp :
        (([.i32Const .uint32 0, .localSet ⟨`freeListCursor⟩,
          .loop ⟨`freeListClearLoop⟩ [
            .localGet ⟨`freeListCursor⟩,
            .i32Const .uint32 (UInt32.ofNat Concrete.heapBase),
            .i32LtU,
            .ifElse [
              .localGet ⟨`freeListCursor⟩,
              .i32Const .uint32 0,
              .i32Store .uint32 0,
              .localGet ⟨`freeListCursor⟩,
              .i32Const .uint32 4,
              .i32Add,
              .localSet ⟨`freeListCursor⟩,
              .br ⟨`freeListClearLoop⟩] []]] : List Instruction) ++
         [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret]) =
        ([.i32Const .uint32 0, .localSet ⟨`freeListCursor⟩] ++
         [.loop ⟨`freeListClearLoop⟩ [
            .localGet ⟨`freeListCursor⟩,
            .i32Const .uint32 (UInt32.ofNat Concrete.heapBase),
            .i32LtU,
            .ifElse [
              .localGet ⟨`freeListCursor⟩,
              .i32Const .uint32 0,
              .i32Store .uint32 0,
              .localGet ⟨`freeListCursor⟩,
              .i32Const .uint32 4,
              .i32Add,
              .localSet ⟨`freeListCursor⟩,
              .br ⟨`freeListClearLoop⟩] []]] ++
         [.localGet ⟨`address⟩, .globalSet 0 .uint32, .ret]) := rfl
    rw [hSp, checkInstructions_append, checkInstructions_append, h3a]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [h3b]; simp only []; rw [h3c]; rfl
  rw [h1]; simp only [Bind.bind, Except.bind, pure, Except.pure]; rw [h2]; simp only []; rw [h3]; rfl

private theorem validateFunction_rewindFunction {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (ResidentAllocator.rewindFunction 0) = .ok () := by
  let fn := ResidentAllocator.rewindFunction 0
  have hLocNd : ((fn.params ++ fn.locals).map (·.1)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by decide +kernel
  have hLblNd : (collectLabels fn.body).Nodup := by decide +kernel
  refine validateFunction_ok_of_nodup m fn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  have hL : ∀ p ∈ (fn.params ++ fn.locals).toList,
      (validationContext m.checkIndex m fn).localKind? p.1 = some p.2 :=
    fun p hp => validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd p hp
  exact validateFunction_rewindBody hMem hGlob0 rfl
    (hL (⟨`address⟩, .uint32) (by decide))
    (hL (⟨`current⟩, .uint32) (by decide))
    (hL (⟨`freeListCursor⟩, .uint32) (by decide))

private theorem validateFunction_boundedRewind {m : Fir.Wasm.Module}
    (desc : ResidentPanicReport.Descriptor)
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (rprBoundedRewind desc (ResidentAllocator.rewindFunction 0)) = .ok () := by
  let fn := rprBoundedRewind desc (ResidentAllocator.rewindFunction 0)
  have hFnEq : fn = { ResidentAllocator.rewindFunction 0 with
      body := [.localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat desc.finish), .i32LtU,
        .ifElse [.unreachable] []] ++ (ResidentAllocator.rewindFunction 0).body } := rfl
  have hParams : fn.params = (ResidentAllocator.rewindFunction 0).params := rfl
  have hLocals : fn.locals = (ResidentAllocator.rewindFunction 0).locals := rfl
  have hLocNd : ((fn.params ++ fn.locals).map (·.1)).toList.Nodup := by
    rw [hParams, hLocals]; decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by
    rw [hParams, hLocals]; decide +kernel
  have hLblNd : (collectLabels fn.body).Nodup := by
    have hCollectCons : ∀ i rest, collectLabels (i :: rest) = collectLabelsInstruction i ++ collectLabels rest := by
      intro i rest
      unfold collectLabels
      simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    have hEq : collectLabels fn.body = collectLabels (ResidentAllocator.rewindFunction 0).body := by
      rw [hFnEq]
      simp only [List.cons_append, List.nil_append, hCollectCons, collectLabelsInstruction,
        collectLabels, List.attach_nil, List.flatMap_nil,
        List.append_nil]
    rw [hEq]; decide +kernel
  refine validateFunction_ok_of_nodup m fn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  have hL : ∀ p ∈ (fn.params ++ fn.locals).toList,
      (validationContext m.checkIndex m fn).localKind? p.1 = some p.2 :=
    fun p hp => validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd p hp
  have hParamsLocals : (fn.params ++ fn.locals).toList =
      [(⟨`address⟩, .uint32), (⟨`current⟩, .uint32), (⟨`freeListCursor⟩, .uint32)] := by
    rw [hParams, hLocals]; decide +kernel
  have hAddr : (validationContext m.checkIndex m fn).localKind? ⟨`address⟩ = some .uint32 :=
    hL (⟨`address⟩, .uint32) (by rw [hParamsLocals]; simp)
  have hCur : (validationContext m.checkIndex m fn).localKind? ⟨`current⟩ = some .uint32 :=
    hL (⟨`current⟩, .uint32) (by rw [hParamsLocals]; simp)
  have hFLC : (validationContext m.checkIndex m fn).localKind? ⟨`freeListCursor⟩ = some .uint32 :=
    hL (⟨`freeListCursor⟩, .uint32) (by rw [hParamsLocals]; simp)
  have hPre : checkInstructions (validationContext m.checkIndex m fn) (some [])
      [.localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat desc.finish), .i32LtU,
       .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
    simp only [checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hAddr,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hRest := validateFunction_rewindBody hMem hGlob0 rfl hAddr hCur hFLC
  change checkInstructions (validationContext m.checkIndex m fn) (some []) fn.body = _
  rw [hFnEq]
  change checkInstructions (validationContext m.checkIndex m fn) (some [])
    ([.localGet ⟨`address⟩, .i32Const .uint32 (UInt32.ofNat desc.finish), .i32LtU,
      .ifElse [.unreachable] []] ++ (ResidentAllocator.rewindFunction 0).body) = _
  rw [checkInstructions_append, hPre]
  simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hRest]
  rfl

private theorem validateFunction_allocateFunction {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hGlob0 : m.globalKinds[0]? = some .uint32) :
    Fir.Wasm.validateFunction m (ResidentAllocator.allocateFunction 0) = .ok () := by
  let fn := ResidentAllocator.allocateFunction 0
  have hLocNd : ((fn.params ++ fn.locals).map (·.1)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by decide +kernel
  have hLblNd : (collectLabels fn.body).Nodup := by decide +kernel
  refine validateFunction_ok_of_nodup m fn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  let ctx0 := validationContext m.checkIndex m fn
  let ctx : List LabelTarget → CheckContext := fun ls => { ctx0 with labels := ls }
  have hCtxMem : ∀ ls, (ctx ls).module.memory.isSome = true := fun _ => hMem
  have hG0 : ∀ ls, (ctx ls).globalKinds[0]? = some .uint32 := fun _ => hGlob0
  have hFnRes : ∀ ls, (ctx ls).function.results = #[.uint32] := fun _ => rfl
  have hL : ∀ p ∈ (fn.params ++ fn.locals).toList,
      ∀ ls, (ctx ls).localKind? p.1 = some p.2 :=
    fun p hp _ => validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd p hp
  have hReq : ∀ ls, (ctx ls).localKind? ⟨`requestedBytes⟩ = some .uint32 := hL (⟨`requestedBytes⟩, .uint32) (by decide)
  have hCur : ∀ ls, (ctx ls).localKind? ⟨`current⟩ = some .uint32 := hL (⟨`current⟩, .uint32) (by decide)
  have hEnd : ∀ ls, (ctx ls).localKind? ⟨`allocationEnd⟩ = some .uint32 := hL (⟨`allocationEnd⟩, .uint32) (by decide)
  have hReqP : ∀ ls, (ctx ls).localKind? ⟨`requiredPages⟩ = some .uint32 := hL (⟨`requiredPages⟩, .uint32) (by decide)
  have hCurP : ∀ ls, (ctx ls).localKind? ⟨`currentPages⟩ = some .uint32 := hL (⟨`currentPages⟩, .uint32) (by decide)
  have hGrow : ∀ ls, (ctx ls).localKind? ⟨`growResult⟩ = some .uint32 := hL (⟨`growResult⟩, .uint32) (by decide)
  have hAB : ∀ ls, (ctx ls).localKind? ⟨`allocationBytes⟩ = some .uint32 := hL (⟨`allocationBytes⟩, .uint32) (by decide)
  have hBA : ∀ ls, (ctx ls).localKind? ⟨`bucketAddress⟩ = some .uint32 := hL (⟨`bucketAddress⟩, .uint32) (by decide)
  have hCand : ∀ ls, (ctx ls).localKind? ⟨`candidate⟩ = some .uint32 := hL (⟨`candidate⟩, .uint32) (by decide)
  have hPrev : ∀ ls, (ctx ls).localKind? ⟨`previous⟩ = some .uint32 := hL (⟨`previous⟩, .uint32) (by decide)
  have hNext : ∀ ls, (ctx ls).localKind? ⟨`next⟩ = some .uint32 := hL (⟨`next⟩, .uint32) (by decide)
  -- Validate `validateCandidateBody` under arbitrary label stack `ls`
  have hValCand : ∀ ls, checkInstructions (ctx ls) (some []) ResidentAllocator.validateCandidateBody =
      .ok { fallthrough := some [], branches := [] } := by
    intro ls
    have hSplit : ResidentAllocator.validateCandidateBody =
        ([.localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes),
          .i32Add, .localSet ⟨`allocationEnd⟩,
          .localGet ⟨`allocationEnd⟩, .localGet ⟨`candidate⟩, .i32LtU, .ifElse [.unreachable] [],
          .localGet ⟨`current⟩, .localGet ⟨`allocationEnd⟩, .i32LtU, .ifElse [.unreachable] []] ++
         [.localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset),
          .i32Const .uint32 Concrete.ObjectKind.freed.code, .i32Ne, .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerFlagsOffset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerRefCountOffset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
          .ifElse [.unreachable] []] ++
         [.localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux1Offset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux2Offset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux3Offset),
          .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAllocationBytesOffset),
          .localSet ⟨`allocationBytes⟩] ++
         [.localGet ⟨`allocationBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
          .ifElse [.unreachable] [],
          .localGet ⟨`allocationBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] [],
          .localGet ⟨`candidate⟩, .localGet ⟨`allocationBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
          .localGet ⟨`allocationEnd⟩, .localGet ⟨`candidate⟩, .i32LtU, .ifElse [.unreachable] [],
          .localGet ⟨`current⟩, .localGet ⟨`allocationEnd⟩, .i32LtU, .ifElse [.unreachable] []]) := by rfl
    rw [hSplit, checkInstructions_append, checkInstructions_append, checkInstructions_append]
    have c1 : checkInstructions (ctx ls) (some [])
        [.localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
         .i32And, .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes),
         .i32Add, .localSet ⟨`allocationEnd⟩,
         .localGet ⟨`allocationEnd⟩, .localGet ⟨`candidate⟩, .i32LtU, .ifElse [.unreachable] [],
         .localGet ⟨`current⟩, .localGet ⟨`allocationEnd⟩, .i32LtU, .ifElse [.unreachable] []] =
        .ok { fallthrough := some [], branches := [] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCand, hEnd, hCur,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    have c2 : checkInstructions (ctx ls) (some [])
        [.localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerKindOffset),
         .i32Const .uint32 Concrete.ObjectKind.freed.code, .i32Ne, .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerFlagsOffset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerRefCountOffset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux0Offset),
         .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckLoadPhysical, valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hCand,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    have c3 : checkInstructions (ctx ls) (some [])
        [.localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux1Offset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux2Offset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAux3Offset),
         .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .i32Load .uint32 (UInt32.ofNat Concrete.headerAllocationBytesOffset),
         .localSet ⟨`allocationBytes⟩] = .ok { fallthrough := some [], branches := [] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckLoadPhysical, mergeFallthrough, hCtxMem, hCand, hAB,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    have c4 : checkInstructions (ctx ls) (some [])
        [.localGet ⟨`allocationBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
         .ifElse [.unreachable] [],
         .localGet ⟨`allocationBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
         .i32And, .ifElse [.unreachable] [],
         .localGet ⟨`candidate⟩, .localGet ⟨`allocationBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
         .localGet ⟨`allocationEnd⟩, .localGet ⟨`candidate⟩, .i32LtU, .ifElse [.unreachable] [],
         .localGet ⟨`current⟩, .localGet ⟨`allocationEnd⟩, .i32LtU, .ifElse [.unreachable] []] =
        .ok { fallthrough := some [], branches := [] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckBinaryPhysical, valRepKind, mergeFallthrough, hAB, hCand, hEnd, hCur,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    rw [c1]; simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [c2]; simp only []
    rw [c3]; simp only []
    rw [c4]; rfl
  have hReuse : checkInstructions (ctx []) (some []) ResidentAllocator.reuseSearchBody =
      .ok { fallthrough := some [], branches := [] } := by
    have hSplit : ResidentAllocator.reuseSearchBody =
        (ResidentAllocator.bucketAddressBody ⟨`requestedBytes⟩ ⟨`bucketAddress⟩ ++
         [.localGet ⟨`bucketAddress⟩, .i32Load .uint32 0, .localSet ⟨`candidate⟩,
          .i32Const .uint32 0, .localSet ⟨`previous⟩]) ++
        [.loop ⟨`freeListSearchLoop⟩ [
          .localGet ⟨`candidate⟩,
          .ifElse
            (ResidentAllocator.validateCandidateBody ++ [
              .localGet ⟨`candidate⟩,
              .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
              .localSet ⟨`next⟩,
              .localGet ⟨`allocationBytes⟩,
              .localGet ⟨`requestedBytes⟩,
              .i32Eq,
              .ifElse [
                .localGet ⟨`previous⟩,
                .i32Eqz,
                .ifElse [
                  .localGet ⟨`bucketAddress⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 0] [
                  .localGet ⟨`previous⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
                .localGet ⟨`candidate⟩,
                .ret] [
                .localGet ⟨`candidate⟩,
                .localSet ⟨`previous⟩,
                .localGet ⟨`next⟩,
                .localSet ⟨`candidate⟩,
                .br ⟨`freeListSearchLoop⟩]])
            []]] := by rfl
    rw [hSplit, checkInstructions_append]
    have r1 : checkInstructions (ctx []) (some [])
        (ResidentAllocator.bucketAddressBody ⟨`requestedBytes⟩ ⟨`bucketAddress⟩ ++
         [.localGet ⟨`bucketAddress⟩, .i32Load .uint32 0, .localSet ⟨`candidate⟩,
          .i32Const .uint32 0, .localSet ⟨`previous⟩]) =
        .ok { fallthrough := some [], branches := [] } := by
      simp only [ResidentAllocator.bucketAddressBody, List.cons_append, List.nil_append,
        ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckLoadPhysical, valCheckBinaryPhysical, valRepKind, hCtxMem, hReq, hBA, hCand, hPrev,
        Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    have r2 : checkInstructions (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [])
        [.localGet ⟨`candidate⟩,
         .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
         .localSet ⟨`next⟩,
         .localGet ⟨`allocationBytes⟩,
         .localGet ⟨`requestedBytes⟩,
         .i32Eq,
         .ifElse [
           .localGet ⟨`previous⟩,
           .i32Eqz,
           .ifElse [
             .localGet ⟨`bucketAddress⟩,
             .localGet ⟨`next⟩,
             .i32Store .uint32 0] [
             .localGet ⟨`previous⟩,
             .localGet ⟨`next⟩,
             .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
           .localGet ⟨`candidate⟩,
           .ret] [
           .localGet ⟨`candidate⟩,
           .localSet ⟨`previous⟩,
           .localGet ⟨`next⟩,
           .localSet ⟨`candidate⟩,
           .br ⟨`freeListSearchLoop⟩]] =
        .ok { fallthrough := none, branches := [⟨`freeListSearchLoop⟩] } := by
      simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
        valCheckLoadPhysical, valCheckStorePhysical, valCheckUnaryPhysical,         valRepKind, mergeFallthrough, CheckContext.findLabel?, hCtxMem, hCand, hNext,
        hAB, hReq, hPrev, hBA, Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
      rfl
    rw [r1]; simp only [Bind.bind, Except.bind]
    have hLoopBody : checkInstructions (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [])
        [.localGet ⟨`candidate⟩,
         .ifElse
           (ResidentAllocator.validateCandidateBody ++ [
             .localGet ⟨`candidate⟩,
             .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
             .localSet ⟨`next⟩,
             .localGet ⟨`allocationBytes⟩,
             .localGet ⟨`requestedBytes⟩,
             .i32Eq,
             .ifElse [
               .localGet ⟨`previous⟩,
               .i32Eqz,
               .ifElse [
                 .localGet ⟨`bucketAddress⟩,
                 .localGet ⟨`next⟩,
                 .i32Store .uint32 0] [
                 .localGet ⟨`previous⟩,
                 .localGet ⟨`next⟩,
                 .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
               .localGet ⟨`candidate⟩,
               .ret] [
               .localGet ⟨`candidate⟩,
               .localSet ⟨`previous⟩,
               .localGet ⟨`next⟩,
               .localSet ⟨`candidate⟩,
               .br ⟨`freeListSearchLoop⟩]])
           []] = .ok { fallthrough := some [], branches := [⟨`freeListSearchLoop⟩] } := by
      have hThen : checkInstructions (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [])
          (ResidentAllocator.validateCandidateBody ++ [
             .localGet ⟨`candidate⟩,
             .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
             .localSet ⟨`next⟩,
             .localGet ⟨`allocationBytes⟩,
             .localGet ⟨`requestedBytes⟩,
             .i32Eq,
             .ifElse [
               .localGet ⟨`previous⟩,
               .i32Eqz,
               .ifElse [
                 .localGet ⟨`bucketAddress⟩,
                 .localGet ⟨`next⟩,
                 .i32Store .uint32 0] [
                 .localGet ⟨`previous⟩,
                 .localGet ⟨`next⟩,
                 .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
               .localGet ⟨`candidate⟩,
               .ret] [
               .localGet ⟨`candidate⟩,
               .localSet ⟨`previous⟩,
               .localGet ⟨`next⟩,
               .localSet ⟨`candidate⟩,
               .br ⟨`freeListSearchLoop⟩]]) =
          .ok { fallthrough := none, branches := [⟨`freeListSearchLoop⟩] } := by
        rw [checkInstructions_append, hValCand]
        simp only [Bind.bind, Except.bind, pure, Except.pure]
        rw [r2]; rfl
      have hIf : checkInstruction (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [.uint32])
          (.ifElse
            (ResidentAllocator.validateCandidateBody ++ [
              .localGet ⟨`candidate⟩,
              .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
              .localSet ⟨`next⟩,
              .localGet ⟨`allocationBytes⟩,
              .localGet ⟨`requestedBytes⟩,
              .i32Eq,
              .ifElse [
                .localGet ⟨`previous⟩,
                .i32Eqz,
                .ifElse [
                  .localGet ⟨`bucketAddress⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 0] [
                  .localGet ⟨`previous⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
                .localGet ⟨`candidate⟩,
                .ret] [
                .localGet ⟨`candidate⟩,
                .localSet ⟨`previous⟩,
                .localGet ⟨`next⟩,
                .localSet ⟨`candidate⟩,
                .br ⟨`freeListSearchLoop⟩]])
            []) = .ok { fallthrough := some [], branches := [⟨`freeListSearchLoop⟩] } := by
        simp only [checkInstruction, Bind.bind, Except.bind]
        have hPop : (some [.uint32] : Option OperandStack).mapM
            (fun s => popKinds (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]).function.name s [.uint32]) =
            .ok (some []) := by
          simp [Option.mapM, popKinds, ctx, stackMatches]; rfl
        rw [hPop]
        dsimp only
        rw [hThen]
        rfl
      have hGetC : checkInstruction (ctx [⟨⟨`freeListSearchLoop⟩, some []⟩]) (some [])
          (.localGet ⟨`candidate⟩) = .ok { fallthrough := some [.uint32] } := by
        simp only [checkInstruction, hCand, pure, Except.pure, Option.map]
        rfl
      rw [checkInstructions_cons, hGetC]
      simp only [Bind.bind, Except.bind, pure, Except.pure]
      rw [checkInstructions_cons, hIf]
      simp only [Bind.bind, Except.bind, pure, Except.pure]
      rw [checkInstructions_nil]
      rfl
    have hLoop : checkInstruction (ctx []) (some [])
        (.loop ⟨`freeListSearchLoop⟩ [
          .localGet ⟨`candidate⟩,
          .ifElse
            (ResidentAllocator.validateCandidateBody ++ [
              .localGet ⟨`candidate⟩,
              .i32Load .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset),
              .localSet ⟨`next⟩,
              .localGet ⟨`allocationBytes⟩,
              .localGet ⟨`requestedBytes⟩,
              .i32Eq,
              .ifElse [
                .localGet ⟨`previous⟩,
                .i32Eqz,
                .ifElse [
                  .localGet ⟨`bucketAddress⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 0] [
                  .localGet ⟨`previous⟩,
                  .localGet ⟨`next⟩,
                  .i32Store .uint32 (UInt32.ofNat ResidentAllocator.freeListLinkOffset)],
                .localGet ⟨`candidate⟩,
                .ret] [
                .localGet ⟨`candidate⟩,
                .localSet ⟨`previous⟩,
                .localGet ⟨`next⟩,
                .localSet ⟨`candidate⟩,
                .br ⟨`freeListSearchLoop⟩]])
            []]) = .ok { fallthrough := some [], branches := [] } := by
      unfold checkInstruction
      have hCtxEq : ({ ctx [] with labels := ⟨⟨`freeListSearchLoop⟩, some []⟩ :: (ctx []).labels } : CheckContext) =
          ctx [⟨⟨`freeListSearchLoop⟩, some []⟩] := rfl
      rw [hCtxEq]
      dsimp only
      rw [hLoopBody]
      rfl
    rw [checkInstructions_cons, hLoop]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [checkInstructions_nil]
    rfl
  have hBodySplit : fn.body =
      ([.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
        .ifElse [.unreachable] [],
        .localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
        .i32And, .ifElse [.unreachable] [],
        .globalGet 0 .uint32, .localSet ⟨`current⟩,
        .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
        .ifElse [.unreachable] [],
        .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
        .i32And, .ifElse [.unreachable] []] ++
       ResidentAllocator.reuseSearchBody ++
       ([.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
         .localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
         .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] [],
         .localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
         .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
         .memorySize, .localSet ⟨`currentPages⟩] ++
        [.localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
         .ifElse
           [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
            .memoryGrow, .localSet ⟨`growResult⟩,
            .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
            .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
           [],
         .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret])) := by
    have hPreEq :
        ([.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
          .ifElse [.unreachable] [],
          .localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] [],
          .globalGet 0 .uint32, .localSet ⟨`current⟩,
          .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
          .ifElse [.unreachable] [],
          .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] []] : List Instruction) =
        ((([.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
            .ifElse [.unreachable] []] ++
           [.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
            .i32And, .ifElse [.unreachable] []]) ++
          [.globalGet 0 .uint32, .localSet ⟨`current⟩]) ++
         [.localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
          .ifElse [.unreachable] []]) ++
        [.localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
         .i32And, .ifElse [.unreachable] []] := rfl
    have hPostEq :
        (([.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
          .localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
          .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] [],
          .localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
          .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
          .memorySize, .localSet ⟨`currentPages⟩] : List Instruction) ++
         [.localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
          .ifElse
            [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
             .memoryGrow, .localSet ⟨`growResult⟩,
             .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
             .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
            [],
          .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret]) =
        ([.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩] ++
         ([.localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
           .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []] ++
          ([.localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
            .i32Const .uint32 1, .i32Add] ++
           [.localSet ⟨`requiredPages⟩, .memorySize, .localSet ⟨`currentPages⟩,
            .localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
            .ifElse
              [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
               .memoryGrow, .localSet ⟨`growResult⟩,
               .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
               .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
              [],
            .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret]))) := rfl
    have hRaw : fn.body =
        [.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
          .ifElse [.unreachable] []] ++
        ([.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
          .i32And, .ifElse [.unreachable] []] ++
         ([.globalGet 0 .uint32, .localSet ⟨`current⟩] ++
          ([.localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
            .ifElse [.unreachable] []] ++
           ([.localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
             .i32And, .ifElse [.unreachable] []] ++
            (ResidentAllocator.reuseSearchBody ++
             ([.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩] ++
              ([.localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
                .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []] ++
               ([.localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
                 .i32Const .uint32 1, .i32Add] ++
                [.localSet ⟨`requiredPages⟩, .memorySize, .localSet ⟨`currentPages⟩,
                 .localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
                 .ifElse
                   [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
                    .memoryGrow, .localSet ⟨`growResult⟩,
                    .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
                    .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
                   [],
                 .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret])))))))) := rfl
    rw [hRaw, hPreEq, hPostEq]
    simp only [List.append_assoc]
  change checkInstructions (ctx []) (some []) fn.body = _
  rw [hBodySplit, checkInstructions_append, checkInstructions_append]
  have hPre : checkInstructions (ctx []) (some [])
      [.localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat Concrete.headerBytes), .i32LtU,
       .ifElse [.unreachable] [],
       .localGet ⟨`requestedBytes⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
       .i32And, .ifElse [.unreachable] [],
       .globalGet 0 .uint32, .localSet ⟨`current⟩,
       .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat Concrete.heapBase), .i32LtU,
       .ifElse [.unreachable] [],
       .localGet ⟨`current⟩, .i32Const .uint32 (UInt32.ofNat (Concrete.target.heapAlignment - 1)),
       .i32And, .ifElse [.unreachable] []] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hG0, hReq, hCur,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hPost1 : checkInstructions (ctx []) (some [])
      [.localGet ⟨`current⟩, .localGet ⟨`requestedBytes⟩, .i32Add, .localSet ⟨`allocationEnd⟩,
       .localGet ⟨`allocationEnd⟩, .localGet ⟨`current⟩, .i32LtU,
       .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] [],
       .localGet ⟨`allocationEnd⟩, .i32Const .uint32 1, .i32Sub, .i32Const .uint32 16, .i32ShrU,
       .i32Const .uint32 1, .i32Add, .localSet ⟨`requiredPages⟩,
       .memorySize, .localSet ⟨`currentPages⟩] = .ok { fallthrough := some [], branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hG0,
      hCur, hReq, hEnd, hReqP, hCurP,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  have hPost2 : checkInstructions (ctx []) (some [])
      [.localGet ⟨`currentPages⟩, .localGet ⟨`requiredPages⟩, .i32LtU,
       .ifElse
         [.localGet ⟨`requiredPages⟩, .localGet ⟨`currentPages⟩, .i32Sub,
          .memoryGrow, .localSet ⟨`growResult⟩,
          .localGet ⟨`growResult⟩, .i32Const .uint32 4294967295, .i32Eq,
          .ifElse [.i32Const .uint32 ResidentAllocator.oomFrontierMark, .globalSet 0 .uint32, .unreachable] []]
         [],
       .localGet ⟨`allocationEnd⟩, .globalSet 0 .uint32, .localGet ⟨`current⟩, .ret] =
      .ok { fallthrough := none, branches := [] } := by
    simp only [ctx, checkInstructions_cons, checkInstructions_nil, checkInstruction,
      valCheckBinaryPhysical, valRepKind, mergeFallthrough, hCtxMem, hG0,       hCur, hEnd, hReqP, hCurP, hGrow,
      Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map]
    rfl
  rw [hPre]; simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hReuse]; simp only []
  rw [checkInstructions_append, hPost1]; simp only [Bind.bind, Except.bind, pure, Except.pure]
  rw [hPost2]; rfl

/-! ### Part 3C: General `ResidentPanicReport.installBounds` + `reserveRange` Coverage -/

private theorem collectInstruction_preserves_inv :
    ∀ (i : Instruction) (ops : Array RuntimeOp) (s : Std.HashSet RuntimeOp),
      ops.size ≤ (collectRuntimeOpsFrom.collectInstruction (ops, s) i).1.size ∧
      ((∀ op, s.contains op = true → 0 < ops.size) →
        ∀ op, (collectRuntimeOpsFrom.collectInstruction (ops, s) i).2.contains op = true →
          0 < (collectRuntimeOpsFrom.collectInstruction (ops, s) i).1.size) ∧
      ((∀ op, s.contains op = true → 0 < ops.size) →
        ¬ NoRuntimeOpInstr i →
        0 < (collectRuntimeOpsFrom.collectInstruction (ops, s) i).1.size) := by
  intro i ops s
  cases hi : i with
  | call t =>
      cases t with
      | declaration _ =>
          unfold collectRuntimeOpsFrom.collectInstruction
          exact ⟨Nat.le_refl _, fun h => h, fun _ hN => absurd (by simp [NoRuntimeOpInstr]) hN⟩
      | runtime op =>
          unfold collectRuntimeOpsFrom.collectInstruction
          dsimp only
          by_cases hC : s.contains op = true
          · rw [ite_eq_left hC]
            exact ⟨Nat.le_refl _, fun h => h, fun h _ => h op hC⟩
          · rw [ite_eq_right hC]
            refine ⟨by simp, fun _ _ _ => by simp, fun _ _ => by simp⟩
  | block label body =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block label body)) →
          o.size ≤ (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2.contains op = true →
              0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            (∃ x ∈ xs, ¬ NoRuntimeOpInstr x) →
            0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) := by
        intro xs
        induction xs with
        | nil => intro o st _; exact ⟨Nat.le_refl _, fun h => h, fun _ ⟨_, h, _⟩ => by cases h⟩
        | cons x rest ih =>
            intro o st hSz
            have h1 := collectInstruction_preserves_inv x o st
            have hR := ih (collectRuntimeOpsFrom.collectInstruction (o, st) x).1
              (collectRuntimeOpsFrom.collectInstruction (o, st) x).2
              (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            simp only [List.foldl_cons]
            refine ⟨Nat.le_trans h1.1 hR.1, fun hInv => hR.2.1 (h1.2.1 hInv), ?_⟩
            intro hInv ⟨y, hy, hNot⟩
            rcases List.mem_cons.mp hy with rfl | hMemR
            · exact Nat.lt_of_lt_of_le (h1.2.2 hInv hNot) hR.1
            · exact hR.2.2 (h1.2.1 hInv) ⟨y, hMemR, hNot⟩
      have hG := go body ops s (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      refine ⟨hG.1, hG.2.1, fun hInv hNot => hG.2.2 hInv ?_⟩
      apply Classical.byContradiction
      intro hNoEx
      apply hNot
      unfold NoRuntimeOpInstr
      intro x hx
      apply Classical.byContradiction
      intro hNx
      exact hNoEx ⟨x, hx, hNx⟩
  | loop label body =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop label body)) →
          o.size ≤ (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2.contains op = true →
              0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            (∃ x ∈ xs, ¬ NoRuntimeOpInstr x) →
            0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) := by
        intro xs
        induction xs with
        | nil => intro o st _; exact ⟨Nat.le_refl _, fun h => h, fun _ ⟨_, h, _⟩ => by cases h⟩
        | cons x rest ih =>
            intro o st hSz
            have h1 := collectInstruction_preserves_inv x o st
            have hR := ih (collectRuntimeOpsFrom.collectInstruction (o, st) x).1
              (collectRuntimeOpsFrom.collectInstruction (o, st) x).2
              (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            simp only [List.foldl_cons]
            refine ⟨Nat.le_trans h1.1 hR.1, fun hInv => hR.2.1 (h1.2.1 hInv), ?_⟩
            intro hInv ⟨y, hy, hNot⟩
            rcases List.mem_cons.mp hy with rfl | hMemR
            · exact Nat.lt_of_lt_of_le (h1.2.2 hInv hNot) hR.1
            · exact hR.2.2 (h1.2.1 hInv) ⟨y, hMemR, hNot⟩
      have hG := go body ops s (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      refine ⟨hG.1, hG.2.1, fun hInv hNot => hG.2.2 hInv ?_⟩
      apply Classical.byContradiction
      intro hNoEx
      apply hNot
      unfold NoRuntimeOpInstr
      intro x hx
      apply Classical.byContradiction
      intro hNx
      exact hNoEx ⟨x, hx, hNx⟩
  | ifElse t e =>
      unfold collectRuntimeOpsFrom.collectInstruction
      have go : ∀ (xs : List Instruction) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
          (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          o.size ≤ (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2.contains op = true →
              0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) ∧
          ((∀ op, st.contains op = true → 0 < o.size) →
            (∃ x ∈ xs, ¬ NoRuntimeOpInstr x) →
            0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) := by
        intro xs
        induction xs with
        | nil => intro o st _; exact ⟨Nat.le_refl _, fun h => h, fun _ ⟨_, h, _⟩ => by cases h⟩
        | cons x rest ih =>
            intro o st hSz
            have h1 := collectInstruction_preserves_inv x o st
            have hR := ih (collectRuntimeOpsFrom.collectInstruction (o, st) x).1
              (collectRuntimeOpsFrom.collectInstruction (o, st) x).2
              (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            simp only [List.foldl_cons]
            refine ⟨Nat.le_trans h1.1 hR.1, fun hInv => hR.2.1 (h1.2.1 hInv), ?_⟩
            intro hInv ⟨y, hy, hNot⟩
            rcases List.mem_cons.mp hy with rfl | hMemR
            · exact Nat.lt_of_lt_of_le (h1.2.2 hInv hNot) hR.1
            · exact hR.2.2 (h1.2.1 hInv) ⟨y, hMemR, hNot⟩
      have hT := go t ops s (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      have hE := go e (t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s)).1
        (t.foldl collectRuntimeOpsFrom.collectInstruction (ops, s)).2
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      refine ⟨Nat.le_trans hT.1 hE.1, fun hInv => hE.2.1 (hT.2.1 hInv), ?_⟩
      intro hInv hNot
      have hEx : (∃ x ∈ t, ¬ NoRuntimeOpInstr x) ∨ (∃ x ∈ e, ¬ NoRuntimeOpInstr x) := by
        apply Classical.byContradiction
        intro hNo
        apply hNot
        unfold NoRuntimeOpInstr
        constructor
        · intro x hx; apply Classical.byContradiction; intro hNx; exact hNo (Or.inl ⟨x, hx, hNx⟩)
        · intro x hx; apply Classical.byContradiction; intro hNx; exact hNo (Or.inr ⟨x, hx, hNx⟩)
      rcases hEx with hExT | hExE
      · exact Nat.lt_of_lt_of_le (hT.2.2 hInv hExT) hE.1
      · exact hE.2.2 (hT.2.1 hInv) hExE
  | _ =>
      unfold collectRuntimeOpsFrom.collectInstruction
      exact ⟨Nat.le_refl _, fun h => h, fun _ hN => absurd (by simp [NoRuntimeOpInstr]) hN⟩
termination_by i => sizeOf i
decreasing_by
  all_goals
    subst hi
    exact hSz x List.mem_cons_self

private theorem noRuntimeOpInstr_of_collectRuntimeOps_empty {fns : Array Function}
    (hEmpty : collectRuntimeOps fns = #[]) :
    ∀ f ∈ fns, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
  have hList : ∀ (xs : List Instruction) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
      o.size ≤ (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size ∧
      ((∀ op, st.contains op = true → 0 < o.size) →
        ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2.contains op = true →
          0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) ∧
      ((∀ op, st.contains op = true → 0 < o.size) →
        (∃ x ∈ xs, ¬ NoRuntimeOpInstr x) →
        0 < (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1.size) := by
    intro xs
    induction xs with
    | nil => intro o st; exact ⟨Nat.le_refl _, fun h => h, fun _ ⟨_, h, _⟩ => by cases h⟩
    | cons x rest ih =>
        intro o st
        have h1 := collectInstruction_preserves_inv x o st
        have hR := ih (collectRuntimeOpsFrom.collectInstruction (o, st) x).1
          (collectRuntimeOpsFrom.collectInstruction (o, st) x).2
        simp only [List.foldl_cons]
        refine ⟨Nat.le_trans h1.1 hR.1, fun hInv => hR.2.1 (h1.2.1 hInv), ?_⟩
        intro hInv ⟨y, hy, hNot⟩
        rcases List.mem_cons.mp hy with rfl | hMemR
        · exact Nat.lt_of_lt_of_le (h1.2.2 hInv hNot) hR.1
        · exact hR.2.2 (h1.2.1 hInv) ⟨y, hMemR, hNot⟩
  have hFns : ∀ (fs : List Function) (o : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
      o.size ≤ (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, st)).1.size ∧
      ((∀ op, st.contains op = true → 0 < o.size) →
        (∃ f ∈ fs, ∃ i ∈ f.body, ¬ NoRuntimeOpInstr i) →
        0 < (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, st)).1.size) := by
    intro fs
    induction fs with
    | nil => intro o st; exact ⟨Nat.le_refl _, fun _ ⟨_, h, _⟩ => by cases h⟩
    | cons f rest ih =>
        intro o st
        have hB := hList f.body o st
        have hR := ih (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).1
          (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, st)).2
        simp only [List.foldl_cons]
        refine ⟨Nat.le_trans hB.1 hR.1, ?_⟩
        intro hInv ⟨g, hg, i, hi, hNot⟩
        rcases List.mem_cons.mp hg with rfl | hMemR
        · exact Nat.lt_of_lt_of_le (hB.2.2 hInv ⟨i, hi, hNot⟩) hR.1
        · exact hR.2 (hB.2.1 hInv) ⟨g, hMemR, i, hi, hNot⟩
  intro f hf i hi
  apply Classical.byContradiction
  intro hNot
  have hPos : 0 < (collectRuntimeOps fns).size := by
    unfold collectRuntimeOps collectRuntimeOpsFrom
    dsimp only
    rw [← Array.foldl_toList]
    exact (hFns fns.toList #[] _).2 (fun op hop => by simp at hop)
      ⟨f, Array.mem_toList_iff.mpr hf, i, hi, hNot⟩
  rw [hEmpty] at hPos
  simp at hPos

private theorem beq_self_alloc_and_rpr :
    (ResidentAllocator.allocateFunction 0 == ResidentAllocator.allocateFunction 0) = true ∧
    (ResidentAllocator.frontierFunction 0 == ResidentAllocator.frontierFunction 0) = true ∧
    (ResidentAllocator.setFrontierFunction 0 == ResidentAllocator.setFrontierFunction 0) = true ∧
    (ResidentAllocator.rewindFunction 0 == ResidentAllocator.rewindFunction 0) = true ∧
    (ResidentPanicReport.appendFunction floorReportDescriptor == ResidentPanicReport.appendFunction floorReportDescriptor) = true ∧
    (ResidentPanicReport.resetFunction floorReportDescriptor == ResidentPanicReport.resetFunction floorReportDescriptor) = true := by
  decide

/-- **Part 3C (General `ResidentPanicReport.installBounds` + `reserveRange` Coverage):**
For ANY validated linked module `m` with:
- `m.runtimeOperations = #[]`, `m.memory = some ResidentRuntime.residentMemory`,
  `m.dataSegments = #[]`, `m.initializers = #[]`, `m.globals = #[rprHeapStartGlobal]`,
- `ResidentPanicReport.resetName ∈ m.exports`,
- any panic-report function present in `m.functions` matches `floorReportDescriptor`
  (and no `appendBoundsName` function is present),
- no `ResidentFallback.helperNames` and no `ResidentArray.boundsFunctions` in `m.functions`,
- the 4 public allocator functions (`frontier`, `setFrontier`, `rewind`, `allocate`) present
  at frontier index `0`:
1. `ResidentPanicReport.installBounds floorReportDescriptor m = m` (no-op);
2. `ResidentPanicReport.reserveRange floorReportDescriptor m = .ok final` with
   `Fir.Wasm.validateModule final = .ok ()`,
   `final.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 }`,
   `final.imports = m.imports`, `final.runtimeOperations = #[]`, `final.exports = m.exports`,
   and `final.functions.map (·.name) = m.functions.map (·.name)`. -/
theorem reserveRange_ok_of_linked_noBounds
    {m : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hOpsEmpty : m.runtimeOperations = #[])
    (hMem : m.memory = some ResidentRuntime.residentMemory)
    (hDataEmpty : m.dataSegments = #[])
    (hInitEmpty : m.initializers = #[])
    (hGlobals : m.globals = #[rprHeapStartGlobal])
    (hResetExp : ResidentPanicReport.resetName ∈ m.exports)
    (hRprMatch : ∀ f ∈ m.functions,
      (f.name = ResidentPanicReport.appendName → f = ResidentPanicReport.appendFunction floorReportDescriptor) ∧
      f.name ≠ ResidentPanicReport.appendBoundsName ∧
      (f.name = ResidentPanicReport.resetName → f = ResidentPanicReport.resetFunction floorReportDescriptor))
    (hNoFallback : ∀ f ∈ m.functions, f.name ∉ ResidentFallback.helperNames)
    (hNoBounds : ∀ f ∈ m.functions,
      ∀ bf ∈ ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName), f.name ≠ bf.name)
    (hAlloc : ResidentAllocator.frontierFunction 0 ∈ m.functions ∧
      ResidentAllocator.setFrontierFunction 0 ∈ m.functions ∧
      ResidentAllocator.rewindFunction 0 ∈ m.functions ∧
      ResidentAllocator.allocateFunction 0 ∈ m.functions) :
    ResidentPanicReport.installBounds floorReportDescriptor m = m ∧
    ∃ final,
      ResidentPanicReport.reserveRange floorReportDescriptor m = .ok final ∧
      Fir.Wasm.validateModule final = .ok () ∧
      final.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 } ∧
      final.imports = m.imports ∧
      final.runtimeOperations = #[] ∧
      final.exports = m.exports ∧
      final.functions.map (·.name) = m.functions.map (·.name) := by
  have ⟨hFnNd, hCDNd, hCDsNd, hOC, hCov, hOWF, hONC, hIP, hIK, hIN, hDN, hExpNd, hExpIn,
      hINd, hIS, hLV, hGO, hFO⟩ := validateModuleShape_facts hValid
  have hMemFacts := validateModule_memory_ok_of_valid hValid
  rw [hMem] at hMemFacts
  have hFindUnique : ∀ fn ∈ m.functions, m.functions.find? (·.name == fn.name) = some fn := by
    intro fn hfn
    have hNE : m.functions.find? (·.name == fn.name) ≠ none := by
      intro hN
      exact (Array.find?_eq_none.mp hN fn hfn) (by simp)
    cases hF : m.functions.find? (·.name == fn.name) with
    | none => exact absurd hF hNE
    | some g =>
        have hMemG := Array.mem_of_find?_eq_some hF
        have hEqG : g.name = fn.name := beq_iff_eq.mp (Array.find?_some (p := fun (x : Function) => x.name == fn.name) hF)
        obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hMemG
        obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hfn
        have hIdxEq : i1 = i2 := by
          have h1 : (m.functions.map (·.name)).toList[i1]'(by simpa using hi1) = g.name := by simp [hAt1]
          have h2 : (m.functions.map (·.name)).toList[i2]'(by simpa using hi2) = fn.name := by simp [hAt2]
          exact nodup_getElem_inj hFnNd (by simpa using hi1) (by simpa using hi2) (by rw [h1, h2, hEqG])
        subst hIdxEq; rw [← hAt1, hAt2]
  have hBoundsNamesEq :
      (ResidentArray.boundsFunctions none).map (·.name) =
      (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).map (·.name) := by
    apply Array.ext'
    simp only [ResidentArray.boundsFunctions, Array.toList_map, Array.toList_flatMap,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_append, List.map_cons, List.map_nil]
    rfl
  have hInstBounds : ResidentPanicReport.installBounds floorReportDescriptor m = m := by
    unfold ResidentPanicReport.installBounds
    dsimp only
    have hNoChange : (m.functions.map fun function =>
        match (ResidentArray.boundsFunctions.zip
          (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
          (·.1 == function) with
        | some (_, reporting) => reporting
        | none => function) = m.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall
      intro f hf
      have hNone : (ResidentArray.boundsFunctions.zip
          (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
          (·.1 == f) = none := by
        rw [Array.find?_eq_none]
        intro pair hPair hEq
        have hEqNm : pair.1.name = f.name := by
          have hLaw : ∀ (a b : Function), (a == b) = true → a.name = b.name := by
            intro a b h
            cases a; cases b
            unfold BEq.beq instBEqFunction instBEqFunction.beq at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact h.1
          exact hLaw pair.1 f hEq
        obtain ⟨idx, hIdx, hAt⟩ := Array.mem_iff_getElem.mp hPair
        have hIdx1 : idx < ResidentArray.boundsFunctions.size := by
          simp [Array.size_zip] at hIdx; omega
        have hPair1 : pair.1 = ResidentArray.boundsFunctions[idx]'hIdx1 := by
          rw [← hAt]; simp [Array.getElem_zip]
        have hIn1 : pair.1 ∈ ResidentArray.boundsFunctions := hPair1 ▸ Array.getElem_mem hIdx1
        have hInNames : pair.1.name ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).map (·.name) := by
          rw [← hBoundsNamesEq]
          exact Array.mem_map.mpr ⟨pair.1, hIn1, rfl⟩
        obtain ⟨bf, hbf, hBfNm⟩ := Array.mem_map.mp hInNames
        exact hNoBounds f (Array.mem_toList_iff.mp hf) bf hbf (by rw [← hEqNm, hBfNm])
      simp [hNone]
    change (if (m.functions.map fun function =>
        match (ResidentArray.boundsFunctions.zip
          (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
          (·.1 == function) with
        | some (_, reporting) => reporting
        | none => function) == m.functions then m else _) = m
    rw [hNoChange, beq_self_eq_true]
    rfl
  have hAllocGlob : rprAllocatorGlobals? m = some (rprAllocatorGlobalsMk 0 none) := by
    unfold rprAllocatorGlobals?
    have hCacheSize : m.cacheGlobalKinds.size = 0 := by simp [Module.cacheGlobalKinds, hInitEmpty]
    have hGlobSize : m.globals.size = 1 := by simp [hGlobals]
    have hFAlloc := hFindUnique _ hAlloc.2.2.2
    have hFFront := hFindUnique _ hAlloc.1
    have hFSetF := hFindUnique _ hAlloc.2.1
    have hFRew := hFindUnique _ hAlloc.2.2.1
    change (do
      let indices := (List.range m.globals.size).map (m.cacheGlobalKinds.size + ·)
      let allocate ← m.functions.find? (·.name == ResidentAllocator.allocateName)
      let frontier ← indices.find? fun index => ResidentAllocator.allocateFunction index == allocate
      let same := fun (function : Function) =>
        (m.functions.find? (·.name == function.name)).all (· == function)
      guard (same (ResidentAllocator.frontierFunction frontier))
      guard (same (ResidentAllocator.setFrontierFunction frontier))
      if same (ResidentAllocator.rewindFunction frontier) then
        return rprAllocatorGlobalsMk frontier none
      else
        let floor ← indices.find? fun index =>
          same (ResidentAllocator.cacheAwareRewindFunction frontier index)
        return rprAllocatorGlobalsMk frontier (some floor) : Option rprAllocatorGlobals) = _
    rw [hCacheSize, hGlobSize]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      Nat.zero_add]
    have hFAlloc' : m.functions.find? (·.name == ResidentAllocator.allocateName) =
        some (ResidentAllocator.allocateFunction 0) := hFAlloc
    rw [hFAlloc']
    simp only [Bind.bind, Option.bind, List.find?_cons, beq_self_alloc_and_rpr.1,
      Option.all, guard, pure, Pure.pure]
    have hFF' : m.functions.find? (·.name == (ResidentAllocator.frontierFunction 0).name) =
        some (ResidentAllocator.frontierFunction 0) := hFFront
    have hSF' : m.functions.find? (·.name == (ResidentAllocator.setFrontierFunction 0).name) =
        some (ResidentAllocator.setFrontierFunction 0) := hFSetF
    have hRW' : m.functions.find? (·.name == (ResidentAllocator.rewindFunction 0).name) =
        some (ResidentAllocator.rewindFunction 0) := hFRew
    rw [hFF', hSF', hRW']
    simp
  let finalFns := m.functions.map fun fn =>
    if (fn.name == ResidentAllocator.rewindName && true) = true then
      rprBoundedRewind floorReportDescriptor fn
    else fn
  let final : Fir.Wasm.Module := {
    m with
    functions := finalFns
    globals := #[{ rprHeapStartGlobal with init := .i32 (UInt32.ofNat floorReportDescriptor.finish) }]
    memory := some { ResidentRuntime.residentMemory with pagesMin := 2 } }
  have hFinalNames : final.functions.map (·.name) = m.functions.map (·.name) := by
    apply Array.ext'; simp only [final, finalFns, Array.toList_map, List.map_map]
    apply List.map_congr_left
    intro f _
    dsimp only [Function.comp]
    split
    · unfold rprBoundedRewind; cases f.params[0]? <;> rfl
    · rfl
  have hFinalCheckIdx : ∀ t, final.checkIndex.callSignature? t = m.checkIndex.callSignature? t := by
    intro t
    cases t with
    | runtime op =>
        rfl
    | declaration nm =>
        simp only [CheckIndex.callSignature?, Module.checkIndex, final, finalFns,
          ← Array.foldl_toList, Array.toList_map, Std.HashMap.get?_eq_getElem?]
        have hMapEq : ∀ (fs : List Function) (acc : Std.HashMap Name Signature),
            (fs.map fun fn => if (fn.name == ResidentAllocator.rewindName && true) = true then
                rprBoundedRewind floorReportDescriptor fn else fn).foldl
              (fun calls fn => valInsertDeclCall calls fn.name fn.signature) acc =
            fs.foldl (fun calls fn => valInsertDeclCall calls fn.name fn.signature) acc := by
          intro fs
          induction fs with
          | nil => intro acc; rfl
          | cons f rest ih =>
              intro acc
              simp only [List.map_cons, List.foldl_cons]
              have hSigEq : (if (f.name == ResidentAllocator.rewindName && true) = true then
                  rprBoundedRewind floorReportDescriptor f else f).name = f.name ∧
                (if (f.name == ResidentAllocator.rewindName && true) = true then
                  rprBoundedRewind floorReportDescriptor f else f).signature = f.signature := by
                split
                · unfold rprBoundedRewind Function.signature; cases f.params[0]? <;> exact ⟨rfl, rfl⟩
                · exact ⟨rfl, rfl⟩
              rw [hSigEq.1, hSigEq.2]
              exact ih _
        rw [hMapEq]
        have hSizeEq : (m.functions.map fun fn =>
            if (fn.name == ResidentAllocator.rewindName && true) = true then
              rprBoundedRewind floorReportDescriptor fn else fn).size = m.functions.size := by simp
        rw [hSizeEq]
  have hOldOps : collectRuntimeOps m.functions = #[] := by
    have hC := hCov
    rw [hOpsEmpty] at hC
    unfold runtimeOperationsCover at hC
    by_cases hEq : ((#[] : Array RuntimeOp) == collectRuntimeOps m.functions) = true
    · exact (beq_iff_eq.mp hEq).symm
    · rw [ite_eq_right hEq] at hC
      simp only [Bool.and_eq_true] at hC
      cases hList : collectRuntimeOps m.functions with
      | mk xs =>
          cases xs with
          | nil => rfl
          | cons op rest =>
              have hIn := List.all_eq_true.mp hC.1 op (by simp [hList])
              simp at hIn
  have hFinalOps : collectRuntimeOps final.functions = #[] := by
    have hNoM := noRuntimeOpInstr_of_collectRuntimeOps_empty hOldOps
    apply collectRuntimeOps_eq_empty_of_no_ops
    intro f hf
    obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.mp hf
    split
    · intro i hi
      cases hP : f0.params[0]? with
      | none => simp [rprBoundedRewind, hP] at hi; exact hNoM f0 hf0 i hi
      | some p =>
          simp only [rprBoundedRewind, hP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with (rfl | rfl | rfl | rfl) | hOld
          · simp [NoRuntimeOpInstr]
          · simp [NoRuntimeOpInstr]
          · simp [NoRuntimeOpInstr]
          · simp [NoRuntimeOpInstr]
          · exact hNoM f0 hf0 i hOld
    · exact hNoM f0 hf0
  have hValFinal : Fir.Wasm.validateModule final = .ok () := by
    apply validateModule_ok_of_parts
    · rw [hFinalNames]; exact hFnNd
    · exact hCDNd
    · exact hCDsNd
    · exact hOC
    · simp [final, hOpsEmpty, hFinalOps, runtimeOperationsCover]
    · exact hOWF
    · exact hONC
    · exact hIP
    · exact hIK
    · exact hIN
    · simpa [final, hFinalNames] using hDN
    · exact hExpNd
    · simpa [final, hFinalNames] using hExpIn
    · refine ⟨by decide, fun _ h => by simp [ResidentRuntime.residentMemory] at h,
        fun expName hEN e he => hMemFacts.2.2.1 expName hEN e he,
        fun _ h => by simp [final, hDataEmpty] at h⟩
    · exact hINd
    · intro init hinit; simp [final, hInitEmpty] at hinit
    · simp [final, hInitEmpty, Module.lazyCacheInitializersValid, listAllUnique]
    · intro g hg
      simp only [final, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; rfl
    · intro f hf
      obtain ⟨f0, hf0, rfl⟩ := Array.mem_map.mp hf
      by_cases hIsRew : (f0.name == ResidentAllocator.rewindName && true) = true
      · rw [ite_eq_left hIsRew]
        have hNmEq : f0.name = ResidentAllocator.rewindName := by
          simp only [Bool.and_true, beq_iff_eq] at hIsRew; exact hIsRew
        have hF0Eq : f0 = ResidentAllocator.rewindFunction 0 := by
          have h1 := hFindUnique f0 hf0
          have h2 := hFindUnique _ hAlloc.2.2.1
          rw [hNmEq] at h1
          exact Option.some.inj (h1.symm.trans h2)
        rw [hF0Eq]
        exact validateFunction_boundedRewind floorReportDescriptor
          (by simp [final])
          (by simp [final, Module.globalKinds, Module.cacheGlobalKinds, hInitEmpty, rprHeapStartGlobal])
      · rw [ite_eq_right hIsRew]
        have hGKEq : final.globalKinds = m.globalKinds := by
          simp [final, Module.globalKinds, Module.cacheGlobalKinds, hInitEmpty, hGlobals,
            rprHeapStartGlobal]
        exact validateFunction_mono (m1 := m) (m2 := final)
          (fun _ => by simp [final])
          (fun i k hk => by
            simp only [validationContext, CheckContext.globalKinds, Module.checkIndex] at hk ⊢
            rw [hGKEq]; exact hk)
          (fun t s hs => by
            simp only [validationContext, CheckContext.callSignature?] at hs ⊢
            rw [hFinalCheckIdx t]; exact hs)
          (hFO f0 hf0)
  refine ⟨hInstBounds, final, ?_, hValFinal, rfl, rfl, hOpsEmpty, rfl, hFinalNames⟩
  unfold ResidentPanicReport.reserveRange rprValidateInput rprValidateOutput
  simp only [hValid, Except.mapError, Bind.bind, Except.bind, pure, Except.pure,
    hOpsEmpty, Array.any_empty, Bool.false_eq_true, ↓reduceIte, hMem, beq_self_eq_true,
    hDataEmpty, Array.toList_empty, List.zipIdx_nil, List.forIn_nil]
  have hResetCont : m.exports.contains ResidentPanicReport.resetName = true :=
    array_contains_of_mem hResetExp
  have hExpAll : (#[ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.appendBoundsFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor].all fun function =>
        m.functions.all fun candidate =>
          candidate.name != function.name || candidate == function) = true := by
    rw [Array.all_eq_true']
    intro fn hfn
    rw [Array.all_eq_true']
    intro cand hcand
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl
    · by_cases hEq : cand.name = ResidentPanicReport.appendName
      · rw [(hRprMatch cand hcand).1 hEq, beq_self_alloc_and_rpr.2.2.2.2.1]; simp
      · simp [ResidentPanicReport.appendFunction, bne_iff_ne, hEq]
    · simp [ResidentPanicReport.appendBoundsFunction, bne_iff_ne, (hRprMatch cand hcand).2.1]
    · by_cases hEq : cand.name = ResidentPanicReport.resetName
      · rw [(hRprMatch cand hcand).2.2 hEq, beq_self_alloc_and_rpr.2.2.2.2.2]; simp
      · simp [ResidentPanicReport.resetFunction, bne_iff_ne, hEq]
  have hNoFb : (ResidentFallback.helperNames.any fun name => m.functions.any (·.name == name)) = false := by
    cases hA : (ResidentFallback.helperNames.any fun name => m.functions.any (·.name == name)) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hIn⟩ := Array.any_eq_true.mp hA
        obtain ⟨j, hj, hEq⟩ := Array.any_eq_true.mp hIn
        have hNmEq := beq_iff_eq.mp hEq
        exact absurd (hNmEq ▸ Array.getElem_mem hi) (hNoFallback _ (Array.getElem_mem hj))
  rw [hResetCont, hExpAll, hNoFb]
  simp only [Bool.and_self, ↓reduceIte, Bool.false_eq_true]
  rw [forIn_array_except_ok (h := by
    intro f hf
    have hAny : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
        (·.name == f.name)) = false := by
      cases hA : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
          (·.name == f.name)) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          exact absurd (beq_iff_eq.mp hEq).symm (hNoBounds f hf _ (Array.getElem_mem hi))
    simp [hAny])]
  dsimp only
  rw [hAllocGlob]
  dsimp only
  have hCacheZero : m.cacheGlobalKinds.size = 0 := by simp [Module.cacheGlobalKinds, hInitEmpty]
  have hSetGlob : (#[rprHeapStartGlobal]).set! 0
      { rprHeapStartGlobal with init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } =
      #[{ rprHeapStartGlobal with init := .i32 (UInt32.ofNat floorReportDescriptor.finish) }] := rfl
  have hGetGlob : (#[rprHeapStartGlobal])[0]? = some rprHeapStartGlobal := rfl
  have hSomeGlobSelf : (some rprHeapStartGlobal == some rprHeapStartGlobal) = true := rfl
  have hPages : (floorReportDescriptor.finish + 65536 - 1) / 65536 = 2 := by decide
  simp only [hGlobals, hCacheZero, Option.toList_none, List.append_nil, List.forIn_cons,
    List.forIn_nil, Nat.sub_zero, hGetGlob, hSomeGlobSelf, ↓reduceIte,
    Bind.bind, Except.bind, pure, Except.pure, Option.isNone_none]
  have hModEq : ({
      imports := m.imports
      functions := m.functions.map fun function =>
        if (function.name == ResidentAllocator.rewindName && true) = true then
          rprBoundedRewind floorReportDescriptor function
        else function
      exports := m.exports
      initializers := m.initializers
      runtimeOperations := #[]
      closureDispatch := m.closureDispatch
      closureDescriptors := m.closureDescriptors
      memory := some {
        pagesMin := UInt32.ofNat ((floorReportDescriptor.finish + 65536 - 1) / 65536)
        pagesMax := ResidentRuntime.residentMemory.pagesMax
        exportName := ResidentRuntime.residentMemory.exportName }
      dataSegments := #[]
      globals := (#[rprHeapStartGlobal]).set! 0
        { kind := rprHeapStartGlobal.kind, init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } } : Fir.Wasm.Module) = final := by
    have hSet2 : (#[rprHeapStartGlobal]).set! 0
        { kind := rprHeapStartGlobal.kind, init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } =
        #[{ rprHeapStartGlobal with init := .i32 (UInt32.ofNat floorReportDescriptor.finish) }] := rfl
    rw [hSet2, hPages]
    simp [final, finalFns, hOpsEmpty, hDataEmpty, rprHeapStartGlobal]
  have hTargetEq :
      Except.map (fun _ => {
        imports := m.imports
        functions := m.functions.map fun function =>
          if (function.name == ResidentAllocator.rewindName && true) = true then
            rprBoundedRewind floorReportDescriptor function
          else function
        exports := m.exports
        initializers := m.initializers
        runtimeOperations := #[]
        closureDispatch := m.closureDispatch
        closureDescriptors := m.closureDescriptors
        memory := some {
          pagesMin := UInt32.ofNat ((floorReportDescriptor.finish + 65536 - 1) / 65536)
          pagesMax := ResidentRuntime.residentMemory.pagesMax
          exportName := ResidentRuntime.residentMemory.exportName }
        dataSegments := #[]
        globals := (#[rprHeapStartGlobal]).set! 0
          { kind := rprHeapStartGlobal.kind, init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } })
        (Except.mapError ResidentPanicReport.Error.invalidOutput (Fir.Wasm.validateModule {
          imports := m.imports
          functions := m.functions.map fun function =>
            if (function.name == ResidentAllocator.rewindName && true) = true then
              rprBoundedRewind floorReportDescriptor function
            else function
          exports := m.exports
          initializers := m.initializers
          runtimeOperations := #[]
          closureDispatch := m.closureDispatch
          closureDescriptors := m.closureDescriptors
          memory := some {
            pagesMin := UInt32.ofNat ((floorReportDescriptor.finish + 65536 - 1) / 65536)
            pagesMax := ResidentRuntime.residentMemory.pagesMax
            exportName := ResidentRuntime.residentMemory.exportName }
          dataSegments := #[]
          globals := (#[rprHeapStartGlobal]).set! 0
            { kind := rprHeapStartGlobal.kind, init := .i32 (UInt32.ofNat floorReportDescriptor.finish) } })) =
      Except.map (fun _ => final)
        (Except.mapError ResidentPanicReport.Error.invalidOutput (Fir.Wasm.validateModule final)) :=
    congrArg (fun mod => Except.map (fun _ => mod)
      (Except.mapError ResidentPanicReport.Error.invalidOutput (Fir.Wasm.validateModule mod))) hModEq
  exact hTargetEq.trans (by rw [hValFinal]; rfl)

/-! ### Part 3D: General Persistent-Planning & Helper-Tail-Call Coverage (Plan 1 + `.cacheSets` + Plan 2) -/

mutual
  private def noRtInstrBool : Instruction → Bool
    | .call (.runtime _) => false
    | .block _ body => noRtListBool body
    | .loop _ body => noRtListBool body
    | .ifElse t e => noRtListBool t && noRtListBool e
    | _ => true

  private def noRtListBool : List Instruction → Bool
    | [] => true
    | i :: rest => noRtInstrBool i && noRtListBool rest
end

private theorem noRuntimeOpInstr_of_noRtInstrBool :
    ∀ (i : Instruction), noRtInstrBool i = true → NoRuntimeOpInstr i := by
  have go : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n → noRtInstrBool i = true → NoRuntimeOpInstr i := by
    intro n
    induction n with
    | zero => intro i hSz; cases i <;> simp at hSz
    | succ k ih =>
        have goList : ∀ (xs : List Instruction), sizeOf xs ≤ k → noRtListBool xs = true →
            ∀ x ∈ xs, NoRuntimeOpInstr x := by
          intro xs
          induction xs with
          | nil => intro _ _ _ h; cases h
          | cons a rest ihL =>
              intro hSz hL x hx
              simp only [noRtListBool, Bool.and_eq_true] at hL
              rcases List.mem_cons.mp hx with rfl | hR
              · exact ih x (by simp at hSz; omega) hL.1
              · exact ihL (by simp at hSz; omega) hL.2 x hR
        intro i hSz h
        cases i with
        | call t =>
            cases t with
            | runtime _ => simp [noRtInstrBool] at h
            | declaration _ => unfold NoRuntimeOpInstr; trivial
        | block _ body =>
            simp only [noRtInstrBool] at h
            unfold NoRuntimeOpInstr
            exact goList body (by simp at hSz; omega) h
        | loop _ body =>
            simp only [noRtInstrBool] at h
            unfold NoRuntimeOpInstr
            exact goList body (by simp at hSz; omega) h
        | ifElse t e =>
            simp only [noRtInstrBool, Bool.and_eq_true] at h
            unfold NoRuntimeOpInstr
            exact ⟨goList t (by simp at hSz; omega) h.1, goList e (by simp at hSz; omega) h.2⟩
        | _ => unfold NoRuntimeOpInstr; trivial
  intro i h
  exact go (sizeOf i) i (Nat.le_refl _) h

private theorem noRuntimeOpInstr_of_noRtListBool :
    ∀ (xs : List Instruction), noRtListBool xs = true → ∀ i ∈ xs, NoRuntimeOpInstr i
  | [], _, _, h => by cases h
  | a :: rest, hL, i, hi => by
      simp only [noRtListBool, Bool.and_eq_true] at hL
      rcases List.mem_cons.mp hi with rfl | hR
      · exact noRuntimeOpInstr_of_noRtInstrBool i hL.1
      · exact noRuntimeOpInstr_of_noRtListBool rest hL.2 i hR

mutual
  private def callsInListInstr (allowed : List Name) : Instruction → Bool
    | .call (.declaration nm) => allowed.contains nm
    | .block _ body => callsInList allowed body
    | .loop _ body => callsInList allowed body
    | .ifElse t e => callsInList allowed t && callsInList allowed e
    | _ => true

  private def callsInList (allowed : List Name) : List Instruction → Bool
    | [] => true
    | i :: rest => callsInListInstr allowed i && callsInList allowed rest
end

mutual
  private def collectDeclCallsInstr : Instruction → List Name
    | .call (.declaration nm) => [nm]
    | .block _ body => collectDeclCalls body
    | .loop _ body => collectDeclCalls body
    | .ifElse t e => collectDeclCalls t ++ collectDeclCalls e
    | _ => []

  private def collectDeclCalls : List Instruction → List Name
    | [] => []
    | i :: rest => collectDeclCallsInstr i ++ collectDeclCalls rest
end

private theorem callsInList_eq_all_collectDeclCalls (allowed : List Name) :
    (∀ (i : Instruction), callsInListInstr allowed i = (collectDeclCallsInstr i).all (allowed.contains ·)) ∧
    (∀ (xs : List Instruction), callsInList allowed xs = (collectDeclCalls xs).all (allowed.contains ·)) := by
  have go : ∀ (n : Nat),
      (∀ (i : Instruction), sizeOf i ≤ n →
        callsInListInstr allowed i = (collectDeclCallsInstr i).all (allowed.contains ·)) ∧
      (∀ (xs : List Instruction), sizeOf xs ≤ n →
        callsInList allowed xs = (collectDeclCalls xs).all (allowed.contains ·)) := by
    intro n
    induction n with
    | zero =>
        exact ⟨fun i h => by cases i <;> simp at h, fun xs h => by cases xs <;> simp at h⟩
    | succ k ih =>
        constructor
        · intro i hSz
          cases i with
          | call t =>
              cases t with
              | runtime _ => rfl
              | declaration nm => simp [callsInListInstr, collectDeclCallsInstr]
          | block _ body =>
              simp only [callsInListInstr, collectDeclCallsInstr]
              exact ih.2 body (by simp at hSz; omega)
          | loop _ body =>
              simp only [callsInListInstr, collectDeclCallsInstr]
              exact ih.2 body (by simp at hSz; omega)
          | ifElse t e =>
              simp only [callsInListInstr, collectDeclCallsInstr, List.all_append]
              rw [ih.2 t (by simp at hSz; omega), ih.2 e (by simp at hSz; omega)]
          | _ => rfl
        · intro xs hSz
          cases xs with
          | nil => rfl
          | cons a rest =>
              simp only [callsInList, collectDeclCalls, List.all_append]
              rw [ih.1 a (by simp at hSz; omega), ih.2 rest (by simp at hSz; omega)]
  exact ⟨fun i => (go (sizeOf i)).1 i (Nat.le_refl _),
         fun xs => (go (sizeOf xs)).2 xs (Nat.le_refl _)⟩

private def replaceDotChar (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '.' then '_' else c)

private theorem string_replace_dot_underscore (s : String) :
    s.replace "." "_" = replaceDotChar s := by
  open String.Slice.Pattern in
  have hSearch :=
    (String.Slice.Pattern.Model.ForwardStringSearcher.lawfulToForwardSearcherModel
      (pat := ".") (by decide)).isValidSearchFrom_toList s.toSlice
  have hCopySplit : ∀ {pos₁ pos₂ : s.toSlice.Pos} (h : pos₁ ≤ pos₂),
      (s.toSlice.sliceFrom pos₁).copy =
        (s.toSlice.slice pos₁ pos₂ h).copy ++ (s.toSlice.sliceFrom pos₂).copy := by
    intro pos₁ pos₂ h
    have h1 := String.Slice.copy_eq_copy_sliceTo (s := s.toSlice) (pos := pos₁)
    have h2 := String.Slice.copy_eq_copy_slice (s := s.toSlice) (pos₁ := pos₁) (pos₂ := pos₂) (h := h)
    rw [h1, String.append_assoc] at h2
    exact (String.append_right_inj _).mp h2
  have hMkSplit : ∀ {t₁ t₂ : String}, s.toSlice.copy = t₁ ++ t₂ →
      ∃ p : s.toSlice.Pos, p.Splits t₁ t₂ := by
    intro t₁ t₂ hEq
    have hEqS : s = t₁ ++ t₂ := by simpa using hEq
    have hValS : t₁.rawEndPos.IsValid s := by
      rw [hEqS]
      exact (String.Pos.Raw.isValid_rawEndPos (s := t₁)).append_right t₂
    exact ⟨s.toSlice.pos t₁.rawEndPos hValS.toSlice, ⟨hEq, rfl⟩⟩
  have go : ∀ {p : s.toSlice.Pos} {l : List (String.Slice.Pattern.SearchStep s.toSlice)} (acc : String),
      String.Slice.Pattern.Model.IsValidSearchFrom "." p l →
      (l.foldl (fun
        | sofar, .matched .. => sofar ++ String.ToSlice.toSlice "_"
        | sofar, .rejected start stop => sofar ++ s.toSlice.slice! start stop) acc).toList =
      acc.toList ++ ((s.toSlice.sliceFrom p).copy.toList.map fun c => if c == '.' then '_' else c) := by
    intro p l acc hV
    induction hV generalizing acc with
    | endPos => simp
    | @matched l startPos endPos hMatch hRest ih =>
        simp only [List.foldl_cons]
        rw [ih]
        have hLe : startPos ≤ endPos := hMatch.le
        have hSlice : (s.toSlice.slice startPos endPos hLe).copy = "." := by
          have hM := hMatch.matches_slice
          simpa [String.Slice.Pattern.Model.PatternModel.Matches] using hM
        rw [hCopySplit hLe, hSlice]
        have hUnder : (String.ToSlice.toSlice "_").copy = "_" := rfl
        simp [String.toList_append, hUnder]
    | @mismatched l startPos endPos hLt hNoMatch hRest ih =>
        simp only [List.foldl_cons]
        rw [ih]
        have hLe : startPos ≤ endPos := Std.le_of_lt hLt
        have hBang : (s.toSlice.slice! startPos endPos).copy =
            (s.toSlice.slice startPos endPos hLe).copy := by
          simp [String.Slice.slice!, hLe]
        have hNoDot : ∀ c ∈ (s.toSlice.slice startPos endPos hLe).copy.toList, c ≠ '.' := by
          intro c hc hEq
          subst hEq
          obtain ⟨l1, l2, hL⟩ := List.append_of_mem hc
          have hEqApp : (s.toSlice.slice startPos endPos hLe).copy =
              String.ofList l1 ++ ("." ++ String.ofList l2) := by
            apply String.ext
            simp [String.toList_append, hL]
          have hEqApp2 : s.toSlice.copy =
              ((s.toSlice.sliceTo startPos).copy ++ String.ofList l1) ++
              ("." ++ (String.ofList l2 ++ (s.toSlice.sliceFrom endPos).copy)) := by
            rw [String.Slice.copy_eq_copy_slice (pos₁ := startPos) (pos₂ := endPos) (h := hLe), hEqApp]
            simp [String.append_assoc]
          obtain ⟨pos1, hp1⟩ := hMkSplit hEqApp2
          have hEqApp3 : s.toSlice.copy =
              (((s.toSlice.sliceTo startPos).copy ++ String.ofList l1) ++ ".") ++
              (String.ofList l2 ++ (s.toSlice.sliceFrom endPos).copy) := by
            simpa [String.append_assoc] using hEqApp2
          obtain ⟨pos2, hp2⟩ := hMkSplit hEqApp3
          have hStartS : startPos.Splits (s.toSlice.sliceTo startPos).copy (s.toSlice.sliceFrom startPos).copy :=
            String.Slice.Pos.splits startPos
          have hEndS : endPos.Splits (s.toSlice.sliceTo endPos).copy (s.toSlice.sliceFrom endPos).copy :=
            String.Slice.Pos.splits endPos
          have hPos1Ge : startPos ≤ pos1 := by
            rw [String.Slice.Pos.le_iff, hStartS.offset_eq_rawEndPos, hp1.offset_eq_rawEndPos]
            simp only [String.Pos.Raw.le_iff, String.rawEndPos, String.utf8ByteSize_append]
            omega
          have hPos1Lt : pos1 < endPos := by
            rw [String.Slice.Pos.lt_iff, hp1.offset_eq_rawEndPos, hEndS.offset_eq_rawEndPos]
            have hEndTo : (s.toSlice.sliceTo endPos).copy =
                (s.toSlice.sliceTo startPos).copy ++ (s.toSlice.slice startPos endPos hLe).copy := by
              have h1 := String.Slice.copy_eq_copy_sliceTo (s := s.toSlice) (pos := endPos)
              have h2 := String.Slice.copy_eq_copy_slice (s := s.toSlice) (pos₁ := startPos) (pos₂ := endPos) (h := hLe)
              rw [h1] at h2
              exact (String.append_left_inj _).mp h2
            rw [hEndTo, hEqApp]
            simp only [String.Pos.Raw.lt_iff, String.rawEndPos, String.utf8ByteSize_append]
            have : ".".utf8ByteSize = 1 := by decide
            omega
          have hPos1Le2 : pos1 ≤ pos2 := by
            rw [String.Slice.Pos.le_iff, hp1.offset_eq_rawEndPos, hp2.offset_eq_rawEndPos]
            simp only [String.Pos.Raw.le_iff, String.rawEndPos, String.utf8ByteSize_append]
            omega
          have hSliceDot : (s.toSlice.slice pos1 pos2 hPos1Le2).copy = "." := by
            have h1 := hp1.copy_sliceTo_eq
            have h2 := hp2.copy_sliceTo_eq
            have hEndTo : (s.toSlice.sliceTo pos2).copy =
                (s.toSlice.sliceTo pos1).copy ++ (s.toSlice.slice pos1 pos2 hPos1Le2).copy := by
              have ha := String.Slice.copy_eq_copy_sliceTo (s := s.toSlice) (pos := pos2)
              have hb := String.Slice.copy_eq_copy_slice (s := s.toSlice) (pos₁ := pos1) (pos₂ := pos2) (h := hPos1Le2)
              rw [ha] at hb
              exact (String.append_left_inj _).mp hb
            rw [h1, h2] at hEndTo
            exact ((String.append_right_inj _).mp hEndTo).symm
          have hMatches : String.Slice.Pattern.Model.MatchesAt "." pos1 := by
            refine ⟨pos2, hPos1Le2, ?_⟩
            rw [String.Slice.Pattern.Model.isLongestMatch_iff]
            refine ⟨by simpa [String.Slice.Pattern.Model.isMatch_iff,
              String.Slice.Pattern.Model.PatternModel.Matches] using hSliceDot, ?_⟩
            intro q hqLt hqM
            have hQCopy : ((s.toSlice.sliceFrom pos1).sliceTo q).copy = "." := by
              simpa [String.Slice.Pattern.Model.isMatch_iff,
                String.Slice.Pattern.Model.PatternModel.Matches] using hqM
            rw [String.Slice.Pos.lt_iff] at hqLt
            have hSq1 := (String.Slice.Pos.splits q).offset_eq_rawEndPos
            have hSq2 := (String.Slice.Pos.splits (pos1.sliceFrom pos2 hPos1Le2)).offset_eq_rawEndPos
            have hCopy2 : ((s.toSlice.sliceFrom pos1).sliceTo (pos1.sliceFrom pos2 hPos1Le2)).copy = "." := by
              simpa using hSliceDot
            rw [hSq1, hSq2, hQCopy, hCopy2] at hqLt
            exact Std.lt_irrefl hqLt
          exact hNoMatch pos1 hPos1Ge hPos1Lt hMatches
        rw [hCopySplit hLe, String.toList_append, List.map_append]
        have hMapId : ((s.toSlice.slice startPos endPos hLe).copy.toList.map fun c =>
            if c == '.' then '_' else c) = (s.toSlice.slice startPos endPos hLe).copy.toList := by
          generalize (s.toSlice.slice startPos endPos hLe).copy.toList = cs at hNoDot ⊢
          induction cs with
          | nil => rfl
          | cons ch rest ihc =>
              simp only [List.map_cons]
              have hNe : ch ≠ '.' := hNoDot ch List.mem_cons_self
              rw [ite_eq_right (by simpa using hNe), ihc (fun x hx => hNoDot x (List.mem_cons_of_mem _ hx))]
        rw [hMapId, ← hBang]
        simp [String.toList_append, List.append_assoc]
  apply String.ext
  have hRes := go "" hSearch
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  exact (congrArg (fun fn => (List.foldl fn ""
      (String.Slice.Pattern.ToForwardSearcher.toSearcher "." s.toSlice).toList).toList)
      (by funext a b; cases b <;> rfl)).trans (hRes.trans (by simp [replaceDotChar]))

private theorem escapePart_plain (s : String) (hNE : s.utf8ByteSize > 0)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    Name.escapePart s false = some s := by
  have hNoEsc : nameNeedsNoEscape s hNE = true := by
    unfold nameNeedsNoEscape
    have h2 : (Lean.isIdFirst s.front && (s.toRawSubstring.drop 1).all Lean.isIdRest) = true := by
      simp only [Bool.and_eq_true, hFirst, true_and, Substring.Raw.all]
      simpa using hRest
    rw [h2, Bool.or_true]
  unfold Name.escapePart
  rw [dite_eq_left hNE]
  simp only [hNoEsc, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem one_part_toString (s : String) (hNE : s.utf8ByteSize > 0)
    (hFirst : Lean.isIdFirst s.front = true)
    (hRest : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str .anonymous s).toString = s := by
  have hE := escapePart_plain s hNE hFirst hRest
  unfold Name.toString Name.toStringWithToken Name.toStringWithSep
  simp only [nameMaybeEscape]
  split
  · rw [hE]; rfl
  · rfl

private theorem two_part_toString (p s : String)
    (hNEp : p.utf8ByteSize > 0) (hFp : Lean.isIdFirst p.front = true)
    (hRp : ((p.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true)
    (hNEs : s.utf8ByteSize > 0) (hFs : Lean.isIdFirst s.front = true)
    (hRs : ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true) :
    (Name.str (.str .anonymous p) s).toString = p ++ "." ++ s := by
  have hEp := escapePart_plain p hNEp hFp hRp
  have hEs := escapePart_plain s hNEs hFs hRs
  unfold Name.toString Name.toStringWithToken
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Name.toStringWithSep, nameMaybeEscape]
  split
  · rw [hEp, hEs]; rfl
  · rfl

private theorem rnumExt_eval :
    ResidentNumeric.externalName `Int.ofNat = `fir_ext_Int_ofNat ∧
    ResidentNumeric.externalName `Int.decLt = `fir_ext_Int_decLt ∧
    ResidentNumeric.externalName `Int.natAbs = `fir_ext_Int_natAbs ∧
    ResidentNumeric.externalName `Int.sub = `fir_ext_Int_sub ∧
    ResidentNumeric.externalName `Nat.add = `fir_ext_Nat_add ∧
    ResidentNumeric.externalName `Nat.decEq = `fir_ext_Nat_decEq ∧
    ResidentNumeric.externalName `Nat.sub = `fir_ext_Nat_sub ∧
    ResidentNumeric.externalName `Int.add = `fir_ext_Int_add ∧
    ResidentNumeric.externalName `Nat.decLt = `fir_ext_Nat_decLt ∧
    ResidentNumeric.externalName `Nat.decLe = `fir_ext_Nat_decLe ∧
    ResidentNumeric.externalName `Int.negSucc = `fir_ext_Int_negSucc ∧
    ResidentNumeric.externalName `Int.neg = `fir_ext_Int_neg ∧
    ResidentNumeric.externalName `Int.decEq = `fir_ext_Int_decEq ∧
    ResidentNumeric.externalName `Int.decLe = `fir_ext_Int_decLe := by
  have mk2 : ∀ p s out,
      p.utf8ByteSize > 0 → Lean.isIdFirst p.front = true →
      ((p.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      s.utf8ByteSize > 0 → Lean.isIdFirst s.front = true →
      ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      Name.mkSimple s!"fir_ext_{replaceDotChar (p ++ "." ++ s)}" = out →
      ResidentNumeric.externalName (Name.str (.str .anonymous p) s) = out := by
    intro p s out h1 h2 h3 h4 h5 h6 hOut
    unfold ResidentNumeric.externalName
    rw [two_part_toString p s h1 h2 h3 h4 h5 h6, string_replace_dot_underscore]
    exact hOut
  refine ⟨
    mk2 "Int" "ofNat" `fir_ext_Int_ofNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decLt" `fir_ext_Int_decLt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "natAbs" `fir_ext_Int_natAbs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "sub" `fir_ext_Int_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "add" `fir_ext_Nat_add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decEq" `fir_ext_Nat_decEq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "sub" `fir_ext_Nat_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "add" `fir_ext_Int_add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decLt" `fir_ext_Nat_decLt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decLe" `fir_ext_Nat_decLe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "negSucc" `fir_ext_Int_negSucc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "neg" `fir_ext_Int_neg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decEq" `fir_ext_Int_decEq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decLe" `fir_ext_Int_decLe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem rbnExt_eval :
    ResidentBigNumeric.externalName `Int.ofNat = `fir_big_ext_Int_ofNat ∧
    ResidentBigNumeric.externalName `Int.decLt = `fir_big_ext_Int_decLt ∧
    ResidentBigNumeric.externalName `Int.natAbs = `fir_big_ext_Int_natAbs ∧
    ResidentBigNumeric.externalName `Int.sub = `fir_big_ext_Int_sub ∧
    ResidentBigNumeric.externalName `Nat.add = `fir_big_ext_Nat_add ∧
    ResidentBigNumeric.externalName `Nat.decEq = `fir_big_ext_Nat_decEq ∧
    ResidentBigNumeric.externalName `Nat.sub = `fir_big_ext_Nat_sub ∧
    ResidentBigNumeric.externalName `Int.add = `fir_big_ext_Int_add ∧
    ResidentBigNumeric.externalName `Nat.decLt = `fir_big_ext_Nat_decLt ∧
    ResidentBigNumeric.externalName `Nat.decLe = `fir_big_ext_Nat_decLe ∧
    ResidentBigNumeric.externalName `Int.negSucc = `fir_big_ext_Int_negSucc ∧
    ResidentBigNumeric.externalName `Int.neg = `fir_big_ext_Int_neg ∧
    ResidentBigNumeric.externalName `Int.decEq = `fir_big_ext_Int_decEq ∧
    ResidentBigNumeric.externalName `Int.decLe = `fir_big_ext_Int_decLe := by
  have mk2 : ∀ p s out,
      p.utf8ByteSize > 0 → Lean.isIdFirst p.front = true →
      ((p.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      s.utf8ByteSize > 0 → Lean.isIdFirst s.front = true →
      ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      Name.mkSimple s!"fir_big_ext_{replaceDotChar (p ++ "." ++ s)}" = out →
      ResidentBigNumeric.externalName (Name.str (.str .anonymous p) s) = out := by
    intro p s out h1 h2 h3 h4 h5 h6 hOut
    unfold ResidentBigNumeric.externalName
    rw [two_part_toString p s h1 h2 h3 h4 h5 h6, string_replace_dot_underscore]
    exact hOut
  refine ⟨
    mk2 "Int" "ofNat" `fir_big_ext_Int_ofNat (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decLt" `fir_big_ext_Int_decLt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "natAbs" `fir_big_ext_Int_natAbs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "sub" `fir_big_ext_Int_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "add" `fir_big_ext_Nat_add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decEq" `fir_big_ext_Nat_decEq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "sub" `fir_big_ext_Nat_sub (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "add" `fir_big_ext_Int_add (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decLt" `fir_big_ext_Nat_decLt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Nat" "decLe" `fir_big_ext_Nat_decLe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "negSucc" `fir_big_ext_Int_negSucc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "neg" `fir_big_ext_Int_neg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decEq" `fir_big_ext_Int_decEq (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    mk2 "Int" "decLe" `fir_big_ext_Int_decLe (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem rfb_and_rarr_ext_eval :
    ResidentFallback.helperNames.toList = [`fir_ext_panicCore] ∧
    ResidentArray.externalName `Array.get!InternalBorrowed = `fir_ext_Array_get!InternalBorrowed ∧
    ResidentArray.externalName `Array.get!Internal = `fir_ext_Array_get!Internal ∧
    ResidentArray.externalName `Array.set! = `fir_ext_Array_set! := by
  have hPanic : ResidentFallback.externalName `panicCore = `fir_ext_panicCore := by
    unfold ResidentFallback.externalName ResidentNumeric.externalName
    rw [one_part_toString "panicCore" (by decide) (by decide) (by decide), string_replace_dot_underscore]
    decide
  have mkArr : ∀ s out,
      s.utf8ByteSize > 0 → Lean.isIdFirst s.front = true →
      ((s.toRawSubstring.drop 1).toSlice?.get!.copy.toList.all Lean.isIdRest) = true →
      Name.mkSimple s!"fir_ext_{replaceDotChar ("Array" ++ "." ++ s)}" = out →
      ResidentArray.externalName (Name.str (.str .anonymous "Array") s) = out := by
    intro s out h1 h2 h3 hOut
    unfold ResidentArray.externalName
    rw [two_part_toString "Array" s (by decide) (by decide) (by decide) h1 h2 h3, string_replace_dot_underscore]
    exact hOut
  refine ⟨by simp [ResidentFallback.helperNames, ResidentFallback.externalDeclarations, hPanic],
    mkArr "get!InternalBorrowed" `fir_ext_Array_get!InternalBorrowed (by decide) (by decide) (by decide) (by decide),
    mkArr "get!Internal" `fir_ext_Array_get!Internal (by decide) (by decide) (by decide) (by decide),
    mkArr "set!" `fir_ext_Array_set! (by decide) (by decide) (by decide) (by decide)⟩

private def rnumHelperNamesLit : List Name :=
  ResidentNumeric.internalHelperNames.toList ++
    [`fir_ext_Int_ofNat, `fir_ext_Int_decLt, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
     `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
     `fir_ext_Nat_decLt, `fir_ext_Nat_decLe, `fir_ext_Int_negSucc, `fir_ext_Int_neg,
     `fir_ext_Int_decEq, `fir_ext_Int_decLe]

private def rbnHelperNamesLit : List Name :=
  ResidentBigNumeric.internalHelperNames.toList ++
    [`fir_big_ext_Int_ofNat, `fir_big_ext_Int_decLt, `fir_big_ext_Int_natAbs, `fir_big_ext_Int_sub,
     `fir_big_ext_Nat_add, `fir_big_ext_Nat_decEq, `fir_big_ext_Nat_sub, `fir_big_ext_Int_add,
     `fir_big_ext_Nat_decLt, `fir_big_ext_Nat_decLe, `fir_big_ext_Int_negSucc, `fir_big_ext_Int_neg,
     `fir_big_ext_Int_decEq, `fir_big_ext_Int_decLe]

private theorem rnum_helperNames_eq_lit :
    ResidentNumeric.helperNames.toList = rnumHelperNamesLit := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := rnumExt_eval
  simp only [ResidentNumeric.helperNames, ResidentNumeric.externalHelperNames,
    ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
    ResidentNumeric.additionalExternalDeclarations, Array.toList_append, Array.toList_map,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    rnumHelperNamesLit, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

private theorem rbn_helperNames_eq_lit :
    ResidentBigNumeric.helperNames.toList = rbnHelperNamesLit := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := rbnExt_eval
  simp only [ResidentBigNumeric.helperNames, ResidentBigNumeric.externalHelperNames,
    ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
    ResidentNumeric.additionalExternalDeclarations, Array.toList_append, Array.toList_map,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    rbnHelperNamesLit, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

private def rnumFnNamesLit : List Name :=
  ResidentNumeric.internalHelperNames.toList ++
    [`fir_ext_Int_ofNat, `fir_ext_Int_negSucc, `fir_ext_Int_neg, `fir_ext_Int_decEq,
     `fir_ext_Int_decLt, `fir_ext_Int_decLe, `fir_ext_Int_natAbs, `fir_ext_Int_sub,
     `fir_ext_Nat_add, `fir_ext_Nat_decEq, `fir_ext_Nat_sub, `fir_ext_Int_add,
     `fir_ext_Nat_decLt, `fir_ext_Nat_decLe]

private def rbnFnNamesLit : List Name :=
  [`fir_big_numeric_validate_common, `fir_big_numeric_natural_count, `fir_big_numeric_natural_low,
   `fir_big_numeric_natural_high, `fir_big_numeric_validate_natural, `fir_big_numeric_integer_count,
   `fir_big_numeric_integer_sign, `fir_big_numeric_integer_low, `fir_big_numeric_integer_high,
   `fir_big_numeric_validate_integer, `fir_big_numeric_magnitude_count, `fir_big_numeric_magnitude_low,
   `fir_big_numeric_magnitude_high, `fir_big_numeric_allocate, `fir_big_numeric_compare_at,
   `fir_big_numeric_compare, `fir_big_numeric_copy_from, `fir_big_numeric_sum_carry_from,
   `fir_big_numeric_write_sum_from, `fir_big_numeric_difference_scan_from,
   `fir_big_numeric_write_difference_from, `fir_big_numeric_difference_low,
   `fir_big_numeric_difference_high, `fir_big_numeric_integer_combine,
   `fir_big_ext_Int_ofNat, `fir_big_ext_Int_negSucc, `fir_big_ext_Int_neg, `fir_big_ext_Int_decEq,
   `fir_big_ext_Int_decLt, `fir_big_ext_Int_decLe, `fir_big_ext_Int_natAbs, `fir_big_ext_Int_sub,
   `fir_big_ext_Nat_add, `fir_big_ext_Nat_decEq, `fir_big_ext_Nat_sub, `fir_big_ext_Int_add,
   `fir_big_ext_Nat_decLt, `fir_big_ext_Nat_decLe]

private theorem rnumFnNames_mem_iff (nm : Name) :
    nm ∈ rnumFnNamesLit ↔ nm ∈ rnumHelperNamesLit := by
  have h1 : rnumFnNamesLit.all (rnumHelperNamesLit.contains ·) = true := by decide +kernel
  have h2 : rnumHelperNamesLit.all (rnumFnNamesLit.contains ·) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h1 nm h),
         fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h2 nm h)⟩

private theorem rbnFnNames_mem_iff (nm : Name) :
    nm ∈ rbnFnNamesLit ↔ nm ∈ rbnHelperNamesLit := by
  have h1 : rbnFnNamesLit.all (rbnHelperNamesLit.contains ·) = true := by decide +kernel
  have h2 : rbnHelperNamesLit.all (rbnFnNamesLit.contains ·) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h1 nm h),
         fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h2 nm h)⟩

private theorem rdcCalls_subset_of_callsInListInstr (allowed : List Name) :
    ∀ (i : Instruction), callsInListInstr allowed i = true →
      ∀ c ∈ rdcInstructionCalls [] i, c ∈ allowed := by
  have go : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n →
      callsInListInstr allowed i = true → ∀ c ∈ rdcInstructionCalls [] i, c ∈ allowed := by
    intro n
    induction n with
    | zero => intro i hSz; cases i <;> simp at hSz
    | succ k ih =>
        have goList : ∀ (xs : List Instruction), sizeOf xs ≤ k → callsInList allowed xs = true →
            ∀ c ∈ xs.foldl rdcInstructionCalls [], c ∈ allowed := by
          intro xs
          induction xs with
          | nil => intro _ _ _ hc; cases hc
          | cons a rest ihL =>
              intro hSz hL c hc
              simp only [callsInList, Bool.and_eq_true] at hL
              rw [List.foldl_cons, rdcInstructionCalls_foldl_append, List.mem_append] at hc
              rcases hc with hR | hA
              · exact ihL (by simp at hSz; omega) hL.2 c hR
              · exact ih a (by simp at hSz; omega) hL.1 c hA
        intro i hSz hOk c hc
        cases i with
        | call t =>
            cases t with
            | runtime _ => unfold rdcInstructionCalls at hc; cases hc
            | declaration nm =>
                unfold rdcInstructionCalls at hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                subst hc
                simp only [callsInListInstr] at hOk
                exact List.contains_iff_mem.mp hOk
        | block _ body =>
            unfold rdcInstructionCalls at hc
            simp only [callsInListInstr] at hOk
            exact goList body (by simp at hSz; omega) hOk c hc
        | loop _ body =>
            unfold rdcInstructionCalls at hc
            simp only [callsInListInstr] at hOk
            exact goList body (by simp at hSz; omega) hOk c hc
        | ifElse t e =>
            unfold rdcInstructionCalls at hc
            simp only [callsInListInstr, Bool.and_eq_true] at hOk
            rw [rdcInstructionCalls_foldl_append, List.mem_append] at hc
            rcases hc with hE | hT
            · exact goList e (by simp at hSz; omega) hOk.2 c hE
            · exact goList t (by simp at hSz; omega) hOk.1 c hT
        | _ => unfold rdcInstructionCalls at hc; cases hc
  intro i hOk c hc
  exact go (sizeOf i) i (Nat.le_refl _) hOk c hc

private theorem rdcFunctionCalls_subset_of_callsInList (allowed : List Name) (f : Function)
    (hOk : callsInList allowed f.body = true) :
    ∀ c ∈ rdcFunctionCalls f [], c ∈ allowed := by
  unfold rdcFunctionCalls
  have go : ∀ (xs : List Instruction), callsInList allowed xs = true →
      ∀ c ∈ xs.foldl rdcInstructionCalls [], c ∈ allowed := by
    intro xs
    induction xs with
    | nil => intro _ _ hc; cases hc
    | cons x rest ih =>
        intro hL c hc
        simp only [callsInList, Bool.and_eq_true] at hL
        rw [List.foldl_cons, rdcInstructionCalls_foldl_append, List.mem_append] at hc
        rcases hc with hR | hX
        · exact ih hL.2 c hR
        · exact rdcCalls_subset_of_callsInListInstr allowed x hL.1 c hX
  exact go f.body hOk

private def decOnce0 : Function :=
  match ResidentRelease.decrementOnceFunction #[] true with
  | .ok f => f
  | .error _ => default

private theorem decrementOnceFunction_empty_ok :
    ResidentRelease.decrementOnceFunction #[] true = .ok decOnce0 := rfl

private def plan1Helpers : Array Function :=
  ResidentAllocator.functions 0 ++
    #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0]

private def residentInstalledHelperNames : Array Name :=
  ResidentAllocator.installedFunctionNames ++
    #[ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
      ResidentRelease.decrementOnceName] ++
    ResidentNumeric.helperNames ++
    ResidentBigNumeric.helperNames

private def residentInstalledHelperNamesLit : List Name :=
  ResidentAllocator.installedFunctionNames.toList ++
    [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
      ResidentRelease.decrementOnceName] ++
    rnumHelperNamesLit ++
    rbnHelperNamesLit

private theorem residentInstalledHelperNames_eq_lit :
    residentInstalledHelperNames.toList = residentInstalledHelperNamesLit := by
  simp only [residentInstalledHelperNames, residentInstalledHelperNamesLit,
    Array.toList_append, rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]

private theorem residentInstalledHelperNames_facts :
    (residentInstalledHelperNames.toList.all fun n =>
      match n with | .str .anonymous s => s.toList.take 4 == ['f', 'i', 'r', '_'] | _ => false) = true ∧
    residentInstalledHelperNames.toList.Nodup ∧
    ResidentPanicReport.appendName ∉ residentInstalledHelperNames.toList ∧
    ResidentPanicReport.resetName ∉ residentInstalledHelperNames.toList ∧
    ResidentPanicReport.appendBoundsName ∉ residentInstalledHelperNames.toList ∧
    rlRewriteProbeName ∉ residentInstalledHelperNames.toList ∧
    (residentInstalledHelperNames.toList.all fun n =>
      !ResidentFallback.helperNames.toList.contains n) = true ∧
    (residentInstalledHelperNames.toList.all fun n =>
      !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.any (·.name == n)) = true := by
  rw [residentInstalledHelperNames_eq_lit, rfb_and_rarr_ext_eval.1]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have hBN : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
      [`fir_ext_Array_get!InternalBorrowed,
       `fir_ext_Array_get!Internal,
       `fir_ext_Array_set!,
       `fir_ext_Array_get!InternalBorrowed,
       `fir_ext_Array_get!Internal,
       `fir_ext_Array_set!] := by
    have hRaw : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
        [ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!,
         ResidentArray.externalName `Array.get!InternalBorrowed,
         ResidentArray.externalName `Array.get!Internal,
         ResidentArray.externalName `Array.set!] := rfl
    rw [hRaw, rfb_and_rarr_ext_eval.2.1, rfb_and_rarr_ext_eval.2.2.1, rfb_and_rarr_ext_eval.2.2.2]
  have hAnyMap : ∀ (nm : Name),
      ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.any (·.name == nm)) =
      ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name)).any (· == nm) := by
    intro nm
    rw [List.any_map]; rfl
  simp only [hAnyMap, hBN]
  decide +kernel

private def allocFnNamesLit : List Name :=
  [`fir_heap_frontier, `fir_heap_set_frontier, `fir_heap_rewind, `fir_heap_alloc,
   `fir_heap_recycle, `fir_heap_oom, `fir_heap_store8, `fir_heap_store16,
   `fir_heap_store32, `fir_heap_store64]

private theorem allocFnNames_mem_iff (nm : Name) :
    nm ∈ allocFnNamesLit ↔ nm ∈ ResidentAllocator.installedFunctionNames.toList := by
  have h1 : allocFnNamesLit.all (ResidentAllocator.installedFunctionNames.toList.contains ·) = true := by decide +kernel
  have h2 : ResidentAllocator.installedFunctionNames.toList.all (allocFnNamesLit.contains ·) = true := by decide +kernel
  exact ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h1 nm h),
         fun h => List.contains_iff_mem.mp (List.all_eq_true.mp h2 nm h)⟩

private theorem plan1Helpers_facts :
    (plan1Helpers.map (·.name)).toList =
      allocFnNamesLit ++
        [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
          ResidentRelease.decrementOnceName] ∧
    (plan1Helpers.toList.all fun f => noRtListBool f.body) = true ∧
    (plan1Helpers.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (∀ f ∈ plan1Helpers.toList, ∀ i ∈ f.body, NoCheckedDecInstr i) ∧
    (ResidentAllocator.frontierFunction 0 ∈ plan1Helpers ∧
     ResidentAllocator.setFrontierFunction 0 ∈ plan1Helpers ∧
     ResidentAllocator.rewindFunction 0 ∈ plan1Helpers ∧
     ResidentAllocator.allocateFunction 0 ∈ plan1Helpers) ∧
    ((TailCall.rewriteFunction (ResidentAllocator.frontierFunction 0)).1 = ResidentAllocator.frontierFunction 0 ∧
     (TailCall.rewriteFunction (ResidentAllocator.setFrontierFunction 0)).1 = ResidentAllocator.setFrontierFunction 0 ∧
     (TailCall.rewriteFunction (ResidentAllocator.rewindFunction 0)).1 = ResidentAllocator.rewindFunction 0 ∧
     (TailCall.rewriteFunction (ResidentAllocator.allocateFunction 0)).1 = ResidentAllocator.allocateFunction 0) ∧
    (rdcFunctionCalls (ResidentAllocator.frontierFunction 0) [] = [] ∧
     rdcFunctionCalls (ResidentAllocator.setFrontierFunction 0) [] = [] ∧
     rdcFunctionCalls (ResidentAllocator.rewindFunction 0) [] = [] ∧
     rdcFunctionCalls (ResidentAllocator.allocateFunction 0) [] = []) := by
  have hNoRt : (plan1Helpers.toList.all fun f => noRtListBool f.body) = true := by decide +kernel
  have hNoCD : ∀ f ∈ plan1Helpers.toList, ∀ i ∈ f.body, NoCheckedDecInstr i := by
    intro f hf i hi
    have hRt := noRuntimeOpInstr_of_noRtListBool f.body (List.all_eq_true.mp hNoRt f hf) i hi
    have go : ∀ (n : Nat) (j : Instruction), sizeOf j ≤ n → NoRuntimeOpInstr j → NoCheckedDecInstr j := by
      intro n
      induction n with
      | zero => intro j hSz; cases j <;> simp at hSz
      | succ k ih =>
          intro j hSz hj
          cases j with
          | call t =>
              cases t with
              | runtime _ => unfold NoRuntimeOpInstr at hj; exact False.elim hj
              | declaration _ => unfold NoCheckedDecInstr; trivial
          | block _ body =>
              unfold NoRuntimeOpInstr at hj; unfold NoCheckedDecInstr
              intro x hx
              exact ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hj x hx)
          | loop _ body =>
              unfold NoRuntimeOpInstr at hj; unfold NoCheckedDecInstr
              intro x hx
              exact ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hj x hx)
          | ifElse t e =>
              unfold NoRuntimeOpInstr at hj; unfold NoCheckedDecInstr
              exact ⟨fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hj.1 x hx),
                     fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hj.2 x hx)⟩
          | _ => unfold NoCheckedDecInstr; trivial
    exact go (sizeOf i) i (Nat.le_refl _) hRt
  have hCalls : (plan1Helpers.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]; decide +kernel
  refine ⟨by
      simp only [plan1Helpers, Array.map_append, Array.toList_append, Array.toList_map]
      decide +kernel,
    hNoRt, hCalls, hNoCD,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨rfl, rfl, rfl, rfl⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

private theorem numeric_and_bigNumeric_facts :
    (ResidentNumeric.internalFunctions.toList.all fun f => noRtListBool f.body) = true ∧
    (ResidentNumeric.externalFunctions.toList.all fun f => noRtListBool f.body) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => noRtListBool f.body) = true ∧
    (ResidentBigNumeric.externalFunctions.toList.all fun f => noRtListBool f.body) = true ∧
    (rbnIntRew.toList.all fun r => noRtListBool r.body) = true ∧
    (ResidentNumeric.internalFunctions.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (ResidentNumeric.externalFunctions.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (ResidentBigNumeric.internalFunctions.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (ResidentBigNumeric.externalFunctions.toList.all fun f => callsInList residentInstalledHelperNames.toList f.body) = true ∧
    (rbnIntRew.toList.all fun r => callsInList residentInstalledHelperNames.toList r.body) = true ∧
    ((ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions).map (·.name)).toList =
      rnumFnNamesLit ∧
    ((ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions).map (·.name)).toList =
      rbnFnNamesLit := by
  obtain ⟨rn1, rn2, rn3, rn4, rn5, rn6, rn7, rn8, rn9, rn10, rn11, rn12, rn13, rn14⟩ := rnumExt_eval
  obtain ⟨rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14⟩ := rbnExt_eval
  have hCallsNumInt : (ResidentNumeric.internalFunctions.toList.all fun f =>
      callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]; decide +kernel
  have hCallsNumExt : (ResidentNumeric.externalFunctions.toList.all fun f =>
      callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]
    simp only [(callsInList_eq_all_collectDeclCalls residentInstalledHelperNamesLit).2]
    have hNegSuccCalls : collectDeclCalls ResidentNumeric.intNegSuccFunction.body =
        [ResidentNumeric.externalName `Nat.add, ResidentNumeric.externalName `Int.ofNat,
         ResidentNumeric.integerCombineName] := rfl
    have hNegSuccOk : (collectDeclCalls ResidentNumeric.intNegSuccFunction.body).all
        (residentInstalledHelperNamesLit.contains ·) = true := by
      rw [hNegSuccCalls, rn5, rn1]; decide +kernel
    have hRestOk : (([ResidentNumeric.intOfNatFunction, ResidentNumeric.intNegFunction,
        ResidentNumeric.intDecEqFunction, ResidentNumeric.intDecLtFunction,
        ResidentNumeric.intDecLeFunction, ResidentNumeric.intNatAbsFunction,
        ResidentNumeric.intSubFunction, ResidentNumeric.natAddFunction,
        ResidentNumeric.natDecEqFunction, ResidentNumeric.natSubFunction,
        ResidentNumeric.intAddFunction, ResidentNumeric.natDecLtFunction,
        ResidentNumeric.natDecLeFunction]).all fun f =>
          (collectDeclCalls f.body).all (residentInstalledHelperNamesLit.contains ·)) = true := by
      decide +kernel
    rw [List.all_eq_true]
    intro f hf
    simp only [ResidentNumeric.externalFunctions, List.toList_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | hR
    · exact List.all_eq_true.mp hRestOk _ (by simp)
    · exact hNegSuccOk
    · exact List.all_eq_true.mp hRestOk f (by
        rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hCallsBigInt : (ResidentBigNumeric.internalFunctions.toList.all fun f =>
      callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]; decide +kernel
  have hCallsBigExt : (ResidentBigNumeric.externalFunctions.toList.all fun f =>
      callsInList residentInstalledHelperNames.toList f.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]
    simp only [(callsInList_eq_all_collectDeclCalls residentInstalledHelperNamesLit).2]
    have hNegSuccOk : (collectDeclCalls ResidentBigNumeric.intNegSuccFunction.body).all
        (residentInstalledHelperNamesLit.contains ·) = true := by
      decide +kernel
    have hRestOk : (([ResidentBigNumeric.intOfNatFunction, ResidentBigNumeric.intNegFunction,
        ResidentBigNumeric.intDecEqFunction, ResidentBigNumeric.intDecLtFunction,
        ResidentBigNumeric.intDecLeFunction, ResidentBigNumeric.intNatAbsFunction,
        ResidentBigNumeric.intSubFunction, ResidentBigNumeric.natAddFunction,
        ResidentBigNumeric.natDecEqFunction, ResidentBigNumeric.natSubFunction,
        ResidentBigNumeric.intAddFunction, ResidentBigNumeric.natDecLtFunction,
        ResidentBigNumeric.natDecLeFunction]).all fun f =>
          (collectDeclCalls f.body).all (residentInstalledHelperNamesLit.contains ·)) = true := by
      decide +kernel
    rw [List.all_eq_true]
    intro f hf
    simp only [ResidentBigNumeric.externalFunctions, List.toList_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | hR
    · exact List.all_eq_true.mp hRestOk _ (by simp)
    · exact hNegSuccOk
    · exact List.all_eq_true.mp hRestOk f (by
        rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hCallsRbnRew : (rbnIntRew.toList.all fun r =>
      callsInList residentInstalledHelperNames.toList r.body) = true := by
    rw [residentInstalledHelperNames_eq_lit]
    simp only [(callsInList_eq_all_collectDeclCalls residentInstalledHelperNamesLit).2]
    have hFlatEq : (rbnIntRew.toList.flatMap fun r => collectDeclCalls r.body) =
        [ResidentBigNumeric.externalName `Nat.add, ResidentBigNumeric.externalName `Nat.add,
         ResidentBigNumeric.externalName `Nat.sub, ResidentBigNumeric.externalName `Nat.decEq,
         ResidentBigNumeric.externalName `Nat.decLt, ResidentBigNumeric.externalName `Nat.decLe] := rfl
    have hFlat : (rbnIntRew.toList.flatMap fun r => collectDeclCalls r.body).all
        (residentInstalledHelperNamesLit.contains ·) = true := by
      rw [hFlatEq, rb5, rb7, rb6, rb9, rb10]
      decide +kernel
    rw [List.all_eq_true]
    intro r hr
    rw [List.all_eq_true]
    intro nm hnm
    exact List.all_eq_true.mp hFlat nm (List.mem_flatMap.mpr ⟨r, hr, hnm⟩)
  have hNumNames : ((ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions).map (·.name)).toList =
      rnumFnNamesLit := by
    simp only [ResidentNumeric.internalFunctions, ResidentNumeric.externalFunctions,
      Array.map_append, Array.toList_append, Array.toList_map,       List.map_cons, List.map_nil]
    change ResidentNumeric.internalHelperNames.toList ++
        [ResidentNumeric.externalName `Int.ofNat, ResidentNumeric.externalName `Int.negSucc,
         ResidentNumeric.externalName `Int.neg, ResidentNumeric.externalName `Int.decEq,
         ResidentNumeric.externalName `Int.decLt, ResidentNumeric.externalName `Int.decLe,
         ResidentNumeric.externalName `Int.natAbs, ResidentNumeric.externalName `Int.sub,
         ResidentNumeric.externalName `Nat.add, ResidentNumeric.externalName `Nat.decEq,
         ResidentNumeric.externalName `Nat.sub, ResidentNumeric.externalName `Int.add,
         ResidentNumeric.externalName `Nat.decLt, ResidentNumeric.externalName `Nat.decLe] = rnumFnNamesLit
    rw [rn1, rn11, rn12, rn13, rn2, rn14, rn3, rn4, rn5, rn6, rn7, rn8, rn9, rn10]; rfl
  have hBigNames : ((ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions).map (·.name)).toList =
      rbnFnNamesLit := by
    simp only [ResidentBigNumeric.internalFunctions, ResidentBigNumeric.externalFunctions,
      Array.map_append, Array.toList_append, Array.toList_map,       List.map_cons, List.map_nil]
    change [`fir_big_numeric_validate_common, `fir_big_numeric_natural_count, `fir_big_numeric_natural_low,
       `fir_big_numeric_natural_high, `fir_big_numeric_validate_natural, `fir_big_numeric_integer_count,
       `fir_big_numeric_integer_sign, `fir_big_numeric_integer_low, `fir_big_numeric_integer_high,
       `fir_big_numeric_validate_integer, `fir_big_numeric_magnitude_count, `fir_big_numeric_magnitude_low,
       `fir_big_numeric_magnitude_high, `fir_big_numeric_allocate, `fir_big_numeric_compare_at,
       `fir_big_numeric_compare, `fir_big_numeric_copy_from, `fir_big_numeric_sum_carry_from,
       `fir_big_numeric_write_sum_from, `fir_big_numeric_difference_scan_from,
       `fir_big_numeric_write_difference_from, `fir_big_numeric_difference_low,
       `fir_big_numeric_difference_high, `fir_big_numeric_integer_combine] ++
        [ResidentBigNumeric.externalName `Int.ofNat, ResidentBigNumeric.externalName `Int.negSucc,
         ResidentBigNumeric.externalName `Int.neg, ResidentBigNumeric.externalName `Int.decEq,
         ResidentBigNumeric.externalName `Int.decLt, ResidentBigNumeric.externalName `Int.decLe,
         ResidentBigNumeric.externalName `Int.natAbs, ResidentBigNumeric.externalName `Int.sub,
         ResidentBigNumeric.externalName `Nat.add, ResidentBigNumeric.externalName `Nat.decEq,
         ResidentBigNumeric.externalName `Nat.sub, ResidentBigNumeric.externalName `Int.add,
         ResidentBigNumeric.externalName `Nat.decLt, ResidentBigNumeric.externalName `Nat.decLe] = rbnFnNamesLit
    rw [rb1, rb11, rb12, rb13, rb2, rb14, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10]; rfl
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, hCallsNumInt, hCallsNumExt, hCallsBigInt, hCallsBigExt,
    hCallsRbnRew, hNumNames, hBigNames⟩

private theorem binaryName_not_in_residentInstalledHelperNames (n : Name) :
    binaryName n ∉ residentInstalledHelperNames.toList := by
  intro hMem
  have hFir := List.all_eq_true.mp residentInstalledHelperNames_facts.1 (binaryName n) hMem
  cases hBN : binaryName n with
  | anonymous => rw [hBN] at hFir; cases hFir
  | num _ _ => rw [hBN] at hFir; cases hFir
  | str p s =>
      cases p with
      | anonymous =>
          rw [hBN] at hFir
          have hTake : s.toList.take 4 = ['f', 'i', 'r', '_'] := beq_iff_eq.mp hFir
          have hSplit : s = "fir_" ++ String.ofList (s.toList.drop 4) := by
            apply String.ext
            simp only [String.toList_append, String.toList_ofList]
            have hFirL : ("fir_").toList = ['f', 'i', 'r', '_'] := rfl
            rw [hFirL, ← hTake]
            exact (List.take_append_drop 4 s.toList).symm
          rw [hSplit] at hBN
          exact simple_fir_name_ne_binaryName n (String.ofList (s.toList.drop 4)) hBN
      | str _ _ => rw [hBN] at hFir; cases hFir
      | num _ _ => rw [hBN] at hFir; cases hFir

/-- Operations that are untouched by every step of `closedApplicationAvailablePolicy`
(e.g. `#[]`, `RuntimeOp.usizeProj`, `RuntimeOp.usizeSet`). -/
private def UnhandledOp (op : RuntimeOp) : Prop :=
  op ≠ .getTag ∧ op ≠ .isShared ∧
  ResidentRuntime.supportsReadProjection op = false ∧
  ResidentRuntime.supportsClosureProjection op = false ∧
  ResidentRuntime.isClosureMatch op = false ∧
  ResidentConstructor.isConstructor op = false ∧
  ResidentLiteral.isNaturalLiteral op = false ∧
  ResidentClosureAllocation.isPartialApplication op = false ∧
  ResidentMutation.isSetter op = false ∧
  ResidentReferenceCount.isIncrement op = false ∧
  ResidentRelease.isRelease op = false ∧
  ResidentMutation.isTagSetter op = false ∧
  ResidentCache.isCacheSet op = false ∧
  (rsbRuntimeName? op).isNone = true ∧
  (rfRuntimeName? op).isNone = true ∧
  ResidentLiteral.isStringLiteral op = false ∧
  rrIsClosureAppOp op = false

-- General empty-rewrite identity lemmas on `Instruction`
private theorem rctorRewriteInstr_empty (c : Nat) :
    ∀ (i : Instruction), rctorRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp Name) i = i := by
  intro i
  cases hi : i with
  | call t => cases t with | declaration _ => unfold rctorRewriteInstr; rfl | runtime ro => simp [rctorRewriteInstr]
  | block l b =>
      unfold rctorRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx
      exact rctorRewriteInstr_empty c x
  | loop l b =>
      unfold rctorRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx
      exact rctorRewriteInstr_empty c x
  | ifElse t e =>
      unfold rctorRewriteInstr; congr 1
      · apply list_map_eq_self_of_forall; intro x hx; exact rctorRewriteInstr_empty c x
      · apply list_map_eq_self_of_forall; intro x hx; exact rctorRewriteInstr_empty c x
  | _ => unfold rctorRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

private theorem rlitRewriteInstr_empty (c : Nat) :
    ∀ (i : Instruction), rlitRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp Name) i = i := by
  intro i
  cases hi : i with
  | call t => cases t with | declaration _ => unfold rlitRewriteInstr; rfl | runtime ro => simp [rlitRewriteInstr]
  | block l b =>
      unfold rlitRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rlitRewriteInstr_empty c x
  | loop l b =>
      unfold rlitRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rlitRewriteInstr_empty c x
  | ifElse t e =>
      unfold rlitRewriteInstr; congr 1
      · apply list_map_eq_self_of_forall; intro x hx; exact rlitRewriteInstr_empty c x
      · apply list_map_eq_self_of_forall; intro x hx; exact rlitRewriteInstr_empty c x
  | _ => unfold rlitRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

private theorem rmutRewriteInstr_empty (c : Nat) :
    ∀ (i : Instruction), rmutRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp Name) i = i := by
  intro i
  cases hi : i with
  | call t => cases t with | declaration _ => unfold rmutRewriteInstr; rfl | runtime ro => simp [rmutRewriteInstr]
  | block l b =>
      unfold rmutRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rmutRewriteInstr_empty c x
  | loop l b =>
      unfold rmutRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rmutRewriteInstr_empty c x
  | ifElse t e =>
      unfold rmutRewriteInstr; congr 1
      · apply list_map_eq_self_of_forall; intro x hx; exact rmutRewriteInstr_empty c x
      · apply list_map_eq_self_of_forall; intro x hx; exact rmutRewriteInstr_empty c x
  | _ => unfold rmutRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

private theorem rrcRewriteInstr_empty (c : Nat) :
    ∀ (i : Instruction), rrcRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp Name) i = i := by
  intro i
  cases hi : i with
  | call t => cases t with | declaration _ => unfold rrcRewriteInstr; rfl | runtime ro => simp [rrcRewriteInstr]
  | block l b =>
      unfold rrcRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rrcRewriteInstr_empty c x
  | loop l b =>
      unfold rrcRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rrcRewriteInstr_empty c x
  | ifElse t e =>
      unfold rrcRewriteInstr; congr 1
      · apply list_map_eq_self_of_forall; intro x hx; exact rrcRewriteInstr_empty c x
      · apply list_map_eq_self_of_forall; intro x hx; exact rrcRewriteInstr_empty c x
  | _ => unfold rrcRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

private theorem rrelRewriteInstr_empty :
    ∀ (i : Instruction), rrelRewriteInstr [] i = i := by
  intro i
  cases hi : i with
  | call t => cases t with | declaration _ => unfold rrelRewriteInstr; rfl | runtime ro => simp [rrelRewriteInstr]
  | block l b =>
      unfold rrelRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rrelRewriteInstr_empty x
  | loop l b =>
      unfold rrelRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rrelRewriteInstr_empty x
  | ifElse t e =>
      unfold rrelRewriteInstr; congr 1
      · apply list_map_eq_self_of_forall; intro x hx; exact rrelRewriteInstr_empty x
      · apply list_map_eq_self_of_forall; intro x hx; exact rrelRewriteInstr_empty x
  | _ => unfold rrelRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

private theorem rcaRewriteInstr_empty (c : Nat) :
    ∀ (i : Instruction),
      rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding) i = [i] := by
  intro i
  cases hi : i with
  | call t =>
      cases t with
      | declaration _ => unfold rcaRewriteInstr; rfl
      | runtime ro => unfold rcaRewriteInstr; simp
  | block l b =>
      unfold rcaRewriteInstr
      congr 1; congr 1
      unfold rcaRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block l b)) →
          xs.flatMap (rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding)) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            rw [List.flatMap_cons, rcaRewriteInstr_empty c x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rfl
      exact go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | loop l b =>
      unfold rcaRewriteInstr
      congr 1; congr 1
      unfold rcaRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop l b)) →
          xs.flatMap (rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding)) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            rw [List.flatMap_cons, rcaRewriteInstr_empty c x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rfl
      exact go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | ifElse t e =>
      unfold rcaRewriteInstr
      congr 1; congr 1
      · unfold rcaRewriteInstrs
        have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
            xs.flatMap (rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding)) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hSz
              rw [List.flatMap_cons, rcaRewriteInstr_empty c x,
                ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
              rfl
        exact go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      · unfold rcaRewriteInstrs
        have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
            xs.flatMap (rcaRewriteInstr (Std.HashMap.emptyWithCapacity c : Std.HashMap RuntimeOp rcaRewriteBinding)) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hSz
              rw [List.flatMap_cons, rcaRewriteInstr_empty c x,
                ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
              rfl
        exact go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | _ => unfold rcaRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals exact hSz x List.mem_cons_self

private theorem rnumRewriteInstr_empty :
    ∀ (i : Instruction), rnumRewriteInstr #[] i = i := by
  intro i
  cases hi : i with
  | call t => cases t with | runtime _ => unfold rnumRewriteInstr; rfl | declaration nm => simp [rnumRewriteInstr]
  | block l b =>
      unfold rnumRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rnumRewriteInstr_empty x
  | loop l b =>
      unfold rnumRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rnumRewriteInstr_empty x
  | ifElse t e =>
      unfold rnumRewriteInstr; congr 1
      · apply list_map_eq_self_of_forall; intro x hx; exact rnumRewriteInstr_empty x
      · apply list_map_eq_self_of_forall; intro x hx; exact rnumRewriteInstr_empty x
  | _ => unfold rnumRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

private theorem rarrRewriteInstr_empty :
    ∀ (i : Instruction), rarrRewriteInstr #[] i = i := by
  intro i
  cases hi : i with
  | call t => cases t with | runtime _ => unfold rarrRewriteInstr; rfl | declaration nm => simp [rarrRewriteInstr]
  | block l b =>
      unfold rarrRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rarrRewriteInstr_empty x
  | loop l b =>
      unfold rarrRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rarrRewriteInstr_empty x
  | ifElse t e =>
      unfold rarrRewriteInstr; congr 1
      · apply list_map_eq_self_of_forall; intro x hx; exact rarrRewriteInstr_empty x
      · apply list_map_eq_self_of_forall; intro x hx; exact rarrRewriteInstr_empty x
  | _ => unfold rarrRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

private theorem rusizeRewriteInstr_empty :
    ∀ (i : Instruction), rusizeRewriteInstr #[] i = i := by
  intro i
  cases hi : i with
  | call t => cases t with | runtime _ => unfold rusizeRewriteInstr; rfl | declaration nm => simp [rusizeRewriteInstr]
  | block l b =>
      unfold rusizeRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rusizeRewriteInstr_empty x
  | loop l b =>
      unfold rusizeRewriteInstr; congr 1
      apply list_map_eq_self_of_forall; intro x hx; exact rusizeRewriteInstr_empty x
  | ifElse t e =>
      unfold rusizeRewriteInstr; congr 1
      · apply list_map_eq_self_of_forall; intro x hx; exact rusizeRewriteInstr_empty x
      · apply list_map_eq_self_of_forall; intro x hx; exact rusizeRewriteInstr_empty x
  | _ => unfold rusizeRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals (have := List.sizeOf_lt_of_mem hx; simp_wf; omega)

private theorem rcsRewriteInstr_empty :
    ∀ (i : Instruction), rcsRewriteInstr #[] i = [i] := by
  intro i
  cases hi : i with
  | call t => unfold rcsRewriteInstr; simp
  | block l b =>
      unfold rcsRewriteInstr; congr 1; congr 1
      unfold rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block l b)) →
          xs.flatMap (rcsRewriteInstr #[]) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            rw [List.flatMap_cons, rcsRewriteInstr_empty x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rfl
      exact go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | loop l b =>
      unfold rcsRewriteInstr; congr 1; congr 1
      unfold rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop l b)) →
          xs.flatMap (rcsRewriteInstr #[]) = xs := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hSz
            rw [List.flatMap_cons, rcsRewriteInstr_empty x,
              ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
            rfl
      exact go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | ifElse t e =>
      unfold rcsRewriteInstr; congr 1; congr 1
      · unfold rcsRewriteInstrs
        have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
            xs.flatMap (rcsRewriteInstr #[]) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hSz
              rw [List.flatMap_cons, rcsRewriteInstr_empty x,
                ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
              rfl
        exact go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      · unfold rcsRewriteInstrs
        have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
            xs.flatMap (rcsRewriteInstr #[]) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hSz
              rw [List.flatMap_cons, rcsRewriteInstr_empty x,
                ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))]
              rfl
        exact go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
  | _ => unfold rcsRewriteInstr; rfl
termination_by i => sizeOf i
decreasing_by
  all_goals exact hSz x List.mem_cons_self

private theorem rcsRewriteModuleFunctions_empty (m : Fir.Wasm.Module) :
    ResidentCallSite.rewriteModuleFunctions #[] m = .ok m.functions := by
  unfold ResidentCallSite.rewriteModuleFunctions
  have hVal : ResidentCallSite.validateRewrites #[] m = .ok () := rfl
  rw [hVal]
  simp only [Bind.bind, Except.bind]
  rw [array_mapM_except_eq_ok m.functions (rcsRewriteFn #[]) id (fun f _ => by
    unfold rcsRewriteFn
    rw [refineFunctionLocals_empty]
    dsimp only
    have hRes : ResidentCallSite.reserveLocals #[] f = .ok f := by
      unfold ResidentCallSite.reserveLocals
      simp [Bind.bind, Except.bind, pure, Except.pure]
    rw [hRes]
    simp only [Bind.bind, Except.bind, pure, Except.pure]
    have hB : rcsRewriteInstrs #[] f.body = f.body := by
      unfold rcsRewriteInstrs
      induction f.body with
      | nil => rfl
      | cons x rest ih => rw [List.flatMap_cons, rcsRewriteInstr_empty x, ih]; rfl
    rw [hB]; cases f; rfl)]
  simp

private theorem rcsRefine_preserves_shape (rewrites : Array ResidentCallSite.Rewrite) (f : Function) :
    let g := ResidentCallSite.refineFunctionLocals rewrites f
    g.name = f.name ∧ g.params = f.params ∧ g.results = f.results ∧
    g.body = f.body ∧ g.locals.map (·.1) = f.locals.map (·.1) := by
  unfold ResidentCallSite.refineFunctionLocals
  have hStep : ∀ st,
      (rcsStateFn (rcsRefineOnce rewrites st)).name = (rcsStateFn st).name ∧
      (rcsStateFn (rcsRefineOnce rewrites st)).params = (rcsStateFn st).params ∧
      (rcsStateFn (rcsRefineOnce rewrites st)).results = (rcsStateFn st).results ∧
      (rcsStateFn (rcsRefineOnce rewrites st)).body = (rcsStateFn st).body ∧
      (rcsStateFn (rcsRefineOnce rewrites st)).locals.map (·.1) = (rcsStateFn st).locals.map (·.1) := by
    intro st
    unfold rcsRefineOnce
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    apply Array.ext'; simp only [Array.toList_map, List.map_map]
    apply List.map_congr_left
    intro p _; dsimp only [Function.comp]
    split
    · split <;> rfl
    · rfl
  have go : ∀ fuel st,
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).name = (rcsStateFn st).name ∧
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).params = (rcsStateFn st).params ∧
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).results = (rcsStateFn st).results ∧
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).body = (rcsStateFn st).body ∧
      (rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st)).locals.map (·.1) =
        (rcsStateFn st).locals.map (·.1) := by
    intro fuel
    induction fuel with
    | zero => intro st; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
        intro st
        unfold ResidentCallSite.refineFunctionLocals.loop
        dsimp only
        split
        · exact hStep st
        · have h1 := ih (rcsRefineOnce rewrites st)
          have h2 := hStep st
          exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
            h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.trans h2.2.2.2.2⟩
  exact go _ _

private theorem rcsRefine_empty_body (rewrites : Array ResidentCallSite.Rewrite) (f : Function)
    (hBody : f.body = []) :
    ResidentCallSite.refineFunctionLocals rewrites f = f := by
  unfold ResidentCallSite.refineFunctionLocals
  have hOnce : ∀ st, (rcsStateFn st).body = [] →
      rcsStateFn (rcsRefineOnce rewrites st) = rcsStateFn st := by
    intro st hB
    unfold rcsRefineOnce
    dsimp only
    have hLocEq : ((rcsStateFn st).locals.map fun entry =>
        let applicable := (rewrites.filterMap fun rewrite =>
          rewrite.conditionalResultRefinement?.map fun refinement =>
            (refinement,
              rcsRefinedResultLocals rewrite.target
                ((rcsStateFn st).params.toList ++ (rcsStateFn st).locals.toList) (rcsStateFacts st) refinement
                (rcsStateFn st).body)).filterMap fun candidate =>
          let count := rcsOccurrenceCount candidate.2 entry.1
          if count > 0 && count == rcsOccurrenceCount
              (rcsAssignedLocals (rcsStateFn st).body) entry.1 &&
              candidate.1.kind.refines entry.2 then
            some candidate.1.kind
          else none
        match applicable[0]? with
        | some kind =>
            if applicable.all (· == kind) &&
                !(rcsStateFn st).body.any (rcsReadsAsObject entry.1) then
              (entry.1, kind)
            else entry
        | none => entry) = (rcsStateFn st).locals := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro entry _
      have hZero : ∀ candidate ∈ (rewrites.filterMap fun rewrite =>
          rewrite.conditionalResultRefinement?.map fun refinement =>
            (refinement,
              rcsRefinedResultLocals rewrite.target
                ((rcsStateFn st).params.toList ++ (rcsStateFn st).locals.toList) (rcsStateFacts st) refinement
                (rcsStateFn st).body)), candidate.2 = #[] := by
        intro cand hcand
        obtain ⟨rw_, _, hM⟩ := Array.mem_filterMap.mp hcand
        cases hCR : rw_.conditionalResultRefinement? with
        | none => simp [hCR] at hM
        | some ref =>
            simp only [hCR, Option.map_some, Option.some.injEq] at hM
            subst hM; rw [hB]; unfold rcsRefinedResultLocals; rfl
      have hAppEmpty : ((rewrites.filterMap fun rewrite =>
          rewrite.conditionalResultRefinement?.map fun refinement =>
            (refinement,
              rcsRefinedResultLocals rewrite.target
                ((rcsStateFn st).params.toList ++ (rcsStateFn st).locals.toList) (rcsStateFacts st) refinement
                (rcsStateFn st).body)).filterMap fun candidate =>
          let count := rcsOccurrenceCount candidate.2 entry.1
          if count > 0 && count == rcsOccurrenceCount
              (rcsAssignedLocals (rcsStateFn st).body) entry.1 &&
              candidate.1.kind.refines entry.2 then
            some candidate.1.kind
          else none) = #[] := by
        rw [Array.filterMap_eq_empty_iff]
        intro cand hcand
        rw [hZero cand hcand]; rfl
      rw [hAppEmpty]; rfl
    have hRec : { rcsStateFn st with
        locals := ((rcsStateFn st).locals.map fun entry =>
          let applicable := (rewrites.filterMap fun rewrite =>
            rewrite.conditionalResultRefinement?.map fun refinement =>
              (refinement,
                rcsRefinedResultLocals rewrite.target
                  ((rcsStateFn st).params.toList ++ (rcsStateFn st).locals.toList) (rcsStateFacts st) refinement
                  (rcsStateFn st).body)).filterMap fun candidate =>
            let count := rcsOccurrenceCount candidate.2 entry.1
            if count > 0 && count == rcsOccurrenceCount
                (rcsAssignedLocals (rcsStateFn st).body) entry.1 &&
                candidate.1.kind.refines entry.2 then
              some candidate.1.kind
            else none
          match applicable[0]? with
          | some kind =>
              if applicable.all (· == kind) &&
                  !(rcsStateFn st).body.any (rcsReadsAsObject entry.1) then
                (entry.1, kind)
              else entry
          | none => entry) } = rcsStateFn st := by
      rw [hLocEq]
    exact hRec
  have go : ∀ fuel st, (rcsStateFn st).body = [] →
      rcsStateFn (ResidentCallSite.refineFunctionLocals.loop rewrites fuel st) = rcsStateFn st := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ k ih =>
        intro st hB
        unfold ResidentCallSite.refineFunctionLocals.loop
        dsimp only
        split
        · exact hOnce st hB
        · rw [ih _ (by rw [hOnce st hB]; exact hB), hOnce st hB]
  exact go _ _ hBody

private theorem rcsRefine_no_locals (rewrites : Array ResidentCallSite.Rewrite) (f : Function)
    (hLoc : f.locals = #[]) :
    ResidentCallSite.refineFunctionLocals rewrites f = f := by
  unfold ResidentCallSite.refineFunctionLocals
  simp [hLoc, ResidentCallSite.refineFunctionLocals.loop]

private theorem array_forIn_empty {α β : Type} {m : Type → Type} [Monad m]
    (init : β) (f : α → β → m (ForInStep β)) :
    forIn (#[] : Array α) init f = pure init := by
  rw [← Array.forIn_toList]; rfl

private theorem mem_fst_of_mem_zipIdx {α : Type} {xs : List α} {a : α} {k i : Nat}
    (h : (a, k) ∈ xs.zipIdx i) : a ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons x rest ih =>
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩ | hR
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hR)

private theorem forIn_list_except_inv {α β ε : Type} (P : β → Prop)
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∃ b', step a b = .ok (.yield b') ∧ P b') :
    ∃ b', forIn xs init step = .ok b' ∧ P b' := by
  induction xs generalizing init with
  | nil => exact ⟨init, rfl, hInit⟩
  | cons a rest ih =>
      obtain ⟨b1, hOk1, hP1⟩ := hStep a List.mem_cons_self init hInit
      simp only [List.forIn_cons, hOk1, Bind.bind, Except.bind]
      exact ih b1 hP1 (fun x hx => hStep x (List.mem_cons_of_mem _ hx))

private theorem forIn_list_except_const {α β ε : Type}
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β)
    (hStep : ∀ a ∈ xs, step a init = .ok (.yield init)) :
    forIn xs init step = .ok init := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.forIn_cons, hStep a List.mem_cons_self, Bind.bind, Except.bind]
      exact ih (fun x hx => hStep x (List.mem_cons_of_mem _ hx))

private theorem rcsReserveLocals_ok_of_no_calls (rewrites : Array ResidentCallSite.Rewrite) (f : Function)
    (hNoCalls : ∀ r ∈ rewrites, f.body.any (rcsInstrCalls r.target) = false) :
    ResidentCallSite.reserveLocals rewrites f = .ok f := by
  unfold ResidentCallSite.reserveLocals
  dsimp only
  rw [← Array.forIn_toList]
  rw [forIn_list_except_const _ rewrites.toList #[] (fun r hr => by
    have hNC := hNoCalls r (Array.mem_toList_iff.mp hr)
    simp [hNC, pure, Except.pure])]
  simp [Bind.bind, Except.bind, pure, Except.pure, Array.append_empty]

private theorem forIn_list_except_bind_exists {α β γ ε : Type} (P : β → Prop)
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β) (k : β → γ)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∃ b', step a b = .ok (.yield b') ∧ P b') :
    ∃ b', (do let b ← forIn xs init step; pure (k b)) = Except.ok (k b') ∧ P b' := by
  obtain ⟨b', hOk, hP⟩ := forIn_list_except_inv P step xs init hInit hStep
  exact ⟨b', by simp [hOk, Bind.bind, Except.bind, pure, Except.pure], hP⟩

private theorem except_bind_eq_ok_of_forIn {α β γ ε : Type} (P : β → Prop)
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β) (k : β → γ)
    (hInit : P init)
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∃ b', step a b = .ok (.yield b') ∧ P b') :
    ∃ b', (do let b ← forIn xs init step; pure (k b)) = .ok (k b') := by
  obtain ⟨b', hOk, _⟩ := forIn_list_except_inv P step xs init hInit hStep
  exact ⟨b', by simp [hOk, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem except_forIn_bind_pure_unit {α β ε : Type} (P : β → List α → Prop)
    (step : α → β → Except ε (ForInStep β)) (xs : List α) (init : β)
    (hInit : P init xs)
    (hStep : ∀ a rest b, P b (a :: rest) → ∃ b', step a b = .ok (.yield b') ∧ P b' rest) :
    (do let _ ← forIn xs init step; pure PUnit.unit) = Except.ok PUnit.unit := by
  have hGo : ∀ (ys : List α) (b : β), P b ys → ∃ b', forIn ys b step = .ok b' := by
    intro ys
    induction ys with
    | nil => intro b _; exact ⟨b, rfl⟩
    | cons a rest ih =>
        intro b hP
        obtain ⟨b1, hOk1, hP1⟩ := hStep a rest b hP
        simp only [List.forIn_cons, hOk1, Bind.bind, Except.bind]
        exact ih b1 hP1
  obtain ⟨b', hOk⟩ := hGo xs init hInit
  simp [hOk, Bind.bind, Except.bind, pure, Except.pure]

private theorem except_reserveLocals_of_forIn {α ε : Type} (f : Function)
    (P : Array (FVarId × AbiKind) → Prop)
    (step : α → Array (FVarId × AbiKind) → Except ε (ForInStep (Array (FVarId × AbiKind))))
    (xs : List α)
    (hInit : P #[])
    (hStep : ∀ a ∈ xs, ∀ b, P b → ∃ b', step a b = .ok (.yield b') ∧ P b') :
    ∃ locals', (do let reqs ← forIn xs #[] step; pure { f with locals := f.locals ++ reqs }) =
      Except.ok { f with locals := locals' } := by
  obtain ⟨reqs', hOk, _⟩ := forIn_list_except_inv P step xs #[] hInit hStep
  exact ⟨f.locals ++ reqs', by simp [hOk, Bind.bind, Except.bind, pure, Except.pure]⟩

private theorem rcsReserveLocals_ok_of_disjoint (rewrites : Array ResidentCallSite.Rewrite) (f : Function)
    (hDisj : ∀ r ∈ rewrites, ∀ req ∈ r.locals,
      (f.params.any (·.1 == req.1) || f.locals.any (·.1 == req.1)) = false)
    (hConsist : ∀ r1 ∈ rewrites, ∀ q1 ∈ r1.locals, ∀ r2 ∈ rewrites, ∀ q2 ∈ r2.locals,
      q1.1 = q2.1 → q1.2 = q2.2) :
    ∃ locals', ResidentCallSite.reserveLocals rewrites f = .ok { f with locals := locals' } := by
  unfold ResidentCallSite.reserveLocals
  dsimp only
  rw [← Array.forIn_toList]
  let Inv : Array (FVarId × AbiKind) → Prop :=
    fun reqs => ∀ q ∈ reqs, ∃ r ∈ rewrites, q ∈ r.locals
  apply except_reserveLocals_of_forIn f Inv _ rewrites.toList (fun _ h => by simp at h)
  intro r hr acc hInv
  have hrA : r ∈ rewrites := Array.mem_toList_iff.mp hr
  by_cases hCalls : f.body.any (rcsInstrCalls r.target) = true
  · simp only [hCalls, ↓reduceIte]
    rw [← Array.forIn_toList]
    apply forIn_list_except_bind_exists Inv _ r.locals.toList acc ForInStep.yield hInv
    intro q hq b hB
    have hqA : q ∈ r.locals := Array.mem_toList_iff.mp hq
    have hD := hDisj r hrA q hqA
    simp only [hD, Bool.false_eq_true, ↓reduceIte]
    cases hF : b.find? (·.1 == q.1) with
    | none =>
        exact ⟨b.push q, rfl, fun z hz => by
          rcases Array.mem_push.mp hz with hOld | rfl
          · exact hB z hOld
          · exact ⟨r, hrA, hqA⟩⟩
    | some prev =>
        have hMemPrev := Array.mem_of_find?_eq_some hF
        have hEqId : prev.1 = q.1 :=
          beq_iff_eq.mp (Array.find?_some (p := fun (x : FVarId × AbiKind) => x.1 == q.1) hF)
        obtain ⟨rPrev, hrPrev, hqPrev⟩ := hB prev hMemPrev
        have hEqKind : prev.2 = q.2 := hConsist rPrev hrPrev prev hqPrev r hrA q hqA hEqId
        simp only [hEqKind, beq_self_eq_true, ↓reduceIte]
        exact ⟨b, rfl, hB⟩
  · simp only [hCalls]
    exact ⟨acc, rfl, hInv⟩

private theorem noRtListBool_append (a b : List Instruction) :
    noRtListBool (a ++ b) = (noRtListBool a && noRtListBool b) := by
  induction a with
  | nil => simp [noRtListBool]
  | cons x rest ih => simp [noRtListBool, ih, Bool.and_assoc]

private theorem callsInList_append (allowed : List Name) (a b : List Instruction) :
    callsInList allowed (a ++ b) = (callsInList allowed a && callsInList allowed b) := by
  induction a with
  | nil => simp [callsInList]
  | cons x rest ih => simp [callsInList, ih, Bool.and_assoc]

private theorem rcsRewriteInstr_preserves_noRt_calls
    (rewrites : Array ResidentCallSite.Rewrite) (allowed : List Name)
    (hRewNoRt : ∀ r ∈ rewrites, noRtListBool r.body = true)
    (hRewCalls : ∀ r ∈ rewrites, callsInList allowed r.body = true) :
    ∀ (i : Instruction),
      (noRtInstrBool i = true → noRtListBool (rcsRewriteInstr rewrites i) = true) ∧
      (callsInListInstr allowed i = true → callsInList allowed (rcsRewriteInstr rewrites i) = true) := by
  intro i
  cases hi : i with
  | call t =>
      unfold rcsRewriteInstr
      cases hF : rewrites.find? (·.target == t) with
      | none =>
          simp [noRtListBool, callsInList]
      | some r =>
          have hr := Array.mem_of_find?_eq_some hF
          exact ⟨fun _ => hRewNoRt r hr, fun _ => hRewCalls r hr⟩
  | block l b =>
      unfold rcsRewriteInstr rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block l b)) →
          (noRtListBool xs = true → noRtListBool (xs.flatMap (rcsRewriteInstr rewrites)) = true) ∧
          (callsInList allowed xs = true → callsInList allowed (xs.flatMap (rcsRewriteInstr rewrites)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rcsRewriteInstr_preserves_noRt_calls rewrites allowed hRewNoRt hRewCalls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, noRtListBool_append, h1.1 hL.1, h2.1 hL.2]; rfl
            · intro hL; simp only [callsInList, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, callsInList_append, h1.2 hL.1, h2.2 hL.2]; rfl
      have hB := go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by simp [noRtListBool, noRtInstrBool] at h ⊢; exact hB.1 h,
             fun h => by simp [callsInList, callsInListInstr] at h ⊢; exact hB.2 h⟩
  | loop l b =>
      unfold rcsRewriteInstr rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop l b)) →
          (noRtListBool xs = true → noRtListBool (xs.flatMap (rcsRewriteInstr rewrites)) = true) ∧
          (callsInList allowed xs = true → callsInList allowed (xs.flatMap (rcsRewriteInstr rewrites)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rcsRewriteInstr_preserves_noRt_calls rewrites allowed hRewNoRt hRewCalls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, noRtListBool_append, h1.1 hL.1, h2.1 hL.2]; rfl
            · intro hL; simp only [callsInList, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, callsInList_append, h1.2 hL.1, h2.2 hL.2]; rfl
      have hB := go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by simp [noRtListBool, noRtInstrBool] at h ⊢; exact hB.1 h,
             fun h => by simp [callsInList, callsInListInstr] at h ⊢; exact hB.2 h⟩
  | ifElse t e =>
      unfold rcsRewriteInstr rcsRewriteInstrs
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          (noRtListBool xs = true → noRtListBool (xs.flatMap (rcsRewriteInstr rewrites)) = true) ∧
          (callsInList allowed xs = true → callsInList allowed (xs.flatMap (rcsRewriteInstr rewrites)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rcsRewriteInstr_preserves_noRt_calls rewrites allowed hRewNoRt hRewCalls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, noRtListBool_append, h1.1 hL.1, h2.1 hL.2]; rfl
            · intro hL; simp only [callsInList, Bool.and_eq_true] at hL
              rw [List.flatMap_cons, callsInList_append, h1.2 hL.1, h2.2 hL.2]; rfl
      have hT := go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      have hE := go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by
               simp only [noRtListBool, noRtInstrBool, Bool.and_eq_true, Bool.and_true] at h ⊢
               exact ⟨hT.1 h.1, hE.1 h.2⟩,
             fun h => by
               simp only [callsInList, callsInListInstr, Bool.and_eq_true, Bool.and_true] at h ⊢
               exact ⟨hT.2 h.1, hE.2 h.2⟩⟩
  | _ =>
      unfold rcsRewriteInstr
      exact ⟨fun h => by simp [noRtListBool, h], fun h => by simp [callsInList, h]⟩
termination_by i => sizeOf i
decreasing_by
  all_goals exact hSz x List.mem_cons_self

private theorem rbnReplNames_mem_allowed (k v : Name) (hGet : rbnReplNames.get? k = some v) :
    v ∈ residentInstalledHelperNames.toList := by
  have hInv : ∀ (xs : List Name) (acc : Std.HashMap Name Name),
      (∀ a b, acc.get? a = some b → b ∈ residentInstalledHelperNames.toList) →
      (∀ d ∈ xs, ResidentBigNumeric.externalName d ∈ residentInstalledHelperNames.toList) →
      ∀ a b, (xs.foldl (fun names decl =>
        names.insert (ResidentNumeric.externalName decl) (ResidentBigNumeric.externalName decl)) acc).get? a = some b →
        b ∈ residentInstalledHelperNames.toList := by
    intro xs
    induction xs with
    | nil => intro acc hA _ a b hG; exact hA a b hG
    | cons d rest ih =>
        intro acc hA hD a b hG
        apply ih _ _ (fun x hx => hD x (List.mem_cons_of_mem _ hx)) a b hG
        intro a' b' hG'
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hG'
        split at hG'
        · cases hG'; exact hD d List.mem_cons_self
        · rw [← Std.HashMap.get?_eq_getElem?] at hG'; exact hA a' b' hG'
  unfold rbnReplNames at hGet
  rw [← Array.foldl_toList] at hGet
  exact hInv ResidentNumeric.externalDeclarations.toList _
    (fun _ _ h => by simp at h)
    (by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := rbnExt_eval
      have hSub : (ResidentNumeric.externalDeclarations.toList.all fun d =>
          residentInstalledHelperNames.toList.contains (ResidentBigNumeric.externalName d)) = true := by
        rw [residentInstalledHelperNames_eq_lit]
        simp only [ResidentNumeric.externalDeclarations, ResidentNumeric.requiredExternalDeclarations,
          ResidentNumeric.additionalExternalDeclarations, Array.toList_append,           List.all_append, List.all_cons, List.all_nil,
          e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
        decide +kernel
      intro d hd
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hSub d hd))
    k v hGet

private theorem rbnRewriteInstr_preserves_noRt_calls :
    ∀ (i : Instruction),
      (noRtInstrBool i = true → noRtInstrBool (rbnRewriteInstr rbnReplNames i) = true) ∧
      (callsInListInstr residentInstalledHelperNames.toList i = true →
        callsInListInstr residentInstalledHelperNames.toList (rbnRewriteInstr rbnReplNames i) = true) := by
  intro i
  cases hi : i with
  | call t =>
      cases t with
      | runtime _ =>
          unfold rbnRewriteInstr; exact ⟨id, id⟩
      | declaration nm =>
          unfold rbnRewriteInstr
          cases hG : rbnReplNames.get? nm with
          | none => exact ⟨id, id⟩
          | some repl =>
              refine ⟨fun _ => rfl, fun _ => ?_⟩
              simp only [callsInListInstr]
              exact List.contains_iff_mem.mpr (rbnReplNames_mem_allowed nm repl hG)
  | block l b =>
      unfold rbnRewriteInstr
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.block l b)) →
          (noRtListBool xs = true → noRtListBool (xs.map (rbnRewriteInstr rbnReplNames)) = true) ∧
          (callsInList residentInstalledHelperNames.toList xs = true →
            callsInList residentInstalledHelperNames.toList (xs.map (rbnRewriteInstr rbnReplNames)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rbnRewriteInstr_preserves_noRt_calls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, List.map_cons, Bool.and_eq_true] at hL ⊢
              exact ⟨h1.1 hL.1, h2.1 hL.2⟩
            · intro hL; simp only [callsInList, List.map_cons, Bool.and_eq_true] at hL ⊢
              exact ⟨h1.2 hL.1, h2.2 hL.2⟩
      have hB := go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by simpa [noRtInstrBool] using hB.1 h,
             fun h => by simpa [callsInListInstr] using hB.2 h⟩
  | loop l b =>
      unfold rbnRewriteInstr
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.loop l b)) →
          (noRtListBool xs = true → noRtListBool (xs.map (rbnRewriteInstr rbnReplNames)) = true) ∧
          (callsInList residentInstalledHelperNames.toList xs = true →
            callsInList residentInstalledHelperNames.toList (xs.map (rbnRewriteInstr rbnReplNames)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rbnRewriteInstr_preserves_noRt_calls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, List.map_cons, Bool.and_eq_true] at hL ⊢
              exact ⟨h1.1 hL.1, h2.1 hL.2⟩
            · intro hL; simp only [callsInList, List.map_cons, Bool.and_eq_true] at hL ⊢
              exact ⟨h1.2 hL.1, h2.2 hL.2⟩
      have hB := go b (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by simpa [noRtInstrBool] using hB.1 h,
             fun h => by simpa [callsInListInstr] using hB.2 h⟩
  | ifElse t e =>
      unfold rbnRewriteInstr
      have go : ∀ (xs : List Instruction), (∀ x ∈ xs, sizeOf x < sizeOf (Instruction.ifElse t e)) →
          (noRtListBool xs = true → noRtListBool (xs.map (rbnRewriteInstr rbnReplNames)) = true) ∧
          (callsInList residentInstalledHelperNames.toList xs = true →
            callsInList residentInstalledHelperNames.toList (xs.map (rbnRewriteInstr rbnReplNames)) = true) := by
        intro xs
        induction xs with
        | nil => intro _; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | cons x rest ih =>
            intro hSz
            have h1 := rbnRewriteInstr_preserves_noRt_calls x
            have h2 := ih (fun y hy => hSz y (List.mem_cons_of_mem _ hy))
            constructor
            · intro hL; simp only [noRtListBool, List.map_cons, Bool.and_eq_true] at hL ⊢
              exact ⟨h1.1 hL.1, h2.1 hL.2⟩
            · intro hL; simp only [callsInList, List.map_cons, Bool.and_eq_true] at hL ⊢
              exact ⟨h1.2 hL.1, h2.2 hL.2⟩
      have hT := go t (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      have hE := go e (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp_wf; omega)
      exact ⟨fun h => by simp only [noRtInstrBool, Bool.and_eq_true] at h ⊢; exact ⟨hT.1 h.1, hE.1 h.2⟩,
             fun h => by simp only [callsInListInstr, Bool.and_eq_true] at h ⊢; exact ⟨hT.2 h.1, hE.2 h.2⟩⟩
  | _ => unfold rbnRewriteInstr; exact ⟨id, id⟩
termination_by i => sizeOf i
decreasing_by
  all_goals exact hSz x List.mem_cons_self

private theorem tcRewrite_preserves_noRt_calls (f : Function) (lbl : FVarId)
    (restart : List Instruction) (allowed : List Name)
    (hRestNoRt : noRtListBool restart = true)
    (hRestCalls : callsInList allowed restart = true) :
    (∀ (is : List Instruction),
      (noRtListBool is = true → noRtListBool (tcRewriteInstrs f lbl restart is).1 = true) ∧
      (callsInList allowed is = true → callsInList allowed (tcRewriteInstrs f lbl restart is).1 = true)) := by
  have goList : ∀ (n : Nat) (is : List Instruction), sizeOf is ≤ n →
      (noRtListBool is = true → noRtListBool (tcRewriteInstrs f lbl restart is).1 = true) ∧
      (callsInList allowed is = true → callsInList allowed (tcRewriteInstrs f lbl restart is).1 = true) := by
    intro n
    induction n with
    | zero =>
        intro is hSz; cases is <;> simp at hSz
    | succ k ih =>
        have goInstr : ∀ (i : Instruction), sizeOf i ≤ k →
            (noRtInstrBool i = true → noRtInstrBool (tcRewriteInstr f lbl restart i).1 = true) ∧
            (callsInListInstr allowed i = true → callsInListInstr allowed (tcRewriteInstr f lbl restart i).1 = true) := by
          intro i hSz
          cases i with
          | block l b =>
              unfold tcRewriteInstr
              have hB := ih b (by simp at hSz; omega)
              exact ⟨fun h => by simpa [noRtInstrBool] using hB.1 h,
                     fun h => by simpa [callsInListInstr] using hB.2 h⟩
          | loop l b =>
              unfold tcRewriteInstr
              have hB := ih b (by simp at hSz; omega)
              exact ⟨fun h => by simpa [noRtInstrBool] using hB.1 h,
                     fun h => by simpa [callsInListInstr] using hB.2 h⟩
          | ifElse t e =>
              unfold tcRewriteInstr
              have hT := ih t (by simp at hSz; omega)
              have hE := ih e (by simp at hSz; omega)
              exact ⟨fun h => by simp only [noRtInstrBool, Bool.and_eq_true] at h ⊢; exact ⟨hT.1 h.1, hE.1 h.2⟩,
                     fun h => by simp only [callsInListInstr, Bool.and_eq_true] at h ⊢; exact ⟨hT.2 h.1, hE.2 h.2⟩⟩
          | _ => unfold tcRewriteInstr; exact ⟨id, id⟩
        intro is hSz
        cases is with
        | nil => unfold tcRewriteInstrs; exact ⟨id, id⟩
        | cons a rest =>
            have hStepCons :
                (noRtListBool (a :: rest) = true →
                  noRtListBool ((tcRewriteInstr f lbl restart a).1 :: (tcRewriteInstrs f lbl restart rest).1) = true) ∧
                (callsInList allowed (a :: rest) = true →
                  callsInList allowed ((tcRewriteInstr f lbl restart a).1 :: (tcRewriteInstrs f lbl restart rest).1) = true) := by
              have h1 := goInstr a (by simp at hSz; omega)
              have h2 := ih rest (by simp at hSz; omega)
              exact ⟨fun h => by simp only [noRtListBool, Bool.and_eq_true] at h ⊢; exact ⟨h1.1 h.1, h2.1 h.2⟩,
                     fun h => by simp only [callsInList, Bool.and_eq_true] at h ⊢; exact ⟨h1.2 h.1, h2.2 h.2⟩⟩
            cases a with
            | call t =>
                cases t with
                | runtime _ =>
                    unfold tcRewriteInstrs; exact hStepCons
                | declaration callee =>
                    cases rest with
                    | nil => unfold tcRewriteInstrs; exact hStepCons
                    | cons b rest1 =>
                        cases b with
                        | ret =>
                            cases rest1 with
                            | nil =>
                                unfold tcRewriteInstrs
                                split
                                · exact ⟨fun _ => hRestNoRt, fun _ => hRestCalls⟩
                                · exact ⟨id, id⟩
                            | cons c cs => unfold tcRewriteInstrs; exact hStepCons
                        | localSet res =>
                            cases rest1 with
                            | nil => unfold tcRewriteInstrs; exact hStepCons
                            | cons c rest2 =>
                                cases c with
                                | localGet retv =>
                                    cases rest2 with
                                    | nil => unfold tcRewriteInstrs; exact hStepCons
                                    | cons d rest3 =>
                                        cases d with
                                        | ret =>
                                            cases rest3 with
                                            | nil =>
                                                unfold tcRewriteInstrs
                                                split
                                                · exact ⟨fun _ => hRestNoRt, fun _ => hRestCalls⟩
                                                · exact ⟨id, id⟩
                                            | cons e es => unfold tcRewriteInstrs; exact hStepCons
                                        | _ => unfold tcRewriteInstrs; exact hStepCons
                                | _ => unfold tcRewriteInstrs; exact hStepCons
                        | _ => unfold tcRewriteInstrs; exact hStepCons
            | _ => unfold tcRewriteInstrs; exact hStepCons
  exact fun is => goList (sizeOf is) is (Nat.le_refl _)

private theorem tailCall_rewriteFunction_preserves_noRt_calls (f : Function)
    (hNoRt : noRtListBool f.body = true)
    (hCalls : callsInList residentInstalledHelperNames.toList f.body = true) :
    (TailCall.rewriteFunction f).1.name = f.name ∧
    noRtListBool (TailCall.rewriteFunction f).1.body = true ∧
    callsInList residentInstalledHelperNames.toList (TailCall.rewriteFunction f).1.body = true := by
  have hRestart : ∀ (lbl : FVarId),
      noRtListBool (tcRestartInstrs f lbl) = true ∧
      callsInList residentInstalledHelperNames.toList (tcRestartInstrs f lbl) = true := by
    intro lbl
    unfold tcRestartInstrs tcParamAssigns tcLocalInits
    simp only [noRtListBool_append, callsInList_append, noRtListBool, noRtInstrBool,
      callsInList, callsInListInstr, Bool.and_true, Bool.and_eq_true]
    have hPA :
        noRtListBool (f.params.toList.reverse.map fun p => Instruction.localSet p.1) = true ∧
        callsInList residentInstalledHelperNames.toList
          (f.params.toList.reverse.map fun p => Instruction.localSet p.1) = true := by
      induction f.params.toList.reverse with
      | nil => exact ⟨rfl, rfl⟩
      | cons p pr ih => simp [noRtListBool, noRtInstrBool, callsInList, callsInListInstr, ih]
    have hLI : ∀ (xs : List (FVarId × AbiKind)) (s : Std.HashSet Name),
        noRtListBool (xs.flatMap fun p => if s.contains p.1.name then tcZeroValue p.2 ++ [.localSet p.1] else []) = true ∧
        callsInList residentInstalledHelperNames.toList
          (xs.flatMap fun p => if s.contains p.1.name then tcZeroValue p.2 ++ [.localSet p.1] else []) = true := by
      intro xs s
      induction xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons p pr ih =>
          simp only [List.flatMap_cons, noRtListBool_append, callsInList_append, Bool.and_eq_true]
          split
          · refine ⟨⟨?_, ih.1⟩, ⟨?_, ih.2⟩⟩
            · cases p.2 <;> rfl
            · cases p.2 <;> rfl
          · exact ⟨⟨rfl, ih.1⟩, ⟨rfl, ih.2⟩⟩
    exact ⟨⟨hPA.1, (hLI _ _).1⟩, ⟨hPA.2, (hLI _ _).2⟩⟩
  unfold TailCall.rewriteFunction
  split
  · exact ⟨rfl, hNoRt, hCalls⟩
  · dsimp only
    have hRS := hRestart (tcFreshLoopLabel f)
    have hR := tcRewrite_preserves_noRt_calls f (tcFreshLoopLabel f) (tcRestartInstrs f (tcFreshLoopLabel f))
      residentInstalledHelperNames.toList hRS.1 hRS.2 f.body
    refine ⟨rfl, ?_, ?_⟩
    · simp only [noRtListBool, noRtInstrBool, Bool.and_true]
      split
      · simp [noRtListBool_append, noRtListBool, noRtInstrBool, hR.1 hNoRt]
      · exact hR.1 hNoRt
    · simp only [callsInList, callsInListInstr, Bool.and_true]
      split
      · simp [callsInList_append, callsInList, callsInListInstr, hR.2 hCalls]
      · exact hR.2 hCalls

private theorem validateRewrites_rbnIntRew_ok (m : Fir.Wasm.Module)
    (hNoExt : ∀ imp ∈ m.imports, imp.declaration? = none)
    (hFns : ∃ prefixFns, m.functions = prefixFns ++
        (ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions) ∧
      ∀ f ∈ prefixFns, f.name ∉ ResidentNumeric.helperNames.toList) :
    ResidentCallSite.validateRewrites rbnIntRew m = .ok () := by
  obtain ⟨prefixFns, hFnsEq, hPrefixDisj⟩ := hFns
  let numericFns := ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions
  have hSig : ∀ nm ∈ ResidentNumeric.helperNames.toList,
      m.callSignature? (.declaration nm) =
      (numericFns.toList.find? (·.name == nm)).map Function.signature := by
    intro nm hnm
    unfold Module.callSignature?
    dsimp only
    have hImpNone : m.imports.find? (·.declaration? == some nm) = none := by
      rw [Array.find?_eq_none]
      intro imp himp
      simp [hNoExt imp himp]
    rw [hImpNone]
    dsimp only
    rw [hFnsEq, ← Array.find?_toList, Array.toList_append, List.find?_append]
    have hPrefNone : prefixFns.toList.find? (·.name == nm) = none := by
      rw [List.find?_eq_none]
      intro f hf hEq
      have hEqNm : f.name = nm := beq_iff_eq.mp hEq
      exact hPrefixDisj f (Array.mem_toList_iff.mp hf) (hEqNm ▸ hnm)
    rw [hPrefNone]
    rfl
  obtain ⟨rn1, rn2, rn3, rn4, rn5, rn6, rn7, rn8, rn9, rn10, rn11, rn12, rn13, rn14⟩ := rnumExt_eval
  have hNumSigList : numericFns.toList.map (fun f => (f.name, f.signature)) =
      (ResidentNumeric.internalFunctions.toList.map fun f => (f.name, f.signature)) ++
      [(`fir_ext_Int_ofNat, ResidentNumeric.intOfNatFunction.signature),
       (`fir_ext_Int_negSucc, ResidentNumeric.intNegSuccFunction.signature),
       (`fir_ext_Int_neg, ResidentNumeric.intNegFunction.signature),
       (`fir_ext_Int_decEq, ResidentNumeric.intDecEqFunction.signature),
       (`fir_ext_Int_decLt, ResidentNumeric.intDecLtFunction.signature),
       (`fir_ext_Int_decLe, ResidentNumeric.intDecLeFunction.signature),
       (`fir_ext_Int_natAbs, ResidentNumeric.intNatAbsFunction.signature),
       (`fir_ext_Int_sub, ResidentNumeric.intSubFunction.signature),
       (`fir_ext_Nat_add, ResidentNumeric.natAddFunction.signature),
       (`fir_ext_Nat_decEq, ResidentNumeric.natDecEqFunction.signature),
       (`fir_ext_Nat_sub, ResidentNumeric.natSubFunction.signature),
       (`fir_ext_Int_add, ResidentNumeric.intAddFunction.signature),
       (`fir_ext_Nat_decLt, ResidentNumeric.natDecLtFunction.signature),
       (`fir_ext_Nat_decLe, ResidentNumeric.natDecLeFunction.signature)] := by
    simp only [numericFns, ResidentNumeric.externalFunctions, Array.toList_append, List.map_append,
      List.map_cons, List.map_nil]
    change _ ++ [(ResidentNumeric.externalName `Int.ofNat, _), (ResidentNumeric.externalName `Int.negSucc, _),
      (ResidentNumeric.externalName `Int.neg, _), (ResidentNumeric.externalName `Int.decEq, _),
      (ResidentNumeric.externalName `Int.decLt, _), (ResidentNumeric.externalName `Int.decLe, _),
      (ResidentNumeric.externalName `Int.natAbs, _), (ResidentNumeric.externalName `Int.sub, _),
      (ResidentNumeric.externalName `Nat.add, _), (ResidentNumeric.externalName `Nat.decEq, _),
      (ResidentNumeric.externalName `Nat.sub, _), (ResidentNumeric.externalName `Int.add, _),
      (ResidentNumeric.externalName `Nat.decLt, _), (ResidentNumeric.externalName `Nat.decLe, _)] = _
    rw [rn1, rn11, rn12, rn13, rn2, rn14, rn3, rn4, rn5, rn6, rn7, rn8, rn9, rn10]
  have hNumSigFind : ∀ (nm : Name),
      (numericFns.toList.find? (·.name == nm)).map Function.signature =
      ((numericFns.toList.map fun f => (f.name, f.signature)).find? (·.1 == nm)).map Prod.snd := by
    intro nm
    induction numericFns.toList with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.map_cons, List.find?_cons]
        cases (f.name == nm) <;> simp [ih]
  have hRbnMeta : rbnIntRew.toList.map (fun r => (r.target, r.signature, r.conditionalResultRefinement?)) =
      [(.declaration `fir_ext_Nat_add, (rbnIntRew[0]!).signature, (rbnIntRew[0]!).conditionalResultRefinement?),
       (.declaration `fir_ext_Nat_sub, (rbnIntRew[1]!).signature, (rbnIntRew[1]!).conditionalResultRefinement?),
       (.declaration `fir_ext_Nat_decEq, (rbnIntRew[2]!).signature, (rbnIntRew[2]!).conditionalResultRefinement?),
       (.declaration `fir_ext_Nat_decLt, (rbnIntRew[3]!).signature, (rbnIntRew[3]!).conditionalResultRefinement?),
       (.declaration `fir_ext_Nat_decLe, (rbnIntRew[4]!).signature, (rbnIntRew[4]!).conditionalResultRefinement?)] := by
    have hRaw : rbnIntRew.toList.map (fun r => (r.target, r.signature, r.conditionalResultRefinement?)) =
        [(.declaration (ResidentNumeric.externalName `Nat.add), (rbnIntRew[0]!).signature, (rbnIntRew[0]!).conditionalResultRefinement?),
         (.declaration (ResidentNumeric.externalName `Nat.sub), (rbnIntRew[1]!).signature, (rbnIntRew[1]!).conditionalResultRefinement?),
         (.declaration (ResidentNumeric.externalName `Nat.decEq), (rbnIntRew[2]!).signature, (rbnIntRew[2]!).conditionalResultRefinement?),
         (.declaration (ResidentNumeric.externalName `Nat.decLt), (rbnIntRew[3]!).signature, (rbnIntRew[3]!).conditionalResultRefinement?),
         (.declaration (ResidentNumeric.externalName `Nat.decLe), (rbnIntRew[4]!).signature, (rbnIntRew[4]!).conditionalResultRefinement?)] := rfl
    rw [hRaw, rn5, rn7, rn6, rn9, rn10]
  have hSigsMatch :
      (rbnIntRew.toList.all fun rw_ =>
        match rw_.target with
        | .declaration nm =>
            ResidentNumeric.helperNames.toList.contains nm &&
            ((numericFns.toList.find? (·.name == nm)).map Function.signature == some rw_.signature) &&
            (match rw_.conditionalResultRefinement? with
             | none => true
             | some ref =>
                 ref.argumentKinds.size == rw_.signature.params.size &&
                 (ref.argumentFacts.isEmpty || ref.argumentFacts.size == rw_.signature.params.size) &&
                 match rw_.signature.results[0]? with
                 | none => false
                 | some ord =>
                     rw_.signature.results.size == 1 && ref.kind.refines ord &&
                     (ref.argumentKinds.zip rw_.signature.params).toList.all fun pair =>
                       match pair.1 with | none => true | some act => act.refines pair.2)
        | .runtime _ => false) = true := by
    let chk : CallTarget × Signature × Option ResidentCallSite.ConditionalResultRefinement → Bool :=
      fun (tgt, sig, cref) =>
        match tgt with
        | .declaration nm =>
            rnumHelperNamesLit.contains nm &&
            (((numericFns.toList.map fun f => (f.name, f.signature)).find? (·.1 == nm)).map Prod.snd == some sig) &&
            (match cref with
             | none => true
             | some ref =>
                 ref.argumentKinds.size == sig.params.size &&
                 (ref.argumentFacts.isEmpty || ref.argumentFacts.size == sig.params.size) &&
                 match sig.results[0]? with
                 | none => false
                 | some ord =>
                     sig.results.size == 1 && ref.kind.refines ord &&
                     (ref.argumentKinds.zip sig.params).toList.all fun pair =>
                       match pair.1 with | none => true | some act => act.refines pair.2)
        | .runtime _ => false
    have hMapAll : (rbnIntRew.toList.all fun rw_ =>
        match rw_.target with
        | .declaration nm =>
            ResidentNumeric.helperNames.toList.contains nm &&
            ((numericFns.toList.find? (·.name == nm)).map Function.signature == some rw_.signature) &&
            (match rw_.conditionalResultRefinement? with
             | none => true
             | some ref =>
                 ref.argumentKinds.size == rw_.signature.params.size &&
                 (ref.argumentFacts.isEmpty || ref.argumentFacts.size == rw_.signature.params.size) &&
                 match rw_.signature.results[0]? with
                 | none => false
                 | some ord =>
                     rw_.signature.results.size == 1 && ref.kind.refines ord &&
                     (ref.argumentKinds.zip rw_.signature.params).toList.all fun pair =>
                       match pair.1 with | none => true | some act => act.refines pair.2)
        | .runtime _ => false) =
        (rbnIntRew.toList.map fun r => (r.target, r.signature, r.conditionalResultRefinement?)).all chk := by
      rw [List.all_map]
      simp only [chk, hNumSigFind, rnum_helperNames_eq_lit]
      rfl
    rw [hMapAll, hRbnMeta]
    simp only [chk, hNumSigList]
    decide +kernel
  have hTargetsEq : rbnIntRew.toList.map (·.target) =
      [.declaration `fir_ext_Nat_add, .declaration `fir_ext_Nat_sub,
       .declaration `fir_ext_Nat_decEq, .declaration `fir_ext_Nat_decLt,
       .declaration `fir_ext_Nat_decLe] := by
    have hRaw : rbnIntRew.toList.map (·.target) =
        [.declaration (ResidentNumeric.externalName `Nat.add),
         .declaration (ResidentNumeric.externalName `Nat.sub),
         .declaration (ResidentNumeric.externalName `Nat.decEq),
         .declaration (ResidentNumeric.externalName `Nat.decLt),
         .declaration (ResidentNumeric.externalName `Nat.decLe)] := rfl
    rw [hRaw, rn5, rn7, rn6, rn9, rn10]
  have hTargetsNd : (rbnIntRew.toList.map (·.target)).Nodup := by
    rw [hTargetsEq]
    simp [List.nodup_cons]
  unfold ResidentCallSite.validateRewrites
  dsimp only
  rw [← Array.forIn_toList]
  let xs0 := rbnIntRew.zipIdx.toList
  have hXs0Mem : ∀ p ∈ xs0, p.1 ∈ rbnIntRew.toList := by
    intro p hp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hp)
    have hLt : i < rbnIntRew.size := by simpa using hi
    have hP1 : p.1 = rbnIntRew[i]'hLt := by rw [← hAt]; simp
    rw [hP1]; exact Array.mem_toList_iff.mpr (Array.getElem_mem hLt)
  have hXs0Nd : (xs0.map (·.1.target)).Nodup := by
    have hMapEq : xs0.map (·.1.target) = rbnIntRew.toList.map (·.target) := by
      apply List.ext_getElem
      · simp [xs0]
      · intro i h1 h2; simp [xs0]
    rw [hMapEq]; exact hTargetsNd
  let P : Std.HashMap CallTarget Nat → List (ResidentCallSite.Rewrite × Nat) → Prop :=
    fun seen xs =>
      (∀ p ∈ xs, p.1 ∈ rbnIntRew.toList) ∧
      (xs.map (·.1.target)).Nodup ∧
      (∀ p ∈ xs, seen.get? p.1.target = none)
  apply except_forIn_bind_pure_unit P _ xs0 (Std.HashMap.emptyWithCapacity rbnIntRew.size)
    ⟨hXs0Mem, hXs0Nd, fun _ _ => by simp⟩
  intro p rest seen ⟨hMem, hNd, hAbs⟩
  rcases p with ⟨rw_, idx⟩
  have hPIn := hMem (rw_, idx) List.mem_cons_self
  have hChk := List.all_eq_true.mp hSigsMatch rw_ hPIn
  have hAbsent := hAbs (rw_, idx) List.mem_cons_self
  have ⟨hNotInRest, hRestNd⟩ := List.nodup_cons.mp hNd
  simp only [hAbsent]
  cases hT : rw_.target with
  | runtime _ => rw [hT] at hChk; cases hChk
  | declaration nm =>
      rw [hT] at hChk
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      have hInNum : nm ∈ ResidentNumeric.helperNames.toList :=
        List.contains_iff_mem.mp hChk.1.1
      have hSigEq : m.callSignature? (.declaration nm) = some rw_.signature := by
        rw [hSig nm hInNum]; exact hChk.1.2
      simp only [hSigEq, beq_self_eq_true, ↓reduceIte]
      have hNextP : P (seen.insert (.declaration nm) idx) rest := by
        refine ⟨fun q hq => hMem q (List.mem_cons_of_mem _ hq), hRestNd, fun q hq => ?_⟩
        have hNe : CallTarget.declaration nm ≠ q.1.target := fun hEq =>
          hNotInRest (List.mem_map.mpr ⟨q, hq, by rw [← hEq, ← hT]⟩)
        rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_false_of_ne hNe]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← Std.HashMap.get?_eq_getElem?]
        exact hAbs q (List.mem_cons_of_mem _ hq)
      cases hRef : rw_.conditionalResultRefinement? with
      | none =>
          exact ⟨seen.insert (.declaration nm) idx, rfl, hNextP⟩
      | some ref =>
          rw [hRef] at hChk
          have hR := hChk.2
          simp only [Bool.and_eq_true] at hR
          dsimp only
          rw [hR.1.1, hR.1.2]
          simp only [↓reduceIte]
          cases hOrd : rw_.signature.results[0]? with
          | none => rw [hOrd] at hR; simp at hR
          | some ord =>
              rw [hOrd] at hR
              have hR2 := hR.2
              simp only [Bool.and_eq_true] at hR2
              dsimp only
              rw [hR2.1.1, hR2.1.2]
              simp only [Bool.and_self, ↓reduceIte]
              rw [forIn_array_except_ok (h := fun pair' hpair' => by
                have hPairOk := List.all_eq_true.mp hR2.2 pair' (Array.mem_toList_iff.mpr hpair')
                cases hAct : pair'.1 with
                | none => rfl
                | some act =>
                    rw [hAct] at hPairOk
                    simp only [hPairOk, ↓reduceIte]; rfl)]
              exact ⟨seen.insert (.declaration nm) idx, rfl, hNextP⟩

private theorem collectRuntimeOps_nodup (fns : Array Function) :
    (collectRuntimeOps fns).toList.Nodup := by
  have hInv : ∀ (n : Nat) (instr : Instruction), sizeOf instr ≤ n →
      ∀ (acc : Array RuntimeOp) (s : Std.HashSet RuntimeOp),
        acc.toList.Nodup → (∀ op, s.contains op = true ↔ op ∈ acc.toList) →
        (collectRuntimeOpsFrom.collectInstruction (acc, s) instr).1.toList.Nodup ∧
        (∀ op, (collectRuntimeOpsFrom.collectInstruction (acc, s) instr).2.contains op = true ↔
          op ∈ (collectRuntimeOpsFrom.collectInstruction (acc, s) instr).1.toList) := by
    intro n
    induction n with
    | zero => intro instr hSz; cases instr <;> simp at hSz
    | succ k ih =>
        have goList : ∀ (xs : List Instruction), sizeOf xs ≤ k →
            ∀ (a : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
              a.toList.Nodup → (∀ op, st.contains op = true ↔ op ∈ a.toList) →
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).1.toList.Nodup ∧
              (∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).2.contains op = true ↔
                op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).1.toList) := by
          intro xs
          induction xs with
          | nil => intro _ a st h1 h2; exact ⟨h1, h2⟩
          | cons x rest ihL =>
              intro hSz a st h1 h2
              simp only [List.foldl_cons]
              have hStep := ih x (by simp at hSz; omega) a st h1 h2
              exact ihL (by simp at hSz; omega) _ _ hStep.1 hStep.2
        intro instr hSz acc s hN hS
        cases instr with
        | call t =>
            cases t with
            | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨hN, hS⟩
            | runtime ro =>
                unfold collectRuntimeOpsFrom.collectInstruction; dsimp only
                cases hC : s.contains ro with
                | true => exact ⟨hN, hS⟩
                | false =>
                    have hNotIn : ro ∉ acc.toList := fun hM => by rw [(hS ro).mpr hM] at hC; cases hC
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    refine ⟨by rw [Array.toList_push, List.nodup_append]; exact ⟨hN, by simp, fun x hx y hy hEq => by simp at hy; subst hy; subst hEq; exact hNotIn hx⟩, ?_⟩
                    intro op
                    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
                      Array.toList_push, List.mem_append, List.mem_singleton]
                    rw [hS op]
                    constructor
                    · intro h; rcases h with rfl | h2; exact Or.inr rfl; exact Or.inl h2
                    · intro h; rcases h with h1 | rfl; exact Or.inr h1; exact Or.inl rfl
        | block _ b =>
            unfold collectRuntimeOpsFrom.collectInstruction
            exact goList b (by simp at hSz; omega) acc s hN hS
        | loop _ b =>
            unfold collectRuntimeOpsFrom.collectInstruction
            exact goList b (by simp at hSz; omega) acc s hN hS
        | ifElse t e =>
            unfold collectRuntimeOpsFrom.collectInstruction
            have hT := goList t (by simp at hSz; omega) acc s hN hS
            exact goList e (by simp at hSz; omega) _ _ hT.1 hT.2
        | _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨hN, hS⟩
  have hGoList : ∀ (xs : List Instruction) (a : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
      a.toList.Nodup → (∀ op, st.contains op = true ↔ op ∈ a.toList) →
      (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).1.toList.Nodup ∧
      (∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).2.contains op = true ↔
        op ∈ (xs.foldl collectRuntimeOpsFrom.collectInstruction (a, st)).1.toList) := by
    intro xs
    induction xs with
    | nil => intro a st h1 h2; exact ⟨h1, h2⟩
    | cons x rest ih =>
        intro a st h1 h2
        simp only [List.foldl_cons]
        have hStep := hInv (sizeOf x) x (Nat.le_refl _) a st h1 h2
        exact ih _ _ hStep.1 hStep.2
  have hGoFns : ∀ (fs : List Function) (a : Array RuntimeOp) (st : Std.HashSet RuntimeOp),
      a.toList.Nodup → (∀ op, st.contains op = true ↔ op ∈ a.toList) →
      (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (a, st)).1.toList.Nodup := by
    intro fs
    induction fs with
    | nil => intro a _ h1 _; exact h1
    | cons f rest ih =>
        intro a st h1 h2
        simp only [List.foldl_cons]
        have hStep := hGoList f.body a st h1 h2
        exact ih _ _ hStep.1 hStep.2
  unfold collectRuntimeOps collectRuntimeOpsFrom
  simp only [Array.foldl_empty]
  rw [← Array.foldl_toList]
  exact hGoFns fns.toList #[] _ List.nodup_nil (fun op => by simp)

private theorem collectRuntimeOps_probe_eq (skels : Array Function) (ops : Array RuntimeOp)
    (hSkelNo : ∀ f ∈ skels, ∀ i ∈ f.body, NoRuntimeOpInstr i)
    (hOpsNd : ops.toList.Nodup) :
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[],
      body := (ops.map CallTarget.runtime).toList.zipIdx.map fun (t, i) =>
        .block (rlRewriteProbeLabel i) [.call t] }
    collectRuntimeOps (skels.push probe) = ops := by
  intro probe
  have hSkelFold : ∀ (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      skels.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) st = st := by
    intro st
    rw [← Array.foldl_toList]
    have go : ∀ (xs : List Function), (∀ f ∈ xs, ∀ i ∈ f.body, NoRuntimeOpInstr i) →
        xs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) st = st := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons f rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          rw [collectRuntimeOpsFromInstrs_no_ops f.body _ (hxs f List.mem_cons_self)]
          exact ih (fun g hg => hxs g (List.mem_cons_of_mem _ hg))
    exact go skels.toList (fun f hf => hSkelNo f (Array.mem_toList_iff.mp hf))
  have hProbeFold : ∀ (xs : List RuntimeOp) (idx0 : Nat) (acc : Array RuntimeOp) (s : Std.HashSet RuntimeOp),
      xs.Nodup → (∀ op ∈ xs, s.contains op = false) →
      ((xs.map CallTarget.runtime |>.zipIdx idx0 |>.map fun (t, i) =>
          Instruction.block (rlRewriteProbeLabel i) [.call t]).foldl
        collectRuntimeOpsFrom.collectInstruction (acc, s)).1 = acc ++ xs.toArray := by
    intro xs
    induction xs with
    | nil => intro _ acc _ _ _; simp
    | cons op rest ih =>
        intro idx0 acc s hNd hAbs
        have ⟨hNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
        have hC : s.contains op = false := hAbs op List.mem_cons_self
        simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons]
        have hOne : collectRuntimeOpsFrom.collectInstruction (acc, s)
            (.block (rlRewriteProbeLabel idx0) [.call (.runtime op)]) =
            (acc.push op, s.insert op) := by
          simp [collectRuntimeOpsFrom.collectInstruction, hC]
        rw [hOne]
        rw [ih (idx0 + 1) (acc.push op) (s.insert op) hRestNd (fun x hx => by
          have hNe : op ≠ x := fun hEq => hNotIn (hEq ▸ hx)
          simp [Std.HashSet.contains_insert, hNe, hAbs x (List.mem_cons_of_mem _ hx)])]
        apply Array.ext'; simp
  unfold collectRuntimeOps collectRuntimeOpsFrom
  simp only [Array.foldl_empty]
  rw [Array.foldl_push, hSkelFold]
  simp only [probe, Array.toList_map]
  rw [hProbeFold ops.toList 0 #[] _ hOpsNd (fun _ _ => by simp)]
  simp

private theorem list_toArray_nil {α : Type} : ([] : List α).toArray = #[] := rfl

private theorem array_mapIdxM_empty {α β : Type} {m : Type → Type} [Monad m]
    (f : Nat → α → m β) : (#[] : Array α).mapIdxM f = pure #[] := by
  simp [Array.mapIdxM, Array.mapFinIdxM, Array.mapFinIdxM.map]

private theorem array_foldl_empty_0 {α β : Type} (f : β → α → β) (init : β) :
    (#[] : Array α).foldl f init 0 0 = init := rfl

private theorem array_filter_const_false {α : Type} (xs : Array α) :
    xs.filter (fun _ => false) = #[] := by
  rw [Array.filter_eq_empty_iff]; intro _ _; simp

private theorem array_filter_const_true {α : Type} (xs : Array α) :
    xs.filter (fun _ => true) = xs := by
  apply Array.ext'; rw [Array.toList_filter]
  exact List.filter_eq_self.mpr (fun _ _ => rfl)

private theorem array_filter_eq_empty_of_false {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = false) : xs.filter p = #[] := by
  rw [Array.filter_eq_empty_iff]; intro x hx; rw [h x hx]; decide

private theorem array_filter_eq_self_of_true {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  apply Array.ext'; rw [Array.toList_filter]
  exact List.filter_eq_self.mpr (fun x hx => h x (Array.mem_toList_iff.mp hx))

private theorem array_extract_append_right {α : Type} (a b : Array α) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_extract, Array.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega

private theorem forIn_range_except_ok {ε : Type} (n : Nat)
    (step : Nat → PUnit → Except ε (ForInStep PUnit))
    (h : ∀ i, i < n → step i PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn [:n] PUnit.unit step = .ok PUnit.unit := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have go : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) →
      forIn xs PUnit.unit step = .ok PUnit.unit := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a rest ih =>
        intro hxs
        simp only [List.forIn_cons, h a (hxs a List.mem_cons_self), Bind.bind, Except.bind]
        exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
  apply go
  intro i hi
  simp [List.mem_range'] at hi
  omega

private theorem forIn_array_except_const {α β ε : Type}
    (step : α → β → Except ε (ForInStep β)) (xs : Array α) (init : β)
    (h : ∀ a ∈ xs, step a init = .ok (.yield init)) :
    forIn xs init step = .ok init := by
  rw [← Array.forIn_toList]
  exact forIn_list_except_const step xs.toList init (fun a ha => h a (Array.mem_toList_iff.mp ha))

/-- **Plan 1 Steps 1–5 (`getObjTagNatAvailable`..`closureMatches`) on Unhandled Ops:**
Installs `ResidentAllocator.functions 0`, `ResidentAllocator.helperNames`, and
`#[rprHeapStartGlobal]` while leaving all other fields unchanged. -/
private theorem plan1_head5_unhandled_ops (m0 : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hImp : m0.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps : m0.runtimeOperations = ops)
    (hInit : m0.initializers = #[])
    (hGlob : m0.globals = #[])
    (hMem : m0.memory = some ResidentRuntime.residentMemory)
    (hNoHeadOps : ∀ op ∈ ops,
      ResidentRuntime.supportsReadProjection op = false ∧
      ResidentRuntime.supportsClosureProjection op = false ∧
      ResidentRuntime.isClosureMatch op = false ∧
      rrIsClosureAppOp op = false)
    (hFnDisj : ∀ f ∈ m0.functions, f.name ∉ residentInstalledHelperNames.toList)
    (hExpDisj : ∀ e ∈ m0.exports, e ∉ residentInstalledHelperNames.toList) :
    rlApplySteps false
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections, .closureMatches]
      m0 = .ok {
        m0 with
        functions := m0.functions ++ ResidentAllocator.functions 0
        exports := m0.exports ++ ResidentAllocator.helperNames
        memory := some ResidentRuntime.residentMemory
        globals := #[rprHeapStartGlobal] } := by
  have hImpNoDecl : ∀ imp ∈ m0.imports, imp.declaration? = none := by
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (hImp ▸ himp)
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hStep1 : rlApplyStep false .getObjTagNatAvailable m0 = .ok m0 := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRuntime.internalizeGetObjTagNat
    have hF : m0.imports.filter (·.declaration? == some ResidentRuntime.getObjTagNatDeclaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp; simp [hImpNoDecl imp himp]
    simp [rrValidateInput, hF, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  have hStep2 : rlApplyStep false .readProjections m0 = .ok m0 := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRuntime.internalizeReadProjections
    have hF : m0.runtimeOperations.filter ResidentRuntime.supportsReadProjection = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      simp [(hNoHeadOps op (hOps ▸ hop)).1]
    simp only [rrValidateInput, rrValidateOutput, rrInternalizeOpsUnchecked, Bool.false_eq_true,
      ↓reduceIte, hF, Array.mapM_empty, Array.isEmpty_empty, Bind.bind, Except.bind, pure,
      Except.pure, Except.mapError]
  let mAlloc : Fir.Wasm.Module := {
    m0 with
    functions := m0.functions ++ ResidentAllocator.functions 0
    exports := m0.exports ++ ResidentAllocator.helperNames
    memory := some ResidentRuntime.residentMemory
    globals := #[rprHeapStartGlobal] }
  have hNotRes : ∀ nm ∈ residentInstalledHelperNames.toList,
      (m0.imports.any (·.declaration? == some nm) ||
       m0.functions.any (·.name == nm) ||
       m0.exports.contains nm) = false := by
    intro nm hnm
    have hI : m0.imports.any (·.declaration? == some nm) = false := by
      cases hA : m0.imports.any (·.declaration? == some nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hF : m0.functions.any (·.name == nm) = false := by
      cases hA : m0.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          exact absurd (beq_iff_eq.mp hEq ▸ hnm) (hFnDisj _ (Array.getElem_mem hi))
    have hE : m0.exports.contains nm = false := by
      cases hC : m0.exports.contains nm with
      | false => rfl
      | true =>
          have hCL : m0.exports.toList.contains nm = true := by rwa [Array.contains_toList]
          exact absurd hnm (hExpDisj nm (Array.mem_toList_iff.mp (List.contains_iff_mem.mp hCL)))
    rw [hI, hF, hE]; rfl
  have hStep3 : rlApplyStep false .allocator m0 = .ok mAlloc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentAllocator.install
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure,
      Except.mapError, hMem, beq_self_eq_true]
    rw [forIn_array_except_ok (h := fun nm hnm => by
      have hIn : nm ∈ residentInstalledHelperNames.toList := by
        simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Array.mem_toList_iff.mpr hnm)))
      rw [hNotRes nm hIn]; rfl)]
    simp [Module.cacheGlobalCount, hInit, hGlob, mAlloc, rprHeapStartGlobal]
    rfl
  have hStep4 : rlApplyStep false .closureProjections mAlloc = .ok mAlloc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRuntime.internalizeClosureProjections
    have hNoCA : mAlloc.runtimeOperations.any rrIsClosureAppOp = false := by
      cases hA : mAlloc.runtimeOperations.any rrIsClosureAppOp with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : mAlloc.runtimeOperations[i] ∈ ops := by rw [← hOps]; exact Array.getElem_mem hi
          rw [(hNoHeadOps _ hMem).2.2.2] at hEq; cases hEq
    have hF : mAlloc.runtimeOperations.filter ResidentRuntime.supportsClosureProjection = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      simp [(hNoHeadOps op (hOps ▸ hop)).2.1]
    simp only [rrValidateInput, rrValidateOutput, rrInternalizeOpsUnchecked, Bool.false_eq_true,
      ↓reduceIte, hNoCA, hF, Array.mapM_empty, Array.isEmpty_empty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  have hStep5 : rlApplyStep false .closureMatches mAlloc = .ok mAlloc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRuntime.internalizeClosureMatches
    have hNoCA : mAlloc.runtimeOperations.any rrIsClosureAppOp = false := by
      cases hA : mAlloc.runtimeOperations.any rrIsClosureAppOp with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : mAlloc.runtimeOperations[i] ∈ ops := by rw [← hOps]; exact Array.getElem_mem hi
          rw [(hNoHeadOps _ hMem).2.2.2] at hEq; cases hEq
    have hF : mAlloc.runtimeOperations.filter ResidentRuntime.isClosureMatch = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      simp [(hNoHeadOps op (hOps ▸ hop)).2.2.1]
    simp only [rrValidateInput, Bool.false_eq_true,
      ↓reduceIte, hF, Array.isEmpty_empty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  simp only [rlApplySteps, Bind.bind, Except.bind, pure, Except.pure]
  rw [hStep1]; dsimp only
  rw [hStep2]; dsimp only
  rw [hStep3]; dsimp only
  rw [hStep4]; dsimp only
  rw [hStep5]

/-- **Plan 1 Steps 7–12 (`immediateNaturals`..`tagSetters`) on Unhandled Ops:**
Starting from a post-allocator (and optionally post-constructor) module `mA` whose remaining
runtime operations `ops` are all `UnhandledOp`, installs `#[rrcIncOnceFn, releaseHeaderFunction, decOnce0]`. -/
private theorem plan1_tail6_unhandled_ops (mA : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hImp : mA.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps : mA.runtimeOperations = ops)
    (hOpsCollect : collectRuntimeOps mA.functions = ops)
    (hMem : mA.memory = some ResidentRuntime.residentMemory)
    (hCDs : mA.closureDescriptors = #[])
    (hUnhandled : ∀ op ∈ ops, UnhandledOp op)
    (hHasAlloc : mA.functions.any (·.name == ResidentAllocator.allocateName) = true)
    (hHasRec : mA.functions.any (·.name == ResidentAllocator.recycleName) = true)
    (hNoCD : ∀ f ∈ mA.functions, ∀ i ∈ f.body, NoCheckedDecInstr i)
    (hNotRC : ∀ nm ∈ #[ResidentReferenceCount.incrementOnceName,
        ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList,
      (mA.imports.any (·.declaration? == some nm) ||
       mA.functions.any (·.name == nm) ||
       mA.exports.contains nm) = false) :
    rlApplySteps false
      [.immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]
      mA = .ok {
        mA with
        functions := mA.functions ++ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0] } := by
  have hExtFiltEmpty : mA.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImp, Array.filter_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; simp [Fir.Wasm.runtimeImport, Import.operation?]
  have hRCNoRt : ∀ f ∈ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0],
      ∀ i ∈ f.body, NoRuntimeOpInstr i := by
    intro f hf
    have hInP1 : f ∈ plan1Helpers.toList := by
      simp only [plan1Helpers, Array.toList_append, List.mem_append]
      exact Or.inr (Array.mem_toList_iff.mpr hf)
    exact noRuntimeOpInstr_of_noRtListBool f.body (List.all_eq_true.mp plan1Helpers_facts.2.1 f hInP1)
  have hStep7 : rlApplyStep false .immediateNaturals mA = .ok mA := by
    unfold rlApplyStep rlTransform; dsimp only
    unfold ResidentLiteral.internalizeImmediateNaturals rlitInternalizeMatching
    have hF : mA.runtimeOperations.filter ResidentLiteral.isNaturalLiteral = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.1]
    have hMapId : mA.functions.map (rlitRewriteFn (Std.HashMap.emptyWithCapacity 0)) = mA.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rlitRewriteFn
      have hB : f.body.map (rlitRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body :=
        list_map_eq_self_of_forall _ _ (fun x _ => rlitRewriteInstr_empty 0 x)
      cases f; simp [hB]
    have hUpd : Fir.Wasm.updateRuntimeOps mA.runtimeOperations #[] #[] = mA.runtimeOperations := by
      simp [Fir.Wasm.updateRuntimeOps, collectRuntimeOpsFrom]
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hMem, beq_self_eq_true,
      hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, Array.foldlM_empty, Array.size_empty,
      array_foldl_empty_0, Array.map_empty, hMapId, hUpd, Array.append_empty,
      hExtFiltEmpty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hOps, ← hImp, ← hOps, ← hMem]
  have hStep8 : rlApplyStep false .partialApplications mA = .ok mA := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentClosureAllocation.internalizePartialApplications
    have hF : mA.runtimeOperations.filter ResidentClosureAllocation.isPartialApplication = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.1]
    have hKeys : rcaCollectHelperKeys #[] = #[] := rfl
    have hMapId : (mA.functions.map fun f =>
        { f with body := rcaRewriteInstrs (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp rcaRewriteBinding) f.body }) =
        mA.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      have hB : rcaRewriteInstrs (Std.HashMap.emptyWithCapacity 0 : Std.HashMap RuntimeOp rcaRewriteBinding) f.body = f.body := by
        unfold rcaRewriteInstrs
        induction f.body with
        | nil => rfl
        | cons x rest ih => rw [List.flatMap_cons, rcaRewriteInstr_empty 0 x, ih]; rfl
      cases f; simp [hB]
    have hUpd : Fir.Wasm.updateRuntimeOps mA.runtimeOperations #[] #[] = mA.runtimeOperations := by
      simp [Fir.Wasm.updateRuntimeOps, collectRuntimeOpsFrom]
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc, hMem, beq_self_eq_true,
      hF, hKeys, array_mapIdxM_empty, Array.foldlM_empty,
      Array.size_empty, array_foldl_empty_0, Array.map_empty, hMapId, hUpd, Array.append_empty,
      hExtFiltEmpty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [hOps, ← hImp, ← hOps, ← hMem]
  have hStep9 : rlApplyStep false .setters mA = .ok mA := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentMutation.internalizeSetters
    have hF : mA.runtimeOperations.filter ResidentMutation.isSetter = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.2.1]
    have hBind : rmutInternalizeBindings #[] mA = .ok mA := by
      unfold rmutInternalizeBindings
      have hMapId : (mA.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr (Std.HashMap.emptyWithCapacity 0)) }) =
          mA.functions := by
        apply Array.ext'; rw [Array.toList_map]
        apply list_map_eq_self_of_forall; intro f _
        have hB : f.body.map (rmutRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body :=
          list_map_eq_self_of_forall _ _ (fun x _ => rmutRewriteInstr_empty 0 x)
        cases f; simp [hB]
      simp only [Array.size_empty, array_foldl_empty_0,         array_forIn_empty, hMapId, hOpsCollect, Array.append_empty,
        hExtFiltEmpty, Bind.bind, Except.bind, pure, Except.pure]
      rw [← hImp, ← hOps]
    simp only [Bool.false_eq_true, ↓reduceIte, hMem, beq_self_eq_true,
      hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, hBind, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  let mInc : Fir.Wasm.Module := { mA with functions := mA.functions.push rrcIncOnceFn }
  have hOpsInc : collectRuntimeOps (mA.functions.push rrcIncOnceFn) = ops := by
    rw [Array.push_eq_append, collectRuntimeOps_append_no_ops mA.functions #[rrcIncOnceFn]
      (fun f hf => hRCNoRt f (by simp at hf; subst hf; simp))]
    exact hOpsCollect
  have hStep10 : rlApplyStep false .increments mA = .ok mInc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentReferenceCount.internalizeIncrements
    have hNR := hNotRC ResidentReferenceCount.incrementOnceName (by simp)
    have hF : mA.runtimeOperations.filter ResidentReferenceCount.isIncrement = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.1]
    have hMapId : (mA.functions.push rrcIncOnceFn).map
        (fun f => { f with body := f.body.map (rrcRewriteInstr (Std.HashMap.emptyWithCapacity 0)) }) =
        mA.functions.push rrcIncOnceFn := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      have hB : f.body.map (rrcRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body :=
        list_map_eq_self_of_forall _ _ (fun x _ => rrcRewriteInstr_empty 0 x)
      cases f; simp [hB]
    simp only [Bool.false_eq_true, ↓reduceIte, hNR, hMem, beq_self_eq_true,
      hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, Array.size_empty, array_foldl_empty_0,
      hMapId, array_forIn_empty, hOpsInc, Array.append_empty,
      hExtFiltEmpty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [← hImp, ← hOps, ← hMem]
  let mRel : Fir.Wasm.Module := {
    mA with
    functions := mA.functions ++ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0] }
  have hOpsRel : collectRuntimeOps mRel.functions = ops := by
    rw [show mRel.functions = mA.functions ++ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0] from rfl]
    rw [collectRuntimeOps_append_no_ops mA.functions _ hRCNoRt]
    exact hOpsCollect
  have hStep11 : rlApplyStep false .releases mInc = .ok mRel := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentRelease.internalizeReleases
    have hSpecInc : ResidentRelease.specializeCheckedDecrements mInc = mInc := by
      unfold ResidentRelease.specializeCheckedDecrements
      have hFns : mInc.functions.map ResidentRelease.specializeCheckedDecrementFunction = mInc.functions := by
        apply Array.ext'; rw [Array.toList_map]
        apply list_map_eq_self_of_forall; intro f hf
        unfold ResidentRelease.specializeCheckedDecrementFunction
        have hBody : rrSpecDecInstrs (f.params.toList ++ f.locals.toList) f.body = f.body := by
          apply specializeCheckedDecrementInstructions_no_dec
          have hf' := Array.mem_push.mp (Array.mem_toList_iff.mp hf)
          rcases hf' with hOld | rfl
          · exact hNoCD f hOld
          · exact plan1Helpers_facts.2.2.2.1 rrcIncOnceFn (by simp [plan1Helpers])
        rw [hBody]
      simp only [hFns, show collectRuntimeOps mInc.functions = ops from hOpsInc,
        show mInc.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty, Array.append_empty]
      rw [← hImp, ← hOps]
    have hF : mInc.runtimeOperations.filter ResidentRelease.isRelease = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.2.1]
    have hNotResRel : ∀ nm ∈ [ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName],
        rrelReserved mInc nm = false := by
      intro nm hnm
      unfold rrelReserved
      have hIn3 : nm ∈ #[ResidentReferenceCount.incrementOnceName,
          ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> simp
      have h0 := hNotRC nm hIn3
      have hNeInc : (rrcIncOnceFn.name == nm) = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
        rcases hnm with rfl | rfl <;> decide +kernel
      simp only [mInc, Array.any_push, hNeInc, Bool.or_false]
      exact h0
    have hFindNone : [ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].find?
        (rrelReserved mInc) = none := by
      rw [List.find?_eq_none]; intro nm hnm; simp [hNotResRel nm hnm]
    have hRecTrue : mInc.functions.any (·.name == ResidentAllocator.recycleName) = true := by
      simp [mInc, hHasRec]
    have hMapId : mInc.functions.map (rrelRewriteFn []) = mInc.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rrelRewriteFn
      have hB : f.body.map (rrelRewriteInstr []) = f.body :=
        list_map_eq_self_of_forall _ _ (fun x _ => rrelRewriteInstr_empty x)
      cases f; simp [hB]
    have hFnsEq : mInc.functions ++ #[ResidentRelease.releaseHeaderFunction, decOnce0] =
        mRel.functions := by
      simp only [mInc, mRel, Array.push_eq_append, Array.append_assoc]; rfl
    rw [hSpecInc]
    simp only [Bool.false_eq_true, ↓reduceIte,
      show mInc.memory = some ResidentRuntime.residentMemory from hMem,
      beq_self_eq_true, hF, Array.contains_empty, Bool.and_false, array_filter_const_false,
      Array.foldl_empty, Array.toList_empty, List.zipIdx_nil, List.map_nil,
      hFindNone, hRecTrue,
      show mInc.closureDescriptors = #[] from hCDs,
      decrementOnceFunction_empty_ok, List.mapM_nil, Array.append_empty,
      hMapId, hFnsEq, hOpsRel, List.foldl_nil,
      show mInc.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [← hImp, ← hOps, ← hCDs, ← hMem]
  have hStep12 : rlApplyStep false .tagSetters mRel = .ok mRel := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentMutation.internalizeTagSetters
    have hF : mRel.runtimeOperations.filter ResidentMutation.isTagSetter = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.2.2.1]
    have hBind : rmutInternalizeBindings #[] mRel = .ok mRel := by
      unfold rmutInternalizeBindings
      have hMapId : (mRel.functions.map fun f => { f with body := f.body.map (rmutRewriteInstr (Std.HashMap.emptyWithCapacity 0)) }) =
          mRel.functions := by
        apply Array.ext'; rw [Array.toList_map]
        apply list_map_eq_self_of_forall; intro f _
        have hB : f.body.map (rmutRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body :=
          list_map_eq_self_of_forall _ _ (fun x _ => rmutRewriteInstr_empty 0 x)
        cases f; simp [hB]
      simp only [Array.size_empty, array_foldl_empty_0,         array_forIn_empty, hMapId, hOpsRel, Array.append_empty,
        show mRel.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
        Bind.bind, Except.bind, pure, Except.pure]
      rw [← hImp, ← hOps]
    simp only [Bool.false_eq_true, ↓reduceIte,
      show mRel.memory = some ResidentRuntime.residentMemory from hMem,
      beq_self_eq_true, hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, hBind, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
  simp only [rlApplySteps, Bind.bind, Except.bind, pure, Except.pure]
  rw [hStep7]; dsimp only
  rw [hStep8]; dsimp only
  rw [hStep9]; dsimp only
  rw [hStep10]; dsimp only
  rw [hStep11]; dsimp only
  rw [hStep12]

/-- **Plan 1 Full 12-Step Fold (`getObjTagNatAvailable`..`tagSetters`) on Unhandled Ops:**
Composes `plan1_head5_unhandled_ops`, `.constructors` (no-op), and `plan1_tail6_unhandled_ops`.
Reused both by `plan1_persistent_unhandled_ops` and by `reservedLocalCounterexample_gap` (after `.getTag`). -/
private theorem plan1_fold12_unhandled_ops (m0 : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hImp : m0.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps : m0.runtimeOperations = ops)
    (hOpsCollect : collectRuntimeOps m0.functions = ops)
    (hInit : m0.initializers = #[])
    (hGlob : m0.globals = #[])
    (hMem : m0.memory = some ResidentRuntime.residentMemory)
    (hCDs : m0.closureDescriptors = #[])
    (hUnhandled : ∀ op ∈ ops, UnhandledOp op)
    (hNoCD : ∀ f ∈ m0.functions, ∀ i ∈ f.body, NoCheckedDecInstr i)
    (hFnDisj : ∀ f ∈ m0.functions, f.name ∉ residentInstalledHelperNames.toList)
    (hExpDisj : ∀ e ∈ m0.exports, e ∉ residentInstalledHelperNames.toList) :
    rlApplySteps false
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters]
      m0 = .ok {
        m0 with
        functions := m0.functions ++ plan1Helpers
        exports := m0.exports ++ ResidentAllocator.helperNames
        memory := some ResidentRuntime.residentMemory
        globals := #[rprHeapStartGlobal] } := by
  let mAlloc : Fir.Wasm.Module := {
    m0 with
    functions := m0.functions ++ ResidentAllocator.functions 0
    exports := m0.exports ++ ResidentAllocator.helperNames
    memory := some ResidentRuntime.residentMemory
    globals := #[rprHeapStartGlobal] }
  have hHead5 := plan1_head5_unhandled_ops m0 ops hImp hOps hInit hGlob hMem
    (fun op hop =>
      have hU := hUnhandled op hop
      ⟨hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    hFnDisj hExpDisj
  have hExtFiltEmpty : m0.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImp, Array.filter_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; simp [Fir.Wasm.runtimeImport, Import.operation?]
  have hHasAlloc : mAlloc.functions.any (·.name == ResidentAllocator.allocateName) = true := by
    rw [Array.any_eq_true]
    have hMemA : ResidentAllocator.allocateFunction 0 ∈ mAlloc.functions := by
      simp only [mAlloc, Array.mem_append]; right; simp [ResidentAllocator.functions]
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMemA
    exact ⟨i, hi, by rw [hAt]; rfl⟩
  have hHasRec : mAlloc.functions.any (·.name == ResidentAllocator.recycleName) = true := by
    rw [Array.any_eq_true]
    have hMemR : ResidentAllocator.recycleFunction 0 ∈ mAlloc.functions := by
      simp only [mAlloc, Array.mem_append]; right; simp [ResidentAllocator.functions]
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMemR
    exact ⟨i, hi, by rw [hAt]; rfl⟩
  have hStep6 : rlApplyStep false .constructors mAlloc = .ok mAlloc := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentConstructor.internalizeConstructors
    have hF : mAlloc.runtimeOperations.filter ResidentConstructor.isConstructor = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps ▸ hop); simp [hU.2.2.2.2.2.1]
    have hMapId : mAlloc.functions.map (rctorRewriteFn (Std.HashMap.emptyWithCapacity 0)) = mAlloc.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rctorRewriteFn
      have hB : f.body.map (rctorRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body :=
        list_map_eq_self_of_forall _ _ (fun x _ => rctorRewriteInstr_empty 0 x)
      cases f; simp [hB]
    have hUpd : Fir.Wasm.updateRuntimeOps mAlloc.runtimeOperations #[] #[] = mAlloc.runtimeOperations := by
      simp [Fir.Wasm.updateRuntimeOps, collectRuntimeOpsFrom]
    simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc,
      show mAlloc.memory = some ResidentRuntime.residentMemory from rfl,
      beq_self_eq_true, hF, Array.toList_empty, List.zipIdx_nil,       Array.mapM_empty, Array.foldlM_empty, Array.size_empty,
      array_foldl_empty_0, Array.map_empty, hMapId, hUpd, Array.append_empty,
      show mAlloc.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [show mAlloc.runtimeOperations = ops from hOps, ← hImp, ← hOps]
  have hOpsAlloc : collectRuntimeOps mAlloc.functions = ops := by
    rw [show mAlloc.functions = m0.functions ++ ResidentAllocator.functions 0 from rfl]
    rw [collectRuntimeOps_append_no_ops m0.functions _ (fun f hf =>
      noRuntimeOpInstr_of_noRtListBool f.body
        (List.all_eq_true.mp plan1Helpers_facts.2.1 f
          (by simp only [plan1Helpers, Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hf))))]
    exact hOpsCollect
  have hNoCDAlloc : ∀ f ∈ mAlloc.functions, ∀ i ∈ f.body, NoCheckedDecInstr i := by
    intro f hf
    simp only [mAlloc, Array.mem_append] at hf
    rcases hf with h0 | hA
    · exact hNoCD f h0
    · exact plan1Helpers_facts.2.2.2.1 f
        (by simp only [plan1Helpers, Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hA))
  have hImpNoDecl : ∀ imp ∈ m0.imports, imp.declaration? = none := by
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (hImp ▸ himp)
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hNotRC : ∀ nm ∈ #[ResidentReferenceCount.incrementOnceName,
      ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList,
      (mAlloc.imports.any (·.declaration? == some nm) ||
       mAlloc.functions.any (·.name == nm) ||
       mAlloc.exports.contains nm) = false := by
    intro nm hnm
    have hIn : nm ∈ residentInstalledHelperNames.toList := by
      simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append]
      exact Or.inl (Or.inl (Or.inr hnm))
    have hI : m0.imports.any (·.declaration? == some nm) = false := by
      cases hA : m0.imports.any (·.declaration? == some nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hF0 : m0.functions.any (·.name == nm) = false := by
      cases hA : m0.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          exact absurd (beq_iff_eq.mp hEq ▸ hIn) (hFnDisj _ (Array.getElem_mem hi))
    have hE0 : m0.exports.contains nm = false := by
      cases hC : m0.exports.contains nm with
      | false => rfl
      | true =>
          have hCL : m0.exports.toList.contains nm = true := by rwa [Array.contains_toList]
          exact absurd hIn (hExpDisj nm (Array.mem_toList_iff.mp (List.contains_iff_mem.mp hCL)))
    have hNotInAllocFn : (ResidentAllocator.functions 0).any (·.name == nm) = false := by
      have hAll : (#[ResidentReferenceCount.incrementOnceName,
          ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList.all fun x =>
          !(ResidentAllocator.functions 0).toList.any (·.name == x)) = true := by decide +kernel
      have h := List.all_eq_true.mp hAll nm hnm
      rw [← Array.any_toList]; simpa using h
    have hNotInAllocExp : ResidentAllocator.helperNames.contains nm = false := by
      have hAll : (#[ResidentReferenceCount.incrementOnceName,
          ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList.all fun x =>
          !ResidentAllocator.helperNames.toList.contains x) = true := by decide +kernel
      have h := List.all_eq_true.mp hAll nm hnm
      rw [← Array.contains_toList]; simpa using h
    simp only [mAlloc, Array.any_append, Array.contains_append, hI, hF0, hE0,
      hNotInAllocFn, hNotInAllocExp, Bool.or_false]
  have hTail6 := plan1_tail6_unhandled_ops mAlloc ops hImp hOps hOpsAlloc rfl hCDs
    hUnhandled hHasAlloc hHasRec hNoCDAlloc hNotRC
  have hBind5 : ∀ (s1 s2 : List ResidentLinker.Step) (mod : Fir.Wasm.Module),
      rlApplySteps false (s1 ++ s2) mod =
        rlApplySteps false s1 mod >>= rlApplySteps false s2 := by
    intro s1
    induction s1 with
    | nil => intro s2 mod; rfl
    | cons s rest ih =>
        intro s2 mod
        simp only [List.cons_append, rlApplySteps, Bind.bind, Except.bind]
        cases rlApplyStep false s mod with
        | error _ => rfl
        | ok mod' => exact ih s2 mod'
  have hSplit : ([.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
      .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters] : List ResidentLinker.Step) =
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections, .closureMatches] ++
      (.constructors :: [.immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]) := rfl
  rw [hSplit, hBind5, hHead5]
  change (rlApplyStep false .constructors mAlloc >>=
    rlApplySteps false [.immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]) = _
  rw [hStep6]; simp only [Bind.bind, Except.bind]
  rw [hTail6]
  simp only [mAlloc, plan1Helpers, Array.append_assoc]

/-- **Plan 1 Persistent Plan on Unhandled Runtime Operations:**
For any external-free, initializer-free, global-free, closure-descriptor-free module `m`
with `m.memory = some ResidentRuntime.residentMemory` whose runtime operations `ops`
are all unhandled (`UnhandledOp`), whose function names avoid `_fir_resident_link_rewrite_probe`,
and whose functions/exports avoid `residentInstalledHelperNames`:
`rlApplyPersistentPlan` on the 12 Plan-1 steps succeeds and produces `m1` with
`m1.functions = m.functions ++ plan1Helpers` and `m1.globals = #[rprHeapStartGlobal]`. -/
private theorem plan1_persistent_unhandled_ops (m : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hImp : m.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps : m.runtimeOperations = ops)
    (hOpsCollect : collectRuntimeOps m.functions = ops)
    (hInit : m.initializers = #[])
    (hGlob : m.globals = #[])
    (hMem : m.memory = some ResidentRuntime.residentMemory)
    (hCDs : m.closureDescriptors = #[])
    (hUnhandled : ∀ op ∈ ops, UnhandledOp op)
    (hNoProbe : ∀ f ∈ m.functions, f.name ≠ rlRewriteProbeName)
    (hFnDisj : ∀ f ∈ m.functions, f.name ∉ residentInstalledHelperNames.toList)
    (hExpDisj : ∀ e ∈ m.exports, e ∉ residentInstalledHelperNames.toList) :
    let plan1Steps : Array ResidentLinker.Step :=
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters]
    rlApplyPersistentPlan plan1Steps m = .ok {
      m with
      functions := m.functions ++ plan1Helpers
      exports := m.exports ++ ResidentAllocator.helperNames
      globals := #[rprHeapStartGlobal]
      memory := some ResidentRuntime.residentMemory } := by
  intro plan1Steps
  let skeletons := m.functions.map fun f => { f with body := [] }
  let targets := ops.map CallTarget.runtime
  let probe : Function := {
    name := rlRewriteProbeName
    params := #[]
    results := #[]
    locals := #[]
    body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
  let m0 : Fir.Wasm.Module := { m with functions := skeletons.push probe }
  have hNoExt : m.imports.filterMap (·.declaration?) = #[] := by
    rw [hImp, Array.filterMap_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hExtFiltEmpty : m.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImp, Array.filter_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; simp [Fir.Wasm.runtimeImport, Import.operation?]
  have hOpsM0 : collectRuntimeOps m0.functions = ops := by
    have hSkelNo : ∀ f ∈ skeletons, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
      intro f hf i hi
      obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf; cases hi
    exact collectRuntimeOps_probe_eq skeletons ops hSkelNo (hOpsCollect ▸ collectRuntimeOps_nodup m.functions)
  have hNoCDM0 : ∀ f ∈ m0.functions, ∀ i ∈ f.body, NoCheckedDecInstr i := by
    intro f hf
    simp only [m0, Array.mem_push] at hf
    rcases hf with hSk | rfl
    · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hSk; intro _ hi; cases hi
    · intro i hi
      obtain ⟨⟨t, idx⟩, hMem, rfl⟩ := List.mem_map.mp hi
      have ht : t ∈ targets.toList := mem_fst_of_mem_zipIdx hMem
      obtain ⟨op, hop, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ ht)
      have hNotRel := (hUnhandled op (Array.mem_toList_iff.mp hop)).2.2.2.2.2.2.2.2.2.2.1
      unfold NoCheckedDecInstr
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      cases op <;> simp [NoCheckedDecInstr, ResidentRelease.isRelease] at hNotRel ⊢
  have hFnDisjM0 : ∀ f ∈ m0.functions, f.name ∉ residentInstalledHelperNames.toList := by
    intro f hf
    simp only [m0, Array.mem_push] at hf
    rcases hf with hSk | rfl
    · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hSk; exact hFnDisj g hg
    · exact residentInstalledHelperNames_facts.2.2.2.2.2.1
  let mRel : Fir.Wasm.Module := {
    m0 with
    functions := m0.functions ++ plan1Helpers
    exports := m0.exports ++ ResidentAllocator.helperNames
    memory := some ResidentRuntime.residentMemory
    globals := #[rprHeapStartGlobal] }
  have hAllSteps : rlApplySteps false plan1Steps.toList m0 = .ok mRel :=
    plan1_fold12_unhandled_ops m0 ops hImp hOps hOpsM0 hInit hGlob hMem hCDs
      hUnhandled hNoCDM0 hFnDisjM0 hExpDisj
  -- Now unfold `rlApplyPersistentPlan` and discharge the prefix/probe checks
  unfold rlApplyPersistentPlan
  have hNE : plan1Steps.isEmpty = false := rfl
  have hNotProbeAny : m.functions.any (·.name == rlRewriteProbeName) = false := by
    cases hA : m.functions.any (·.name == rlRewriteProbeName) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        exact absurd (beq_iff_eq.mp hEq) (hNoProbe _ (Array.getElem_mem hi))
  simp only [hNE, hNotProbeAny, Bool.false_eq_true, ↓reduceIte, hNoExt, Array.filter_empty,
    Array.map_empty, Array.append_empty]
  have hTargetsEq : m.runtimeOperations.map CallTarget.runtime = targets := by rw [hOps]
  rw [hTargetsEq]
  change (rlApplySteps false plan1Steps.toList m0 >>= fun planned => _) = _
  rw [hAllSteps]
  simp only [Bind.bind, Except.bind]
  have hPrefixLe : (m.functions.map fun f => { f with body := [] }).size + 1 ≤ mRel.functions.size := by
    simp [mRel, m0, skeletons]
  simp only [hPrefixLe, ↓reduceIte]
  -- Prefix skeleton preservation loop
  have hAt : ∀ index, index < skeletons.size →
      mRel.functions[index]! = skeletons[index]! ∧ skeletons[index]!.body = [] := by
    intro index hLt
    have hLt1 : index < (skeletons.push probe).size := by simp; omega
    have hLt2 : index < mRel.functions.size := by simp [mRel, m0]; omega
    constructor
    · simp only [getElem!_pos, hLt, hLt2, mRel, m0]
      rw [Array.getElem_append_left hLt1, Array.getElem_push_lt hLt]
    · simp only [getElem!_pos, hLt, skeletons, Array.getElem_map]
  rw [forIn_range_except_ok (h := fun index hLt => by
    have ⟨hEqFn, hBEmpty⟩ := hAt index hLt
    simp only [hEqFn, hBEmpty, skeletons, beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte]; rfl)]
  dsimp only
  -- Rewritten probe equals original `probe`
  have hProbeAt : mRel.functions[skeletons.size]! = probe := by
    have hLt1 : skeletons.size < (skeletons.push probe).size := by simp
    have hLt2 : skeletons.size < mRel.functions.size := by simp [mRel, m0]; omega
    simp only [getElem!_pos, hLt2, mRel, m0]
    rw [Array.getElem_append_left hLt1, Array.getElem_push_eq]
  have hProbeLen : probe.body.length = targets.size := by simp [probe]
  rw [hProbeAt]
  simp only [probe, beq_self_eq_true, hProbeLen, Bool.and_self, ↓reduceIte]
  -- Probe boundary loop leaves `callRewrites = {}`
  have hAllUnch : ∀ entry ∈ (targets.zip probe.body.toArray).zipIdx,
      entry.1.2 = .block (rlRewriteProbeLabel entry.2) [.call entry.1.1] := by
    intro entry hentry
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hentry
    have hLt : i < targets.size := by
      simp only [Array.size_zipIdx, Array.size_zip, List.size_toArray, hProbeLen, Nat.min_self] at hi
      exact hi
    rw [← hAt]
    simp [probe]
  rw [forIn_array_except_const (h := fun entry hentry => by
    have hE := hAllUnch entry hentry
    simp only [hE, beq_self_eq_true, ↓reduceIte]; rfl)]
  dsimp only
  -- `availableCallSiteRewrites plan1Steps m = #[]` (plan1Steps has no `.getTag`, and `m` has no externals!)
  have hCSR : rlAvailableCallSiteRewrites plan1Steps m = #[] := by
    unfold rlAvailableCallSiteRewrites
    rw [hNoExt, Array.filter_eq_empty_iff]
    intro r hr
    obtain ⟨s, hs, hrIn⟩ := Array.mem_flatMap.mp hr
    have hS : rlCallSiteRewritesForStep s = #[] := by
      have hs' := Array.mem_toList_iff.mpr hs
      simp only [plan1Steps, List.mem_cons, List.not_mem_nil, or_false] at hs'
      rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hS] at hrIn; simp at hrIn
  rw [hCSR]
  have hValRew : ResidentCallSite.validateRewrites #[] m = .ok () := rfl
  rw [hValRew]
  simp only [Except.mapError]
  -- `rewriteFunctionBatch` with empty plan is identity
  have hBatch : m.functions.mapM (rlRewriteFunctionBatch (rlRewritePlanMk {} #[])) =
      .ok m.functions := by
    rw [array_mapM_except_eq_ok m.functions _ id (fun f _ => by
      unfold rlRewriteFunctionBatch
      dsimp only
      rw [refineFunctionLocals_empty, rcsReserveLocals_ok_of_no_calls #[] f (fun _ h => by simp at h)]
      simp [Except.mapError, Bind.bind, Except.bind, pure, Except.pure])]
    simp
  rw [hBatch]
  dsimp only
  have hNewFns : mRel.functions.extract (skeletons.size + 1) mRel.functions.size = plan1Helpers := by
    have hSz : skeletons.size + 1 = (skeletons.push probe).size := by simp
    rw [hSz]; exact array_extract_append_right (skeletons.push probe) plan1Helpers
  rw [hNewFns]
  have hOpsFinal : collectRuntimeOps (m.functions ++ plan1Helpers) = ops := by
    rw [collectRuntimeOps_append_no_ops m.functions plan1Helpers (fun f hf =>
      noRuntimeOpInstr_of_noRtListBool f.body
        (List.all_eq_true.mp plan1Helpers_facts.2.1 f (Array.mem_toList_iff.mpr hf)))]
    exact hOpsCollect
  simp only [hOpsFinal, mRel, m0, hExtFiltEmpty, Array.append_empty,
    pure, Except.pure]
  rw [← hImp, ← hOps]

/-- **`.cacheSets` + Plan 2 + `helperTailCalls` on Unhandled Runtime Operations:**
Starting from the post-Plan-1 module `m1` (with `m1.functions = userFns ++ p1Fns` where
`p1Fns = ResidentAllocator.functions 0 ++ p1Mid ++ #[rrcIncOnceFn, releaseHeaderFunction, decOnce0]`,
`m1.globals = #[rprHeapStartGlobal]`, `m1.memory = some ResidentRuntime.residentMemory`,
`m1.imports = ops.mapIdx runtimeImport`, `m1.runtimeOperations = ops` with all `UnhandledOp`),
runs `.cacheSets`, the 17 Plan-2 steps (`.scalarBoxesAvailable`..`.fallbacksAvailable`), and
`helperTailCalls userFns.size`. -/
private theorem plan2_and_tail_unhandled_ops
    (userFns p1Mid : Array Function) (m1 : Fir.Wasm.Module) (ops : Array RuntimeOp)
    (hFns1 : m1.functions = userFns ++
      (ResidentAllocator.functions 0 ++ p1Mid ++
        #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0]))
    (hImp1 : m1.imports = ops.mapIdx Fir.Wasm.runtimeImport)
    (hOps1 : m1.runtimeOperations = ops)
    (hOpsCollect1 : collectRuntimeOps userFns = ops)
    (hInit1 : m1.initializers = #[])
    (hGlob1 : m1.globals = #[rprHeapStartGlobal])
    (hMem1 : m1.memory = some ResidentRuntime.residentMemory)
    (hUnhandled : ∀ op ∈ ops, UnhandledOp op)
    (hNoProbe : ∀ f ∈ userFns, f.name ≠ rlRewriteProbeName)
    (hFnDisj : ∀ f ∈ userFns, f.name ∉ residentInstalledHelperNames.toList)
    (hExpDisj : ∀ e ∈ m1.exports, e ∉ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList)
    (hP1Mid : (p1Mid.map (·.name)).toList.Nodup ∧
      ∀ f ∈ p1Mid, f.name ≠ rlRewriteProbeName ∧
        f.name ∉ residentInstalledHelperNames.toList ∧
        noRtListBool f.body = true ∧
        callsInList residentInstalledHelperNames.toList f.body = true) :
    let tailSteps : List ResidentLinker.Step :=
      [.cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable]
    ∃ m2 extraHelpers,
      rlApplyStepsPlanned userFns.size tailSteps #[] m1 = .ok m2 ∧
      m2.functions = userFns ++ extraHelpers ∧
      ((extraHelpers.map (·.name)).toList.Nodup ∧
       ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔
         nm ∈ residentInstalledHelperNames.toList ∨ nm ∈ (p1Mid.map (·.name)).toList) ∧
      (ResidentAllocator.frontierFunction 0 ∈ extraHelpers ∧
       ResidentAllocator.setFrontierFunction 0 ∈ extraHelpers ∧
       ResidentAllocator.rewindFunction 0 ∈ extraHelpers ∧
       ResidentAllocator.allocateFunction 0 ∈ extraHelpers) ∧
      (∀ f ∈ p1Mid, (TailCall.rewriteFunction f).1 ∈ extraHelpers) ∧
      (∀ f ∈ extraHelpers, noRtListBool f.body = true ∧
        callsInList residentInstalledHelperNames.toList f.body = true) ∧
      m2.imports = ops.mapIdx Fir.Wasm.runtimeImport ∧
      m2.runtimeOperations = ops ∧
      m2.initializers = #[] ∧
      m2.globals = #[rprHeapStartGlobal] ∧
      m2.memory = some ResidentRuntime.residentMemory ∧
      m2.dataSegments = m1.dataSegments ∧
      m2.closureDescriptors = m1.closureDescriptors ∧
      m2.closureDispatch = m1.closureDispatch ∧
      (∀ e ∈ m1.exports, e ∈ m2.exports) := by
  intro tailSteps
  let p1Fns : Array Function :=
    ResidentAllocator.functions 0 ++ p1Mid ++
      #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0]
  have hP1FnsMem : ∀ f ∈ p1Fns, f ∈ plan1Helpers ∨ f ∈ p1Mid := by
    intro f hf
    simp only [p1Fns, Array.mem_append] at hf
    rcases hf with (hA | hM) | hRC
    · left; simp only [plan1Helpers, Array.mem_append]; exact Or.inl hA
    · right; exact hM
    · left; simp only [plan1Helpers, Array.mem_append]; exact Or.inr hRC
  have hP1HelpersSub : ∀ f ∈ plan1Helpers, f ∈ p1Fns := by
    intro f hf
    simp only [plan1Helpers, Array.mem_append] at hf
    simp only [p1Fns, Array.mem_append]
    rcases hf with hA | hRC
    · exact Or.inl (Or.inl hA)
    · exact Or.inr hRC
  -- Step A: `.cacheSets` is a no-op on `m1`
  have hCacheStep : rlApplyStep false .cacheSets m1 = .ok m1 := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentCache.internalizeCacheSets
    have hF : m1.runtimeOperations.filter ResidentCache.isCacheSet = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps1 ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.2.2.2.1]
    simp [Bool.false_eq_true, ↓reduceIte, hMem1, hF, pure, Except.pure,
      Except.mapError]
  -- Step B: Plan 2 (17 steps) inside `rlApplyPersistentPlan`
  let plan2Steps : Array ResidentLinker.Step :=
    #[.scalarBoxesAvailable, .numericAvailable, .bigNumeric,
      .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
      .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
      .natShiftAvailable, .platformAvailable, .usizeAvailable,
      .stringOperationsAvailable, .hashAvailable, .nameAvailable,
      .stringLiterals, .fallbacksAvailable]
  let skeletons2 := m1.functions.map fun f => { f with body := [] }
  let targets := ops.map CallTarget.runtime
  let probe2 : Function := {
    name := rlRewriteProbeName
    params := #[]
    results := #[]
    locals := #[]
    body := targets.toList.zipIdx.map fun (t, i) => .block (rlRewriteProbeLabel i) [.call t] }
  let m2_0 : Fir.Wasm.Module := { m1 with functions := skeletons2.push probe2 }
  have hNoExt : m1.imports.filterMap (·.declaration?) = #[] := by
    rw [hImp1, Array.filterMap_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hImpNoDecl : ∀ imp ∈ m1.imports, imp.declaration? = none := by
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp (hImp1 ▸ himp)
    rw [← hAt, Array.getElem_mapIdx]; rfl
  have hExtFiltEmpty : m1.imports.filter (·.operation?.isNone) = #[] := by
    rw [hImp1, Array.filter_eq_empty_iff]
    intro imp himp
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp himp
    rw [← hAt, Array.getElem_mapIdx]; simp [Fir.Wasm.runtimeImport, Import.operation?]
  have hSkel2Has : ∀ nm ∈ (ResidentAllocator.installedFunctionNames ++
      #[ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
        ResidentRelease.decrementOnceName]).toList,
      m2_0.functions.any (·.name == nm) = true := by
    intro nm hnm
    have hInP1 : nm ∈ (plan1Helpers.map (·.name)).toList := by
      rw [plan1Helpers_facts.1, List.mem_append]
      simp only [Array.toList_append, List.mem_append] at hnm
      rcases hnm with hA | hB
      · exact Or.inl ((allocFnNames_mem_iff nm).mpr hA)
      · exact Or.inr hB
    obtain ⟨f, hf, hEqNm⟩ := List.mem_map.mp (Array.toList_map ▸ hInP1)
    have hInM1 : f ∈ m1.functions := by
      rw [hFns1, Array.mem_append]; exact Or.inr (hP1HelpersSub f (Array.mem_toList_iff.mp hf))
    have hInSk : { f with body := [] } ∈ m2_0.functions := by
      simp only [m2_0, Array.mem_push]; exact Or.inl (Array.mem_map.mpr ⟨f, hInM1, rfl⟩)
    obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hInSk
    exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_iff_eq.mpr hEqNm⟩
  have hNotResNumBig : ∀ nm ∈ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList,
      (m2_0.imports.any (·.declaration? == some nm) ||
       m2_0.functions.any (·.name == nm) ||
       m2_0.exports.contains nm) = false := by
    intro nm hnm
    have hI : m2_0.imports.any (·.declaration? == some nm) = false := by
      cases hA : m2_0.imports.any (·.declaration? == some nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hInAll : nm ∈ residentInstalledHelperNames.toList := by
      simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append] at hnm ⊢
      rcases hnm with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    have hNotInP1 : nm ∉ (plan1Helpers.map (·.name)).toList := by
      rw [plan1Helpers_facts.1]
      have hAll : ((ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList.all fun x =>
          !(allocFnNamesLit ++
            [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
              ResidentRelease.decrementOnceName]).contains x) = true := by
        rw [Array.toList_append, rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]
        decide +kernel
      intro hInP1
      have h := List.all_eq_true.mp hAll nm hnm
      rw [List.contains_iff_mem.mpr hInP1] at h; cases h
    have hF : m2_0.functions.any (·.name == nm) = false := by
      cases hA : m2_0.functions.any (·.name == nm) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem := Array.getElem_mem hi
          have hNmEq := beq_iff_eq.mp hEq
          simp only [m2_0, Array.mem_push] at hMem
          rcases hMem with hSk | hProbe
          · obtain ⟨g, hg, hGEq⟩ := Array.mem_map.mp hSk
            have hNmG : g.name = nm := by rw [← hNmEq, ← hGEq]
            rw [hFns1, Array.mem_append] at hg
            rcases hg with hU | hP
            · exact absurd (hNmG ▸ hInAll) (hFnDisj g hU)
            · rcases hP1FnsMem g hP with hP1 | hMid
              · exact absurd (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨g, hP1, hNmG⟩)) hNotInP1
              · exact absurd (hNmG ▸ hInAll) (hP1Mid.2 g hMid).2.1
          · have hNmP : rlRewriteProbeName = nm := by rw [← hNmEq, hProbe]
            exact absurd (hNmP ▸ hInAll) residentInstalledHelperNames_facts.2.2.2.2.2.1
    have hE : m2_0.exports.contains nm = false := by
      cases hC : m2_0.exports.contains nm with
      | false => rfl
      | true =>
          have hCL : m2_0.exports.toList.contains nm = true := by rwa [Array.contains_toList]
          exact absurd hnm (hExpDisj nm (Array.mem_toList_iff.mp (List.contains_iff_mem.mp hCL)))
    rw [hI, hF, hE]; rfl
  -- Step 1 of Plan 2: `.scalarBoxesAvailable` is identity
  have hP2_1 : rlApplyStep false .scalarBoxesAvailable m2_0 = .ok m2_0 := by
    unfold rlApplyStep rlTransform; dsimp only
    unfold ResidentScalarBox.internalizeAvailable ResidentScalarBox.internalizeOperations
    have hF : m2_0.runtimeOperations.filter (fun op => (rsbRuntimeName? op).isSome) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps1 ▸ hop)
      unfold UnhandledOp at hU
      cases hR : rsbRuntimeName? op with
      | none => simp
      | some _ => rw [hR] at hU; simp at hU
    have hNoU32 : m2_0.imports.any (·.declaration? == some `UInt32.decEq) = false := by
      cases hA : m2_0.imports.any (·.declaration? == some `UInt32.decEq) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hMapId : (m2_0.functions.map fun f => { f with body := f.body.map (rsbRewriteInstr #[]) }) =
        m2_0.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      have hf' := Array.mem_toList_iff.mp hf
      simp only [m2_0, Array.mem_push] at hf'
      rcases hf' with hSk | rfl
      · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hSk; rfl
      · have hB : probe2.body.map (rsbRewriteInstr #[]) = probe2.body := by
          apply list_map_eq_self_of_forall; intro i hi
          obtain ⟨⟨t, idx⟩, ht, rfl⟩ := List.mem_map.mp hi
          obtain ⟨op, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ mem_fst_of_mem_zipIdx ht)
          unfold rsbRewriteInstr
          simp only [List.map_cons, List.map_nil]
          unfold rsbRewriteInstr; simp
        rw [hB]
    have hOpsM2_0 : collectRuntimeOps m2_0.functions = ops := by
      have hSkelNo : ∀ f ∈ skeletons2, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
        intro f hf i hi; obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf; cases hi
      exact collectRuntimeOps_probe_eq skeletons2 ops hSkelNo (hOpsCollect1 ▸ collectRuntimeOps_nodup userFns)
    simp only [Bool.false_eq_true, ↓reduceIte, hF, hNoU32,
      show m2_0.memory = some ResidentRuntime.residentMemory from hMem1,
      beq_self_eq_true, Array.mapM_empty, Array.foldl_empty, Array.foldlM_empty,
      hMapId, hOpsM2_0, Bool.false_and, Bool.not_false, Bool.and_true,
      show m2_0.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
      Array.append_empty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [← hImp1, ← hOps1, ← hMem1]
  -- Step 2 of Plan 2: `.numericAvailable` appends `ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions`
  let numFns := ResidentNumeric.internalFunctions ++ ResidentNumeric.externalFunctions
  let m2_num : Fir.Wasm.Module := {
    m2_0 with
    functions := m2_0.functions ++ numFns
    exports := ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m2_0.exports }
  have hP2_2 : rlApplyStep false .numericAvailable m2_0 = .ok m2_num := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentNumeric.internalizeAvailable
    have hAllocIn : m2_0.functions.any (·.name == ResidentAllocator.allocateName) = true :=
      hSkel2Has ResidentAllocator.allocateName (by decide +kernel)
    have hPres : ResidentNumeric.externalDeclarations.filter
        (fun d => m2_0.imports.any (·.declaration? == some d)) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro d _
      cases hA : m2_0.imports.any (·.declaration? == some d) with
      | false => simp
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
    have hMapId : m2_0.functions.map (rnumRewriteFn #[]) = m2_0.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rnumRewriteFn
      have hB : f.body.map (rnumRewriteInstr #[]) = f.body :=
        list_map_eq_self_of_forall _ _ (fun x _ => rnumRewriteInstr_empty x)
      cases f; simp [hB]
    have hMatchTrue : ∀ (o : Option Name), (match o with | some _ => true | none => true) = true :=
      fun o => by cases o <;> rfl
    simp only [Bool.false_eq_true, ↓reduceIte, hAllocIn, m2_0, hMem1, beq_self_eq_true,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [forIn_array_except_ok (h := fun nm hnm => by
      have hIn : nm ∈ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
        simp only [Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hnm)
      have hR := hNotResNumBig nm hIn
      simp only [m2_0] at hR
      rw [hR]; rfl)]
    simp only [hPres, array_forIn_empty, hMapId, Array.contains_empty, Bool.not_false,
      m2_num, m2_0, numFns, Array.append_assoc, pure, Except.pure, hMem1]
    rw [array_filter_eq_self_of_true _ _ (fun imp _ => by cases imp.declaration? <;> rfl)]
  -- Step 3 of Plan 2: `.bigNumeric` rewrites `numFns` via `rbnIntRew` + `rbnRewriteFn`, leaves `skeletons2.push probe2` untouched, and appends `ResidentBigNumeric.internalFunctions ++ externalFunctions`
  have hNumRew : ∃ numRew : Array Function,
      numFns.mapM (rcsRewriteFn rbnIntRew) = .ok numRew ∧
      (numRew.map (·.name)).toList = rnumFnNamesLit ∧
      (∀ f ∈ numRew, noRtListBool f.body = true ∧ callsInList residentInstalledHelperNames.toList f.body = true) := by
    have hDisjAll : (numFns.toList.all fun f =>
        rbnIntRew.toList.all fun r =>
          r.locals.toList.all fun req =>
            !(f.params.toList.any (·.1 == req.1) || f.locals.toList.any (·.1 == req.1))) = true := by
      decide +kernel
    have hConsistAll : (rbnIntRew.toList.all fun r1 =>
        r1.locals.toList.all fun q1 =>
          rbnIntRew.toList.all fun r2 =>
            r2.locals.toList.all fun q2 =>
              !(q1.1 == q2.1) || (q1.2 == q2.2)) = true := by
      decide +kernel
    have hEach : ∀ f ∈ numFns, ∃ g, rcsRewriteFn rbnIntRew f = .ok g ∧ g.name = f.name ∧
        noRtListBool g.body = true ∧ callsInList residentInstalledHelperNames.toList g.body = true := by
      intro f hf
      unfold rcsRewriteFn
      let f1 := ResidentCallSite.refineFunctionLocals rbnIntRew f
      have hSh := rcsRefine_preserves_shape rbnIntRew f
      have hDisjF1 : ∀ r ∈ rbnIntRew, ∀ req ∈ r.locals,
          (f1.params.any (·.1 == req.1) || f1.locals.any (·.1 == req.1)) = false := by
        intro r hr req hreq
        have hOrig := List.all_eq_true.mp
          (List.all_eq_true.mp (List.all_eq_true.mp hDisjAll f (Array.mem_toList_iff.mpr hf))
            r (Array.mem_toList_iff.mpr hr)) req (Array.mem_toList_iff.mpr hreq)
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hOrig
        have hP : f1.params.any (·.1 == req.1) = false := by
          rw [hSh.2.1, ← Array.any_toList]; exact hOrig.1
        have hL : f1.locals.any (·.1 == req.1) = false := by
          have hEqAny : f1.locals.any (·.1 == req.1) = (f1.locals.map (·.1)).any (· == req.1) := by
            rw [← Array.any_toList, ← Array.any_toList, Array.toList_map, List.any_map]; rfl
          have hEqAnyF : f.locals.any (·.1 == req.1) = (f.locals.map (·.1)).any (· == req.1) := by
            rw [← Array.any_toList, ← Array.any_toList, Array.toList_map, List.any_map]; rfl
          rw [hEqAny, hSh.2.2.2.2, ← hEqAnyF, ← Array.any_toList]; exact hOrig.2
        simp [hP, hL]
      have hConsist : ∀ r1 ∈ rbnIntRew, ∀ q1 ∈ r1.locals, ∀ r2 ∈ rbnIntRew, ∀ q2 ∈ r2.locals,
          q1.1 = q2.1 → q1.2 = q2.2 := by
        intro r1 hr1 q1 hq1 r2 hr2 q2 hq2 hId
        have hC := List.all_eq_true.mp
          (List.all_eq_true.mp
            (List.all_eq_true.mp
              (List.all_eq_true.mp hConsistAll r1 (Array.mem_toList_iff.mpr hr1))
              q1 (Array.mem_toList_iff.mpr hq1))
            r2 (Array.mem_toList_iff.mpr hr2))
          q2 (Array.mem_toList_iff.mpr hq2)
        simp only [hId, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at hC
        exact hC
      obtain ⟨locs', hResOk⟩ := rcsReserveLocals_ok_of_disjoint rbnIntRew f1 hDisjF1 hConsist
      refine ⟨{ f1 with locals := locs', body := rcsRewriteInstrs rbnIntRew f1.body }, ?_, ?_, ?_, ?_⟩
      · simp only [Bind.bind, Except.bind, pure, Except.pure, f1]
        rw [hResOk]
      · exact hSh.1
      · have hNoRtF : noRtListBool f.body = true := by
          simp only [numFns, Array.mem_append] at hf
          rcases hf with hI | hE
          · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.1 f (Array.mem_toList_iff.mpr hI)
          · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.1 f (Array.mem_toList_iff.mpr hE)
        have hB : noRtListBool f1.body = true := hSh.2.2.2.1 ▸ hNoRtF
        unfold rcsRewriteInstrs
        have go : ∀ (xs : List Instruction), noRtListBool xs = true →
            noRtListBool (xs.flatMap (rcsRewriteInstr rbnIntRew)) = true := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hL; simp only [noRtListBool, Bool.and_eq_true] at hL
              have hP := (rcsRewriteInstr_preserves_noRt_calls rbnIntRew
                residentInstalledHelperNames.toList
                (fun r hr => List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.1 r (Array.mem_toList_iff.mpr hr))
                (fun r hr => List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.1 r (Array.mem_toList_iff.mpr hr)) x).1 hL.1
              rw [List.flatMap_cons, noRtListBool_append, hP, ih hL.2]; rfl
        exact go f1.body hB
      · have hCallsF : callsInList residentInstalledHelperNames.toList f.body = true := by
          simp only [numFns, Array.mem_append] at hf
          rcases hf with hI | hE
          · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.1 f (Array.mem_toList_iff.mpr hI)
          · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.1 f (Array.mem_toList_iff.mpr hE)
        have hB : callsInList residentInstalledHelperNames.toList f1.body = true := hSh.2.2.2.1 ▸ hCallsF
        unfold rcsRewriteInstrs
        have go : ∀ (xs : List Instruction), callsInList residentInstalledHelperNames.toList xs = true →
            callsInList residentInstalledHelperNames.toList (xs.flatMap (rcsRewriteInstr rbnIntRew)) = true := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hL; simp only [callsInList, Bool.and_eq_true] at hL
              have hP := (rcsRewriteInstr_preserves_noRt_calls rbnIntRew
                residentInstalledHelperNames.toList
                (fun r hr => List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.1 r (Array.mem_toList_iff.mpr hr))
                (fun r hr => List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.1 r (Array.mem_toList_iff.mpr hr)) x).2 hL.1
              rw [List.flatMap_cons, callsInList_append, hP, ih hL.2]; rfl
        exact go f1.body hB
    -- Collect `mapM` over `numFns`
    have hMapM : ∀ (xs : List Function), (∀ f ∈ xs, f ∈ numFns) →
        ∃ ys : List Function,
          xs.mapM (rcsRewriteFn rbnIntRew) = .ok ys ∧
          ys.map (·.name) = xs.map (·.name) ∧
          ∀ g ∈ ys, noRtListBool g.body = true ∧ callsInList residentInstalledHelperNames.toList g.body = true := by
      intro xs
      induction xs with
      | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
      | cons f rest ih =>
          intro hxs
          obtain ⟨g, hOk, hNm, hNoRt, hCalls⟩ := hEach f (hxs f List.mem_cons_self)
          obtain ⟨gs, hRestOk, hRestNm, hRestInv⟩ := ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
          refine ⟨g :: gs, ?_, by simp [hNm, hRestNm], fun x hx => ?_⟩
          · simp [List.mapM_cons, hOk, hRestOk, Bind.bind, Except.bind, pure, Except.pure]
          · rcases List.mem_cons.mp hx with rfl | hR
            · exact ⟨hNoRt, hCalls⟩
            · exact hRestInv x hR
    obtain ⟨ys, hOkL, hNmL, hInvL⟩ := hMapM numFns.toList (fun f hf => Array.mem_toList_iff.mp hf)
    refine ⟨ys.toArray, ?_, ?_, fun g hg => hInvL g (List.mem_toArray.mp hg)⟩
    · rw [← Array.toArray_toList (xs := numFns), List.mapM_toArray]
      simp [hOkL, Functor.map, Except.map]
    · rw [Array.toList_map, List.toList_toArray, hNmL, ← Array.toList_map]
      exact numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨numRew, hNumRewOk, hNumRewNames, hNumRewInv⟩ := hNumRew
  let plan2Helpers : Array Function :=
    numRew.map rbnRewriteFn ++ ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions
  let m2_big : Fir.Wasm.Module := {
    m2_num with
    functions := m2_0.functions ++ plan2Helpers
    exports := ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique m2_num.exports }
  have hP2_3 : rlApplyStep false .bigNumeric m2_num = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentBigNumeric.internalize
    have hAllocIn : m2_num.functions.any (·.name == ResidentAllocator.allocateName) = true := by
      simp [m2_num, hSkel2Has ResidentAllocator.allocateName (by decide +kernel)]
    have hOomIn : m2_num.functions.any (·.name == ResidentAllocator.oomTrapName) = true := by
      simp [m2_num, hSkel2Has ResidentAllocator.oomTrapName (by decide +kernel)]
    have hNumPres : ∀ nm ∈ ResidentNumeric.helperNames, m2_num.functions.any (·.name == nm) = true := by
      intro nm hnm
      have hIn : nm ∈ (numFns.map (·.name)).toList := by
        rw [numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.2.1, rnumFnNames_mem_iff, ← rnum_helperNames_eq_lit]
        exact Array.mem_toList_iff.mpr hnm
      obtain ⟨f, hf, hEqNm⟩ := List.mem_map.mp (Array.toList_map ▸ hIn)
      have hMem : f ∈ m2_num.functions := by
        simp only [m2_num, Array.mem_append]; exact Or.inr (Array.mem_toList_iff.mp hf)
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMem
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_iff_eq.mpr hEqNm⟩
    have hBigNotRes : ∀ nm ∈ ResidentBigNumeric.helperNames,
        (m2_num.imports.any (·.declaration? == some nm) ||
         m2_num.functions.any (·.name == nm) ||
         m2_num.exports.contains nm) = false := by
      intro nm hnm
      have hIn : nm ∈ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
        simp only [Array.toList_append, List.mem_append]; exact Or.inr (Array.mem_toList_iff.mpr hnm)
      have h0 := hNotResNumBig nm hIn
      simp only [Bool.or_eq_false_iff] at h0
      have hNotInNum : numFns.any (·.name == nm) = false := by
        have hAll : (ResidentBigNumeric.helperNames.toList.all fun x =>
            !ResidentNumeric.helperNames.toList.contains x) = true := by
          rw [rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]; decide +kernel
        cases hA : numFns.any (·.name == nm) with
        | false => rfl
        | true =>
            obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
            have hInNum : nm ∈ ResidentNumeric.helperNames.toList := by
              rw [rnum_helperNames_eq_lit, ← rnumFnNames_mem_iff, ← numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.2.1]
              exact Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨_, Array.getElem_mem hi, beq_iff_eq.mp hEq⟩)
            have hC := List.all_eq_true.mp hAll nm (Array.mem_toList_iff.mpr hnm)
            rw [List.contains_iff_mem.mpr hInNum] at hC; cases hC
      have hNotInExp : (ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m2_0.exports).contains nm = false := by
        have hAll : (ResidentBigNumeric.helperNames.toList.all fun x =>
            !ResidentNumeric.helperNames.toList.contains x) = true := by
          rw [rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]; decide +kernel
        have hNotNum : nm ∉ ResidentNumeric.helperNames.toList := fun hInN => by
          have hC := List.all_eq_true.mp hAll nm (Array.mem_toList_iff.mpr hnm)
          rw [List.contains_iff_mem.mpr hInN] at hC; cases hC
        have go : ∀ (xs : List Name) (acc : Array Name),
            nm ∉ xs → acc.contains nm = false →
            (xs.foldl Fir.Wasm.addUnique acc).contains nm = false := by
          intro xs
          induction xs with
          | nil => intro acc _ hA; exact hA
          | cons x rest ih =>
              intro acc hxs hA
              have hNe : x ≠ nm := fun hEq => hxs (hEq ▸ List.mem_cons_self)
              simp only [List.foldl_cons]
              apply ih _ (fun hR => hxs (List.mem_cons_of_mem _ hR))
              unfold Fir.Wasm.addUnique
              split
              · exact hA
              · rw [← Array.contains_toList, Array.toList_push, List.contains_append,
                  Array.contains_toList, hA]
                simp [hNe.symm]
        rw [← Array.foldl_toList]
        exact go ResidentNumeric.helperNames.toList m2_0.exports hNotNum h0.2
      simp only [m2_num, Array.any_append, h0.1.1, h0.1.2, hNotInNum, hNotInExp, Bool.or_false]
    have hValRew : ResidentCallSite.validateRewrites rbnIntRew m2_num = .ok () := by
      apply validateRewrites_rbnIntRew_ok m2_num hImpNoDecl
      refine ⟨m2_0.functions, rfl, fun f hf hInNum => ?_⟩
      have hInBoth : f.name ∈ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
        simp only [Array.toList_append, List.mem_append]; exact Or.inl hInNum
      have h0 := hNotResNumBig f.name hInBoth
      simp only [Bool.or_eq_false_iff] at h0
      have hAny := h0.1.2
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hf
      have hTrue : m2_0.functions.any (·.name == f.name) = true :=
        Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_self_eq_true f.name⟩
      rw [hTrue] at hAny; cases hAny
    have hRbnDeclOnly : ∀ r ∈ rbnIntRew, ∃ nm, r.target = .declaration nm := by
      have hAll : (rbnIntRew.toList.all fun r => match r.target with | .declaration _ => true | .runtime _ => false) = true := by
        decide +kernel
      intro r hr
      have h := List.all_eq_true.mp hAll r (Array.mem_toList_iff.mpr hr)
      cases hT : r.target with
      | runtime _ => rw [hT] at h; cases h
      | declaration nm => exact ⟨nm, rfl⟩
    have hM2_0Id : m2_0.functions.mapM (rcsRewriteFn rbnIntRew) = .ok m2_0.functions := by
      rw [array_mapM_except_eq_ok m2_0.functions (rcsRewriteFn rbnIntRew) id (fun f hf => by
        unfold rcsRewriteFn
        simp only [m2_0, Array.mem_push] at hf
        rcases hf with hSk | rfl
        · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hSk
          rw [rcsRefine_empty_body rbnIntRew _ rfl]
          dsimp only
          rw [rcsReserveLocals_ok_of_no_calls rbnIntRew _ (fun _ _ => rfl)]
          simp [Bind.bind, Except.bind, pure, Except.pure, rcsRewriteInstrs]
        · rw [rcsRefine_no_locals rbnIntRew probe2 rfl]
          dsimp only
          have hNoC : ∀ r ∈ rbnIntRew, probe2.body.any (rcsInstrCalls r.target) = false := by
            intro r hr
            obtain ⟨nm, hT⟩ := hRbnDeclOnly r hr
            rw [hT]
            apply List.any_eq_false.mpr
            intro i hi
            obtain ⟨⟨t, idx⟩, ht, rfl⟩ := List.mem_map.mp hi
            have hTIn : t ∈ targets.toList := mem_fst_of_mem_zipIdx ht
            obtain ⟨op, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hTIn)
            simp [rcsInstrCalls]
          rw [rcsReserveLocals_ok_of_no_calls rbnIntRew probe2 hNoC]
          simp only [Bind.bind, Except.bind, pure, Except.pure]
          have hBId : rcsRewriteInstrs rbnIntRew probe2.body = probe2.body := by
            unfold rcsRewriteInstrs
            have go : ∀ (xs : List Instruction),
                (∀ i ∈ xs, ∃ lbl op, i = .block lbl [.call (.runtime op)]) →
                xs.flatMap (rcsRewriteInstr rbnIntRew) = xs := by
              intro xs
              induction xs with
              | nil => intro _; rfl
              | cons i rest ih =>
                  intro hxs
                  obtain ⟨lbl, op, rfl⟩ := hxs i List.mem_cons_self
                  have hFind : rbnIntRew.find? (·.target == .runtime op) = none := by
                    rw [Array.find?_eq_none]
                    intro r hr; obtain ⟨nm, hT⟩ := hRbnDeclOnly r hr; simp [hT]
                  have hOne : rcsRewriteInstr rbnIntRew (.block lbl [.call (.runtime op)]) =
                      [.block lbl [.call (.runtime op)]] := by
                    unfold rcsRewriteInstr rcsRewriteInstrs
                    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                    unfold rcsRewriteInstr
                    rw [hFind]
                  rw [List.flatMap_cons, hOne, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
                  rfl
            exact go probe2.body (fun i hi => by
              obtain ⟨⟨t, idx⟩, ht, rfl⟩ := List.mem_map.mp hi
              obtain ⟨op, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ mem_fst_of_mem_zipIdx ht)
              exact ⟨rlRewriteProbeLabel idx, op, rfl⟩)
          rw [hBId]; rfl)]
      simp
    have hRewMod : ResidentCallSite.rewriteModuleFunctions rbnIntRew m2_num =
        .ok (m2_0.functions ++ numRew) := by
      unfold ResidentCallSite.rewriteModuleFunctions
      rw [hValRew]
      simp only [Bind.bind, Except.bind, m2_num]
      rw [← Array.toArray_toList (xs := m2_0.functions ++ numFns),
        List.mapM_toArray, Array.toList_append, List.mapM_append]
      have hL1 : m2_0.functions.toList.mapM (rcsRewriteFn rbnIntRew) = .ok m2_0.functions.toList := by
        rw [← Array.toArray_toList (xs := m2_0.functions), List.mapM_toArray] at hM2_0Id
        cases h : m2_0.functions.toList.mapM (rcsRewriteFn rbnIntRew) with
        | error e => simp [h, Functor.map, Except.map] at hM2_0Id
        | ok xs =>
            simp only [h, Functor.map, Except.map, Except.ok.injEq] at hM2_0Id
            exact congrArg Except.ok (by simpa using congrArg Array.toList hM2_0Id)
      have hL2 : numFns.toList.mapM (rcsRewriteFn rbnIntRew) = .ok numRew.toList := by
        rw [← Array.toArray_toList (xs := numFns), List.mapM_toArray] at hNumRewOk
        cases h : numFns.toList.mapM (rcsRewriteFn rbnIntRew) with
        | error e => simp [h, Functor.map, Except.map] at hNumRewOk
        | ok xs =>
            simp only [h, Functor.map, Except.map, Except.ok.injEq] at hNumRewOk
            exact congrArg Except.ok (by simpa using congrArg Array.toList hNumRewOk)
      rw [hL1, hL2]
      simp [Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have hRbnM2_0Id : m2_0.functions.map rbnRewriteFn = m2_0.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      unfold rbnRewriteFn
      have hf' := Array.mem_toList_iff.mp hf
      simp only [m2_0, Array.mem_push] at hf'
      rcases hf' with hSk | rfl
      · obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hSk; rfl
      · have hB : probe2.body.map (rbnRewriteInstr rbnReplNames) = probe2.body := by
          apply list_map_eq_self_of_forall; intro i hi
          obtain ⟨⟨t, idx⟩, ht, rfl⟩ := List.mem_map.mp hi
          have hTIn : t ∈ targets.toList := mem_fst_of_mem_zipIdx ht
          obtain ⟨op, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hTIn)
          unfold rbnRewriteInstr
          simp only [List.map_cons, List.map_nil]
          unfold rbnRewriteInstr; rfl
        rw [hB]
    simp only [Bool.false_eq_true, ↓reduceIte, hAllocIn, hOomIn, Bool.and_self,
      show m2_num.memory = some ResidentRuntime.residentMemory from hMem1,
      beq_self_eq_true, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [forIn_array_except_ok (h := fun nm hnm => by rw [hNumPres nm hnm]; rfl)]
    dsimp only
    rw [forIn_array_except_ok (h := fun nm hnm => by rw [hBigNotRes nm hnm]; rfl)]
    dsimp only
    rw [hRewMod]
    have hFnsAppend : m2_0.functions ++ numRew.map rbnRewriteFn ++
        ResidentBigNumeric.internalFunctions ++ ResidentBigNumeric.externalFunctions =
        m2_0.functions ++ plan2Helpers := by
      simp only [plan2Helpers, Array.append_assoc]
    simp only [Array.map_append, hRbnM2_0Id, hFnsAppend, m2_big]
    rw [show m2_num.memory = some ResidentRuntime.residentMemory from hMem1]
  -- Properties of `plan2Helpers`
  have hPlan2NoRt : ∀ f ∈ plan2Helpers, noRtListBool f.body = true := by
    intro f hf
    simp only [plan2Helpers, Array.mem_append] at hf
    rcases hf with (hNR | hBI) | hBE
    · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hNR
      have hG := (hNumRewInv g hg).1
      unfold rbnRewriteFn
      have go : ∀ (xs : List Instruction), noRtListBool xs = true →
          noRtListBool (xs.map (rbnRewriteInstr rbnReplNames)) = true := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hL; simp only [noRtListBool, List.map_cons, Bool.and_eq_true] at hL ⊢
            exact ⟨(rbnRewriteInstr_preserves_noRt_calls x).1 hL.1, ih hL.2⟩
      exact go g.body hG
    · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.1 f (Array.mem_toList_iff.mpr hBI)
    · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.1 f (Array.mem_toList_iff.mpr hBE)
  have hPlan2Calls : ∀ f ∈ plan2Helpers, callsInList residentInstalledHelperNames.toList f.body = true := by
    intro f hf
    simp only [plan2Helpers, Array.mem_append] at hf
    rcases hf with (hNR | hBI) | hBE
    · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hNR
      have hG := (hNumRewInv g hg).2
      unfold rbnRewriteFn
      have go : ∀ (xs : List Instruction), callsInList residentInstalledHelperNames.toList xs = true →
          callsInList residentInstalledHelperNames.toList (xs.map (rbnRewriteInstr rbnReplNames)) = true := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x rest ih =>
            intro hL; simp only [callsInList, List.map_cons, Bool.and_eq_true] at hL ⊢
            exact ⟨(rbnRewriteInstr_preserves_noRt_calls x).2 hL.1, ih hL.2⟩
      exact go g.body hG
    · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.1 f (Array.mem_toList_iff.mpr hBI)
    · exact List.all_eq_true.mp numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.1 f (Array.mem_toList_iff.mpr hBE)
  have hPlan2Names : (plan2Helpers.map (·.name)).toList =
      rnumFnNamesLit ++ rbnFnNamesLit := by
    have hMapRbn : (numRew.map rbnRewriteFn).map (·.name) = numRew.map (·.name) := by
      apply Array.ext'; simp only [Array.toList_map, List.map_map]
      apply List.map_congr_left; intro f _; rfl
    simp only [plan2Helpers, Array.map_append, Array.toList_append, hMapRbn, hNumRewNames,
      List.append_assoc]
    have hBigN := numeric_and_bigNumeric_facts.2.2.2.2.2.2.2.2.2.2.2
    simp only [Array.map_append, Array.toList_append] at hBigN
    rw [hBigN]
  -- `collectRuntimeOps m2_big.functions = ops`
  have hOpsM2Big : collectRuntimeOps m2_big.functions = ops := by
    have hEq : m2_big.functions = skeletons2.push probe2 ++ plan2Helpers := rfl
    rw [hEq, collectRuntimeOps_append_no_ops _ plan2Helpers (fun f hf =>
      noRuntimeOpInstr_of_noRtListBool f.body (hPlan2NoRt f hf))]
    have hSkelNo : ∀ f ∈ skeletons2, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
      intro f hf i hi; obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf; cases hi
    exact collectRuntimeOps_probe_eq skeletons2 ops hSkelNo (hOpsCollect1 ▸ collectRuntimeOps_nodup userFns)
  -- Steps 4..17 of Plan 2 are all exact identities on `m2_big`!
  have hImpNoDeclBig : ∀ (ds : Array Name),
      ds.filter (fun d => m2_big.imports.any (·.declaration? == some d)) = #[] := by
    intro ds
    rw [Array.filter_eq_empty_iff]; intro d _
    cases hA : m2_big.imports.any (·.declaration? == some d) with
    | false => simp
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
  have hImpAnyFalseBig : ∀ d, m2_big.imports.any (·.declaration? == some d) = false := by
    intro d
    cases hA : m2_big.imports.any (·.declaration? == some d) with
    | false => rfl
    | true =>
        obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
        simp [hImpNoDecl _ (Array.getElem_mem hi)] at hEq
  have hImpFiltIdBig : m2_big.imports.filter (fun imp =>
      match imp.declaration? with | some d => !(#[] : Array Name).contains d | none => true) = m2_big.imports := by
    apply Array.ext'; rw [Array.toList_filter]
    apply List.filter_eq_self.mpr; intro imp himp
    rw [hImpNoDecl imp (Array.mem_toList_iff.mp himp)]
  have hBigHas : ∀ nm ∈ residentInstalledHelperNames.toList,
      m2_big.functions.any (·.name == nm) = true := by
    intro nm hnm
    simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append] at hnm
    rcases hnm with (hP1 | hNum) | hBig
    · simp only [m2_big, Array.any_append]
      rw [hSkel2Has nm (by simp only [Array.toList_append, List.mem_append]; exact hP1)]; rfl
    · have hIn : nm ∈ (plan2Helpers.map (·.name)).toList := by
        rw [hPlan2Names, List.mem_append]; exact Or.inl ((rnumFnNames_mem_iff nm).mpr (rnum_helperNames_eq_lit ▸ hNum))
      obtain ⟨f, hf, hEqNm⟩ := List.mem_map.mp (Array.toList_map ▸ hIn)
      have hMem : f ∈ m2_big.functions := by
        simp only [m2_big, Array.mem_append]; exact Or.inr (Array.mem_toList_iff.mp hf)
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMem
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_iff_eq.mpr hEqNm⟩
    · have hIn : nm ∈ (plan2Helpers.map (·.name)).toList := by
        rw [hPlan2Names, List.mem_append]; exact Or.inr ((rbnFnNames_mem_iff nm).mpr (rbn_helperNames_eq_lit ▸ hBig))
      obtain ⟨f, hf, hEqNm⟩ := List.mem_map.mp (Array.toList_map ▸ hIn)
      have hMem : f ∈ m2_big.functions := by
        simp only [m2_big, Array.mem_append]; exact Or.inr (Array.mem_toList_iff.mp hf)
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hMem
      exact Array.any_eq_true.mpr ⟨i, hi, by rw [hAt]; exact beq_iff_eq.mpr hEqNm⟩
  have hP2_4 : rlApplyStep false .natArithmeticAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentNatArithmetic.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, hImpNoDeclBig,
      pure, Except.pure, Except.mapError]
  have hP2_5 : rlApplyStep false .fixedWidthAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentFixedWidth.internalizeAvailable
    simp [hImpNoDeclBig, pure, Except.pure, Except.mapError]
  have hP2_6 : rlApplyStep false .floatAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentFloat.internalizeAvailable
    have hRtF : m2_big.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) = false := by
      cases hA : m2_big.runtimeOperations.any (fun op => (rfRuntimeName? op).isSome) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : m2_big.runtimeOperations[i] ∈ ops := by
            rw [← hOps1]; exact Array.getElem_mem hi
          have hU := hUnhandled _ hMem
          unfold UnhandledOp at hU
          cases hR : rfRuntimeName? m2_big.runtimeOperations[i] with
          | none => rw [hR] at hEq; cases hEq
          | some _ => rw [hR] at hU; simp at hU
    simp [Bool.false_eq_true, ↓reduceIte, hImpNoDeclBig, hRtF,
      pure, Except.pure, Except.mapError]
  have hP2_7 : rlApplyStep false .arraysTrustedAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only
    unfold ResidentArray.internalizeAvailableTrusted rarrInternalizeSelected
    have hAlloc1 := hBigHas ResidentAllocator.allocateName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hAlloc2 := hBigHas ResidentAllocator.recycleName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hAlloc3 := hBigHas ResidentAllocator.oomTrapName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hNum1 := hBigHas ResidentNumeric.validateNaturalName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hNum2 := hBigHas ResidentNumeric.naturalLowName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hNum3 := hBigHas ResidentNumeric.naturalHighName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hOwn1 := hBigHas ResidentReferenceCount.incrementOnceName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hOwn2 := hBigHas ResidentRelease.decrementOnceName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hMapId : (m2_big.functions.map fun f => { f with body := f.body.map (rarrRewriteInstr #[]) }) =
        m2_big.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      have hB : f.body.map (rarrRewriteInstr #[]) = f.body :=
        list_map_eq_self_of_forall _ _ (fun x _ => rarrRewriteInstr_empty x)
      cases f; simp [hB]
    have hFiltCS : ResidentArray.trustedCallSiteRewrites.filter (fun rw_ =>
        match rw_.target with | .declaration _ => false | .runtime _ => false) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro r _; cases r.target <;> simp
    have hSelEmpty : (rarrFunctionsFor rarrTrustedCalls).filter
        (fun f => (#[] : Array Name).contains f.name) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro _ _; simp
    simp only [hImpNoDeclBig, Bool.false_eq_true, ↓reduceIte, hAlloc1, hAlloc2, hAlloc3,
      Bool.and_self, m2_big, m2_num, m2_0, hMem1, beq_self_eq_true, Bind.bind, Except.bind,
      pure, Except.pure, Except.mapError]
    rw [forIn_array_except_ok (h := fun nm hnm => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl
      · simp only [m2_big, m2_num, m2_0] at hNum1; rw [hNum1]; rfl
      · simp only [m2_big, m2_num, m2_0] at hNum2; rw [hNum2]; rfl
      · simp only [m2_big, m2_num, m2_0] at hNum3; rw [hNum3]; rfl)]
    dsimp only
    rw [forIn_array_except_ok (h := fun nm hnm => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl
      · simp only [m2_big, m2_num, m2_0] at hOwn1; rw [hOwn1]; rfl
      · simp only [m2_big, m2_num, m2_0] at hOwn2; rw [hOwn2]; rfl)]
    simp only [Array.contains_empty, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Array.map_empty,
      array_forIn_empty, rarrTrustedCalls, pure, Except.pure]
    rw [array_filter_eq_empty_of_false _ _ (fun r _ => by cases r.target <;> rfl),
      rcsRewriteModuleFunctions_empty]
    simp only [hMapId, array_filter_const_false, Array.append_empty,
      Array.foldl_empty, hOpsM2Big, m2_big, m2_0, hOps1]
    rw [array_filter_eq_self_of_true _ _ (fun imp _ => by cases imp.declaration? <;> rfl),
      ← hOps1, ← hMem1]
  have hP2_8 : rlApplyStep false .byteArraysTrustedAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentByteArray.internalizeAvailableTrusted
    simp [hImpNoDeclBig, pure, Except.pure, Except.mapError]
  have hP2_9 : rlApplyStep false .natModAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentNatMod.internalizeAvailable
    simp [hImpAnyFalseBig, pure, Except.pure, Except.mapError]
  have hP2_10 : rlApplyStep false .natShiftAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentNatShift.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, hImpAnyFalseBig,
      pure, Except.pure, Except.mapError]
  have hP2_11 : rlApplyStep false .platformAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentPlatform.internalizeAvailable
    simp [hImpAnyFalseBig, pure, Except.pure, Except.mapError]
  have hP2_12 : rlApplyStep false .usizeAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentUSize.internalizeAvailable
    have hMapId : (m2_big.functions.map fun f => { f with body := f.body.map (rusizeRewriteInstr #[]) }) =
        m2_big.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      have hB : f.body.map (rusizeRewriteInstr #[]) = f.body :=
        list_map_eq_self_of_forall _ _ (fun x _ => rusizeRewriteInstr_empty x)
      cases f; simp [hB]
    have hFiltCS : ResidentUSize.callSiteRewrites.filter (fun rw_ =>
        match rw_.target with | .declaration _ => false | .runtime _ => false) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro r _; cases r.target <;> simp
    have hSelEmpty : ResidentUSize.functions.filter (fun _ => false) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro _ _; simp
    simp only [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, beq_self_eq_true,
      hImpNoDeclBig, Array.any_empty, Array.contains_empty, array_forIn_empty, Array.map_empty,
      hSelEmpty, Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [array_filter_eq_empty_of_false _ _ (fun r _ => by cases r.target <;> rfl),
      rcsRewriteModuleFunctions_empty]
    simp only [hMapId, Array.append_empty, Array.foldl_empty, hOpsM2Big, m2_big, m2_0, hOps1]
    rw [array_filter_eq_self_of_true _ _ (fun imp _ => by cases imp.declaration? <;> rfl),
      ← hOps1, ← hMem1]
  have hP2_13 : rlApplyStep false .stringOperationsAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentString.internalizeAvailable
    simp [hImpNoDeclBig, pure, Except.pure, Except.mapError]
  have hP2_14 : rlApplyStep false .hashAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentHash.internalizeAvailable
    simp [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, hImpNoDeclBig,
      pure, Except.pure, Except.mapError]
  have hP2_15 : rlApplyStep false .nameAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentName.internalizeAvailable
    have hF : m2_big.imports.filter (·.declaration? == some ResidentName.declaration) = #[] := by
      rw [Array.filter_eq_empty_iff]; intro imp himp; simp [hImpNoDecl imp himp]
    simp [Bool.false_eq_true, ↓reduceIte, m2_big, m2_num, m2_0, hMem1, hF,
      pure, Except.pure, Except.mapError]
  have hP2_16 : rlApplyStep false .stringLiterals m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only
    unfold ResidentLiteral.internalizeStrings rlitInternalizeMatching
    have hHas := hBigHas ResidentAllocator.allocateName (by rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
    have hF : m2_big.runtimeOperations.filter ResidentLiteral.isStringLiteral = #[] := by
      rw [Array.filter_eq_empty_iff]; intro op hop
      have hU := hUnhandled op (hOps1 ▸ hop); simp [hU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hMapId : m2_big.functions.map (rlitRewriteFn (Std.HashMap.emptyWithCapacity 0)) = m2_big.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f _
      unfold rlitRewriteFn
      have hB : f.body.map (rlitRewriteInstr (Std.HashMap.emptyWithCapacity 0)) = f.body :=
        list_map_eq_self_of_forall _ _ (fun x _ => rlitRewriteInstr_empty 0 x)
      cases f; simp [hB]
    have hUpd : Fir.Wasm.updateRuntimeOps m2_big.runtimeOperations #[] #[] = m2_big.runtimeOperations := by
      simp [Fir.Wasm.updateRuntimeOps, collectRuntimeOpsFrom]
    simp only [Bool.false_eq_true, ↓reduceIte, hHas,
      show m2_big.memory = some ResidentRuntime.residentMemory from hMem1,
      beq_self_eq_true, hF, Array.toList_empty, List.zipIdx_nil,
      Array.mapM_empty, Array.foldlM_empty, Array.size_empty,
      array_foldl_empty_0, Array.map_empty, hMapId, hUpd, Array.append_empty,
      show m2_big.imports.filter (·.operation?.isNone) = #[] from hExtFiltEmpty,
      Bind.bind, Except.bind, pure, Except.pure, Except.mapError]
    rw [show m2_big.runtimeOperations = ops from hOps1, ← hImp1, ← hOps1, ← hMem1]
  have hP2_17 : rlApplyStep false .fallbacksAvailable m2_big = .ok m2_big := by
    unfold rlApplyStep rlTransform; dsimp only; unfold ResidentFallback.internalizeAvailable
    simp [hImpNoDeclBig, pure, Except.pure, Except.mapError]
  have hPlan2StepsOk : rlApplySteps false plan2Steps.toList m2_0 = .ok m2_big := by
    simp only [plan2Steps, rlApplySteps, Bind.bind, Except.bind, pure, Except.pure]
    rw [hP2_1]; dsimp only
    rw [hP2_2]; dsimp only
    rw [hP2_3]; dsimp only
    rw [hP2_4]; dsimp only
    rw [hP2_5]; dsimp only
    rw [hP2_6]; dsimp only
    rw [hP2_7]; dsimp only
    rw [hP2_8]; dsimp only
    rw [hP2_9]; dsimp only
    rw [hP2_10]; dsimp only
    rw [hP2_11]; dsimp only
    rw [hP2_12]; dsimp only
    rw [hP2_13]; dsimp only
    rw [hP2_14]; dsimp only
    rw [hP2_15]; dsimp only
    rw [hP2_16]; dsimp only
    rw [hP2_17]
  -- Now finish `rlApplyPersistentPlan plan2Steps m1`
  let m2PreTC : Fir.Wasm.Module := {
    m2_big with
    functions := m1.functions ++ plan2Helpers
    imports := ops.mapIdx Fir.Wasm.runtimeImport
    runtimeOperations := ops }
  have hPlan2Ok : rlApplyPersistentPlan plan2Steps m1 = .ok m2PreTC := by
    unfold rlApplyPersistentPlan
    have hNE : plan2Steps.isEmpty = false := rfl
    have hNotProbeAny : m1.functions.any (·.name == rlRewriteProbeName) = false := by
      cases hA : m1.functions.any (·.name == rlRewriteProbeName) with
      | false => rfl
      | true =>
          obtain ⟨i, hi, hEq⟩ := Array.any_eq_true.mp hA
          have hMem : m1.functions[i] ∈ userFns ++ p1Fns := by
            rw [← hFns1]; exact Array.getElem_mem hi
          have hNmEq := beq_iff_eq.mp hEq
          rw [Array.mem_append] at hMem
          rcases hMem with hU | hP
          · exact absurd hNmEq (hNoProbe _ hU)
          · rcases hP1FnsMem _ hP with hP1 | hMid
            · have hInAll : rlRewriteProbeName ∈ residentInstalledHelperNames.toList := by
                have hInP1 : rlRewriteProbeName ∈ (plan1Helpers.map (·.name)).toList :=
                  Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨_, hP1, hNmEq⟩)
                rw [plan1Helpers_facts.1, List.mem_append] at hInP1
                simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append]
                rcases hInP1 with hA | hB
                · exact Or.inl (Or.inl (Or.inl ((allocFnNames_mem_iff _).mp hA)))
                · exact Or.inl (Or.inl (Or.inr hB))
              exact absurd hInAll residentInstalledHelperNames_facts.2.2.2.2.2.1
            · exact absurd hNmEq (hP1Mid.2 _ hMid).1
    simp only [hNE, hNotProbeAny, Bool.false_eq_true, ↓reduceIte, hNoExt, Array.filter_empty,
      Array.map_empty, Array.append_empty]
    have hTargetsEq : m1.runtimeOperations.map CallTarget.runtime = targets := by rw [hOps1]
    rw [hTargetsEq]
    change (rlApplySteps false plan2Steps.toList m2_0 >>= fun planned => _) = _
    rw [hPlan2StepsOk]
    simp only [Bind.bind, Except.bind]
    have hPrefixLe : (m1.functions.map fun f => { f with body := [] }).size + 1 ≤ m2_big.functions.size := by
      simp [m2_big, m2_0, skeletons2]
    simp only [hPrefixLe, ↓reduceIte]
    have hAt : ∀ index, index < skeletons2.size →
        m2_big.functions[index]! = skeletons2[index]! ∧ skeletons2[index]!.body = [] := by
      intro index hLt
      have hLt1 : index < (skeletons2.push probe2).size := by simp; omega
      have hLt2 : index < m2_big.functions.size := by simp [m2_big, m2_0]; omega
      constructor
      · simp only [getElem!_pos, hLt, hLt2, m2_big, m2_0]
        rw [Array.getElem_append_left hLt1, Array.getElem_push_lt hLt]
      · simp only [getElem!_pos, hLt, skeletons2, Array.getElem_map]
    rw [forIn_range_except_ok (h := fun index hLt => by
      have ⟨hEqFn, hBEmpty⟩ := hAt index hLt
      simp only [hEqFn, hBEmpty, skeletons2, beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte]; rfl)]
    dsimp only
    have hProbeAt : m2_big.functions[skeletons2.size]! = probe2 := by
      have hLt1 : skeletons2.size < (skeletons2.push probe2).size := by simp
      have hLt2 : skeletons2.size < m2_big.functions.size := by simp [m2_big, m2_0]; omega
      simp only [getElem!_pos, hLt2, m2_big, m2_0]
      rw [Array.getElem_append_left hLt1, Array.getElem_push_eq]
    have hProbeLen : probe2.body.length = targets.size := by simp [probe2]
    rw [hProbeAt]
    simp only [probe2, beq_self_eq_true, hProbeLen, Bool.and_self, ↓reduceIte]
    have hAllUnch : ∀ entry ∈ (targets.zip probe2.body.toArray).zipIdx,
        entry.1.2 = .block (rlRewriteProbeLabel entry.2) [.call entry.1.1] := by
      intro entry hentry
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hentry
      have hLt : i < targets.size := by
        simp only [Array.size_zipIdx, Array.size_zip, List.size_toArray, hProbeLen, Nat.min_self] at hi
        exact hi
      rw [← hAt]
      simp [probe2]
    rw [forIn_array_except_const (h := fun entry hentry => by
      have hE := hAllUnch entry hentry
      simp only [hE, beq_self_eq_true, ↓reduceIte]; rfl)]
    dsimp only
    have hCSR : rlAvailableCallSiteRewrites plan2Steps m1 = #[] := by
      unfold rlAvailableCallSiteRewrites
      rw [hNoExt, Array.filter_eq_empty_iff]
      intro r hr
      obtain ⟨s, hs, hrIn⟩ := Array.mem_flatMap.mp hr
      have hAll := Array.all_eq_true'.mp (callSiteRewritesForStep_runtime_getTag s) r hrIn
      cases hT : r.target with
      | declaration _ => simp
      | runtime ro =>
          rw [hT] at hAll
          have hGT : ro = .getTag := beq_iff_eq.mp hAll
          subst hGT
          cases hC : m1.runtimeOperations.contains .getTag with
          | false => dsimp only; rw [hC]; decide
          | true =>
              have hCL : m1.runtimeOperations.toList.contains .getTag = true := by
                rwa [Array.contains_toList]
              have hMem := Array.mem_toList_iff.mp (List.contains_iff_mem.mp hCL)
              exact absurd rfl (hUnhandled .getTag (hOps1 ▸ hMem)).1
    rw [hCSR]
    have hValRew : ResidentCallSite.validateRewrites #[] m1 = .ok () := rfl
    rw [hValRew]
    simp only [Except.mapError]
    have hBatch : m1.functions.mapM (rlRewriteFunctionBatch (rlRewritePlanMk {} #[])) =
        .ok m1.functions := by
      rw [array_mapM_except_eq_ok m1.functions _ id (fun f _ => by
        unfold rlRewriteFunctionBatch
        dsimp only
        rw [refineFunctionLocals_empty, rcsReserveLocals_ok_of_no_calls #[] f (fun _ h => by simp at h)]
        simp [Except.mapError, Bind.bind, Except.bind, pure, Except.pure])]
      simp
    rw [hBatch]
    dsimp only
    have hNewFns : m2_big.functions.extract (skeletons2.size + 1) m2_big.functions.size = plan2Helpers := by
      have hSz : skeletons2.size + 1 = (skeletons2.push probe2).size := by simp
      rw [hSz]; exact array_extract_append_right (skeletons2.push probe2) plan2Helpers
    rw [hNewFns]
    have hOpsFinal : collectRuntimeOps (m1.functions ++ plan2Helpers) = ops := by
      rw [hFns1, Array.append_assoc]
      rw [collectRuntimeOps_append_no_ops userFns (p1Fns ++ plan2Helpers) (fun f hf => by
        rw [Array.mem_append] at hf
        rcases hf with h1 | h2
        · rcases hP1FnsMem f h1 with hP1 | hMid
          · exact noRuntimeOpInstr_of_noRtListBool f.body
              (List.all_eq_true.mp plan1Helpers_facts.2.1 f (Array.mem_toList_iff.mpr hP1))
          · exact noRuntimeOpInstr_of_noRtListBool f.body (hP1Mid.2 f hMid).2.2.1
        · exact noRuntimeOpInstr_of_noRtListBool f.body (hPlan2NoRt f h2))]
      exact hOpsCollect1
    simp only [hOpsFinal, m2PreTC, m2_big, m2_num, m2_0, hExtFiltEmpty, Array.append_empty,
      pure, Except.pure]
  -- Step C: `helperTailCalls userFns.size m2PreTC`
  let extraHelpers := (p1Fns ++ plan2Helpers).map fun f => (TailCall.rewriteFunction f).1
  let m2 := rlHelperTailCalls userFns.size m2PreTC
  have hM2Fns : m2.functions = userFns ++ extraHelpers := by
    unfold m2 rlHelperTailCalls
    dsimp only
    rw [show m2PreTC.functions = userFns ++ (p1Fns ++ plan2Helpers) by
      simp [m2PreTC, p1Fns, hFns1, Array.append_assoc]]
    apply Array.ext
    · simp [extraHelpers]
    · intro i hi1 hi2
      simp only [Array.getElem_mapIdx]
      by_cases hLt : i < userFns.size
      · simp only [hLt, ↓reduceIte, Array.getElem_append_left]
      · have hGe : userFns.size ≤ i := Nat.le_of_not_lt hLt
        simp only [hLt, ↓reduceIte, Array.getElem_append_right hGe, extraHelpers, Array.getElem_map]
  have hRunSteps : rlApplyStepsPlanned userFns.size tailSteps #[] m1 = .ok m2 := by
    simp only [tailSteps, rlApplyStepsPlanned, rlIsTailCallStep, rlRequiresMaterializedBodies,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    have hEmp1 : rlApplyPersistentPlan #[] m1 = .ok m1 := rfl
    rw [hEmp1]; dsimp only
    rw [hCacheStep]; dsimp only
    change (rlApplyPersistentPlan plan2Steps m1 >>= fun mod =>
      rlApplyPersistentPlan #[] (rlHelperTailCalls userFns.size mod)) = .ok m2
    rw [hPlan2Ok]; rfl
  have hRawHelperInv : ∀ f ∈ p1Fns ++ plan2Helpers,
      noRtListBool f.body = true ∧ callsInList residentInstalledHelperNames.toList f.body = true := by
    intro f hf
    rw [Array.mem_append] at hf
    rcases hf with h1 | h2
    · rcases hP1FnsMem f h1 with hP1 | hMid
      · exact ⟨List.all_eq_true.mp plan1Helpers_facts.2.1 f (Array.mem_toList_iff.mpr hP1),
               List.all_eq_true.mp plan1Helpers_facts.2.2.1 f (Array.mem_toList_iff.mpr hP1)⟩
      · exact ⟨(hP1Mid.2 f hMid).2.2.1, (hP1Mid.2 f hMid).2.2.2⟩
    · exact ⟨hPlan2NoRt f h2, hPlan2Calls f h2⟩
  have hExtraNames :
      (extraHelpers.map (·.name)).toList.Nodup ∧
      ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔
        nm ∈ residentInstalledHelperNames.toList ∨ nm ∈ (p1Mid.map (·.name)).toList := by
    have hSame : extraHelpers.map (·.name) = (p1Fns ++ plan2Helpers).map (·.name) := by
      apply Array.ext'; simp only [extraHelpers, Array.toList_map, List.map_map]
      apply List.map_congr_left; intro f hf
      have hI := hRawHelperInv f (Array.mem_toList_iff.mp hf)
      exact (tailCall_rewriteFunction_preserves_noRt_calls f hI.1 hI.2).1
    have hAllocNames : ((ResidentAllocator.functions 0).map (·.name)).toList = allocFnNamesLit := by
      decide +kernel
    have hRCNames : (#[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0].map (·.name)).toList =
        [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
          ResidentRelease.decrementOnceName] := by decide +kernel
    have hEqList : (extraHelpers.map (·.name)).toList =
        allocFnNamesLit ++ (p1Mid.map (·.name)).toList ++
          [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
            ResidentRelease.decrementOnceName] ++
          rnumFnNamesLit ++ rbnFnNamesLit := by
      rw [hSame, Array.map_append, Array.toList_append, hPlan2Names]
      simp only [p1Fns, Array.map_append, Array.toList_append, hAllocNames, hRCNames, List.append_assoc]
    have hBaseNd : (allocFnNamesLit ++
        [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
          ResidentRelease.decrementOnceName] ++ rnumFnNamesLit ++ rbnFnNamesLit).Nodup := by
      decide +kernel
    have hBaseMem : ∀ nm, nm ∈ (allocFnNamesLit ++
        [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
          ResidentRelease.decrementOnceName] ++ rnumFnNamesLit ++ rbnFnNamesLit) ↔
        nm ∈ residentInstalledHelperNames.toList := by
      intro nm
      rw [residentInstalledHelperNames_eq_lit]
      simp only [residentInstalledHelperNamesLit, List.mem_append, allocFnNames_mem_iff,
        rnumFnNames_mem_iff, rbnFnNames_mem_iff]
    have hNd : (extraHelpers.map (·.name)).toList.Nodup := by
      rw [hEqList]
      have hPerm : List.Perm
          (allocFnNamesLit ++ (p1Mid.map (·.name)).toList ++
            [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
              ResidentRelease.decrementOnceName] ++ rnumFnNamesLit ++ rbnFnNamesLit)
          ((allocFnNamesLit ++
            [ResidentReferenceCount.incrementOnceName, ResidentRelease.releaseHeaderName,
              ResidentRelease.decrementOnceName] ++ rnumFnNamesLit ++ rbnFnNamesLit) ++
            (p1Mid.map (·.name)).toList) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        exact List.perm_append_comm
      rw [hPerm.nodup_iff, List.nodup_append]
      refine ⟨hBaseNd, hP1Mid.1, fun x hx y hy hEq => ?_⟩
      subst hEq
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hy)
      exact (hP1Mid.2 f (Array.mem_toList_iff.mp hf)).2.1 ((hBaseMem f.name).mp hx)
    refine ⟨hNd, fun nm => ?_⟩
    rw [hEqList]
    simp only [List.mem_append]
    rw [← hBaseMem nm]
    simp only [List.mem_append]
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · rintro ((((h | h) | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  have hExtraAlloc :
      ResidentAllocator.frontierFunction 0 ∈ extraHelpers ∧
      ResidentAllocator.setFrontierFunction 0 ∈ extraHelpers ∧
      ResidentAllocator.rewindFunction 0 ∈ extraHelpers ∧
      ResidentAllocator.allocateFunction 0 ∈ extraHelpers := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← plan1Helpers_facts.2.2.2.2.2.1.1]
      exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hP1HelpersSub _ plan1Helpers_facts.2.2.2.2.1.1)), rfl⟩
    · rw [← plan1Helpers_facts.2.2.2.2.2.1.2.1]
      exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hP1HelpersSub _ plan1Helpers_facts.2.2.2.2.1.2.1)), rfl⟩
    · rw [← plan1Helpers_facts.2.2.2.2.2.1.2.2.1]
      exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hP1HelpersSub _ plan1Helpers_facts.2.2.2.2.1.2.2.1)), rfl⟩
    · rw [← plan1Helpers_facts.2.2.2.2.2.1.2.2.2]
      exact Array.mem_map.mpr ⟨_, Array.mem_append.mpr (Or.inl (hP1HelpersSub _ plan1Helpers_facts.2.2.2.2.1.2.2.2)), rfl⟩
  have hExtraMid : ∀ f ∈ p1Mid, (TailCall.rewriteFunction f).1 ∈ extraHelpers := by
    intro f hf
    exact Array.mem_map.mpr ⟨f, Array.mem_append.mpr (Or.inl (by simp [p1Fns, hf])), rfl⟩
  have hExtraInv : ∀ f ∈ extraHelpers,
      noRtListBool f.body = true ∧ callsInList residentInstalledHelperNames.toList f.body = true := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hf
    have hI := hRawHelperInv g hg
    have hP := tailCall_rewriteFunction_preserves_noRt_calls g hI.1 hI.2
    exact ⟨hP.2.1, hP.2.2⟩
  have hAddUniqueMem : ∀ (xs : List Name) (acc : Array Name) (e : Name),
      e ∈ acc → e ∈ xs.foldl Fir.Wasm.addUnique acc := by
    intro xs
    induction xs with
    | nil => intro acc e he; exact he
    | cons x rest ih =>
        intro acc e he
        simp only [List.foldl_cons]
        apply ih
        unfold Fir.Wasm.addUnique
        split
        · exact he
        · exact Array.mem_push.mpr (Or.inl he)
  have hExpKeep : ∀ e ∈ m1.exports, e ∈ m2.exports := by
    intro e he
    change e ∈ ResidentBigNumeric.helperNames.foldl Fir.Wasm.addUnique
      (ResidentNumeric.helperNames.foldl Fir.Wasm.addUnique m1.exports)
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    exact hAddUniqueMem _ _ e (hAddUniqueMem _ _ e he)
  exact ⟨m2, extraHelpers, hRunSteps, hM2Fns, hExtraNames, hExtraAlloc, hExtraMid, hExtraInv,
    rfl, rfl, hInit1, hGlob1, hMem1, rfl, rfl, rfl, hExpKeep⟩

/-! ## Part 4: Constructive End-to-End `ResidentPanicReport.link` & `compileBinaryArtifact` Coverage -/

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hInj : ∀ a b, f a = f b → a = b) {xs : List α} (hNd : xs.Nodup) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      have ⟨hNotIn, hRest⟩ := List.nodup_cons.mp hNd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hMem => ?_, ih hRest⟩
      obtain ⟨b, hb, hEq⟩ := List.mem_map.mp hMem
      exact hNotIn (hInj b a hEq ▸ hb)

private theorem rdcInstructionCalls_subset_of_check {m : Fir.Wasm.Module} {fn : Function}
    (hImpEmpty : m.imports = #[])
    (hFnNd : (m.functions.map (·.name)).toList.Nodup) :
    ∀ (code : List Instruction) (labels : List LabelTarget) (stIn : Option OperandStack)
      (flow : Flow) (acc : List Name),
      checkInstructions { validationContext m.checkIndex m fn with labels := labels } stIn code = .ok flow →
      (∀ c ∈ acc, c ∈ m.functions.map (·.name)) →
      ∀ c ∈ code.foldl rdcInstructionCalls acc, c ∈ m.functions.map (·.name) := by
  have hStep : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n →
      ∀ (lbs : List LabelTarget) (s0 : Option OperandStack) (fl : Flow) (ac : List Name),
        checkInstruction { validationContext m.checkIndex m fn with labels := lbs } s0 i = .ok fl →
        (∀ x ∈ ac, x ∈ m.functions.map (·.name)) →
        ∀ x ∈ rdcInstructionCalls ac i, x ∈ m.functions.map (·.name) := by
    intro n
    induction n with
    | zero => intro i hSz; cases i <;> simp at hSz
    | succ k ihN =>
        have goL : ∀ (xs : List Instruction), sizeOf xs ≤ k →
            ∀ (lbs : List LabelTarget) (s0 : Option OperandStack) (fl : Flow) (ac : List Name),
              checkInstructions { validationContext m.checkIndex m fn with labels := lbs } s0 xs = .ok fl →
              (∀ x ∈ ac, x ∈ m.functions.map (·.name)) →
              ∀ x ∈ xs.foldl rdcInstructionCalls ac, x ∈ m.functions.map (·.name) := by
          intro xs
          induction xs with
          | nil => intro _ _ _ _ ac _ hAc x hx; exact hAc x hx
          | cons hd tl ihL =>
              intro hSz lbs s0 fl ac hC hAc x hx
              simp only [List.foldl_cons] at hx
              rw [checkInstructions_cons] at hC
              cases h1 : checkInstruction { validationContext m.checkIndex m fn with labels := lbs } s0 hd with
              | error _ => simp [h1, Bind.bind, Except.bind] at hC
              | ok fl1 =>
                  rw [h1] at hC; simp only [Bind.bind, Except.bind] at hC
                  cases h2 : checkInstructions { validationContext m.checkIndex m fn with labels := lbs } fl1.fallthrough tl with
                  | error _ => simp [h2] at hC
                  | ok fl2 =>
                      exact ihL (by simp at hSz; omega) lbs fl1.fallthrough fl2 _ h2
                        (ihN hd (by simp at hSz; omega) lbs s0 fl1 ac h1 hAc) x hx
        intro i hSz lbs s0 fl ac hC hAc x hx
        cases i with
        | call t =>
            cases t with
            | runtime _ => unfold rdcInstructionCalls at hx; exact hAc x hx
            | declaration nm =>
                unfold rdcInstructionCalls at hx
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hOld
                · simp only [checkInstruction] at hC
                  cases hSig : ({ validationContext m.checkIndex m fn with labels := lbs }).callSignature? (.declaration x) with
                  | none => simp [hSig] at hC
                  | some _ =>
                      change m.checkIndex.callSignature? (.declaration x) = some _ at hSig
                      rw [checkIndex_decl_of_empty_imports m hImpEmpty hFnNd x] at hSig
                      cases hF : m.functions.toList.find? (·.name == x) with
                      | none => simp [hF] at hSig
                      | some g =>
                          have hMemG := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
                          have hEqG := beq_iff_eq.mp (List.find?_some (p := fun (y : Function) => y.name == x) hF)
                          exact Array.mem_map.mpr ⟨g, hMemG, hEqG⟩
                · exact hAc x hOld
        | block lbl b =>
            unfold rdcInstructionCalls at hx
            simp only [checkInstruction] at hC
            cases hB : checkInstructions { validationContext m.checkIndex m fn with labels := { fvarId := lbl, stack? := s0 } :: lbs } s0 b with
            | error _ => simp [hB, Bind.bind, Except.bind] at hC
            | ok fb => exact goL b (by simp at hSz; omega) _ s0 fb ac hB hAc x hx
        | loop lbl b =>
            unfold rdcInstructionCalls at hx
            simp only [checkInstruction] at hC
            cases hB : checkInstructions { validationContext m.checkIndex m fn with labels := { fvarId := lbl, stack? := s0 } :: lbs } s0 b with
            | error _ => simp [hB, Bind.bind, Except.bind] at hC
            | ok fb => exact goL b (by simp at hSz; omega) _ s0 fb ac hB hAc x hx
        | ifElse t e =>
            unfold rdcInstructionCalls at hx
            let ctx : CheckContext := { validationContext m.checkIndex m fn with labels := lbs }
            change checkInstruction ctx s0 (.ifElse t e) = .ok fl at hC
            simp only [checkInstruction] at hC
            cases hBI : (s0.mapM fun stack => popKinds ctx.function.name stack [.uint32]) with
            | error _ => simp [hBI, Bind.bind, Except.bind] at hC
            | ok bi =>
                rw [hBI] at hC; simp only [Bind.bind, Except.bind] at hC
                cases hT : checkInstructions ctx bi t with
                | error _ => simp [hT] at hC
                | ok ft =>
                    rw [hT] at hC; simp only [] at hC
                    cases hE : checkInstructions ctx bi e with
                    | error _ => simp [hE] at hC
                    | ok fe =>
                        exact goL e (by simp at hSz; omega) lbs bi fe _ hE
                          (goL t (by simp at hSz; omega) lbs bi ft ac hT hAc) x hx
        | _ => unfold rdcInstructionCalls at hx; exact hAc x hx
  intro code
  induction code with
  | nil => intro _ _ _ acc _ hAcc c hc; exact hAcc c hc
  | cons instr rest ih =>
      intro labels stIn flow acc hChk hAcc c hc
      simp only [List.foldl_cons] at hc
      rw [checkInstructions_cons] at hChk
      cases hOne : checkInstruction { validationContext m.checkIndex m fn with labels := labels } stIn instr with
      | error _ => simp [hOne, Bind.bind, Except.bind] at hChk
      | ok f1 =>
          rw [hOne] at hChk; simp only [Bind.bind, Except.bind] at hChk
          cases hTail : checkInstructions { validationContext m.checkIndex m fn with labels := labels } f1.fallthrough rest with
          | error _ => simp [hTail] at hChk
          | ok f2 =>
              exact ih labels f1.fallthrough f2 (rdcInstructionCalls acc instr) hTail
                (hStep (sizeOf instr) instr (Nat.le_refl _) labels stIn f1 acc hOne hAcc) c hc

private theorem rdcFunctionCalls_subset_of_valid_closed {m : Fir.Wasm.Module} {fn : Function}
    (hValid : Fir.Wasm.validateModule m = .ok ())
    (hImpEmpty : m.imports = #[])
    (hFnMem : fn ∈ m.functions) :
    ∀ c ∈ rdcFunctionCalls fn [], c ∈ m.functions.map (·.name) := by
  have ⟨hFnNd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFnsOk⟩ := validateModuleShape_facts hValid
  obtain ⟨_, _, flow, hChk, _, _⟩ := validateFunction_facts (hFnsOk fn hFnMem)
  exact rdcInstructionCalls_subset_of_check hImpEmpty hFnNd fn.body [] (some []) flow [] hChk
    (fun _ h => by cases h)

private theorem noCheckedDecInstr_of_noRuntimeOpInstr :
    ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n → NoRuntimeOpInstr i → NoCheckedDecInstr i := by
  intro n
  induction n with
  | zero => intro i hSz; cases i <;> simp at hSz
  | succ k ih =>
      intro i hSz hi
      cases i with
      | call t =>
          cases t with
          | runtime _ => unfold NoRuntimeOpInstr at hi; exact False.elim hi
          | declaration _ => unfold NoCheckedDecInstr; trivial
      | block _ b =>
          unfold NoRuntimeOpInstr at hi; unfold NoCheckedDecInstr
          intro x hx
          exact ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hi x hx)
      | loop _ b =>
          unfold NoRuntimeOpInstr at hi; unfold NoCheckedDecInstr
          intro x hx
          exact ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hi x hx)
      | ifElse t e =>
          unfold NoRuntimeOpInstr at hi; unfold NoCheckedDecInstr
          exact ⟨fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hi.1 x hx),
                 fun x hx => ih x (by have := List.sizeOf_lt_of_mem hx; simp at hSz; omega) (hi.2 x hx)⟩
      | _ => unfold NoCheckedDecInstr; trivial

/-- **Part 4A — Constructive End-to-End `ResidentPanicReport.link` Coverage (Closed Scalar Programs):**
For EVERY multi-function, possibly recursive, runtime-op-free `Accepted ∧ SupportedEntries`
program without externs, cached initializers, or closure descriptors (with deduplicated
`entries`):
`lowerWithTailCalls`, `BinaryNames.prepare`, and `ResidentPanicReport.link` ALL succeed
constructively, producing a symbolically valid closed module with 2-page resident memory,
empty imports, empty runtime operations, and every `binaryName e` (`e ∈ entries`) exported
and defined. -/
private theorem fn_eq_of_name_eq_of_nodup {fns : Array Fir.Wasm.Function}
    (hNd : (fns.map (·.name)).toList.Nodup) {f g : Fir.Wasm.Function}
    (hf : f ∈ fns) (hg : g ∈ fns) (hEq : f.name = g.name) : f = g := by
  obtain ⟨i1, hi1, hAt1⟩ := Array.mem_iff_getElem.mp hf
  obtain ⟨i2, hi2, hAt2⟩ := Array.mem_iff_getElem.mp hg
  have hL : (fns.map (·.name)).toList = fns.toList.map (·.name) := Array.toList_map
  have hNd' : (fns.toList.map (·.name)).Nodup := hL ▸ hNd
  have h1 : i1 < (fns.toList.map (·.name)).length := by simpa using hi1
  have h2 : i2 < (fns.toList.map (·.name)).length := by simpa using hi2
  have hGetEq : (fns.toList.map (·.name))[i1]'h1 = (fns.toList.map (·.name))[i2]'h2 := by
    simp only [List.getElem_map, Array.getElem_toList, hAt1, hAt2, hEq]
  have hIdx := nodup_getElem_inj hNd' h1 h2 hGetEq
  subst hIdx; rw [← hAt1, hAt2]

theorem link_ok_of_closed_scalar_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hNoExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → False)
    (hNoErased : NoErasedCachedCalls m.program)
    (hDirect : DirectErasedJumpsProgram m.program)
    (hNoApply : NoApplyNameCollision m.program)
    (hClosedScalar : ∀ raw, Fir.Wasm.lower m.program = .ok raw →
      raw.runtimeOperations = #[] ∧ raw.initializers = #[] ∧ raw.closureDescriptors = #[])
    (hEntriesNd : entries.toList.Nodup) :
    ∃ source linked,
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (entries.map binaryName))
        (BinaryNames.prepare source) = .ok (linked, floorReportDescriptor) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 } ∧
      linked.imports = #[] ∧
      linked.runtimeOperations = #[] ∧
      (∀ e ∈ entries,
        binaryName e ∈ linked.exports ∧
        ∃ fn ∈ linked.functions, fn.name = binaryName e) := by
  have hResExt : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr →
      Fir.Compiler.Contract.residentExtern d = true :=
    fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)
  have hNoPanic : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → d.name ≠ `panicCore :=
    fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)
  obtain ⟨raw, lowered, installed, routed, hLow, hTail, hInst, hValInst, _, hRouteInst, _, hExpReady⟩ :=
    installFunctions_and_route_ok_of_accepted hAcc hSup hResExt hNoPanic hNoErased hDirect hNoApply
  have ⟨hRawOps, hRawInit, hRawCDs⟩ := hClosedScalar raw hLow
  have hValRaw : Fir.Wasm.validateModule raw = .ok () := by
    obtain ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff m.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = raw := Except.ok.inj (hL'.symm.trans hLow)
    exact hEqR ▸ hVR'
  have hLowEq : lowered =
      { raw with functions := raw.functions.map fun f => (TailCall.rewriteFunction f).1 } :=
    Except.ok.inj (hTail.symm.trans (Coverage.lowerWithTailCalls_eq_of_valid hLow hValRaw))
  obtain ⟨declared, externals, hDeclOk, hExtOk, _, _, hRawMod⟩ :=
    Fir.Wasm.lowerWithClosureTargetFilter_ok_iff.mp hLow
  have hExtEmpty : externals = #[] := by
    have hNone : ∀ d ∈ m.program.decls, Fir.Wasm.externalDeclarationRow d = .ok none := by
      intro d hd
      unfold Fir.Wasm.externalDeclarationRow
      cases hV : d.value with
      | code _ => rfl
      | extern attr => exact False.elim (hNoExterns d hd attr hV)
    have hList : m.program.decls.toList.filterMapM Fir.Wasm.externalDeclarationRow = .ok [] := by
      have go : ∀ (xs : List (LCNF.Decl .impure)),
          (∀ d ∈ xs, Fir.Wasm.externalDeclarationRow d = .ok none) →
          xs.filterMapM Fir.Wasm.externalDeclarationRow = .ok [] := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons d rest ih =>
            intro hxs
            simp [List.filterMapM_cons, hxs d List.mem_cons_self,
              ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy)), Bind.bind, Except.bind]
      exact go m.program.decls.toList (fun d hd => hNone d (Array.mem_toList_iff.mp hd))
    rw [← Array.toArray_toList (xs := m.program.decls), List.filterMapM_toArray] at hExtOk
    rw [hList] at hExtOk
    simp only [Functor.map, Except.map, Except.ok.injEq] at hExtOk
    exact hExtOk.symm
  have hRawImp : raw.imports = #[] := by
    rw [hRawMod]; unfold loweredModule
    have hOps0 : collectRuntimeOps (declared ++ applyFunctions m.program m.program.decls declared) = #[] := by
      have := hRawOps; rw [hRawMod] at this; exact this
    simp [hOps0, hExtEmpty]
  have hLowImp : lowered.imports = #[] := by rw [hLowEq]; exact hRawImp
  have hLowOps : lowered.runtimeOperations = #[] := by rw [hLowEq]; exact hRawOps
  have hLowInit : lowered.initializers = #[] := by rw [hLowEq]; exact hRawInit
  have hLowCDs : lowered.closureDescriptors = #[] := by rw [hLowEq]; exact hRawCDs
  have ⟨hLowMem, hLowData, hLowGlob⟩ := lowerWithTailCalls_memory_data_globals hTail
  let prepared := BinaryNames.prepare lowered
  have hPrepImp : prepared.imports = #[] := by
    unfold prepared BinaryNames.prepare; dsimp only; split <;> simp [bnRewrite, hLowImp]
  have hPrepOps : prepared.runtimeOperations = #[] := by
    unfold prepared BinaryNames.prepare; dsimp only; split <;> simp [bnRewrite, hLowOps]
  have hPrepInit : prepared.initializers = #[] := by
    unfold prepared BinaryNames.prepare; dsimp only; split <;> simp [bnRewrite, hLowInit]
  have hPrepCDs : prepared.closureDescriptors = #[] := by
    unfold prepared BinaryNames.prepare; dsimp only; split <;> simp [bnRewrite, hLowCDs]
  have ⟨hPrepMem, hPrepData, hPrepGlob⟩ := prepare_preserves_memory_data_globals lowered
  have hPrepMemNone : prepared.memory = none := hPrepMem.trans hLowMem
  have hPrepDataEmpty : prepared.dataSegments = #[] := hPrepData.trans hLowData
  have hPrepGlobEmpty : prepared.globals = #[] := hPrepGlob.trans hLowGlob
  -- Function names in `prepared.functions` are all `binaryName _`, never `rlRewriteProbeName`,
  -- and never in `residentInstalledHelperNames`
  have hValLow : Fir.Wasm.validateModule lowered = .ok () := by
    have hNames := Coverage.accepted_program_names_unique hAcc
    obtain ⟨_, l', _, _, hT', hVL'⟩ :=
      GeneralCoverage.lowerWithTailCalls_ok_of_supported hSup.1 hNames
    have hEqL : l' = lowered := Except.ok.inj (hT'.symm.trans hTail)
    subst hEqL; exact hVL'
  have ⟨hPrepFnsBin, hPrepExpsBin, _⟩ := prepare_fn_names_and_exports_binary lowered hValLow
  -- Exact structure of `installed` from `installFunctions_ok_of_valid_no_panic`
  have hInstShape : installed = {
      prepared with
      functions := prepared.functions ++
        #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor]
      exports := prepared.exports.push ResidentPanicReport.resetName
      memory := some ResidentRuntime.residentMemory } := by
    have hValPrep : Fir.Wasm.validateModule prepared = .ok () := by
      obtain ⟨_, l', _, _, hT', hVP', _, _, _, _, _⟩ :=
        EncodeCoverage.prepared_then_routed_ok_of_accepted hAcc hSup hResExt
      have hEqL : l' = lowered := Except.ok.inj (hT'.symm.trans hTail)
      dsimp only [prepared]
      exact hEqL ▸ hVP'
    have hInst2 := (installFunctions_ok_of_valid_no_panic hValPrep hPrepMemNone hPrepDataEmpty
      (fun imp himp => by rw [hPrepImp] at himp; simp at himp)
      (fun imp himp => by rw [hPrepImp] at himp; simp at himp)
      (fun fn hfn => by
        obtain ⟨fn0, _, hN⟩ := hPrepFnsBin fn hfn
        rw [hN]
        exact ⟨simple_fir_name_ne_binaryName fn0.name "panic_report_append",
               simple_fir_name_ne_binaryName fn0.name "panic_report_append_bounds",
               simple_fir_name_ne_binaryName fn0.name "panic_report_reset"⟩)
      (fun e he => by
        obtain ⟨n, hN⟩ := hPrepExpsBin e he
        rw [hN]; exact binaryName_ne_memory_str n)).1
    have hPair := Except.ok.inj (hInst.symm.trans hInst2)
    exact congrArg Prod.fst hPair
  have hInstImp : installed.imports = #[] := by rw [hInstShape]; exact hPrepImp
  have hInstOps : installed.runtimeOperations = #[] := by rw [hInstShape]; exact hPrepOps
  have hInstInit : installed.initializers = #[] := by rw [hInstShape]; exact hPrepInit
  have hInstCDs : installed.closureDescriptors = #[] := by rw [hInstShape]; exact hPrepCDs
  have hInstGlob : installed.globals = #[] := by rw [hInstShape]; exact hPrepGlobEmpty
  have hInstData : installed.dataSegments = #[] := by rw [hInstShape]; exact hPrepDataEmpty
  have hInstMem : installed.memory = some ResidentRuntime.residentMemory := by rw [hInstShape]
  have hRoutedEq : routed = installed := by
    have hR0 := route_empty_initializers (m := installed)
      (entries := (entries.map binaryName ++ ResidentLinker.allocatorExports).push
        ResidentPanicReport.resetName) hInstInit
    exact Except.ok.inj (hRouteInst.symm.trans hR0)
  subst routed
  have hPrepNoProbe : ∀ f ∈ prepared.functions, f.name ≠ rlRewriteProbeName := by
    intro f hf
    obtain ⟨orig, _, hBin⟩ := hPrepFnsBin f hf
    exact hBin ▸ binaryName_ne_probe orig.name
  -- Now trace `ResidentLinker.linkModule policy installed`
  let policy := ResidentLinker.closedApplicationAvailablePolicy prepared (entries.map binaryName)
  let rprPolicy : ResidentLinker.Policy := {
    policy with
    publicExports := some ((entries.map binaryName ++ ResidentLinker.allocatorExports).push
      ResidentPanicReport.resetName) }
  let pubExports : Array Name :=
    (entries.map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  have hBinNd : (entries.map binaryName).toList.Nodup := by
    rw [Array.toList_map]
    exact nodup_map_of_inj (fun a b h => Fir.Wasm.Symbol.binaryName_inj (congrArg Name.toString h)) hEntriesNd
  have hValPol : rlValidatePolicy rprPolicy = .ok () :=
    validatePolicy_closedApplicationAvailable_ok prepared hEntriesNd
  have hRewEmpty : rlAvailableCallSiteRewrites rprPolicy.steps installed = #[] :=
    availableCallSiteRewrites_empty_of_empty hInstImp hInstOps
  have hRefineId : installed.functions.map (ResidentCallSite.refineFunctionLocals #[]) =
      installed.functions := by
    apply Array.ext'; rw [Array.toList_map]
    exact list_map_eq_self_of_forall _ _ (fun f _ => refineFunctionLocals_empty f)
  have hInstOpsCollect : collectRuntimeOps installed.functions = #[] := by
    have ⟨_, _, _, _, hCov, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := validateModuleShape_facts hValInst
    rw [hInstOps] at hCov
    cases hC : collectRuntimeOps installed.functions with
    | mk xs =>
        cases xs with
        | nil => rfl
        | cons op rest =>
            simp only [runtimeOperationsCover, hC] at hCov
            have hNE : ((#[] : Array RuntimeOp) == { toList := op :: rest }) = false := by
              cases hB : ((#[] : Array RuntimeOp) == { toList := op :: rest }) with
              | false => rfl
              | true =>
                  have := beq_iff_eq.mp hB
                  exact absurd (congrArg Array.size this) (by simp)
            rw [hNE] at hCov
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_cons] at hCov
            have hEmpty : (Std.HashSet.ofList ([] : List RuntimeOp)).contains op = false := by
              rw [Bool.eq_false_iff]; intro hM
              have := Std.HashSet.mem_ofList.mp (Std.HashSet.mem_iff_contains.mpr hM)
              cases this
            rw [hEmpty] at hCov; simp at hCov
  have hInstNoRt : ∀ f ∈ installed.functions, ∀ i ∈ f.body, NoRuntimeOpInstr i :=
    noRuntimeOpInstr_of_collectRuntimeOps_empty hInstOpsCollect
  have hSpecId : ResidentRelease.specializeCheckedDecrements installed = installed := by
    unfold ResidentRelease.specializeCheckedDecrements
    have hFns : installed.functions.map ResidentRelease.specializeCheckedDecrementFunction =
        installed.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      unfold ResidentRelease.specializeCheckedDecrementFunction
      rw [specializeCheckedDecrementInstructions_no_dec _ _ (fun i hi =>
        noCheckedDecInstr_of_noRuntimeOpInstr (sizeOf i) i (Nat.le_refl _)
          (hInstNoRt f (Array.mem_toList_iff.mp hf) i hi))]
    simp only [hFns, hInstOpsCollect, Array.mapIdx_empty, hInstImp, Array.filter_empty, Array.append_empty]
    rw [← hInstImp, ← hInstOps]
  -- `sourceTailCalls` produces `postTC` with `validateModule postTC = .ok ()`
  let postTC : Fir.Wasm.Module := {
    installed with
    functions := installed.functions.map fun f => (TailCall.rewriteFunction f).1 }
  have hSTC : rlSourceTailCalls rprPolicy.steps installed = .ok postTC := by
    exact sourceTailCalls_closedApplicationAvailable_ok prepared installed entries
  have hValPostTC : Fir.Wasm.validateModule postTC = .ok () := by
    obtain ⟨r, _, hF, hVR⟩ := TailCall.eliminateDirectSelfCalls_total installed hValInst
    have hEq : r.module = postTC := by
      unfold TailCall.eliminateDirectSelfCalls at hF
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
        TailCall.rewriteFold] at hF
      rw [← hF]
    exact hEq ▸ hVR
  have hPostTCNames : postTC.functions.map (·.name) = installed.functions.map (·.name) :=
    TailCall.rewriteFunctions_preservesNames installed.functions
  have hPostTCOpsCollect : collectRuntimeOps postTC.functions = #[] := by
    rw [show postTC.functions = installed.functions.map fun f => (TailCall.rewriteFunction f).1 from rfl,
      TailCall.collectRuntimeOps_rewriteFunctions]
    exact hInstOpsCollect
  have hPostTCFnsShape : postTC.functions =
      (prepared.functions.map fun f => (TailCall.rewriteFunction f).1) ++
      #[ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor] := by
    change (installed.functions.map fun f => (TailCall.rewriteFunction f).1) = _
    rw [hInstShape, Array.map_append]
    apply congrArg (Array.append _)
    have hA : (TailCall.rewriteFunction (ResidentPanicReport.appendFunction floorReportDescriptor)).1 =
        ResidentPanicReport.appendFunction floorReportDescriptor :=
      tailCall_rewriteFunction_eq_of_no_self _ appendFunction_no_self_call
    have hR : (TailCall.rewriteFunction (ResidentPanicReport.resetFunction floorReportDescriptor)).1 =
        ResidentPanicReport.resetFunction floorReportDescriptor :=
      tailCall_rewriteFunction_eq_of_no_self _ resetFunction_no_self_call
    apply Array.ext'
    simp only [Array.toList_map, List.map_cons, List.map_nil, hA, hR]
  have hPostTCNoProbe : ∀ f ∈ postTC.functions, f.name ≠ rlRewriteProbeName := by
    intro f hf
    have hIn : f.name ∈ installed.functions.map (·.name) := by
      rw [← hPostTCNames]; exact Array.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hEq⟩ := Array.mem_map.mp hIn
    rw [← hEq]; rw [hInstShape, Array.mem_append] at hg
    rcases hg with hP | hAR
    · exact hPrepNoProbe g hP
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
      rcases hAR with rfl | rfl <;> decide
  have hPostTCFnDisj : ∀ f ∈ postTC.functions, f.name ∉ residentInstalledHelperNames.toList := by
    intro f hf
    have hIn : f.name ∈ installed.functions.map (·.name) := by
      rw [← hPostTCNames]; exact Array.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hEq⟩ := Array.mem_map.mp hIn
    rw [← hEq]; rw [hInstShape, Array.mem_append] at hg
    rcases hg with hP | hAR
    · obtain ⟨fn0, _, hN⟩ := hPrepFnsBin g hP
      rw [hN]; exact binaryName_not_in_residentInstalledHelperNames fn0.name
    · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
      rcases hAR with rfl | rfl
      · exact residentInstalledHelperNames_facts.2.2.1
      · exact residentInstalledHelperNames_facts.2.2.2.1
  have hPostTCExpDisj : ∀ e ∈ postTC.exports, e ∉ residentInstalledHelperNames.toList := by
    intro e he
    change e ∈ installed.exports at he
    rw [hInstShape] at he
    simp only [Array.mem_push] at he
    rcases he with hP | rfl
    · obtain ⟨n, hN⟩ := hPrepExpsBin e hP
      rw [hN]; exact binaryName_not_in_residentInstalledHelperNames n
    · exact residentInstalledHelperNames_facts.2.2.2.1
  -- Steps of `rprPolicy`: exact Plan 1 + `.cacheSets` + Plan 2 + `.directSelfTailCallsAvailable`
  have hStepsList : rprPolicy.steps.toList =
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
      ResidentLinker.closedApplicationFamilySteps, hPrepOps]
  -- Run Plan 1 (`plan1_persistent_unhandled_ops`)
  have hPlan1 := plan1_persistent_unhandled_ops postTC #[] hInstImp hInstOps
    hPostTCOpsCollect hInstInit hInstGlob hInstMem hInstCDs
    (fun _ h => by simp at h) hPostTCNoProbe hPostTCFnDisj hPostTCExpDisj
  let m1 : Fir.Wasm.Module := {
    postTC with
    functions := postTC.functions ++ plan1Helpers
    exports := postTC.exports ++ ResidentAllocator.helperNames
    globals := #[rprHeapStartGlobal]
    memory := some ResidentRuntime.residentMemory }
  have hM1ExpDisj : ∀ e ∈ m1.exports,
      e ∉ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
    intro e he
    simp only [m1, Array.mem_append] at he
    rcases he with hOld | hAlloc
    · intro hIn
      apply hPostTCExpDisj e hOld
      simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append] at hIn ⊢
      rcases hIn with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · have hAll : (ResidentAllocator.helperNames.toList.all fun x =>
          !(ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList.contains x) = true := by
        rw [Array.toList_append, rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]; decide +kernel
      intro hIn
      have h := List.all_eq_true.mp hAll e (Array.mem_toList_iff.mpr hAlloc)
      rw [List.contains_iff_mem.mpr hIn] at h; cases h
  -- Run `.cacheSets` + Plan 2 + `helperTailCalls` (`plan2_and_tail_unhandled_ops`)
  obtain ⟨m2, extraHelpers, hTailPlan, hM2Fns, hExtraNames0, hExtraAlloc, _, hExtraInv,
      hM2Imp, hM2Ops, hM2Init, hM2Glob, hM2Mem, hM2Data, hM2CDs, hM2CD, hM2ExpKeep⟩ :=
    plan2_and_tail_unhandled_ops postTC.functions #[] m1 #[]
      (by simp [m1, plan1Helpers]) hInstImp hInstOps
      hPostTCOpsCollect hInstInit rfl rfl (fun _ h => by simp at h)
      hPostTCNoProbe hPostTCFnDisj hM1ExpDisj ⟨by simp, fun _ h => by simp at h⟩
  have hExtraNames :
      (extraHelpers.map (·.name)).toList.Nodup ∧
      ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔ nm ∈ residentInstalledHelperNames.toList :=
    ⟨hExtraNames0.1, fun nm => by simpa using hExtraNames0.2 nm⟩
  have hStepsPlannedOk : rlApplyStepsPlanned postTC.functions.size rprPolicy.steps.toList #[] postTC =
      .ok m2 := by
    rw [hStepsList]
    simp only [rlApplyStepsPlanned, rlIsTailCallStep, rlRequiresMaterializedBodies,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hTailPlan ⊢
    have hP1Arr : ((((((((((((#[] : Array ResidentLinker.Step).push .getObjTagNatAvailable).push
        .readProjections).push .allocator).push .closureProjections).push .closureMatches).push
        .constructors).push .immediateNaturals).push .partialApplications).push .setters).push
        .increments).push .releases).push .tagSetters =
        #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
          .closureMatches, .constructors, .immediateNaturals, .partialApplications,
          .setters, .increments, .releases, .tagSetters] := rfl
    rw [hP1Arr, hPlan1]
    dsimp only
    exact hTailPlan
  -- Dead-code pruning (`pruneToExports_ok_of_closed_noInit`)
  let S : Name → Prop := fun nm => nm ∈ postTC.functions.map (·.name) ∨ nm ∈ ResidentLinker.allocatorExports
  have ⟨hPostTCFnNd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPostTCFnsOk⟩ :=
    validateModuleShape_facts hValPostTC
  have hM2FnNd : (m2.functions.map (·.name)).toList.Nodup := by
    rw [hM2Fns, Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨hPostTCFnNd, hExtraNames.1, fun x hx y hy hEq => ?_⟩
    subst hEq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hx)
    exact hPostTCFnDisj f (Array.mem_toList_iff.mp hf) ((hExtraNames.2 f.name).mp hy)
  have hM2NoOps : ∀ f ∈ m2.functions, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
    intro f hf
    rw [hM2Fns, Array.mem_append] at hf
    rcases hf with hU | hEx
    · exact noRuntimeOpInstr_of_collectRuntimeOps_empty hPostTCOpsCollect f hU
    · exact noRuntimeOpInstr_of_noRtListBool f.body (hExtraInv f hEx).1
  have hExpSubM2 : ∀ e ∈ pubExports, e ∈ m2.exports := by
    intro e he
    apply hM2ExpKeep e
    simp only [m1, Array.mem_append]
    simp only [pubExports, Array.mem_push, Array.mem_append] at he
    rcases he with (hE | hA) | rfl
    · left
      obtain ⟨e0, he0, rfl⟩ := Array.mem_map.mp hE
      exact (hExpReady e0 he0).1
    · right
      have hSub : ∀ x ∈ ResidentLinker.allocatorExports, x ∈ ResidentAllocator.helperNames := by
        intro x hx
        simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp [ResidentAllocator.helperNames]
      exact hSub e hA
    · left; change ResidentPanicReport.resetName ∈ installed.exports
      rw [hInstShape]; simp
  have hExpDefM2 : ∀ e ∈ pubExports, e ∈ m2.functions.map (·.name) := by
    intro e he
    rw [hM2Fns, Array.map_append, Array.mem_append]
    simp only [pubExports, Array.mem_push, Array.mem_append] at he
    rcases he with (hE | hA) | rfl
    · left
      obtain ⟨e0, he0, rfl⟩ := Array.mem_map.mp hE
      obtain ⟨fn, hfn, hNm⟩ := (hExpReady e0 he0).2
      rw [hPostTCNames]; exact Array.mem_map.mpr ⟨fn, hfn, hNm⟩
    · right
      apply Array.mem_toList_iff.mp
      rw [hExtraNames.2]
      have hIn : ∀ x ∈ ResidentLinker.allocatorExports.toList,
          x ∈ residentInstalledHelperNames.toList := by
        rw [residentInstalledHelperNames_eq_lit]
        have hAll : (ResidentLinker.allocatorExports.toList.all fun x =>
            residentInstalledHelperNamesLit.contains x) = true := by decide +kernel
        intro x hx; exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll x hx)
      exact hIn e (Array.mem_toList_iff.mpr hA)
    · left
      rw [hPostTCFnsShape]; simp [ResidentPanicReport.resetFunction]
  have hCallsDefM2 : ∀ f ∈ m2.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m2.functions.map (·.name) := by
    intro f hf c hc
    rw [hM2Fns, Array.mem_append] at hf
    rw [hM2Fns, Array.map_append, Array.mem_append]
    rcases hf with hU | hEx
    · left; exact rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hU c hc
    · right
      have hSub := rdcFunctionCalls_subset_of_callsInList residentInstalledHelperNames.toList f
        (hExtraInv f hEx).2 c hc
      exact Array.mem_toList_iff.mp (Array.toList_map ▸ (hExtraNames.2 c).mpr hSub)
  have hSFnM2 : ∀ f ∈ m2.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c := by
    intro f hf hSf c hc
    rw [hM2Fns, Array.mem_append] at hf
    rcases hf with hU | hEx
    · left; exact rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hU c hc
    · rcases hSf with hInU | hInAlloc
      · obtain ⟨g, hg, hEq⟩ := Array.mem_map.mp hInU
        have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
        exact absurd (hEq ▸ hInR) (hPostTCFnDisj g hg)
      · -- `f ∈ extraHelpers` and `f.name ∈ allocatorExports`, so `f` is one of the 4 allocator fns!
        have hEqOneOf4 : f = ResidentAllocator.frontierFunction 0 ∨
            f = ResidentAllocator.setFrontierFunction 0 ∨
            f = ResidentAllocator.rewindFunction 0 ∨
            f = ResidentAllocator.allocateFunction 0 := by
          have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
            fun g hg hNm => fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
          simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
            List.not_mem_nil, or_false] at hInAlloc
          rcases hInAlloc with h1 | h2 | h3 | h4
          · exact Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h1.symm))
          · exact Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h2.symm)))
          · exact Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h3.symm))))
          · exact Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h4.symm))))
        rcases hEqOneOf4 with rfl | rfl | rfl | rfl
        · rw [plan1Helpers_facts.2.2.2.2.2.2.1] at hc; cases hc
        · rw [plan1Helpers_facts.2.2.2.2.2.2.2.1] at hc; cases hc
        · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.1] at hc; cases hc
        · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.2] at hc; cases hc
  obtain ⟨pruned, hPruneOk, hPrunedExp, hPrunedImp, hPrunedOps, hPrunedInit,
      hPrunedMem, hPrunedGlob, hPrunedData, hPrunedFnsSub, hPrunedExpSurv, hPrunedClosed,
      hPrunedFnNd, hPrunedCDsEq0, hPrunedCDDispatch0, _⟩ :=
    pruneToExports_ok_of_closed_noInit S hM2Imp hM2Init hM2FnNd hM2NoOps
      hExpSubM2 hExpDefM2 hCallsDefM2
      (fun e he => by
        simp only [pubExports, Array.mem_push, Array.mem_append] at he
        rcases he with (hE | hA) | rfl
        · left
          obtain ⟨e0, he0, rfl⟩ := Array.mem_map.mp hE
          obtain ⟨fn, hfn, hNm⟩ := (hExpReady e0 he0).2
          rw [hPostTCNames]; exact Array.mem_map.mpr ⟨fn, hfn, hNm⟩
        · right; exact hA
        · left; rw [hPostTCFnsShape]; simp [ResidentPanicReport.resetFunction])
      hSFnM2
  -- Classify every `f ∈ pruned.functions` as either in `postTC.functions` or one of the 4 allocator fns
  have hPrunedClassify : ∀ f ∈ pruned.functions,
      f ∈ postTC.functions ∨
      f = ResidentAllocator.frontierFunction 0 ∨
      f = ResidentAllocator.setFrontierFunction 0 ∨
      f = ResidentAllocator.rewindFunction 0 ∨
      f = ResidentAllocator.allocateFunction 0 := by
    intro f hf
    obtain ⟨hInM2, hSf⟩ := hPrunedFnsSub f hf
    rw [hM2Fns, Array.mem_append] at hInM2
    rcases hInM2 with hU | hEx
    · exact Or.inl hU
    · rcases hSf with hInU | hInAlloc
      · obtain ⟨g, hg, hEq⟩ := Array.mem_map.mp hInU
        have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
        exact absurd (hEq ▸ hInR) (hPostTCFnDisj g hg)
      · right
        have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
          fun g hg hNm => fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
        simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
          List.not_mem_nil, or_false] at hInAlloc
        rcases hInAlloc with h1 | h2 | h3 | h4
        · exact Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h1.symm))
        · exact Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h2.symm)))
        · exact Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h3.symm))))
        · exact Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h4.symm))))
  -- Validate `pruned`!
  have hPubExpNd : pubExports.toList.Nodup := by
    have hAllocNd : ResidentLinker.allocatorExports.toList.Nodup := by decide
    simp only [pubExports, Array.toList_push, Array.toList_append, List.nodup_append]
    refine ⟨⟨hBinNd, hAllocNd, fun x hx y hy hEq => ?_⟩, by simp, fun x hx y hy hEq => ?_⟩
    · subst hEq
      obtain ⟨e0, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hx)
      have hInR : binaryName e0 ∈ residentInstalledHelperNames.toList := by
        rw [residentInstalledHelperNames_eq_lit]
        have hAll : (ResidentLinker.allocatorExports.toList.all fun z =>
            residentInstalledHelperNamesLit.contains z) = true := by decide +kernel
        exact List.contains_iff_mem.mp (List.all_eq_true.mp hAll _ hy)
      exact binaryName_not_in_residentInstalledHelperNames e0 hInR
    · simp only [List.mem_singleton] at hy; subst hy; subst hEq
      simp only [List.mem_append] at hx
      rcases hx with hE | hA
      · obtain ⟨e0, _, hEqR⟩ := List.mem_map.mp (Array.toList_map ▸ hE)
        exact simple_fir_name_ne_binaryName e0 "panic_report_reset" hEqR
      · revert hA; decide
  have hPrunedMemEq : pruned.memory = some ResidentRuntime.residentMemory := hPrunedMem.trans hM2Mem
  have hPrunedGlobEq : pruned.globals = #[rprHeapStartGlobal] := hPrunedGlob.trans hM2Glob
  have hPrunedDataEq : pruned.dataSegments = #[] := hPrunedData.trans (hM2Data.trans hInstData)
  have hPrunedCDsEq : pruned.closureDescriptors = #[] :=
    hPrunedCDsEq0.trans (hM2CDs.trans hInstCDs)
  have hPrunedCDDispatchNd : pruned.closureDispatch.toList.Nodup := by
    have ⟨_, hCDNd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := validateModuleShape_facts hValPostTC
    exact hPrunedCDDispatch0 ▸ hM2CD ▸ hCDNd
  have hValPruned : Fir.Wasm.validateModule pruned = .ok () := by
    apply validateModule_ok_of_parts
    · exact hPrunedFnNd
    · exact hPrunedCDDispatchNd
    · simp [hPrunedCDsEq]
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · have hOps0 : collectRuntimeOps pruned.functions = #[] :=
        collectRuntimeOps_eq_empty_of_no_ops pruned.functions
          (fun f hf => hM2NoOps f (hPrunedFnsSub f hf).1)
      simp [hPrunedOps, hOps0, runtimeOperationsCover]
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · rw [hPrunedImp, hPrunedOps]; rfl
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simpa using hPrunedFnNd
    · rw [hPrunedExp]; exact hPubExpNd
    · intro e he
      rw [hPrunedExp] at he
      obtain ⟨f, hf, hNm⟩ := hPrunedExpSurv e he
      exact Array.mem_map.mpr ⟨f, hf, hNm⟩
    · rw [hPrunedMemEq]
      refine ⟨by decide, (fun _ h => by cases h), ?_, by rw [hPrunedDataEq]; intro d hd; simp at hd⟩
      intro expName hEN e he
      have hENEq : expName = "memory" := by simpa [ResidentRuntime.residentMemory] using hEN.symm
      subst hENEq
      rw [hPrunedExp] at he
      simp only [pubExports, Array.mem_push, Array.mem_append] at he
      rcases he with (hE | hA) | rfl
      · obtain ⟨e0, _, rfl⟩ := Array.mem_map.mp hE
        exact binaryName_ne_memory_str e0
      · revert hA; intro hA
        simp only [ResidentLinker.allocatorExports, List.mem_toArray, List.mem_cons,
          List.not_mem_nil, or_false] at hA
        rcases hA with rfl | rfl | rfl | rfl <;> exact simple_name_toString_ne_memory _ (by decide)
      · exact resetName_toString_ne_memory
    · rw [hPrunedInit]; simp
    · intro init hinit; rw [hPrunedInit] at hinit; simp at hinit
    · simp [Module.lazyCacheInitializersValid, hPrunedInit, listAllUnique]
    · intro g hg; rw [hPrunedGlobEq] at hg
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; rfl
    · have hPrunedMemSome : pruned.memory.isSome = true := by rw [hPrunedMemEq]; rfl
      have hPrunedGlob0 : pruned.globalKinds[0]? = some .uint32 := by
        simp [Module.globalKinds, Module.cacheGlobalKinds, hPrunedInit, hPrunedGlobEq]; rfl
      intro f hf
      rcases hPrunedClassify f hf with hInU | rfl | rfl | rfl | rfl
      · -- `f ∈ postTC.functions`: use `checkInstructions_mono_used`!
        obtain ⟨hLocNd, hLabNd, flow, hChk, hBr, hFall⟩ := validateFunction_facts (hPostTCFnsOk f hInU)
        refine validateFunction_ok_of_nodup pruned f hLocNd hLabNd flow ?_ (by simp [hBr]) hFall
        have hCtxEq : (validationContext pruned.checkIndex pruned f) =
            { validationContext pruned.checkIndex pruned f with labels := [] } := rfl
        rw [hCtxEq]
        apply checkInstructions_mono_used (m1 := postTC) (m2 := pruned)
          (fun _ => hPrunedMemSome)
          (fun i k hk => by
            change postTC.globalKinds[i]? = some k at hk
            have hGk : postTC.globalKinds = #[] := by
              simp [postTC, Module.globalKinds, Module.cacheGlobalKinds, hInstInit, hInstGlob]
            rw [hGk] at hk; simp at hk)
          (fun op s hs => by
            simp only [CheckIndex.callSignature?, Module.checkIndex,
              show postTC.imports = #[] from hInstImp, Array.foldl_empty] at hs
            simp at hs)
          f.body [] (some []) flow _ hChk
        intro c hc s hs
        rw [checkIndex_decl_of_empty_imports postTC hInstImp hPostTCFnNd c] at hs
        rw [checkIndex_decl_of_empty_imports pruned hPrunedImp hPrunedFnNd c]
        obtain ⟨g, hgPruned, hNmG⟩ := hPrunedClosed f hf c hc
        have hInPost : g ∈ postTC.functions := by
          rcases hPrunedClassify g hgPruned with hGU | h1 | h2 | h3 | h4
          · exact hGU
          · have hInU := rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hInU c hc
            obtain ⟨u, hu, hNmU⟩ := Array.mem_map.mp hInU
            have hInR : g.name ∈ residentInstalledHelperNames.toList := by
              rw [h1, residentInstalledHelperNames_eq_lit]; decide +kernel
            rw [hNmG, ← hNmU] at hInR; exact absurd hInR (hPostTCFnDisj u hu)
          · have hInU := rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hInU c hc
            obtain ⟨u, hu, hNmU⟩ := Array.mem_map.mp hInU
            have hInR : g.name ∈ residentInstalledHelperNames.toList := by
              rw [h2, residentInstalledHelperNames_eq_lit]; decide +kernel
            rw [hNmG, ← hNmU] at hInR; exact absurd hInR (hPostTCFnDisj u hu)
          · have hInU := rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hInU c hc
            obtain ⟨u, hu, hNmU⟩ := Array.mem_map.mp hInU
            have hInR : g.name ∈ residentInstalledHelperNames.toList := by
              rw [h3, residentInstalledHelperNames_eq_lit]; decide +kernel
            rw [hNmG, ← hNmU] at hInR; exact absurd hInR (hPostTCFnDisj u hu)
          · have hInU := rdcFunctionCalls_subset_of_valid_closed hValPostTC hInstImp hInU c hc
            obtain ⟨u, hu, hNmU⟩ := Array.mem_map.mp hInU
            have hInR : g.name ∈ residentInstalledHelperNames.toList := by
              rw [h4, residentInstalledHelperNames_eq_lit]; decide +kernel
            rw [hNmG, ← hNmU] at hInR; exact absurd hInR (hPostTCFnDisj u hu)
        have hFindPost : postTC.functions.toList.find? (·.name == c) = some g := by
          have hNE : postTC.functions.toList.find? (·.name == c) ≠ none := by
            intro hN; exact List.find?_eq_none.mp hN g (Array.mem_toList_iff.mpr hInPost) (by simp [hNmG])
          cases hF : postTC.functions.toList.find? (·.name == c) with
          | none => exact absurd hF hNE
          | some g' =>
              have hMem' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
              have hNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == c) hF)
              exact congrArg some (fn_eq_of_name_eq_of_nodup hPostTCFnNd hMem' hInPost (hNm'.trans hNmG.symm))
        have hFindPruned : pruned.functions.toList.find? (·.name == c) = some g := by
          have hNE : pruned.functions.toList.find? (·.name == c) ≠ none := by
            intro hN; exact List.find?_eq_none.mp hN g (Array.mem_toList_iff.mpr hgPruned) (by simp [hNmG])
          cases hF : pruned.functions.toList.find? (·.name == c) with
          | none => exact absurd hF hNE
          | some g' =>
              have hMem' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
              have hNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == c) hF)
              exact congrArg some (fn_eq_of_name_eq_of_nodup hPrunedFnNd hMem' hgPruned (hNm'.trans hNmG.symm))
        rw [hFindPost] at hs; rw [hFindPruned]; exact hs
      · exact validateFunction_frontierFunction hPrunedGlob0
      · exact validateFunction_setFrontierFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_rewindFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_allocateFunction hPrunedMemSome hPrunedGlob0
  -- `rlCheckPostconditions rprPolicy pruned = .ok ()`
  have hPostCond : rlCheckPostconditions rprPolicy pruned = .ok () := by
    unfold rlCheckPostconditions
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      hValPruned, hPrunedMemEq, hPrunedImp, hPrunedOps, hPrunedExp, pubExports,
      pure, Except.pure]
  -- Assemble `ResidentLinker.linkModule rprPolicy installed = .ok pruned`
  have hLinkModOk : ResidentLinker.linkModule rprPolicy installed = .ok pruned := by
    unfold ResidentLinker.linkModule
    rw [hValPol]; simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hValInst]
    change (CachedExport.route installed pubExports |>.mapError Source.CompileError.manifest) >>= (fun mod => _) = _
    rw [route_empty_initializers hInstInit]
    simp only [Except.mapError, Bind.bind, Except.bind]
    rw [hRewEmpty]
    have hVR : ResidentCallSite.validateRewrites #[] installed = .ok () := rfl
    rw [hVR]; simp only [hRefineId]
    have hRelIn : rprPolicy.steps.contains .releases = true := by
      rw [← Array.contains_toList, hStepsList]; decide
    rw [hRelIn]; simp only [↓reduceIte]
    have hModId : ({ installed with functions := installed.functions } : Fir.Wasm.Module) = installed := rfl
    rw [hModId, hSpecId, hSTC]; dsimp only
    rw [hValPostTC]
    have hValEach : rprPolicy.validateEachStep = false := rfl
    rw [hValEach]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hStepsPlannedOk]; dsimp only
    have hPub : rprPolicy.publicExports = some pubExports := rfl
    rw [hPub]; dsimp only
    unfold rlTransform; dsimp only; rw [hPruneOk]
    simp only [Except.mapError]
    rw [hPostCond]
  -- Apply `reserveRange_ok_of_linked_noBounds`!
  have hAllocInPruned :
      ResidentAllocator.frontierFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.setFrontierFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.rewindFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.allocateFunction 0 ∈ pruned.functions := by
    have hHasByName : ∀ (fn : Function), fn ∈ extraHelpers → fn.name ∈ ResidentLinker.allocatorExports →
        fn ∈ pruned.functions := by
      intro fn hfn hInExp
      obtain ⟨g, hg, hNm⟩ := hPrunedExpSurv fn.name (by
        simp only [pubExports, Array.mem_push, Array.mem_append]; exact Or.inl (Or.inr hInExp))
      have hGInM2 := (hPrunedFnsSub g hg).1
      have hFInM2 : fn ∈ m2.functions := by rw [hM2Fns, Array.mem_append]; exact Or.inr hfn
      have hGF : g = fn := fn_eq_of_name_eq_of_nodup hM2FnNd hGInM2 hFInM2 hNm
      exact hGF ▸ hg
    exact ⟨hHasByName _ hExtraAlloc.1 (by simp [ResidentAllocator.frontierFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.1 (by simp [ResidentAllocator.setFrontierFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.2.1 (by simp [ResidentAllocator.rewindFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.2.2 (by simp [ResidentAllocator.allocateFunction, ResidentLinker.allocatorExports])⟩
  have hRprMatch : ∀ f ∈ pruned.functions,
      (f.name = ResidentPanicReport.appendName → f = ResidentPanicReport.appendFunction floorReportDescriptor) ∧
      f.name ≠ ResidentPanicReport.appendBoundsName ∧
      (f.name = ResidentPanicReport.resetName → f = ResidentPanicReport.resetFunction floorReportDescriptor) := by
    intro f hf
    rcases hPrunedClassify f hf with hU | rfl | rfl | rfl | rfl
    · rw [hPostTCFnsShape, Array.mem_append] at hU
      rcases hU with hP | hAR
      · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hP
        have hNmEq : (TailCall.rewriteFunction g).1.name = g.name := by
          have hS := TailCall.rewriteFunctions_preservesNames #[g]
          simpa using congrArg (fun a => a[0]!) hS
        obtain ⟨fn0, _, hN⟩ := hPrepFnsBin g hg
        rw [hNmEq, hN]
        exact ⟨fun h => absurd h (simple_fir_name_ne_binaryName fn0.name "panic_report_append"),
               simple_fir_name_ne_binaryName fn0.name "panic_report_append_bounds",
               fun h => absurd h (simple_fir_name_ne_binaryName fn0.name "panic_report_reset")⟩
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
        rcases hAR with rfl | rfl
        · exact ⟨fun _ => rfl, by decide, fun h => absurd h (by decide)⟩
        · exact ⟨fun h => absurd h (by decide), by decide, fun _ => rfl⟩
    · exact ⟨fun h => absurd h (by decide), by decide, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), by decide, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), by decide, fun h => absurd h (by decide)⟩
    · exact ⟨fun h => absurd h (by decide), by decide, fun h => absurd h (by decide)⟩
  have hNoFallback : ∀ f ∈ pruned.functions, f.name ∉ ResidentFallback.helperNames := by
    intro f hf hIn
    have hInLit : f.name = `fir_ext_panicCore := by
      have hMemL := Array.mem_toList_iff.mpr hIn
      rw [rfb_and_rarr_ext_eval.1] at hMemL
      simpa using hMemL
    rcases hPrunedClassify f hf with hU | rfl | rfl | rfl | rfl
    · rw [hPostTCFnsShape, Array.mem_append] at hU
      rcases hU with hP | hAR
      · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hP
        have hNmEq : (TailCall.rewriteFunction g).1.name = g.name := by
          have hS := TailCall.rewriteFunctions_preservesNames #[g]
          simpa using congrArg (fun a => a[0]!) hS
        obtain ⟨fn0, _, hN⟩ := hPrepFnsBin g hg
        rw [hNmEq, hN] at hInLit
        exact simple_fir_name_ne_binaryName fn0.name "ext_panicCore" hInLit
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
        rcases hAR with rfl | rfl <;> revert hInLit <;> decide
    · revert hInLit; decide
    · revert hInLit; decide
    · revert hInLit; decide
    · revert hInLit; decide
  have hNoBounds : ∀ f ∈ pruned.functions,
      ∀ bf ∈ ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName), f.name ≠ bf.name := by
    intro f hf bf hbf hEq
    have hBoundsNames : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
        [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
         `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
      have hRaw : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
          [ResidentArray.externalName `Array.get!InternalBorrowed,
           ResidentArray.externalName `Array.get!Internal,
           ResidentArray.externalName `Array.set!,
           ResidentArray.externalName `Array.get!InternalBorrowed,
           ResidentArray.externalName `Array.get!Internal,
           ResidentArray.externalName `Array.set!] := rfl
      rw [hRaw, rfb_and_rarr_ext_eval.2.1, rfb_and_rarr_ext_eval.2.2.1, rfb_and_rarr_ext_eval.2.2.2]
    have hInLit : f.name ∈ [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal,
        `fir_ext_Array_set!] := by
      have hMem : bf.name ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) :=
        List.mem_map.mpr ⟨bf, Array.mem_toList_iff.mpr hbf, rfl⟩
      rw [hBoundsNames] at hMem
      have hMem' := hEq ▸ hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem' ⊢
      rcases hMem' with h | h | h | h | h | h <;> simp [h]
    rcases hPrunedClassify f hf with hU | rfl | rfl | rfl | rfl
    · rw [hPostTCFnsShape, Array.mem_append] at hU
      rcases hU with hP | hAR
      · obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hP
        have hNmEq : (TailCall.rewriteFunction g).1.name = g.name := by
          have hS := TailCall.rewriteFunctions_preservesNames #[g]
          simpa using congrArg (fun a => a[0]!) hS
        obtain ⟨fn0, _, hN⟩ := hPrepFnsBin g hg
        rw [hNmEq, hN] at hInLit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hInLit
        rcases hInLit with h | h | h
        · exact simple_fir_name_ne_binaryName fn0.name "ext_Array_get!InternalBorrowed" h
        · exact simple_fir_name_ne_binaryName fn0.name "ext_Array_get!Internal" h
        · exact simple_fir_name_ne_binaryName fn0.name "ext_Array_set!" h
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hAR
        rcases hAR with rfl | rfl <;> revert hInLit <;> decide
    · revert hInLit; decide
    · revert hInLit; decide
    · revert hInLit; decide
    · revert hInLit; decide
  obtain ⟨hBoundsId, final, hResOk, hValFinal, hFinalMem, hFinalImp, hFinalOps, hFinalExp, hFinalFns⟩ :=
    reserveRange_ok_of_linked_noBounds hValPruned hPrunedOps hPrunedMemEq hPrunedDataEq
      hPrunedInit hPrunedGlobEq (by rw [hPrunedExp]; simp [pubExports])
      hRprMatch hNoFallback hNoBounds hAllocInPruned
  have hLinkFull : ResidentPanicReport.link { capacity := floorReportBytes } policy prepared =
      .ok (final, floorReportDescriptor) := by
    unfold ResidentPanicReport.link
    rw [hInst]; simp only [Bind.bind, Except.bind]
    have hPolEq : ({ policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } :
        ResidentLinker.Policy) = rprPolicy := rfl
    rw [hPolEq, hLinkModOk]
    simp only [Except.mapError, hBoundsId, hResOk, pure, Except.pure]
  refine ⟨lowered, final, hTail, hLinkFull, hValFinal, hFinalMem, hFinalImp.trans hPrunedImp,
    hFinalOps, fun e he => ?_⟩
  refine ⟨by rw [hFinalExp, hPrunedExp]; simp [pubExports, Array.mem_map.mpr ⟨e, he, rfl⟩], ?_⟩
  obtain ⟨fn, hfn, hNm⟩ := hPrunedExpSurv (binaryName e)
    (by simp [pubExports, Array.mem_map.mpr ⟨e, he, rfl⟩])
  have hInFinal : binaryName e ∈ final.functions.map (·.name) := by
    rw [hFinalFns]; exact Array.mem_map.mpr ⟨fn, hfn, hNm⟩
  exact Array.mem_map.mp hInFinal

/-- **Part 4B — Constructive End-to-End `compileBinaryArtifact` Coverage (Closed Scalar Programs):**
Composes `link_ok_of_closed_scalar_accepted` with `compileBinaryArtifact_of_link_ok`:
every multi-function, possibly recursive, runtime-op-free `Accepted ∧ SupportedEntries`
program (without externs, initializers, or closure descriptors, with deduplicated
`entries`) compiles constructively through the ENTIRE
`lowerWithTailCalls → BinaryNames.prepare → ResidentPanicReport.link → encode → compileBinaryArtifact`
pipeline, either returning a validated, closed, export-ready `BinaryArtifact` within
`maxBinaryBytes` or returning `binaryTooLargeError`. -/
theorem compileBinaryArtifact_ok_of_closed_scalar_accepted
    {m : Spec.Module} {entry : Name} {entries : Array Name}
    (hAcc : Accepted m entry)
    (hSup : SupportedEntries m.program entries)
    (hNoExterns : ∀ d ∈ m.program.decls, ∀ attr, d.value = .extern attr → False)
    (hNoErased : NoErasedCachedCalls m.program)
    (hDirect : DirectErasedJumpsProgram m.program)
    (hNoApply : NoApplyNameCollision m.program)
    (hClosedScalar : ∀ raw, Fir.Wasm.lower m.program = .ok raw →
      raw.runtimeOperations = #[] ∧ raw.initializers = #[] ∧ raw.closureDescriptors = #[])
    (hEntriesNd : entries.toList.Nodup) :
    (∃ art : BinaryArtifact,
      compileBinaryArtifact m.program entries = .ok art ∧
      Fir.Wasm.validateModule art.linked = .ok () ∧
      art.linked.memory = some { ResidentRuntime.residentMemory with pagesMin := 2 } ∧
      art.linked.imports = #[] ∧
      art.linked.runtimeOperations = #[] ∧
      art.bytes.size ≤ maxBinaryBytes ∧
      (∀ e ∈ entries,
        binaryName e ∈ art.linked.exports ∧
        ∃ fn ∈ art.linked.functions, fn.name = binaryName e)) ∨
    compileBinaryArtifact m.program entries = .error binaryTooLargeError := by
  obtain ⟨source, linked, hTail, hLink, hVal, hMem, hImp, hOps, _⟩ :=
    link_ok_of_closed_scalar_accepted hAcc hSup hNoExterns hNoErased hDirect hNoApply
      hClosedScalar hEntriesNd
  rcases compileBinaryArtifact_of_link_ok hTail hLink with ⟨art, hArt, hL, _, hSz, hExp⟩ | hLarge
  · exact Or.inl ⟨art, hArt, hL ▸ hVal, hL ▸ hMem, hL ▸ hImp, hL ▸ hOps, hSz, hExp⟩
  · exact Or.inr hLarge

/-- **Positive Regression (Gap 4 FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-rewrite-probe-name.md`):**
With `Symbol.binaryPlain` escaping `"_fir_"` names, `probeNameCounterexampleModule`
(whose entry is named `_fir_resident_link_rewrite_probe`) now links cleanly through
`ResidentPanicReport.link` and compiles through `compileBinaryArtifact` (returning
a validated, closed, export-ready artifact or `binaryTooLargeError`, never failing
with the reserved-probe manifest error). -/
theorem probeNameCounterexample_fixed {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    let m := probeNameCounterexampleModule
    let e := `_fir_resident_link_rewrite_probe
    Accepted m e ∧
    (binaryBackend lookupExport).Supported m.program #[e] ∧
    (∃ source linked,
      Fir.Compiler.Contract.lowerWithTailCalls m.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy
          (BinaryNames.prepare source) (#[e].map binaryName))
        (BinaryNames.prepare source) = .ok (linked, floorReportDescriptor) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      binaryName e ∈ linked.exports) ∧
    ((∃ art : BinaryArtifact,
        compileBinaryArtifact m.program #[e] = .ok art ∧
        Fir.Wasm.validateModule art.linked = .ok () ∧
        binaryName e ∈ art.linked.exports) ∨
      compileBinaryArtifact m.program #[e] = .error binaryTooLargeError) := by
  dsimp only
  have hAcc := probeNameCounterexample_accepted
  have hSupEntries : SupportedEntries probeNameCounterexampleProgram
      #[`_fir_resident_link_rewrite_probe] := by
    refine ⟨probeNameCounterexample_supported, by simp, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨probeNameCounterexampleDecl, by simp [probeNameCounterexampleProgram],
      rfl, .return ⟨`u⟩, rfl⟩
  have hNoExterns : ∀ d ∈ probeNameCounterexampleProgram.decls, ∀ attr,
      d.value = .extern attr → False := by
    intro d hd attr hExt
    simp only [probeNameCounterexampleProgram, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; simp [probeNameCounterexampleDecl] at hExt
  have hSup : (binaryBackend lookupExport).Supported probeNameCounterexampleProgram
      #[`_fir_resident_link_rewrite_probe] :=
    ⟨hSupEntries, fun d hd attr hExt => False.elim (hNoExterns d hd attr hExt)⟩
  have hNoErased : NoErasedCachedCalls probeNameCounterexampleProgram := by
    intro d hd _ _
    have hCache : cachedDeclarationNames probeNameCounterexampleProgram = #[] := by decide +kernel
    rw [hCache] at hd; simp at hd
  have hDirect : DirectErasedJumpsProgram probeNameCounterexampleProgram := by
    intro d hd
    simp only [probeNameCounterexampleProgram, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    intro locals _
    simp [DirectErasedJumpsCode]
  have hNoApply : NoApplyNameCollision probeNameCounterexampleProgram := by
    intro d hd
    simp only [probeNameCounterexampleProgram, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    rfl
  let fn : Function := {
    name := `_fir_resident_link_rewrite_probe
    params := #[(⟨`u⟩, .uint32)]
    results := #[.uint32]
    locals := #[]
    body := [.localGet ⟨`u⟩, .ret] }
  let rawC : Fir.Wasm.Module := {
    imports := #[]
    functions := #[fn]
    exports := #[`_fir_resident_link_rewrite_probe]
    initializers := #[]
    runtimeOperations := #[]
    closureDispatch := #[]
    closureDescriptors := #[] }
  have hLowC : Fir.Wasm.lower probeNameCounterexampleProgram = .ok rawC := by
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨#[fn], #[], ?_, ?_, ?_, ?_, ?_⟩
    · have hDecl : lowerDeclWithClosureCandidates probeNameCounterexampleProgram #[] none
          probeNameCounterexampleDecl = .ok (some fn) := by
        exact gcLowerDeclCodeEq (code := .return ⟨`u⟩) (params := [(⟨`u⟩, .uint32)])
          (collected := []) (refined := []) (resKind := .uint32)
          rfl rfl
          (by simp [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
            Bind.bind, Except.bind, pure, Except.pure])
          (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
            applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure])
          (by unfold compileCode finishCompileResult; rw [compileCodeCore.eq_def]; rfl)
          rfl
      have hCache : cachedDeclarationNames probeNameCounterexampleProgram = #[] := by
        decide +kernel
      dsimp only [Option.map]
      rw [hCache]
      change Array.filterMapM _ ([probeNameCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [hDecl, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · change Array.filterMapM _ ([probeNameCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [Fir.Wasm.externalDeclarationRow, probeNameCounterexampleDecl, pure, Except.pure,
        Bind.bind, Except.bind, Functor.map, Except.map]
    · intro f hf
      simp [Fir.Wasm.applyFunctions, fn, Instruction.applyCountCode, Instruction.applyCount] at hf
    · intro op hop
      have hApp : Fir.Wasm.applyFunctions probeNameCounterexampleProgram
          (none.getD probeNameCounterexampleProgram.decls) #[fn] = #[] := by
        apply Fir.Wasm.applyFunctions_eq_empty
        intro g hg
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; rfl
      dsimp only [Option.map] at hop
      rw [hApp] at hop
      have hOps : collectRuntimeOps (#[fn] ++ #[]) = #[] := by
        apply collectRuntimeOps_eq_empty_of_no_ops
        intro f hf
        simp only [Array.append_empty, List.mem_toArray, List.mem_cons, List.not_mem_nil,
          or_false] at hf
        subst hf; intro i hi; simp [fn] at hi; rcases hi with rfl | rfl <;> simp [NoRuntimeOpInstr]
      rw [hOps] at hop; simp at hop
    · have hCache : cachedDeclarationNames probeNameCounterexampleProgram = #[] := by
        decide +kernel
      have hApp : Fir.Wasm.applyFunctions probeNameCounterexampleProgram
          probeNameCounterexampleProgram.decls #[fn] = #[] := by
        apply Fir.Wasm.applyFunctions_eq_empty
        intro g hg
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg; rfl
      have hOps : collectRuntimeOps #[fn] = #[] := by
        apply collectRuntimeOps_eq_empty_of_no_ops
        intro f hf
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf; intro i hi; simp [fn] at hi; rcases hi with rfl | rfl <;> simp [NoRuntimeOpInstr]
      dsimp only [Option.map, Option.getD]
      simp only [Fir.Wasm.loweredModule, hCache, hApp, Array.append_empty, hOps, rawC]
      simp [fn, collectClosureDispatch, collectClosureDescriptors]
  have hClosedScalar : ∀ raw, Fir.Wasm.lower probeNameCounterexampleProgram = .ok raw →
      raw.runtimeOperations = #[] ∧ raw.initializers = #[] ∧ raw.closureDescriptors = #[] := by
    intro raw hL
    have : raw = rawC := Except.ok.inj (hL.symm.trans hLowC)
    subst this; exact ⟨rfl, rfl, rfl⟩
  have hEntriesNd : (#[`_fir_resident_link_rewrite_probe]).toList.Nodup := by simp
  obtain ⟨source, linked, hTail, hLink, hVal, _, _, _, hExp⟩ :=
    link_ok_of_closed_scalar_accepted hAcc hSupEntries hNoExterns hNoErased hDirect hNoApply
      hClosedScalar hEntriesNd
  have hComp :=
    compileBinaryArtifact_ok_of_closed_scalar_accepted hAcc hSupEntries hNoExterns hNoErased
      hDirect hNoApply hClosedScalar hEntriesNd
  refine ⟨hAcc, hSup, ⟨source, linked, hTail, hLink, hVal, (hExp _ (by simp)).1⟩, ?_⟩
  rcases hComp with ⟨art, hArt, hValA, _, _, _, _, hExpA⟩ | hLarge
  · exact Or.inl ⟨art, hArt, hValA, (hExpA _ (by simp)).1⟩
  · exact Or.inr hLarge

/-! ## Part 5: Formal Counterexamples for Remaining Binary Linker Coverage Gaps

Proves the three remaining gaps discovered by auditing `ResidentLinker.linkModule` and
`ResidentPanicReport.link`:
- **Part 5A (Gap 1a):** `uprojCounterexample_gap` + `binaryBackend_not_covers_current`
  (`bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`)
- **Part 5B (Gap 1b):** `usetCounterexample_gap`
  (`bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`)
- **Part 5C (Gap 3):** `reservedLocalCounterexample_gap`
  (`bugs/FIR-BUG-wasm-none-binary-linker-callsite-reserved-local.md`) -/

private theorem collectRuntimeOps_prepend_no_ops (a b : Array Function)
    (hNoA : ∀ f ∈ a, ∀ i ∈ f.body, NoRuntimeOpInstr i) :
    collectRuntimeOps (a ++ b) = collectRuntimeOps b := by
  unfold collectRuntimeOps collectRuntimeOpsFrom
  dsimp only
  rw [Array.foldl_append, ← Array.foldl_toList, ← Array.foldl_toList]
  have go : ∀ (fs : List Function) (acc : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ f ∈ fs, ∀ i ∈ f.body, NoRuntimeOpInstr i) →
      fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) acc = acc := by
    intro fs acc hfs
    induction fs generalizing acc with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.foldl_cons,
          collectRuntimeOpsFromInstrs_no_ops f.body acc (hfs f List.mem_cons_self)]
        exact ih acc (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
  rw [go a.toList _ (fun f hf => hNoA f (Array.mem_toList_iff.mp hf))]
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hFns : ∀ (fs : List Function) (o : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
      (∀ op, s1.contains op = s2.contains op) →
      (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, s1)).1 =
        (fs.foldl (fun state fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction state) (o, s2)).1 := by
    intro fs
    induction fs with
    | nil => intro o s1 s2 _; rfl
    | cons f rest ih =>
        intro o s1 s2 h
        have hBody : ∀ (xs : List Instruction) (o : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
            (∀ op, s1.contains op = s2.contains op) →
            (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1 =
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).1 ∧
            ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).2.contains op =
              (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2.contains op := by
          have hInstr : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n →
              ∀ (o : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
                (∀ op, s1.contains op = s2.contains op) →
                (collectRuntimeOpsFrom.collectInstruction (o, s1) i).1 =
                  (collectRuntimeOpsFrom.collectInstruction (o, s2) i).1 ∧
                ∀ op, (collectRuntimeOpsFrom.collectInstruction (o, s1) i).2.contains op =
                  (collectRuntimeOpsFrom.collectInstruction (o, s2) i).2.contains op := by
            intro n; induction n with
            | zero => intro i h; cases i <;> simp at h
            | succ k ihN =>
                have goL : ∀ (xs : List Instruction), sizeOf xs ≤ k →
                    ∀ (o : Array RuntimeOp) (s1 s2 : Std.HashSet RuntimeOp),
                      (∀ op, s1.contains op = s2.contains op) →
                      (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1 =
                        (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).1 ∧
                      ∀ op, (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).2.contains op =
                        (xs.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2.contains op := by
                  intro xs; induction xs with
                  | nil => intro _ _ _ _ h; exact ⟨rfl, h⟩
                  | cons x tl ihL =>
                      intro hSz o s1 s2 h
                      have ⟨h1, h2⟩ := ihN x (by simp at hSz; omega) o s1 s2 h
                      have hPair := ihL (by simp at hSz; omega)
                        (collectRuntimeOpsFrom.collectInstruction (o, s1) x).1
                        (collectRuntimeOpsFrom.collectInstruction (o, s1) x).2
                        (collectRuntimeOpsFrom.collectInstruction (o, s2) x).2 h2
                      simp only [List.foldl_cons]
                      rw [show (collectRuntimeOpsFrom.collectInstruction (o, s2) x) =
                          ((collectRuntimeOpsFrom.collectInstruction (o, s1) x).1,
                           (collectRuntimeOpsFrom.collectInstruction (o, s2) x).2) from Prod.ext h1.symm rfl]
                      exact hPair
                intro i hSz o s1 s2 h
                cases i with
                | call t =>
                    cases t with
                    | runtime op =>
                        unfold collectRuntimeOpsFrom.collectInstruction
                        rw [h op]; split
                        · exact ⟨rfl, h⟩
                        · exact ⟨rfl, fun x => by simp [Std.HashSet.contains_insert, h x]⟩
                    | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨rfl, h⟩
                | block _ b => unfold collectRuntimeOpsFrom.collectInstruction; exact goL b (by simp at hSz; omega) o s1 s2 h
                | loop _ b => unfold collectRuntimeOpsFrom.collectInstruction; exact goL b (by simp at hSz; omega) o s1 s2 h
                | ifElse t e =>
                    have ⟨h1, h2⟩ := goL t (by simp at hSz; omega) o s1 s2 h
                    have hP := goL e (by simp at hSz; omega)
                      (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1
                      (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).2
                      (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2 h2
                    unfold collectRuntimeOpsFrom.collectInstruction
                    rw [show (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)) =
                        ((t.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1,
                         (t.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2) from Prod.ext h1.symm rfl]
                    exact hP
                | _ => unfold collectRuntimeOpsFrom.collectInstruction; exact ⟨rfl, h⟩
          intro xs; induction xs with
          | nil => intro _ _ _ h; exact ⟨rfl, h⟩
          | cons x tl ihL =>
              intro o s1 s2 h
              have ⟨h1, h2⟩ := hInstr (sizeOf x) x (Nat.le_refl _) o s1 s2 h
              have hP := ihL
                (collectRuntimeOpsFrom.collectInstruction (o, s1) x).1
                (collectRuntimeOpsFrom.collectInstruction (o, s1) x).2
                (collectRuntimeOpsFrom.collectInstruction (o, s2) x).2 h2
              simp only [List.foldl_cons]
              rw [show (collectRuntimeOpsFrom.collectInstruction (o, s2) x) =
                  ((collectRuntimeOpsFrom.collectInstruction (o, s1) x).1,
                   (collectRuntimeOpsFrom.collectInstruction (o, s2) x).2) from Prod.ext h1.symm rfl]
              exact hP
        have ⟨h1, h2⟩ := hBody f.body o s1 s2 h
        simp only [List.foldl_cons]
        rw [show (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)) =
            ((f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, s1)).1,
             (f.body.foldl collectRuntimeOpsFrom.collectInstruction (o, s2)).2) from Prod.ext h1.symm rfl]
        exact ih _ _ _ h2
  exact hFns b.toList #[] _ _ (fun op => by simp)

private theorem collectRuntimeOps_singleton_of_unique_op {fns : Array Function}
    {f0 : Function} {op : RuntimeOp}
    (hNd : (fns.map (·.name)).toList.Nodup)
    (hMem : f0 ∈ fns)
    (hSingle : collectRuntimeOps #[f0] = #[op])
    (hOtherNo : ∀ f ∈ fns, f ≠ f0 → ∀ i ∈ f.body, NoRuntimeOpInstr i) :
    collectRuntimeOps fns = #[op] := by
  obtain ⟨pre, suf, hSplit⟩ := List.append_of_mem (Array.mem_toList_iff.mpr hMem)
  have hArr : fns = pre.toArray ++ (#[f0] ++ suf.toArray) := by
    apply Array.ext'; simp [hSplit]
  have hNoPre : ∀ f ∈ pre.toArray, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
    intro f hf
    have hfL : f ∈ pre := by simpa using hf
    have hfFns : f ∈ fns := Array.mem_toList_iff.mp (hSplit ▸ List.mem_append.mpr (Or.inl hfL))
    apply hOtherNo f hfFns
    intro hEq; subst hEq
    have hNd' : (pre.map (·.name) ++ f.name :: suf.map (·.name)).Nodup := by
      have hM : (fns.map (·.name)).toList = pre.map (·.name) ++ f.name :: suf.map (·.name) := by
        rw [Array.toList_map, hSplit, List.map_append, List.map_cons]
      exact hM ▸ hNd
    have hDisj := (List.nodup_append.mp hNd').2.2
    exact hDisj f.name (List.mem_map.mpr ⟨f, hfL, rfl⟩) f.name List.mem_cons_self rfl
  have hNoSuf : ∀ f ∈ suf.toArray, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
    intro f hf
    have hfL : f ∈ suf := by simpa using hf
    have hfFns : f ∈ fns := Array.mem_toList_iff.mp (hSplit ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hfL)))
    apply hOtherNo f hfFns
    intro hEq; subst hEq
    have hNd' : (pre.map (·.name) ++ f.name :: suf.map (·.name)).Nodup := by
      have hM : (fns.map (·.name)).toList = pre.map (·.name) ++ f.name :: suf.map (·.name) := by
        rw [Array.toList_map, hSplit, List.map_append, List.map_cons]
      exact hM ▸ hNd
    have hCons := List.nodup_cons.mp (List.nodup_append.mp hNd').2.1
    exact hCons.1 (List.mem_map.mpr ⟨f, hfL, rfl⟩)
  rw [hArr, collectRuntimeOps_prepend_no_ops pre.toArray _ hNoPre,
      collectRuntimeOps_append_no_ops #[f0] suf.toArray hNoSuf, hSingle]

private theorem rlApplyStepsPlanned_plan1_then_tail
    (baseCount : Nat) (m m1 m2 : Fir.Wasm.Module)
    (hP1 : rlApplyPersistentPlan
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters] m = .ok m1)
    (hTail : rlApplyStepsPlanned baseCount
      [.cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] #[] m1 = .ok m2) :
    rlApplyStepsPlanned baseCount
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] #[] m = .ok m2 := by
  simp only [rlApplyStepsPlanned, rlIsTailCallStep, rlRequiresMaterializedBodies,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hTail ⊢
  have hP1Arr : ((((((((((((#[] : Array ResidentLinker.Step).push .getObjTagNatAvailable).push
      .readProjections).push .allocator).push .closureProjections).push .closureMatches).push
      .constructors).push .immediateNaturals).push .partialApplications).push .setters).push
      .increments).push .releases).push .tagSetters =
      #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters] := rfl
  rw [hP1Arr, hP1]; dsimp only; exact hTail

/-! ### Part 5A (Gap 1a): `uproj` Unhandled Runtime Operation & Refutation of Current `Covers` -/

/-- Counterexample for Gap 1a (`bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`):
`main (p : object, borrow := true) : usize := let u : usize := .uproj 0 p; return u`. -/
def uprojCounterexampleDecl : LCNF.Decl .impure :=
  let p : FVarId := ⟨`p⟩
  let u : FVarId := ⟨`u⟩
  let letU : LCNF.LetDecl .impure :=
    { fvarId := u, binderName := `u, type := LCNF.ImpureType.usize, value := .uproj 0 p }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.usize
    params := #[{ fvarId := p, binderName := `p, type := LCNF.ImpureType.object, borrow := true }]
    value := .code (.let letU (.return u))
    inlineAttr? := none }

def uprojCounterexampleProgram : ImpureProgram :=
  { decls := #[uprojCounterexampleDecl] }

def uprojCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram uprojCounterexampleProgram

private theorem uprojCounterexample_accepted :
    Accepted uprojCounterexampleModule `main ∧
    WasmSupported uprojCounterexampleProgram := by
  have hHyg : ImpureHygiene.declHygienic uprojCounterexampleDecl = true := by
    simp [ImpureHygiene.declHygienic, uprojCounterexampleDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      LCNF.ImpureType.usize, LCNF.ImpureType.object]
  have hAcc : Accepted uprojCounterexampleModule `main := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith
    have hMod : Spec.checkModule .bits32 uprojCounterexampleModule = true := by
      have hChk : (Spec.Check.declaration .bits32 .leanC uprojCounterexampleProgram
          uprojCounterexampleDecl).isOk = true := by decide +kernel
      have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC uprojCounterexampleProgram = true := by
        simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
        refine ⟨⟨by decide, ?_⟩, ?_⟩
        · rw [Array.all_eq_true']; intro d hd
          simp only [uprojCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hHyg
        · rw [Array.all_eq_true']; intro d hd
          simp only [uprojCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hChk
      simp only [Spec.checkModule, uprojCounterexampleModule, Spec.Module.ofProgram, hTyped,
        Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
      rw [Array.all_eq_true']; intro d hd
      simp only [uprojCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide +kernel
    rw [hMod]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCert : (Spec.RC.certify true .bits32 uprojCounterexampleModule `main).isOk = true := by decide +kernel
    cases hC : Spec.RC.certify true .bits32 uprojCounterexampleModule `main with
    | ok _ => rfl
    | error _ => simp [hC, Except.isOk, Except.toBool] at hCert
  have hWasmSup : WasmSupported uprojCounterexampleProgram := by
    unfold WasmSupported supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    simp only [uprojCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    simp only [supportedDecl, hHyg]
    decide +kernel
  exact ⟨hAcc, hWasmSup⟩

/-- **Part 5A (Gap 1a — Formal Counterexample: Unhandled `RuntimeOp.usizeProj`):**
`uprojCounterexampleModule` satisfies `Accepted`, `(binaryBackend lookupExport).Supported`,
`NoErasedCachedCalls`, `DirectErasedJumpsProgram`, and `NoApplyNameCollision`, yet
`ResidentPanicReport.link` and `compileBinaryArtifact` fail with
`Source.CompileError.manifest "resident linker left 1 function import(s)"`.
Tracked in `bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`. -/
theorem uprojCounterexample_gap {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted uprojCounterexampleModule `main ∧
    (binaryBackend lookupExport).Supported uprojCounterexampleModule.program #[`main] ∧
    NoErasedCachedCalls uprojCounterexampleModule.program ∧
    DirectErasedJumpsProgram uprojCounterexampleModule.program ∧
    NoApplyNameCollision uprojCounterexampleModule.program ∧
    let err : ResidentPanicReport.Error :=
      .linker (.manifest "resident linker left 1 function import(s)")
    (∃ lowered,
      lowerWithTailCalls uprojCounterexampleModule.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
          (#[`main].map binaryName))
        (BinaryNames.prepare lowered) = .error err) ∧
    compileBinaryArtifact uprojCounterexampleModule.program #[`main] = .error (reprStr err) := by
  have ⟨hAcc, hWasmSup⟩ := uprojCounterexample_accepted
  have hSupEntries : SupportedEntries uprojCounterexampleModule.program #[`main] := by
    refine ⟨hWasmSup, by simp, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨uprojCounterexampleDecl,
      by simp [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram],
      rfl, _, rfl⟩
  have hResExt : ∀ d ∈ uprojCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → residentExtern d = true := by
    intro d hd attr hExt
    simp only [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hNoPanic : ∀ d ∈ uprojCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → d.name ≠ `panicCore := by
    intro d hd attr hExt
    simp only [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hSup : (binaryBackend lookupExport).Supported uprojCounterexampleModule.program #[`main] :=
    ⟨hSupEntries, hResExt⟩
  have hNoErased : NoErasedCachedCalls uprojCounterexampleModule.program := by
    intro d hd _ _
    have hCache : cachedDeclarationNames uprojCounterexampleProgram = #[] := by decide +kernel
    change d ∈ cachedDeclarationNames uprojCounterexampleProgram at hd
    rw [hCache] at hd; simp at hd
  have hDirect : DirectErasedJumpsProgram uprojCounterexampleModule.program := by
    intro d hd
    simp only [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    intro locals _
    simp [DirectErasedJumpsCode]
    split <;> trivial
  have hNoApply : NoApplyNameCollision uprojCounterexampleModule.program := by
    intro d hd
    simp only [uprojCounterexampleModule, Spec.Module.ofProgram, uprojCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; rfl
  obtain ⟨raw, lowered, installed, _, hLow, hTail, hInst, hValI, _, _, _, _⟩ :=
    installFunctions_and_route_ok_of_accepted hAcc hSupEntries hResExt hNoPanic hNoErased hDirect hNoApply
  let op : RuntimeOp := .usizeProj 0
  let fn : Function := {
    name := `main
    params := #[(⟨`p⟩, .object)]
    results := #[.usize]
    locals := #[(⟨`u⟩, .usize)]
    body := [.localGet ⟨`p⟩, .call (.runtime op), .localSet ⟨`u⟩, .localGet ⟨`u⟩, .ret] }
  let rawC : Fir.Wasm.Module := {
    imports := #[Fir.Wasm.runtimeImport 0 op]
    functions := #[fn]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := #[op] }
  have hLowC : Fir.Wasm.lower uprojCounterexampleModule.program = .ok rawC := by
    change Fir.Wasm.lower uprojCounterexampleProgram = .ok rawC
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨#[fn], #[], ?_, ?_, ?_, ?_, ?_⟩
    · have hDecl : lowerDeclWithClosureCandidates uprojCounterexampleProgram #[] none
          uprojCounterexampleDecl = .ok (some fn) := by
        exact gcLowerDeclCodeEq
          (code := .let { fvarId := ⟨`u⟩, binderName := `u, type := LCNF.ImpureType.usize,
                          value := .uproj 0 ⟨`p⟩ } (.return ⟨`u⟩))
          (params := [(⟨`p⟩, .object)])
          (collected := [(⟨`u⟩, .usize)])
          (refined := [(⟨`u⟩, .usize)])
          (resKind := .usize)
          rfl rfl
          (by
            have h1 : checkedAbiKind LCNF.ImpureType.usize = .ok .usize := rfl
            simp only [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
              letValueKind, h1, Bind.bind, Except.bind, pure, Except.pure]
            rfl)
          (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
            applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure]; rfl)
          (by unfold compileCode finishCompileResult
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; rfl)
          rfl
      have hCache : cachedDeclarationNames uprojCounterexampleProgram = #[] := by decide +kernel
      dsimp only [Option.map]
      rw [hCache]
      change Array.filterMapM _ ([uprojCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [hDecl, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · change Array.filterMapM _ ([uprojCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [Fir.Wasm.externalDeclarationRow, uprojCounterexampleDecl, pure, Except.pure,
        Bind.bind, Except.bind, Functor.map, Except.map]
    · intro f hf
      simp [Fir.Wasm.applyFunctions, fn, op, Instruction.applyCountCode, Instruction.applyCount] at hf
    · intro o ho
      have hOps1 : collectRuntimeOps #[fn] = #[op] := by
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          fn, op]
      have hApp0 : applyFunctions uprojCounterexampleProgram uprojCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, op, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, hOps1,
        List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; rfl
    · have hOps1 : collectRuntimeOps #[fn] = #[op] := by
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          fn, op]
      have hApp0 : applyFunctions uprojCounterexampleProgram uprojCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, op, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, Fir.Wasm.loweredModule,
        hOps1, Array.append_empty]
      have hCache : cachedDeclarationNames uprojCounterexampleProgram = #[] := by decide +kernel
      have hCD : collectClosureDispatch #[op] = #[] := by
        unfold collectClosureDispatch; rw [← Array.foldl_toList]; simp [op, RuntimeOp.closureTarget?]
      have hCDs : collectClosureDescriptors #[op] = #[] := by
        unfold collectClosureDescriptors; rw [← Array.foldl_toList]; simp [op, RuntimeOp.closureDescriptor?]
      have hImpMap : #[op].mapIdx Fir.Wasm.runtimeImport = #[Fir.Wasm.runtimeImport 0 op] := rfl
      have hExpMap : #[fn].map (·.name) = #[`main] := by simp [fn]
      simp only [hCache, hCD, hCDs, hImpMap, hExpMap, rawC]
  have hRawEq : raw = rawC := Except.ok.inj (hLow.symm.trans hLowC)
  subst hRawEq
  have hNoSelfFn : ∀ i ∈ fn.body, NoDirectSelfCall fn.name i := by
    intro i hi
    simp only [fn, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoDirectSelfCall]
  have hLowEq : lowered = rawC := by
    have ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff uprojCounterexampleModule.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = rawC := Except.ok.inj (hL'.symm.trans hLowC)
    have hT2 := Coverage.lowerWithTailCalls_eq_of_valid hLowC (hEqR ▸ hVR')
    have hEqL := Except.ok.inj (hTail.symm.trans hT2)
    rw [hEqL]
    have hMap1 : rawC.functions.map (fun f => (TailCall.rewriteFunction f).1) = rawC.functions := by
      apply Array.ext'
      simp only [rawC, Array.toList_map, List.map_cons, List.map_nil,
        tailCall_rewriteFunction_eq_of_no_self fn hNoSelfFn]
    simp [hMap1]
  subst hLowEq
  have hPrepId : BinaryNames.prepare rawC = rawC := by
    unfold BinaryNames.prepare
    have hTbl : bnTable rawC = {} := by
      unfold bnTable
      rw [← Array.foldl_toList]
      simp only [rawC, fn, List.foldl_cons, List.foldl_nil, bnRegister, main_binaryPlain, ↓reduceIte]
    have hPl : rawC.functions.all bnFunctionLocalsPlain = true := by
      simp [rawC, fn, bnFunctionLocalsPlain, bnInstrsLocalsPlain,
        p_binaryLocalPlain, u_binaryLocalPlain]
    simp [hTbl, hPl]
  let instC : Fir.Wasm.Module := {
    rawC with
    functions := #[fn, ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := #[`main, ResidentPanicReport.resetName]
    memory := some ResidentRuntime.residentMemory }
  have hInstEq : installed = instC := by
    have hValR : Fir.Wasm.validateModule rawC = .ok () := by
      obtain ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff uprojCounterexampleModule.program).mp ⟨rawC, hTail⟩
      exact (Except.ok.inj (hL'.symm.trans hLowC)) ▸ hVR'
    have hI2 := (installFunctions_ok_of_valid_no_panic hValR rfl rfl
      (fun imp himp => by
        simp only [rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at himp
        subst himp; simp [Fir.Wasm.runtimeImport, Import.declaration?])
      (fun imp himp => by
        simp only [rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at himp
        subst himp; simp [Fir.Wasm.runtimeImport, Import.declaration?])
      (fun f hf => by
        simp only [rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf; exact ⟨by decide, by decide, by decide⟩)
      (fun e he => by
        simp only [rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact simple_name_toString_ne_memory "main" (by decide))).1
    rw [hPrepId] at hInst
    exact congrArg Prod.fst (Except.ok.inj (hInst.symm.trans hI2))
  subst hInstEq
  have hMainBin : binaryName `main = `main := by unfold binaryName; rw [main_binaryPlain]; rfl
  let policy := ResidentLinker.closedApplicationAvailablePolicy rawC (#[`main].map binaryName)
  let rprPolicy : ResidentLinker.Policy :=
    { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) }
  let pubExports : Array Name :=
    (#[`main].map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  have hPubExportsLit : pubExports =
      #[`main, ResidentAllocator.frontierName, ResidentAllocator.setFrontierName,
        ResidentAllocator.rewindName, ResidentAllocator.allocateName,
        ResidentPanicReport.resetName] := by
    simp [pubExports, ResidentLinker.allocatorExports, hMainBin]
  have hValPol : rlValidatePolicy rprPolicy = .ok () :=
    validatePolicy_closedApplicationAvailable_ok rawC (by simp)
  have hStepsList : rprPolicy.steps.toList =
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
      ResidentLinker.closedApplicationFamilySteps, rawC, op]
  have hRewEmpty : rlAvailableCallSiteRewrites rprPolicy.steps instC = #[] := by
    unfold rlAvailableCallSiteRewrites
    have hNoExt : instC.imports.filterMap (·.declaration?) = #[] := by
      simp [instC, rawC, Fir.Wasm.runtimeImport, Import.declaration?]
    rw [hNoExt, Array.filter_eq_empty_iff]
    intro r hr
    obtain ⟨s, _, hrIn⟩ := Array.mem_flatMap.mp hr
    have hT := Array.all_eq_true'.mp (callSiteRewritesForStep_runtime_getTag s) r hrIn
    cases hRT : r.target with
    | runtime ro =>
        rw [hRT] at hT
        have hRoEq : ro = .getTag := beq_iff_eq.mp hT
        subst hRoEq
        simp [instC, rawC, op]
    | declaration d =>
        simp
  have hRefineId : instC.functions.map (ResidentCallSite.refineFunctionLocals #[]) = instC.functions := by
    apply Array.ext'; rw [Array.toList_map]
    exact list_map_eq_self_of_forall _ _ (fun f _ => refineFunctionLocals_empty f)
  have hOpsInst : collectRuntimeOps instC.functions = #[op] := by
    have hFn1 : collectRuntimeOps #[fn] = #[op] := by
      simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn, op]
    change collectRuntimeOps (#[fn] ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]) = #[op]
    rw [collectRuntimeOps_append_no_ops #[fn] _ (fun f hf => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact appendFunction_no_runtime_ops
      · exact resetFunction_no_runtime_ops)]
    exact hFn1
  have hSpecId : ResidentRelease.specializeCheckedDecrements instC = instC := by
    unfold ResidentRelease.specializeCheckedDecrements
    have hFns : instC.functions.map ResidentRelease.specializeCheckedDecrementFunction = instC.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      unfold ResidentRelease.specializeCheckedDecrementFunction
      have hBody : rrSpecDecInstrs (f.params.toList ++ f.locals.toList) f.body = f.body := by
        apply specializeCheckedDecrementInstructions_no_dec
        simp only [instC, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · intro i hi; simp only [fn, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoCheckedDecInstr, op]
        · exact appendFunction_no_checked_dec
        · exact resetFunction_no_checked_dec
      rw [hBody]
    simp only [hFns, hOpsInst]
    rfl
  have hSTC : rlSourceTailCalls rprPolicy.steps instC = .ok instC := by
    change rlSourceTailCalls (closedReportPolicy rawC #[`main]).steps instC = .ok instC
    rw [sourceTailCalls_closedApplicationAvailable_ok rawC instC #[`main]]
    have hNoTC : instC.functions.map (fun f => (TailCall.rewriteFunction f).1) = instC.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      apply tailCall_rewriteFunction_eq_of_no_self
      simp only [instC, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact hNoSelfFn
      · exact appendFunction_no_self_call
      · exact resetFunction_no_self_call
    rw [hNoTC]
  have hUnhandledOp : UnhandledOp op := by
    unfold UnhandledOp
    refine ⟨(fun h => by simp [op] at h), (fun h => by simp [op] at h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [op, rsbRuntimeName?], by simp [op, rfRuntimeName?], rfl, by simp [op, rrIsClosureAppOp]⟩
  have hInstNoProbe : ∀ f ∈ instC.functions, f.name ≠ rlRewriteProbeName := by
    intro f hf
    simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  have hInstFnDisj : ∀ f ∈ instC.functions, f.name ∉ residentInstalledHelperNames.toList := by
    intro f hf
    simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
    · exact residentInstalledHelperNames_facts.2.2.1
    · exact residentInstalledHelperNames_facts.2.2.2.1
  have hInstExpDisj : ∀ e ∈ instC.exports, e ∉ residentInstalledHelperNames.toList := by
    intro e he
    simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
    · exact residentInstalledHelperNames_facts.2.2.2.1
  have hPlan1 := plan1_persistent_unhandled_ops instC #[op] rfl rfl hOpsInst rfl rfl rfl rfl
    (fun o ho => by simp at ho; subst ho; exact hUnhandledOp)
    hInstNoProbe hInstFnDisj hInstExpDisj
  let m1 : Fir.Wasm.Module := {
    instC with
    functions := instC.functions ++ plan1Helpers
    exports := instC.exports ++ ResidentAllocator.helperNames
    globals := #[rprHeapStartGlobal]
    memory := some ResidentRuntime.residentMemory }
  have hM1ExpDisj : ∀ e ∈ m1.exports,
      e ∉ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
    intro e he
    simp only [m1, Array.mem_append] at he
    rcases he with hOld | hAlloc
    · intro hIn
      apply hInstExpDisj e hOld
      simp only [residentInstalledHelperNames, Array.toList_append, List.mem_append] at hIn ⊢
      rcases hIn with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · have hAll : (ResidentAllocator.helperNames.toList.all fun x =>
          !(ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList.contains x) = true := by
        rw [Array.toList_append, rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]; decide +kernel
      intro hIn
      have h := List.all_eq_true.mp hAll e (Array.mem_toList_iff.mpr hAlloc)
      rw [List.contains_iff_mem.mpr hIn] at h; cases h
  obtain ⟨m2, extraHelpers, hTailPlan, hM2Fns, hExtraNames0, hExtraAlloc, _, hExtraInv,
      hM2Imp, hM2Ops, hM2Init, hM2Glob, hM2Mem, hM2Data, hM2CDs, hM2CD, hM2ExpKeep⟩ :=
    plan2_and_tail_unhandled_ops instC.functions #[] m1 #[op]
      (by simp [m1, plan1Helpers]) rfl rfl hOpsInst rfl rfl rfl
      (fun o ho => by simp at ho; subst ho; exact hUnhandledOp)
      hInstNoProbe hInstFnDisj hM1ExpDisj ⟨by simp, fun _ h => by simp at h⟩
  have hExtraNames :
      (extraHelpers.map (·.name)).toList.Nodup ∧
      ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔ nm ∈ residentInstalledHelperNames.toList :=
    ⟨hExtraNames0.1, fun nm => by simpa using hExtraNames0.2 nm⟩
  have hStepsPlannedOk : rlApplyStepsPlanned instC.functions.size rprPolicy.steps.toList #[] instC =
      .ok m2 := by
    rw [hStepsList]
    exact rlApplyStepsPlanned_plan1_then_tail instC.functions.size instC m1 m2 hPlan1 hTailPlan
  -- Prune `m2` to `pubExports` using `pruneToExports_false_ok_of_runtime_only`
  let S : Name → Prop := fun nm => nm ∈ pubExports
  have hInstFnNd : (instC.functions.map (·.name)).toList.Nodup := by
    rw [Array.toList_map]
    simp only [instC, List.map_cons, List.map_nil, fn,
      ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction]
    decide
  have hM2FnNd : (m2.functions.map (·.name)).toList.Nodup := by
    rw [hM2Fns, Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨hInstFnNd, hExtraNames.1, fun x hx y hy hEq => ?_⟩
    subst hEq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hx)
    exact hInstFnDisj f (Array.mem_toList_iff.mp hf) ((hExtraNames.2 f.name).mp hy)
  have hInstCallsNil : ∀ f ∈ instC.functions, rdcFunctionCalls f [] = [] := by
    intro f hf
    simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · simp [rdcFunctionCalls, rdcInstructionCalls, fn]
    · decide +kernel
    · decide +kernel
  have hExpSubM2 : ∀ e ∈ pubExports, e ∈ m2.exports := by
    intro e he
    apply hM2ExpKeep e
    rw [hPubExportsLit] at he
    simp only [m1, instC, Array.mem_append, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inl (Or.inr rfl)
  have hExpDefM2 : ∀ e ∈ pubExports, e ∈ m2.functions.map (·.name) := by
    intro e he
    rw [hM2Fns, Array.map_append, Array.mem_append]
    rw [hPubExportsLit] at he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact Array.mem_map.mpr ⟨fn, by simp [instC], rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.2.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.2.2, rfl⟩
    · left; exact Array.mem_map.mpr ⟨ResidentPanicReport.resetFunction floorReportDescriptor,
        by simp [instC], rfl⟩
  have hCallsDefM2 : ∀ f ∈ m2.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m2.functions.map (·.name) := by
    intro f hf c hc
    rw [hM2Fns, Array.mem_append] at hf
    rw [hM2Fns, Array.map_append, Array.mem_append]
    rcases hf with hU | hEx
    · rw [hInstCallsNil f hU] at hc; cases hc
    · right
      have hSub := rdcFunctionCalls_subset_of_callsInList residentInstalledHelperNames.toList f
        (hExtraInv f hEx).2 c hc
      exact Array.mem_toList_iff.mp (Array.toList_map ▸ (hExtraNames.2 c).mpr hSub)
  have hSFnM2 : ∀ f ∈ m2.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c := by
    intro f hf hSf c hc
    rw [hM2Fns, Array.mem_append] at hf
    rcases hf with hU | hEx
    · rw [hInstCallsNil f hU] at hc; cases hc
    · have hEqOneOf4 : f = ResidentAllocator.frontierFunction 0 ∨
          f = ResidentAllocator.setFrontierFunction 0 ∨
          f = ResidentAllocator.rewindFunction 0 ∨
          f = ResidentAllocator.allocateFunction 0 := by
        have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
          fun g hg hNm => fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
        change f.name ∈ pubExports at hSf
        rw [hPubExportsLit] at hSf
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hSf
        rcases hSf with h1 | h2 | h3 | h4 | h5 | h6
        · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
          rw [h1, residentInstalledHelperNames_eq_lit] at hInR
          exact absurd hInR (by decide +kernel)
        · exact Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h2.symm))
        · exact Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h3.symm)))
        · exact Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h4.symm))))
        · exact Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h5.symm))))
        · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
          exact absurd (h6 ▸ hInR) residentInstalledHelperNames_facts.2.2.2.1
      rcases hEqOneOf4 with rfl | rfl | rfl | rfl
      · rw [plan1Helpers_facts.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.2] at hc; cases hc
  obtain ⟨pruned, hPruneOk, hPrunedExp, hPrunedOpsEq, hPrunedImpEq, hPrunedInit,
      hPrunedMem, hPrunedGlob, hPrunedData, hPrunedFnsSub, hPrunedExpSurv, _,
      hPrunedFnNd, hPrunedCDs, hPrunedCD⟩ :=
    pruneToExports_false_ok_of_runtime_only S
      (by rw [hM2Imp]; simp [Fir.Wasm.runtimeImport, Import.operation?])
      (by rw [hM2Imp]; simp [Fir.Wasm.runtimeImport, Import.declaration?])
      hM2Init hM2FnNd hExpSubM2 hExpDefM2 hCallsDefM2 (fun _ he => he) hSFnM2
  have hPrunedClassify : ∀ f ∈ pruned.functions,
      f = fn ∨
      f = ResidentPanicReport.resetFunction floorReportDescriptor ∨
      f = ResidentAllocator.frontierFunction 0 ∨
      f = ResidentAllocator.setFrontierFunction 0 ∨
      f = ResidentAllocator.rewindFunction 0 ∨
      f = ResidentAllocator.allocateFunction 0 := by
    intro f hf
    obtain ⟨hInM2, hSf⟩ := hPrunedFnsSub f hf
    rw [hM2Fns, Array.mem_append] at hInM2
    change f.name ∈ pubExports at hSf
    rw [hPubExportsLit] at hSf
    rcases hInM2 with hU | hEx
    · simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hSf
        rcases hSf with h | h | h | h | h | h <;> exact absurd h (by decide)
      · exact Or.inr (Or.inl rfl)
    · have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
        fun g hg hNm => fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hSf
      rcases hSf with h1 | h2 | h3 | h4 | h5 | h6
      · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
        rw [h1, residentInstalledHelperNames_eq_lit] at hInR
        exact absurd hInR (by decide +kernel)
      · exact Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h2.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h3.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h4.symm))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h5.symm))))))
      · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
        exact absurd (h6 ▸ hInR) residentInstalledHelperNames_facts.2.2.2.1
  have hFnInPruned : fn ∈ pruned.functions := by
    obtain ⟨g, hg, hNm⟩ := hPrunedExpSurv `main (by rw [hPubExportsLit]; simp)
    have hEq : g = fn := fn_eq_of_name_eq_of_nodup hM2FnNd (hPrunedFnsSub g hg).1
      (by rw [hM2Fns, Array.mem_append]; left; simp [instC]) hNm
    exact hEq ▸ hg
  have hPrunedCollectOps : collectRuntimeOps pruned.functions = #[op] := by
    apply collectRuntimeOps_singleton_of_unique_op hPrunedFnNd hFnInPruned
      (by simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn, op])
    intro f hf hNe
    rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hNe
    · exact resetFunction_no_runtime_ops
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _
        (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (Array.mem_toList_iff.mpr plan1Helpers_facts.2.2.2.2.1.1)) i hi
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _
        (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (Array.mem_toList_iff.mpr plan1Helpers_facts.2.2.2.2.1.2.1)) i hi
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _
        (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (Array.mem_toList_iff.mpr plan1Helpers_facts.2.2.2.2.1.2.2.1)) i hi
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _
        (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (Array.mem_toList_iff.mpr plan1Helpers_facts.2.2.2.2.1.2.2.2)) i hi
  have hPrunedOps : pruned.runtimeOperations = #[op] := hPrunedOpsEq.trans hPrunedCollectOps
  have hPrunedImp : pruned.imports = #[Fir.Wasm.runtimeImport 0 op] := by
    rw [hPrunedImpEq, hPrunedCollectOps]; rfl
  have hPrunedMemEq : pruned.memory = some ResidentRuntime.residentMemory := hPrunedMem.trans hM2Mem
  have hPrunedGlobEq : pruned.globals = #[rprHeapStartGlobal] := hPrunedGlob.trans hM2Glob
  have hPrunedDataEq : pruned.dataSegments = #[] := hPrunedData.trans hM2Data
  have hValPruned : Fir.Wasm.validateModule pruned = .ok () := by
    apply validateModule_ok_of_parts
    · exact hPrunedFnNd
    · simp [hPrunedCD, hM2CD, m1, instC, rawC]
    · simp [hPrunedCDs, hM2CDs, m1, instC, rawC]
    · intro o ho; rw [hPrunedOps] at ho; simp at ho; subst ho; simp [op, RuntimeOp.closureTarget?, RuntimeOp.closureDescriptor?]
    · simp [hPrunedOps, hPrunedCollectOps, runtimeOperationsCover]
    · intro o ho; rw [hPrunedOps] at ho; simp at ho; subst ho; rfl
    · intro o ho; rw [hPrunedOps] at ho; simp at ho; subst ho; rfl
    · rw [hPrunedImp, hPrunedOps]; rfl
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simpa [Fir.Wasm.runtimeImport, Import.declaration?] using hPrunedFnNd
    · rw [hPrunedExp, hPubExportsLit]; decide
    · intro e he
      rw [hPrunedExp] at he
      obtain ⟨f, hf, hNm⟩ := hPrunedExpSurv e he
      exact Array.mem_map.mpr ⟨f, hf, hNm⟩
    · rw [hPrunedMemEq]
      refine ⟨by decide, (fun _ h => by cases h), ?_, by rw [hPrunedDataEq]; intro d hd; simp at hd⟩
      intro expName hEN e he
      have hENEq : expName = "memory" := by simpa [ResidentRuntime.residentMemory] using hEN.symm
      subst hENEq
      rw [hPrunedExp, hPubExportsLit] at he
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact simple_name_toString_ne_memory _ (by decide)
    · rw [hPrunedInit]; simp
    · intro init hinit; rw [hPrunedInit] at hinit; simp at hinit
    · simp [Module.lazyCacheInitializersValid, hPrunedInit, listAllUnique]
    · intro g hg; rw [hPrunedGlobEq] at hg
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; rfl
    · have hPrunedMemSome : pruned.memory.isSome = true := by rw [hPrunedMemEq]; rfl
      have hPrunedGlob0 : pruned.globalKinds[0]? = some .uint32 := by
        simp [Module.globalKinds, Module.cacheGlobalKinds, hPrunedInit, hPrunedGlobEq]; rfl
      intro f hf
      rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl
      · refine validateFunction_ok_of_nodup pruned fn (by simp [fn]) (by simp [fn, collectLabels, collectLabelsInstruction])
          { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
        have hSig : (validationContext pruned.checkIndex pruned fn).callSignature? (.runtime op) =
            some op.signature := by
          simp only [validationContext, CheckContext.callSignature?, CheckIndex.callSignature?,
            Module.checkIndex, hPrunedImp]
          rw [← Array.foldl_toList]
          simp [Fir.Wasm.runtimeImport, Import.operation?, op]
        have hLocNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup := by simp [fn]
        have hLocP : (validationContext pruned.checkIndex pruned fn).localKind? ⟨`p⟩ = some .object :=
          validationContext_localKind_of_nodup pruned.checkIndex pruned fn [] hLocNd (⟨`p⟩, .object) (by simp [fn])
        have hLocU : (validationContext pruned.checkIndex pruned fn).localKind? ⟨`u⟩ = some .usize :=
          validationContext_localKind_of_nodup pruned.checkIndex pruned fn [] hLocNd (⟨`u⟩, .usize) (by simp [fn])
        have hFnRes : (validationContext pruned.checkIndex pruned fn).function.results = #[.usize] := rfl
        simp [fn, op, hFnRes, checkInstructions_cons, checkInstructions_nil, checkInstruction,
          hLocP, hLocU, hSig, RuntimeOp.signature, AbiKind.refines,           popKinds, stackMatches, Bind.bind, Except.bind,
          pure, Except.pure, Option.mapM, Option.map, Functor.map, Except.map]
      · exact validateFunction_resetFunction hPrunedMemSome
      · exact validateFunction_frontierFunction hPrunedGlob0
      · exact validateFunction_setFrontierFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_rewindFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_allocateFunction hPrunedMemSome hPrunedGlob0
  have hPostCondErr : rlCheckPostconditions rprPolicy pruned =
      .error (.manifest "resident linker left 1 function import(s)") := by
    unfold rlCheckPostconditions
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      hValPruned, hPrunedMemEq, hPrunedImp, hMainBin,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    rfl
  have hLinkModErr : ResidentLinker.linkModule rprPolicy instC =
      .error (.manifest "resident linker left 1 function import(s)") := by
    unfold ResidentLinker.linkModule
    rw [hValPol]; simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hValI]
    change (CachedExport.route instC pubExports |>.mapError Source.CompileError.manifest) >>= (fun mod => _) = _
    rw [route_empty_initializers (m := instC) rfl]
    simp only [Except.mapError, Bind.bind, Except.bind]
    rw [hRewEmpty]
    have hVR : ResidentCallSite.validateRewrites #[] instC = .ok () := rfl
    rw [hVR]; simp only [hRefineId]
    have hRelIn : rprPolicy.steps.contains .releases = true := by
      rw [← Array.contains_toList, hStepsList]; decide
    rw [hRelIn]; simp only [↓reduceIte]
    have hModId : ({ instC with functions := instC.functions } : Fir.Wasm.Module) = instC := rfl
    rw [hModId, hSpecId, hSTC]; dsimp only
    rw [hValI]
    have hValEach : rprPolicy.validateEachStep = false := rfl
    rw [hValEach]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hStepsPlannedOk]; dsimp only
    have hPub : rprPolicy.publicExports = some pubExports := rfl
    rw [hPub]; dsimp only
    unfold rlTransform; dsimp only; rw [hPruneOk]
    simp only [Except.mapError]
    rw [hPostCondErr]
  have hLinkErr : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare rawC) (#[`main].map binaryName))
      (BinaryNames.prepare rawC) =
      .error (.linker (.manifest "resident linker left 1 function import(s)")) := by
    unfold ResidentPanicReport.link
    rw [hPrepId] at hInst ⊢
    rw [hInst]; simp only [Bind.bind, Except.bind]
    have hPolEq : ({ policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } :
        ResidentLinker.Policy) = rprPolicy := rfl
    rw [hPolEq, hLinkModErr]; rfl
  exact ⟨hAcc, hSup, hNoErased, hDirect, hNoApply, ⟨rawC, hTail, hLinkErr⟩,
    compileBinaryArtifact_error_of_link_error hTail hLinkErr⟩

/-- **Refutation of `Covers (binaryBackend lookupExport)` on the current compiler:**
Directly follows from `uprojCounterexample_gap` (`uprojCounterexampleModule` satisfies
`Accepted`, `(binaryBackend lookupExport).Supported`, and `` `main ∈ #[`main] ``, yet
`compileBinaryArtifact` fails with `Source.CompileError.manifest "resident linker left 1 function import(s)"`).
The single `hReprNe` hypothesis isolates Lean's opaque `partial def Std.Format.be` inside
`reprStr` so the theorem stays 100% within standard axioms (`[propext, Classical.choice, Quot.sound]`). -/
theorem binaryBackend_not_covers_current {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi))
    (hReprNe :
      reprStr (ResidentPanicReport.Error.linker (.manifest "resident linker left 1 function import(s)")) ≠
      binaryTooLargeError) :
    ¬ Covers (binaryBackend lookupExport) := by
  intro hCov
  obtain ⟨hAcc, hSup, _, _, _, _, hCompErr⟩ := uprojCounterexample_gap lookupExport
  rcases hCov uprojCounterexampleModule `main #[`main] hAcc hSup (by simp) with
    ⟨art, _⟩ | ⟨e, hErr, hLarge⟩
  · have hOk := art.compiled
    simp only [binaryBackend, hCompErr, Bind.bind, Except.bind] at hOk
    cases hOk
  · have hEq : reprStr (ResidentPanicReport.Error.linker
        (.manifest "resident linker left 1 function import(s)")) = e :=
      Except.error.inj (by simpa [binaryBackend, hCompErr, Bind.bind, Except.bind] using hErr)
    change e = binaryTooLargeError at hLarge
    exact hReprNe (hEq.trans hLarge)

/-! ### Part 5B (Gap 1b): `uset` Unhandled Runtime Operation -/

/-- Counterexample for Gap 1b (`bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`):
`main (u : usize) : object := let p : object := .ctor BoxU.mk #[]; .uset p 0 u (return p)`. -/
def usetCounterexampleDecl : LCNF.Decl .impure :=
  let u : FVarId := ⟨`u⟩
  let p : FVarId := ⟨`p⟩
  let info : LCNF.CtorInfo := ⟨`BoxU.mk, 0, 0, 1, 0⟩
  let letP : LCNF.LetDecl .impure :=
    { fvarId := p, binderName := `p, type := LCNF.ImpureType.object, value := .ctor info #[] }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.object
    params := #[{ fvarId := u, binderName := `u, type := LCNF.ImpureType.usize, borrow := false }]
    value := .code (.let letP (.uset p 0 u (.return p)))
    inlineAttr? := none }

def usetCounterexampleProgram : ImpureProgram :=
  { decls := #[usetCounterexampleDecl] }

def usetCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram usetCounterexampleProgram

private def usetBoxCtorOp : RuntimeOp :=
  .allocCtor ⟨`BoxU.mk, 0, 0, 1, 0⟩ #[] .object

private def usetCtorFn : Function :=
  match ResidentConstructor.constructorFunction 0 usetBoxCtorOp with
  | .ok f => f
  | .error _ => { name := `fir_alloc_ctor_0, params := #[], results := #[], locals := #[], body := [] }

private theorem usetCtorFn_ok : ResidentConstructor.constructorFunction 0 usetBoxCtorOp = .ok usetCtorFn := by
  unfold usetCtorFn
  have hOk : (ResidentConstructor.constructorFunction 0 usetBoxCtorOp).isOk = true := by decide +kernel
  cases h : ResidentConstructor.constructorFunction 0 usetBoxCtorOp with
  | ok f => rfl
  | error e => simp [h, Except.isOk, Except.toBool] at hOk

private theorem usetCtorFn_facts :
    usetCtorFn.name = `fir_alloc_ctor_0 ∧
    usetCtorFn.params = #[] ∧
    usetCtorFn.results = #[.object] ∧
    usetCtorFn.name ≠ rlRewriteProbeName ∧
    usetCtorFn.name ∉ residentInstalledHelperNames.toList ∧
    noRtListBool usetCtorFn.body = true ∧
    callsInList residentInstalledHelperNames.toList usetCtorFn.body = true ∧
    (∀ i ∈ usetCtorFn.body, NoDirectSelfCall usetCtorFn.name i) ∧
    (∀ i ∈ usetCtorFn.body, NoCheckedDecInstr i) ∧
    rdcFunctionCalls usetCtorFn [] = [ResidentAllocator.allocateName] := by
  have hNoSelf : ∀ i ∈ usetCtorFn.body, NoDirectSelfCall usetCtorFn.name i := by
    have hC : usetCtorFn.body.all (fun i =>
        match i with
        | .call (.declaration n) => n != usetCtorFn.name
        | .block _ _ | .loop _ _ | .ifElse _ _ => false
        | _ => true) = true := by decide +kernel
    intro i hi
    have hi' := List.all_eq_true.mp hC i hi
    cases i with
    | call t => cases t <;> simp [NoDirectSelfCall] at hi' ⊢; exact hi'
    | block _ _ | loop _ _ | ifElse _ _ => simp at hi'
    | _ => simp [NoDirectSelfCall]
  have hNoCD : ∀ i ∈ usetCtorFn.body, NoCheckedDecInstr i :=
    fun i hi => noCheckedDecInstr_of_noRuntimeOpInstr (sizeOf i) i (Nat.le_refl _)
      (noRuntimeOpInstr_of_noRtListBool usetCtorFn.body (by decide +kernel) i hi)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by rw [residentInstalledHelperNames_eq_lit]; decide +kernel,
    by decide +kernel,
    by rw [residentInstalledHelperNames_eq_lit]; decide +kernel,
    hNoSelf, hNoCD, by decide +kernel⟩

private def checkCtorHelperStep (stack? : Option (List AbiKind)) : Instruction → Option (Option (List AbiKind))
  | .i32Const kind _ =>
      if kind.valueType == .i32 then some (stack?.map (· ++ [kind])) else none
  | .localGet fv =>
      if fv == ⟨`address⟩ then some (stack?.map (· ++ [.uint32])) else none
  | .localSet fv =>
      if fv == ⟨`address⟩ then
        match stack? with
        | none => some none
        | some s =>
            if s.length < 1 then none
            else
              let r := s.take (s.length - 1)
              let o := s.drop (s.length - 1)
              if o.length == 1 && (o[0]?.map (·.refines .uint32)).getD false then some (some r) else none
      else none
  | .call (.declaration nm) =>
      if nm == ResidentAllocator.allocateName then
        match stack? with
        | none => some none
        | some s =>
            if s.length < 1 then none
            else
              let r := s.take (s.length - 1)
              let o := s.drop (s.length - 1)
              if o.length == 1 && (o[0]?.map (·.refines .uint32)).getD false then some (some (r ++ [.uint32])) else none
      else none
  | .i32Store8 v _ | .i32Store16 v _ | .i32Store v _ =>
      if v.valueType == .i32 then
        match stack? with
        | none => some none
        | some s =>
            if s.length < 2 then none
            else
              let r := s.take (s.length - 2)
              let o := s.drop (s.length - 2)
              match o[0]?, o[1]? with
              | some a, some x =>
                  if a.refines .uint32 && x.refines v then some (some r) else none
              | _, _ => none
      else none
  | .i64ExtendI32U res =>
      if res.valueType == .i64 then
        match stack? with
        | none => some none
        | some s =>
            if s.isEmpty then none
            else
              let r := s.take (s.length - 1)
              match s.getLast? with
              | some a => if a.valueType == .i32 then some (some (r ++ [res])) else none
              | none => none
      else none
  | .i32WrapI64 res =>
      if res.valueType == .i32 then
        match stack? with
        | none => some none
        | some s =>
            if s.isEmpty then none
            else
              let r := s.take (s.length - 1)
              match s.getLast? with
              | some a => if a.valueType == .i64 then some (some (r ++ [res])) else none
              | none => none
      else none
  | .ret =>
      match stack? with
      | none => some none
      | some s =>
          if s.length == 1 && (s[0]?.map (·.refines .object)).getD false then some none else none
  | _ => none

private def checkCtorHelperBody (body : List Instruction) (stack? : Option (List AbiKind)) : Bool :=
  match body with
  | [] => stack?.isNone
  | i :: rest =>
      match checkCtorHelperStep stack? i with
      | some stack'? => checkCtorHelperBody rest stack'?
      | none => false

private theorem checkInstructions_of_checkCtorHelperBody
    (ctx : CheckContext)
    (hMem : ctx.module.memory.isSome = true)
    (hAddr : ctx.localKind? ⟨`address⟩ = some .uint32)
    (hAlloc : ctx.callSignature? (.declaration ResidentAllocator.allocateName) =
      some { params := #[.uint32], results := #[.uint32] })
    (hRes : ctx.function.results = #[.object])
    (body : List Instruction) (stack? : Option (List AbiKind))
    (hOk : checkCtorHelperBody body stack? = true) :
    checkInstructions ctx stack? body = .ok { fallthrough := none, branches := [] } := by
  have hPop1 : ∀ (s : List AbiKind) (k : AbiKind),
      (¬ s.length < 1) →
      (s.drop (s.length - 1)).length = 1 →
      ((s.drop (s.length - 1))[0]?.map (·.refines k)).getD false = true →
      popKinds ctx.function.name s [k] = .ok (s.take (s.length - 1)) := by
    intro s k hGe hLen hRef
    cases hD : s.drop (s.length - 1) with
    | nil => simp [hD] at hLen
    | cons a tl =>
        cases tl with
        | nil =>
            simp only [hD, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hRef
            unfold popKinds
            have hNotLt : ¬ s.length < ([k] : List AbiKind).length := by simpa using hGe
            have hNeNil : s ≠ [] := by intro h; subst h; simp at hGe
            simp [hNeNil, hD, hRef, stackMatches, List.zip, pure, Except.pure]
        | cons _ _ => simp [hD] at hLen
  have hStep : ∀ i st st', checkCtorHelperStep st i = some st' →
      checkInstruction ctx st i = .ok { fallthrough := st', branches := [] } := by
    intro i st st' hS
    cases i with
    | i32Const kind val =>
        simp only [checkCtorHelperStep] at hS
        split at hS
        · rename_i hVT; simp only [Option.some.injEq] at hS; subst hS
          simp [checkInstruction, hVT, pure, Except.pure]
        · cases hS
    | localGet fv =>
        simp only [checkCtorHelperStep] at hS
        split at hS
        · rename_i hEq; have hFv : fv = ⟨`address⟩ := beq_iff_eq.mp hEq; subst hFv
          simp only [Option.some.injEq] at hS; subst hS
          simp [checkInstruction, hAddr, pure, Except.pure]
        · cases hS
    | localSet fv =>
        simp only [checkCtorHelperStep] at hS
        split at hS
        · rename_i hEq; have hFv : fv = ⟨`address⟩ := beq_iff_eq.mp hEq; subst hFv
          cases st with
          | none =>
              simp only [Option.some.injEq] at hS; subst hS
              simp [checkInstruction, hAddr, Option.mapM, Bind.bind, Except.bind, pure, Except.pure]
          | some s =>
              simp only at hS
              split at hS
              · cases hS
              · rename_i hGe
                split at hS
                · rename_i hCond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                  simp only [Option.some.injEq] at hS; subst hS
                  simp [checkInstruction, hAddr, hPop1 s .uint32 hGe hCond.1 hCond.2,
                    Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
                · cases hS
        · cases hS
    | call target =>
        cases target with
        | runtime _ => simp [checkCtorHelperStep] at hS
        | declaration nm =>
            simp only [checkCtorHelperStep] at hS
            split at hS
            · rename_i hEq; have hNm : nm = ResidentAllocator.allocateName := beq_iff_eq.mp hEq; subst hNm
              cases st with
              | none =>
                  simp only [Option.some.injEq] at hS; subst hS
                  simp [checkInstruction, hAlloc, Option.mapM, Bind.bind, Except.bind, pure, Except.pure]
              | some s =>
                  simp only at hS
                  split at hS
                  · cases hS
                  · rename_i hGe
                    split at hS
                    · rename_i hCond
                      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                      simp only [Option.some.injEq] at hS; subst hS
                      simp [checkInstruction, hAlloc, hPop1 s .uint32 hGe hCond.1 hCond.2,
                        Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
                    · cases hS
            · cases hS
    | i32Store8 v off | i32Store16 v off | i32Store v off =>
        simp only [checkCtorHelperStep] at hS
        split at hS
        · rename_i hVT
          cases st with
          | none =>
              simp only [Option.some.injEq] at hS; subst hS
              simp [checkInstruction, valCheckStorePhysical, hVT, hMem, Option.mapM, Bind.bind, Except.bind, pure, Except.pure]
          | some s =>
              simp only at hS
              split at hS
              · cases hS
              · rename_i hGe
                cases hD : s.drop (s.length - 2) with
                | nil => simp [hD] at hS
                | cons a tl =>
                    cases tl with
                    | nil => simp [hD] at hS
                    | cons x tl2 =>
                        have hLen2 : (s.drop (s.length - 2)).length = 2 := by simp; omega
                        have hTl2 : tl2 = [] := by rw [hD] at hLen2; simpa using hLen2
                        subst hTl2
                        simp only [hD, List.getElem?_cons_zero, List.getElem?_cons_succ] at hS
                        split at hS
                        · rename_i hCond
                          simp only [Bool.and_eq_true] at hCond
                          simp only [Option.some.injEq] at hS; subst hS
                          have hNotLt : ¬ s.length < 2 := hGe
                          simp [checkInstruction, valCheckStorePhysical, popKinds, stackMatches, hVT, hMem, hNotLt, hD,
                            hCond.1, hCond.2, List.zip, Option.mapM, Functor.map, Except.map,
                            Bind.bind, Except.bind, pure, Except.pure]
                        · cases hS
        · cases hS
    | i64ExtendI32U res =>
        simp only [checkCtorHelperStep] at hS
        split at hS
        · rename_i hVT
          cases st with
          | none =>
              simp only [Option.some.injEq] at hS; subst hS
              simp [checkInstruction, valCheckUnaryPhysical, hVT, Option.mapM, Bind.bind, Except.bind, pure, Except.pure]
          | some s =>
              simp only at hS
              split at hS
              · cases hS
              · rename_i hNE
                have hNE' : s.isEmpty = false := by cases hE : s.isEmpty <;> simp_all
                cases hL : s.getLast? with
                | none => simp [hL] at hS
                | some a =>
                    simp only [hL] at hS
                    split at hS
                    · rename_i hAT
                      simp only [Option.some.injEq] at hS; subst hS
                      simp [checkInstruction, valCheckUnaryPhysical, hVT, hNE', hL, hAT,
                        Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
                    · cases hS
        · cases hS
    | i32WrapI64 res =>
        simp only [checkCtorHelperStep] at hS
        split at hS
        · rename_i hVT
          cases st with
          | none =>
              simp only [Option.some.injEq] at hS; subst hS
              simp [checkInstruction, valCheckUnaryPhysical, hVT, Option.mapM, Bind.bind, Except.bind, pure, Except.pure]
          | some s =>
              simp only at hS
              split at hS
              · cases hS
              · rename_i hNE
                have hNE' : s.isEmpty = false := by cases hE : s.isEmpty <;> simp_all
                cases hL : s.getLast? with
                | none => simp [hL] at hS
                | some a =>
                    simp only [hL] at hS
                    split at hS
                    · rename_i hAT
                      simp only [Option.some.injEq] at hS; subst hS
                      simp [checkInstruction, valCheckUnaryPhysical, hVT, hNE', hL, hAT,
                        Option.mapM, Functor.map, Except.map, Bind.bind, Except.bind, pure, Except.pure]
                    · cases hS
        · cases hS
    | ret =>
        simp only [checkCtorHelperStep] at hS
        cases st with
        | none =>
            simp only [Option.some.injEq] at hS; subst hS
            simp [checkInstruction, pure, Except.pure]
        | some s =>
            simp only at hS
            split at hS
            · rename_i hCond
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond
              simp only [Option.some.injEq] at hS; subst hS
              cases s with
              | nil => simp at hCond
              | cons a tl =>
                  cases tl with
                  | nil =>
                      simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hCond
                      simp [checkInstruction, stackMatches, hRes, hCond.2,
                        List.zip, pure, Except.pure]
                  | cons _ _ => simp at hCond
            · cases hS
    | _ => simp [checkCtorHelperStep] at hS
  induction body generalizing stack? with
  | nil =>
      simp only [checkCtorHelperBody] at hOk
      cases stack? with
      | none => simp [checkInstructions_nil]
      | some _ => simp at hOk
  | cons i rest ih =>
      simp only [checkCtorHelperBody] at hOk
      cases hS : checkCtorHelperStep stack? i with
      | none => simp [hS] at hOk
      | some st' =>
          simp only [hS] at hOk
          rw [checkInstructions_cons, hStep i stack? st' hS]
          simp only [Bind.bind, Except.bind, ih st' hOk, List.nil_append, pure, Except.pure]

private theorem validateFunction_usetCtorFn {m : Fir.Wasm.Module}
    (hMem : m.memory.isSome = true)
    (hAllocSig : m.checkIndex.callSignature? (.declaration ResidentAllocator.allocateName) =
      some { params := #[.uint32], results := #[.uint32] }) :
    Fir.Wasm.validateFunction m usetCtorFn = .ok () := by
  have hLocNd : ((usetCtorFn.params ++ usetCtorFn.locals).map (·.1)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((usetCtorFn.params ++ usetCtorFn.locals).toList.map (·.1.name)).Nodup := by decide +kernel
  have hLblNd : (collectLabels usetCtorFn.body).Nodup := by decide +kernel
  refine validateFunction_ok_of_nodup m usetCtorFn hLocNd hLblNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  apply checkInstructions_of_checkCtorHelperBody
  · exact hMem
  · exact validationContext_localKind_of_nodup m.checkIndex m usetCtorFn [] hLocNameNd
      (⟨`address⟩, .uint32) (by decide +kernel)
  · simpa [validationContext, CheckContext.callSignature?] using hAllocSig
  · exact usetCtorFn_facts.2.2.1
  · decide +kernel

private theorem usetCounterexample_accepted :
    Accepted usetCounterexampleModule `main ∧
    WasmSupported usetCounterexampleProgram := by
  have hHyg : ImpureHygiene.declHygienic usetCounterexampleDecl = true := by
    simp [ImpureHygiene.declHygienic, usetCounterexampleDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.bindersUnique, bindersUnique_go_cons,
      bindersUnique_go_nil, ImpureHygiene.codeScoped, ImpureHygiene.letValueScoped,
      ImpureHygiene.argsScoped, LCNF.ImpureType.usize, LCNF.ImpureType.object]
  have hAcc : Accepted usetCounterexampleModule `main := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith
    have hMod : Spec.checkModule .bits32 usetCounterexampleModule = true := by
      have hChk : (Spec.Check.declaration .bits32 .leanC usetCounterexampleProgram
          usetCounterexampleDecl).isOk = true := by decide +kernel
      have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC usetCounterexampleProgram = true := by
        simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
        refine ⟨⟨by decide, ?_⟩, ?_⟩
        · rw [Array.all_eq_true']; intro d hd
          simp only [usetCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hHyg
        · rw [Array.all_eq_true']; intro d hd
          simp only [usetCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hChk
      simp only [Spec.checkModule, usetCounterexampleModule, Spec.Module.ofProgram, hTyped,
        Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
      rw [Array.all_eq_true']; intro d hd
      simp only [usetCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide +kernel
    rw [hMod]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCert : (Spec.RC.certify true .bits32 usetCounterexampleModule `main).isOk = true := by decide +kernel
    cases hC : Spec.RC.certify true .bits32 usetCounterexampleModule `main with
    | ok _ => rfl
    | error _ => simp [hC, Except.isOk, Except.toBool] at hCert
  have hWasmSup : WasmSupported usetCounterexampleProgram := by
    unfold WasmSupported supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    simp only [usetCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    simp only [supportedDecl, hHyg]
    decide +kernel
  exact ⟨hAcc, hWasmSup⟩

/-- **Part 5B (Gap 1b — Formal Counterexample: Unhandled `RuntimeOp.usizeSet`):**
`usetCounterexampleModule` satisfies `Accepted`, `(binaryBackend lookupExport).Supported`,
`NoErasedCachedCalls`, `DirectErasedJumpsProgram`, and `NoApplyNameCollision`, yet
`ResidentPanicReport.link` and `compileBinaryArtifact` fail with
`Source.CompileError.manifest "resident linker left 1 function import(s)"`.
Tracked in `bugs/FIR-BUG-wasm-none-binary-linker-usize-field-ops.md`. -/
theorem usetCounterexample_gap {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted usetCounterexampleModule `main ∧
    (binaryBackend lookupExport).Supported usetCounterexampleModule.program #[`main] ∧
    NoErasedCachedCalls usetCounterexampleModule.program ∧
    DirectErasedJumpsProgram usetCounterexampleModule.program ∧
    NoApplyNameCollision usetCounterexampleModule.program ∧
    let err : ResidentPanicReport.Error :=
      .linker (.manifest "resident linker left 1 function import(s)")
    (∃ lowered,
      lowerWithTailCalls usetCounterexampleModule.program = .ok lowered ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare lowered)
          (#[`main].map binaryName))
        (BinaryNames.prepare lowered) = .error err) ∧
    compileBinaryArtifact usetCounterexampleModule.program #[`main] = .error (reprStr err) := by
  have ⟨hAcc, hWasmSup⟩ := usetCounterexample_accepted
  have hSupEntries : SupportedEntries usetCounterexampleModule.program #[`main] := by
    refine ⟨hWasmSup, by simp, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨usetCounterexampleDecl,
      by simp [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram],
      rfl, _, rfl⟩
  have hResExt : ∀ d ∈ usetCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → residentExtern d = true := by
    intro d hd attr hExt
    simp only [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hNoPanic : ∀ d ∈ usetCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → d.name ≠ `panicCore := by
    intro d hd attr hExt
    simp only [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hSup : (binaryBackend lookupExport).Supported usetCounterexampleModule.program #[`main] :=
    ⟨hSupEntries, hResExt⟩
  have hNoErased : NoErasedCachedCalls usetCounterexampleModule.program := by
    intro d hd _ _
    have hCache : cachedDeclarationNames usetCounterexampleProgram = #[] := by decide +kernel
    change d ∈ cachedDeclarationNames usetCounterexampleProgram at hd
    rw [hCache] at hd; simp at hd
  have hDirect : DirectErasedJumpsProgram usetCounterexampleModule.program := by
    intro d hd
    simp only [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    intro locals _
    simp [DirectErasedJumpsCode]
    split <;> trivial
  have hNoApply : NoApplyNameCollision usetCounterexampleModule.program := by
    intro d hd
    simp only [usetCounterexampleModule, Spec.Module.ofProgram, usetCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; rfl
  obtain ⟨raw, lowered, installed, _, hLow, hTail, hInst, hValI, _, _, _, _⟩ :=
    installFunctions_and_route_ok_of_accepted hAcc hSupEntries hResExt hNoPanic hNoErased hDirect hNoApply
  let opC : RuntimeOp := usetBoxCtorOp
  let opS : RuntimeOp := .usizeSet 0
  let fn : Function := {
    name := `main
    params := #[(⟨`u⟩, .usize)]
    results := #[.object]
    locals := #[(⟨`p⟩, .object)]
    body := [.call (.runtime opC), .localSet ⟨`p⟩,
             .localGet ⟨`p⟩, .localGet ⟨`u⟩, .call (.runtime opS),
             .localGet ⟨`p⟩, .ret] }
  let rawC : Fir.Wasm.Module := {
    imports := #[Fir.Wasm.runtimeImport 0 opC, Fir.Wasm.runtimeImport 1 opS]
    functions := #[fn]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := #[opC, opS] }
  have hLowC : Fir.Wasm.lower usetCounterexampleModule.program = .ok rawC := by
    change Fir.Wasm.lower usetCounterexampleProgram = .ok rawC
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨#[fn], #[], ?_, ?_, ?_, ?_, ?_⟩
    · have hDecl : lowerDeclWithClosureCandidates usetCounterexampleProgram #[] none
          usetCounterexampleDecl = .ok (some fn) := by
        exact gcLowerDeclCodeEq
          (code := .let { fvarId := ⟨`p⟩, binderName := `p, type := LCNF.ImpureType.object,
                          value := .ctor ⟨`BoxU.mk, 0, 0, 1, 0⟩ #[] }
                    (.uset ⟨`p⟩ 0 ⟨`u⟩ (.return ⟨`p⟩)))
          (params := [(⟨`u⟩, .usize)])
          (collected := [(⟨`p⟩, .object)])
          (refined := [(⟨`p⟩, .object)])
          (resKind := .object)
          rfl rfl
          (by
            have h1 : checkedAbiKind LCNF.ImpureType.object = .ok .object := rfl
            simp only [collectLocals, collectLocalKindInsertions, applyLocalKindInsertions,
              letValueKind, h1, Bind.bind, Except.bind, pure, Except.pure]
            rfl)
          (by simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates,
            applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure]; rfl)
          (by unfold compileCode finishCompileResult
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; rfl)
          rfl
      have hCache : cachedDeclarationNames usetCounterexampleProgram = #[] := by decide +kernel
      dsimp only [Option.map]
      rw [hCache]
      change Array.filterMapM _ ([usetCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [hDecl, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · change Array.filterMapM _ ([usetCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [Fir.Wasm.externalDeclarationRow, usetCounterexampleDecl, pure, Except.pure,
        Bind.bind, Except.bind, Functor.map, Except.map]
    · intro f hf
      simp [Fir.Wasm.applyFunctions, fn, opC, opS, usetBoxCtorOp, Instruction.applyCountCode, Instruction.applyCount] at hf
    · intro o ho
      have hOps2 : collectRuntimeOps #[fn] = #[opC, opS] := by
        have hNe : (opC == opS) = false := by decide
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          fn, Std.HashSet.contains_insert, hNe]
      have hApp0 : applyFunctions usetCounterexampleProgram usetCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, opC, opS, usetBoxCtorOp, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, hOps2,
        List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · decide +kernel
      · rfl
    · have hOps2 : collectRuntimeOps #[fn] = #[opC, opS] := by
        have hNe : (opC == opS) = false := by decide
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          fn, Std.HashSet.contains_insert, hNe]
      have hApp0 : applyFunctions usetCounterexampleProgram usetCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, opC, opS, usetBoxCtorOp, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, Fir.Wasm.loweredModule,
        hOps2, Array.append_empty]
      have hCache : cachedDeclarationNames usetCounterexampleProgram = #[] := by decide +kernel
      have hCD : collectClosureDispatch #[opC, opS] = #[] := by
        unfold collectClosureDispatch; rw [← Array.foldl_toList]
        simp [opC, opS, usetBoxCtorOp, RuntimeOp.closureTarget?]
      have hCDs : collectClosureDescriptors #[opC, opS] = #[] := by
        unfold collectClosureDescriptors; rw [← Array.foldl_toList]
        simp [opC, opS, usetBoxCtorOp, RuntimeOp.closureDescriptor?]
      have hImpMap : #[opC, opS].mapIdx Fir.Wasm.runtimeImport =
          #[Fir.Wasm.runtimeImport 0 opC, Fir.Wasm.runtimeImport 1 opS] := rfl
      have hExpMap : #[fn].map (·.name) = #[`main] := by simp [fn]
      simp only [hCache, hCD, hCDs, hImpMap, hExpMap, rawC]
  have hRawEq : raw = rawC := Except.ok.inj (hLow.symm.trans hLowC)
  subst hRawEq
  have hNoSelfFn : ∀ i ∈ fn.body, NoDirectSelfCall fn.name i := by
    intro i hi
    simp only [fn, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [NoDirectSelfCall]
  have hLowEq : lowered = rawC := by
    have ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff usetCounterexampleModule.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = rawC := Except.ok.inj (hL'.symm.trans hLowC)
    have hT2 := Coverage.lowerWithTailCalls_eq_of_valid hLowC (hEqR ▸ hVR')
    have hEqL := Except.ok.inj (hTail.symm.trans hT2)
    rw [hEqL]
    have hMap1 : rawC.functions.map (fun f => (TailCall.rewriteFunction f).1) = rawC.functions := by
      apply Array.ext'
      simp only [rawC, Array.toList_map, List.map_cons, List.map_nil,
        tailCall_rewriteFunction_eq_of_no_self fn hNoSelfFn]
    simp [hMap1]
  subst hLowEq
  have hPrepId : BinaryNames.prepare rawC = rawC := by
    unfold BinaryNames.prepare
    have hTbl : bnTable rawC = {} := by
      unfold bnTable
      rw [← Array.foldl_toList]
      simp only [rawC, fn, List.foldl_cons, List.foldl_nil, bnRegister, main_binaryPlain, ↓reduceIte]
    have hPl : rawC.functions.all bnFunctionLocalsPlain = true := by
      simp [rawC, fn, bnFunctionLocalsPlain, bnInstrsLocalsPlain,
        u_binaryLocalPlain, p_binaryLocalPlain]
    simp [hTbl, hPl]
  let instC : Fir.Wasm.Module := {
    rawC with
    functions := #[fn, ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := #[`main, ResidentPanicReport.resetName]
    memory := some ResidentRuntime.residentMemory }
  have hInstEq : installed = instC := by
    have hValR : Fir.Wasm.validateModule rawC = .ok () := by
      obtain ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff usetCounterexampleModule.program).mp ⟨rawC, hTail⟩
      exact (Except.ok.inj (hL'.symm.trans hLowC)) ▸ hVR'
    have hI2 := (installFunctions_ok_of_valid_no_panic hValR rfl rfl
      (fun imp himp => by
        simp only [rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at himp
        rcases himp with rfl | rfl <;> simp [Fir.Wasm.runtimeImport, Import.declaration?])
      (fun imp himp => by
        simp only [rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at himp
        rcases himp with rfl | rfl <;> simp [Fir.Wasm.runtimeImport, Import.declaration?])
      (fun f hf => by
        simp only [rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf; exact ⟨by decide, by decide, by decide⟩)
      (fun e he => by
        simp only [rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact simple_name_toString_ne_memory "main" (by decide))).1
    rw [hPrepId] at hInst
    exact congrArg Prod.fst (Except.ok.inj (hInst.symm.trans hI2))
  subst hInstEq
  have hMainBin : binaryName `main = `main := by unfold binaryName; rw [main_binaryPlain]; rfl
  let policy := ResidentLinker.closedApplicationAvailablePolicy rawC (#[`main].map binaryName)
  let rprPolicy : ResidentLinker.Policy :=
    { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) }
  let pubExports : Array Name :=
    (#[`main].map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  have hPubExportsLit : pubExports =
      #[`main, ResidentAllocator.frontierName, ResidentAllocator.setFrontierName,
        ResidentAllocator.rewindName, ResidentAllocator.allocateName,
        ResidentPanicReport.resetName] := by
    simp [pubExports, ResidentLinker.allocatorExports, hMainBin]
  have hValPol : rlValidatePolicy rprPolicy = .ok () :=
    validatePolicy_closedApplicationAvailable_ok rawC (by simp)
  have hStepsList : rprPolicy.steps.toList =
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
      ResidentLinker.closedApplicationFamilySteps, rawC, opC, opS, usetBoxCtorOp]
  have hRewEmpty : rlAvailableCallSiteRewrites rprPolicy.steps instC = #[] := by
    unfold rlAvailableCallSiteRewrites
    have hNoExt : instC.imports.filterMap (·.declaration?) = #[] := by
      simp [instC, rawC, Fir.Wasm.runtimeImport, Import.declaration?]
    rw [hNoExt, Array.filter_eq_empty_iff]
    intro r hr
    obtain ⟨s, _, hrIn⟩ := Array.mem_flatMap.mp hr
    have hT := Array.all_eq_true'.mp (callSiteRewritesForStep_runtime_getTag s) r hrIn
    cases hRT : r.target with
    | runtime ro =>
        rw [hRT] at hT
        have hRoEq : ro = .getTag := beq_iff_eq.mp hT
        subst hRoEq
        simp [instC, rawC, opC, opS, usetBoxCtorOp]
    | declaration d =>
        simp
  have hRefineId : instC.functions.map (ResidentCallSite.refineFunctionLocals #[]) = instC.functions := by
    apply Array.ext'; rw [Array.toList_map]
    exact list_map_eq_self_of_forall _ _ (fun f _ => refineFunctionLocals_empty f)
  have hOpsInst : collectRuntimeOps instC.functions = #[opC, opS] := by
    have hFn2 : collectRuntimeOps #[fn] = #[opC, opS] := by
      have hNe : (opC == opS) = false := by decide
      simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
        fn, Std.HashSet.contains_insert, hNe]
    change collectRuntimeOps (#[fn] ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]) = #[opC, opS]
    rw [collectRuntimeOps_append_no_ops #[fn] _ (fun f hf => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact appendFunction_no_runtime_ops
      · exact resetFunction_no_runtime_ops)]
    exact hFn2
  have hSpecId : ResidentRelease.specializeCheckedDecrements instC = instC := by
    unfold ResidentRelease.specializeCheckedDecrements
    have hFns : instC.functions.map ResidentRelease.specializeCheckedDecrementFunction = instC.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      unfold ResidentRelease.specializeCheckedDecrementFunction
      have hBody : rrSpecDecInstrs (f.params.toList ++ f.locals.toList) f.body = f.body := by
        apply specializeCheckedDecrementInstructions_no_dec
        simp only [instC, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · intro i hi; simp only [fn, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [NoCheckedDecInstr, opC, opS, usetBoxCtorOp]
        · exact appendFunction_no_checked_dec
        · exact resetFunction_no_checked_dec
      rw [hBody]
    simp only [hFns, hOpsInst]
    rfl
  have hSTC : rlSourceTailCalls rprPolicy.steps instC = .ok instC := by
    change rlSourceTailCalls (closedReportPolicy rawC (#[`main].map binaryName)).steps instC = .ok instC
    rw [sourceTailCalls_closedApplicationAvailable_ok rawC instC (#[`main].map binaryName)]
    have hNoTC : instC.functions.map (fun f => (TailCall.rewriteFunction f).1) = instC.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      apply tailCall_rewriteFunction_eq_of_no_self
      simp only [instC, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact hNoSelfFn
      · exact appendFunction_no_self_call
      · exact resetFunction_no_self_call
    rw [hNoTC]
  -- Plan 1: steps 1–5 (`plan1_head5_unhandled_ops`), step 6 (`.constructors` -> `usetCtorFn`),
  -- steps 7–12 (`plan1_tail6_unhandled_ops`), then batch rewrite `fn` -> `fn'`!
  let fn' : Function := {
    fn with
    body := [.call (.declaration `fir_alloc_ctor_0), .localSet ⟨`p⟩,
             .localGet ⟨`p⟩, .localGet ⟨`u⟩, .call (.runtime opS),
             .localGet ⟨`p⟩, .ret] }
  let plan1Steps : Array ResidentLinker.Step :=
    #[.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
      .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters]
  let m1 : Fir.Wasm.Module := {
    imports := #[Fir.Wasm.runtimeImport 0 opS]
    functions := #[fn', ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor] ++
      (ResidentAllocator.functions 0 ++ #[usetCtorFn] ++
        #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0])
    exports := (#[`main, ResidentPanicReport.resetName] ++ ResidentAllocator.helperNames).push `fir_alloc_ctor_0
    initializers := #[]
    runtimeOperations := #[opS]
    closureDispatch := #[]
    closureDescriptors := #[]
    memory := some ResidentRuntime.residentMemory
    dataSegments := #[]
    globals := #[rprHeapStartGlobal] }
  have hUnhandledOpS : UnhandledOp opS := by
    unfold UnhandledOp
    refine ⟨(fun h => by simp [opS] at h), (fun h => by simp [opS] at h), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [opS, rsbRuntimeName?], by simp [opS, rfRuntimeName?], rfl, by simp [opS, rrIsClosureAppOp]⟩
  have hPlan1Ok : rlApplyPersistentPlan plan1Steps instC = .ok m1 := by
    let skeletons := instC.functions.map fun f => { f with body := [] }
    let targets : Array CallTarget := #[.runtime opC, .runtime opS]
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
      body := [.block (rlRewriteProbeLabel 0) [.call (.runtime opC)],
               .block (rlRewriteProbeLabel 1) [.call (.runtime opS)]] }
    let probe' : Function := {
      probe with
      body := [.block (rlRewriteProbeLabel 0) [.call (.declaration `fir_alloc_ctor_0)],
               .block (rlRewriteProbeLabel 1) [.call (.runtime opS)]] }
    let m0 : Fir.Wasm.Module := { instC with functions := skeletons.push probe }
    let mAlloc : Fir.Wasm.Module := {
      m0 with
      functions := m0.functions ++ ResidentAllocator.functions 0
      exports := m0.exports ++ ResidentAllocator.helperNames
      memory := some ResidentRuntime.residentMemory
      globals := #[rprHeapStartGlobal] }
    have hHead5 := plan1_head5_unhandled_ops m0 #[opC, opS] rfl rfl rfl rfl rfl
      (fun o ho => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · refine ⟨rfl, rfl, rfl, by simp [opC, usetBoxCtorOp, rrIsClosureAppOp]⟩
        · exact ⟨hUnhandledOpS.2.2.1, hUnhandledOpS.2.2.2.1, hUnhandledOpS.2.2.2.2.1,
            hUnhandledOpS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
      (fun f hf => by
        simp only [m0, skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with ⟨g, (rfl | rfl | rfl), rfl⟩ | rfl
        · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
        · exact residentInstalledHelperNames_facts.2.2.1
        · exact residentInstalledHelperNames_facts.2.2.2.1
        · exact residentInstalledHelperNames_facts.2.2.2.2.2.1)
      (fun e he => by
        simp only [m0, instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
        · exact residentInstalledHelperNames_facts.2.2.2.1)
    let mCtor : Fir.Wasm.Module := {
      mAlloc with
      imports := #[Fir.Wasm.runtimeImport 0 opS]
      functions := (skeletons.push probe' ++ ResidentAllocator.functions 0) ++ #[usetCtorFn]
      exports := mAlloc.exports.push `fir_alloc_ctor_0
      runtimeOperations := #[opS] }
    have hStep6 : rlApplyStep false .constructors mAlloc = .ok mCtor := by
      unfold rlApplyStep rlTransform; dsimp only; unfold ResidentConstructor.internalizeConstructors
      have hHasAlloc : mAlloc.functions.any (·.name == ResidentAllocator.allocateName) = true := by
        rw [Array.any_eq_true]
        have hM : ResidentAllocator.allocateFunction 0 ∈ mAlloc.functions := by
          simp only [mAlloc, Array.mem_append]; right; simp [ResidentAllocator.functions]
        obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hM
        exact ⟨i, hi, by rw [hAt]; rfl⟩
      have hFiltCtor : mAlloc.runtimeOperations.filter ResidentConstructor.isConstructor = #[opC] := by
        apply Array.ext'; rw [Array.toList_filter]
        simp only [mAlloc, m0, instC, rawC, opC, opS, usetBoxCtorOp,
          List.filter_cons, List.filter_nil, ResidentConstructor.isConstructor, ↓reduceIte,
          Bool.false_eq_true]
      have hNotResCtor :
          (mAlloc.imports.any (·.declaration? == some `fir_alloc_ctor_0) ||
           mAlloc.functions.any (·.name == `fir_alloc_ctor_0) ||
           mAlloc.exports.contains `fir_alloc_ctor_0) = false := by
        have hI : mAlloc.imports.any (·.declaration? == some `fir_alloc_ctor_0) = false := by
          rw [← Array.any_toList]; rfl
        have hF : mAlloc.functions.any (·.name == `fir_alloc_ctor_0) = false := by
          have hAllocNo : (ResidentAllocator.functions 0).any (·.name == `fir_alloc_ctor_0) = false := by
            decide +kernel
          have hSkelNo : skeletons.any (·.name == `fir_alloc_ctor_0) = false := by
            rw [← Array.any_toList, Array.toList_map]
            simp [instC, fn, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
              ResidentPanicReport.appendName, ResidentPanicReport.resetName]
          simp [mAlloc, m0, probe, rlRewriteProbeName, hAllocNo, hSkelNo]
        have hE : mAlloc.exports.contains `fir_alloc_ctor_0 = false := by
          have hAllocE : ResidentAllocator.helperNames.contains `fir_alloc_ctor_0 = false := by decide +kernel
          rw [Array.contains_append, hAllocE, Bool.or_false]
          rw [← Array.contains_toList]
          simp [m0, instC, ResidentPanicReport.resetName]
        rw [hI, hF, hE]; rfl
      have hCtorName : ResidentConstructor.constructorName 0 = `fir_alloc_ctor_0 := rfl
      let namesMap : Std.HashMap RuntimeOp Name :=
        (Std.HashMap.emptyWithCapacity 1).insert opC `fir_alloc_ctor_0
      have hMapFns : mAlloc.functions.map (rctorRewriteFn namesMap) =
          skeletons.push probe' ++ ResidentAllocator.functions 0 := by
        have hRewNoRt : ∀ (f : Function), (∀ i ∈ f.body, NoRuntimeOpInstr i) →
            rctorRewriteFn namesMap f = f := by
          intro f hf
          unfold rctorRewriteFn
          have hB : f.body.map (rctorRewriteInstr namesMap) = f.body := by
            have go : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n → NoRuntimeOpInstr i →
                rctorRewriteInstr namesMap i = i := by
              intro n; induction n with
              | zero => intro i h; cases i <;> simp at h
              | succ k ih =>
                  have goL : ∀ (xs : List Instruction), sizeOf xs ≤ k → (∀ x ∈ xs, NoRuntimeOpInstr x) →
                      xs.map (rctorRewriteInstr namesMap) = xs := by
                    intro xs; induction xs with
                    | nil => intro _ _; rfl
                    | cons a tl ihL =>
                        intro hSz hNo
                        rw [List.map_cons, ih a (by simp at hSz; omega) (hNo a List.mem_cons_self),
                          ihL (by simp at hSz; omega) (fun x hx => hNo x (List.mem_cons_of_mem _ hx))]
                  intro i hSz hNo
                  cases i with
                  | call t => cases t with | runtime _ => unfold NoRuntimeOpInstr at hNo; exact hNo.elim | declaration _ => unfold rctorRewriteInstr; rfl
                  | block l b => unfold NoRuntimeOpInstr at hNo; unfold rctorRewriteInstr; rw [goL b (by simp at hSz; omega) hNo]
                  | loop l b => unfold NoRuntimeOpInstr at hNo; unfold rctorRewriteInstr; rw [goL b (by simp at hSz; omega) hNo]
                  | ifElse t e =>
                      unfold NoRuntimeOpInstr at hNo; unfold rctorRewriteInstr
                      rw [goL t (by simp at hSz; omega) hNo.1, goL e (by simp at hSz; omega) hNo.2]
                  | _ => unfold rctorRewriteInstr; rfl
            exact list_map_eq_self_of_forall _ _ (fun x hx => go (sizeOf x) x (Nat.le_refl _) (hf x hx))
          cases f; simp [hB]
        have hSkelId : skeletons.map (rctorRewriteFn namesMap) = skeletons := by
          apply Array.ext'; rw [Array.toList_map]
          apply list_map_eq_self_of_forall; intro f hf
          obtain ⟨g, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hf)
          exact hRewNoRt _ (fun _ h => by cases h)
        have hAllocId : (ResidentAllocator.functions 0).map (rctorRewriteFn namesMap) =
            ResidentAllocator.functions 0 := by
          apply Array.ext'; rw [Array.toList_map]
          apply list_map_eq_self_of_forall; intro f hf
          exact hRewNoRt f (noRuntimeOpInstr_of_noRtListBool f.body
            (List.all_eq_true.mp plan1Helpers_facts.2.1 f
              (by simp only [plan1Helpers, Array.toList_append, List.mem_append]; exact Or.inl hf)))
        have hProbeRew : rctorRewriteFn namesMap probe = probe' := by
          have hGetC : namesMap[opC]? = some `fir_alloc_ctor_0 := by
            simp [namesMap]
          have hGetS : namesMap[opS]? = none := by
            have hNe : (opC == opS) = false := by decide
            simp [namesMap, hNe]
          simp [rctorRewriteFn, rctorRewriteInstr, probe, probe', hGetC, hGetS]
        simp only [mAlloc, m0, Array.map_append, Array.map_push, hSkelId, hAllocId, hProbeRew]
      have hInstBind : rctorInstallBinding (skeletons.push probe' ++ ResidentAllocator.functions 0)
          (rctorBindingMk opC `fir_alloc_ctor_0 usetCtorFn) =
          .ok ((skeletons.push probe' ++ ResidentAllocator.functions 0) ++ #[usetCtorFn]) := by
        unfold rctorInstallBinding
        have hNo : (skeletons.push probe' ++ ResidentAllocator.functions 0).any (·.name == `fir_alloc_ctor_0) = false := by
          have hAllocNo : (ResidentAllocator.functions 0).any (·.name == `fir_alloc_ctor_0) = false := by
            decide +kernel
          have hSkelNo : skeletons.any (·.name == `fir_alloc_ctor_0) = false := by
            rw [← Array.any_toList, Array.toList_map]
            simp [instC, fn, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
              ResidentPanicReport.appendName, ResidentPanicReport.resetName]
          simp [probe', probe, rlRewriteProbeName, hAllocNo, hSkelNo]
        simp only [hNo, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        rw [Array.push_eq_append]
      have hUpdOps : Fir.Wasm.updateRuntimeOps #[opC, opS] #[opC] #[usetCtorFn] = #[opS] := by
        unfold Fir.Wasm.updateRuntimeOps
        have hNe : (opC == opS) = false := by decide
        have hFilt : (#[opC, opS].filter fun operation =>
            !(#[opC].foldl (init := Std.HashSet.emptyWithCapacity #[opC].size) fun removed operation =>
              removed.insert operation).contains operation) = #[opS] := by
          apply Array.ext'; rw [Array.toList_filter, ← Array.foldl_toList]
          simp [Std.HashSet.contains_insert, hNe]
        dsimp only
        rw [hFilt]
        unfold collectRuntimeOpsFrom
        dsimp only
        rw [← Array.foldl_toList, ← Array.foldl_toList]
        simp only [List.foldl_cons, List.foldl_nil,
          collectRuntimeOpsFromInstrs_no_ops usetCtorFn.body _
            (noRuntimeOpInstr_of_noRtListBool _ usetCtorFn_facts.2.2.2.2.2.1)]
      have hAddExp : Fir.Wasm.addUnique mAlloc.exports `fir_alloc_ctor_0 = mAlloc.exports.push `fir_alloc_ctor_0 := by
        unfold Fir.Wasm.addUnique
        have hNotE : mAlloc.exports.contains `fir_alloc_ctor_0 = false := by
          have hAllocE : ResidentAllocator.helperNames.contains `fir_alloc_ctor_0 = false := by decide +kernel
          simp only [mAlloc, m0, instC, Array.contains_append, hAllocE, Bool.or_false]
          rw [← Array.contains_toList]
          simp [ResidentPanicReport.resetName]
        simp only [hNotE, Bool.false_eq_true, ↓reduceIte]
      have hZip1 : (#[opC] : Array RuntimeOp).toList.zipIdx.toArray = #[(opC, 0)] := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hHasAlloc,
        show mAlloc.memory = some ResidentRuntime.residentMemory from rfl,
        beq_self_eq_true, hFiltCtor, hZip1]
      change ((([(opC, 0)].toArray.mapM _ >>= fun bindings => _) : Except ResidentConstructor.LinkError Fir.Wasm.Module) |>.mapError _) = _
      rw [List.mapM_toArray]
      simp only [List.mapM_cons, List.mapM_nil, hCtorName, hNotResCtor, opC,
        Bool.false_eq_true, ↓reduceIte, usetCtorFn_ok, Bind.bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map, Except.mapError]
      have hFoldNames :
          (#[rctorBindingMk opC `fir_alloc_ctor_0 usetCtorFn]).foldl
            (init := Std.HashMap.emptyWithCapacity 1)
            (fun names b => names.insert (rctorBindingOp b) (rctorBindingName b)) = namesMap := rfl
      have hMapFnArr : (#[rctorBindingMk opC `fir_alloc_ctor_0 usetCtorFn]).map rctorBindingFn = #[usetCtorFn] := by
        simp
      have hFoldExp :
          (#[rctorBindingMk opC `fir_alloc_ctor_0 usetCtorFn]).foldl
            (fun exports b => Fir.Wasm.addUnique exports (rctorBindingName b)) mAlloc.exports =
          mAlloc.exports.push `fir_alloc_ctor_0 := by
        rw [← Array.foldl_toList]; simp only [List.foldl_cons, List.foldl_nil, hAddExp]
      have hExtMAlloc : mAlloc.imports.filter (·.operation?.isNone) = #[] := by
        simp [mAlloc, m0, instC, rawC, Fir.Wasm.runtimeImport, Import.operation?]
      have hSz1 : (#[rctorBindingMk opC `fir_alloc_ctor_0 usetCtorFn]).size = 1 := rfl
      rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldlM_toList, hSz1]
      simp only [List.foldl_cons, List.foldl_nil, List.foldlM_cons, List.foldlM_nil
        ]
      rw [show (Std.HashMap.emptyWithCapacity 1).insert usetBoxCtorOp `fir_alloc_ctor_0 = namesMap from rfl,
        hMapFns, hInstBind]
      simp only [Bind.bind, Except.bind, pure, Except.pure,
        show mAlloc.runtimeOperations = #[opC, opS] from rfl, hExtMAlloc, Array.append_empty, hAddExp]
      rw [hMapFnArr, hUpdOps]
      rfl
    have hOpsCtor : collectRuntimeOps mCtor.functions = #[opS] := by
      have hProbeOps : collectRuntimeOps (skeletons.push probe') = #[opS] := by
        have hSkelNo : ∀ f ∈ skeletons, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
          intro f hf i hi; obtain ⟨_, _, rfl⟩ := Array.mem_map.mp hf; cases hi
        rw [Array.push_eq_append, collectRuntimeOps_prepend_no_ops skeletons #[probe'] hSkelNo]
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction,
          probe', probe, opS]
      have hTailNo : ∀ f ∈ ResidentAllocator.functions 0 ++ #[usetCtorFn],
          ∀ i ∈ f.body, NoRuntimeOpInstr i := by
        intro f hf
        rw [Array.mem_append] at hf
        rcases hf with hA | hC
        · exact noRuntimeOpInstr_of_noRtListBool f.body
            (List.all_eq_true.mp plan1Helpers_facts.2.1 f
              (by simp only [plan1Helpers, Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hA)))
        · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hC
          subst hC; exact noRuntimeOpInstr_of_noRtListBool _ usetCtorFn_facts.2.2.2.2.2.1
      rw [show mCtor.functions = skeletons.push probe' ++ (ResidentAllocator.functions 0 ++ #[usetCtorFn]) by
        simp [mCtor]]
      rw [collectRuntimeOps_append_no_ops _ _ hTailNo]
      exact hProbeOps
    have hHasAllocCtor : mCtor.functions.any (·.name == ResidentAllocator.allocateName) = true := by
      rw [Array.any_eq_true]
      have hM : ResidentAllocator.allocateFunction 0 ∈ mCtor.functions := by
        simp only [mCtor, Array.mem_append]; left; right; simp [ResidentAllocator.functions]
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hM
      exact ⟨i, hi, by rw [hAt]; rfl⟩
    have hHasRecCtor : mCtor.functions.any (·.name == ResidentAllocator.recycleName) = true := by
      rw [Array.any_eq_true]
      have hM : ResidentAllocator.recycleFunction 0 ∈ mCtor.functions := by
        simp only [mCtor, Array.mem_append]; left; right; simp [ResidentAllocator.functions]
      obtain ⟨i, hi, hAt⟩ := Array.mem_iff_getElem.mp hM
      exact ⟨i, hi, by rw [hAt]; rfl⟩
    have hNoCDCtor : ∀ f ∈ mCtor.functions, ∀ i ∈ f.body, NoCheckedDecInstr i := by
      intro f hf
      simp only [mCtor, Array.mem_append, Array.mem_push] at hf
      rcases hf with ((hSk | rfl) | hA) | hC
      · obtain ⟨_, _, rfl⟩ := Array.mem_map.mp hSk; intro _ hi; cases hi
      · intro i hi
        simp only [probe', List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> simp [NoCheckedDecInstr, opS]
      · exact plan1Helpers_facts.2.2.2.1 f
          (by simp only [plan1Helpers, Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hA))
      · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hC
        subst hC; exact usetCtorFn_facts.2.2.2.2.2.2.2.2.1
    have hNotRCCtor : ∀ nm ∈ #[ResidentReferenceCount.incrementOnceName,
        ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList,
        (mCtor.imports.any (·.declaration? == some nm) ||
         mCtor.functions.any (·.name == nm) ||
         mCtor.exports.contains nm) = false := by
      intro nm hnm
      have hI : mCtor.imports.any (·.declaration? == some nm) = false := by
        simp [mCtor, Fir.Wasm.runtimeImport, Import.declaration?]
      have hAllocF : (ResidentAllocator.functions 0).any (·.name == nm) = false := by
        have hAll : (#[ResidentReferenceCount.incrementOnceName,
            ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList.all fun x =>
            !(ResidentAllocator.functions 0).toList.any (·.name == x)) = true := by decide +kernel
        rw [← Array.any_toList]; simpa using List.all_eq_true.mp hAll nm hnm
      have hAllocE : ResidentAllocator.helperNames.contains nm = false := by
        have hAll : (#[ResidentReferenceCount.incrementOnceName,
            ResidentRelease.releaseHeaderName, ResidentRelease.decrementOnceName].toList.all fun x =>
            !ResidentAllocator.helperNames.toList.contains x) = true := by decide +kernel
        rw [← Array.contains_toList]; simpa using List.all_eq_true.mp hAll nm hnm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
      have hF : mCtor.functions.any (·.name == nm) = false := by
        have hSkelNo : skeletons.any (·.name == nm) = false := by
          rw [← Array.any_toList, Array.toList_map]
          simp only [instC, fn, List.map_cons, List.map_nil,
            ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
            ResidentPanicReport.appendName, ResidentPanicReport.resetName]
          rcases hnm with rfl | rfl | rfl <;> decide
        simp only [mCtor, probe', probe, Array.any_append, Array.any_push,
          hAllocF, hSkelNo, Bool.or_false, Bool.false_or]
        rw [← Array.any_toList]
        simp only [List.any_cons, List.any_nil, Bool.or_false, usetCtorFn_facts.1]
        rcases hnm with rfl | rfl | rfl <;> decide
      have hE : mCtor.exports.contains nm = false := by
        simp only [mCtor, mAlloc, m0, instC, Array.contains_push, Array.contains_append,
          hAllocE, Bool.or_false]
        rw [← Array.contains_toList]
        simp only [List.contains_cons, List.contains_nil, Bool.or_false]
        rcases hnm with rfl | rfl | rfl <;> decide
      rw [hI, hF, hE]; rfl
    have hTail6 := plan1_tail6_unhandled_ops mCtor #[opS] rfl rfl hOpsCtor rfl rfl
      (fun o ho => by simp at ho; subst ho; exact hUnhandledOpS)
      hHasAllocCtor hHasRecCtor hNoCDCtor hNotRCCtor
    let mRel : Fir.Wasm.Module := {
      mCtor with
      functions := mCtor.functions ++ #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0] }
    have hAllSteps : rlApplySteps false plan1Steps.toList m0 = .ok mRel := by
      have hBind : ∀ (s1 s2 : List ResidentLinker.Step) (mod : Fir.Wasm.Module),
          rlApplySteps false (s1 ++ s2) mod =
            rlApplySteps false s1 mod >>= rlApplySteps false s2 := by
        intro s1; induction s1 with
        | nil => intro _ _; rfl
        | cons s rest ih =>
            intro s2 mod; simp only [List.cons_append, rlApplySteps, Bind.bind, Except.bind]
            cases rlApplyStep false s mod with
            | error _ => rfl
            | ok mod' => exact ih s2 mod'
      have hSp : plan1Steps.toList =
          [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections, .closureMatches] ++
          (.constructors :: [.immediateNaturals, .partialApplications, .setters, .increments, .releases, .tagSetters]) := rfl
      rw [hSp, hBind, hHead5]
      simp only [Bind.bind, Except.bind, rlApplySteps]
      rw [hStep6]; dsimp only; exact hTail6
    -- Unfold `rlApplyPersistentPlan` on `instC`
    unfold rlApplyPersistentPlan
    have hNotProbe : instC.functions.any (·.name == rlRewriteProbeName) = false := by
      simp [instC, fn, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
        ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName]
    have hNoExt : instC.imports.filterMap (·.declaration?) = #[] := by
      simp [instC, rawC, Fir.Wasm.runtimeImport, Import.declaration?]
    have hTargetsEq : instC.runtimeOperations.map CallTarget.runtime = targets := by
      apply Array.ext'; rw [Array.toList_map]; rfl
    simp only [hNotProbe, hNoExt, hTargetsEq, show plan1Steps.isEmpty = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Array.filter_empty, Array.map_empty, Array.append_empty]
    change (rlApplySteps false plan1Steps.toList m0 >>= fun planned => _) = _
    rw [hAllSteps]; simp only [Bind.bind, Except.bind]
    have hPrefLe : (instC.functions.map fun f => { f with body := [] }).size + 1 ≤ mRel.functions.size := by
      simp [mRel, mCtor, skeletons, instC]
    simp only [hPrefLe, ↓reduceIte]
    have hAt : ∀ index, index < skeletons.size →
        mRel.functions[index]! = skeletons[index]! ∧ skeletons[index]!.body = [] := by
      intro index hLt
      have hLt1 : index < (skeletons.push probe').size := by simp; omega
      have hLt2 : index < mCtor.functions.size := by simp [mCtor]; omega
      have hLt3 : index < mRel.functions.size := by simp [mRel, mCtor]; omega
      constructor
      · simp only [getElem!_pos, hLt, hLt3, mRel, mCtor]
        rw [Array.getElem_append_left hLt2, Array.getElem_append_left (by simp; omega),
            Array.getElem_append_left hLt1, Array.getElem_push_lt hLt]
      · simp only [getElem!_pos, hLt, skeletons, Array.getElem_map]
    rw [forIn_range_except_ok (h := fun index hLt => by
      have ⟨hEqFn, hBEmpty⟩ := hAt index hLt
      simp only [hEqFn, hBEmpty, skeletons, beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte]; rfl)]
    dsimp only
    have hProbeAt : mRel.functions[skeletons.size]! = probe' := by
      have hLt1 : skeletons.size < (skeletons.push probe').size := by simp
      have hLt2 : skeletons.size < mCtor.functions.size := by simp [mCtor]; omega
      have hLt3 : skeletons.size < mRel.functions.size := by simp [mRel, mCtor]; omega
      simp only [getElem!_pos, hLt3, mRel, mCtor]
      rw [Array.getElem_append_left hLt2, Array.getElem_append_left (by simp; omega),
          Array.getElem_append_left hLt1, Array.getElem_push_eq]
    rw [hProbeAt]
    have hProbeLen : probe'.body.length = targets.size := rfl
    simp only [show probe'.name = rlRewriteProbeName from rfl, hProbeLen,
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
    -- Trace the 2-element probe boundary loop explicitly!
    let rewMap : Std.HashMap CallTarget (List Instruction) :=
      ({} : Std.HashMap CallTarget (List Instruction)).insert (.runtime opC) [.call (.declaration `fir_alloc_ctor_0)]
    have hZip : (targets.zip probe'.body.toArray).zipIdx.toList =
        [((.runtime opC, .block (rlRewriteProbeLabel 0) [.call (.declaration `fir_alloc_ctor_0)]), 0),
         ((.runtime opS, .block (rlRewriteProbeLabel 1) [.call (.runtime opS)]), 1)] := by
      simp [targets, probe']
    rw [← Array.forIn_toList, hZip]
    have hNeT : ((CallTarget.declaration `fir_alloc_ctor_0) == CallTarget.runtime opC) = false := rfl
    simp only [List.forIn_cons, List.forIn_nil, beq_self_eq_true, hNeT, Bool.false_eq_true,
      ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
    have hCSR : rlAvailableCallSiteRewrites plan1Steps instC = #[] := by
      unfold rlAvailableCallSiteRewrites
      rw [Array.filter_eq_empty_iff]
      intro r hr
      obtain ⟨s, hs, hrIn⟩ := Array.mem_flatMap.mp hr
      have hS : rlCallSiteRewritesForStep s = #[] := by
        have hs' := Array.mem_toList_iff.mpr hs
        simp only [plan1Steps, List.mem_cons, List.not_mem_nil, or_false] at hs'
        rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hS] at hrIn; simp at hrIn
    rw [hCSR]
    have hValRew : ResidentCallSite.validateRewrites #[] instC = .ok () := rfl
    rw [hValRew]; simp only [Except.mapError]
    let plan1 := rlRewritePlanMk rewMap #[]
    have hRewNoRtBatch : ∀ (f : Function), (∀ i ∈ f.body, NoRuntimeOpInstr i) →
        rlRewriteInstrsBatch plan1 f.body = f.body := by
      intro f hf
      have go : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n → NoRuntimeOpInstr i →
          rlRewriteInstrBatch plan1 i = [i] := by
        intro n; induction n with
        | zero => intro i h; cases i <;> simp at h
        | succ k ih =>
            have goL : ∀ (xs : List Instruction), sizeOf xs ≤ k → (∀ x ∈ xs, NoRuntimeOpInstr x) →
                rlRewriteInstrsBatch plan1 xs = xs := by
              intro xs; induction xs with
              | nil => intro _ _; unfold rlRewriteInstrsBatch; rfl
              | cons a tl ihL =>
                  intro hSz hNo
                  unfold rlRewriteInstrsBatch
                  rw [List.flatMap_cons, ih a (by simp at hSz; omega) (hNo a List.mem_cons_self),
                    List.cons_append, List.nil_append]
                  have hTail := ihL (by simp at hSz; omega) (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
                  unfold rlRewriteInstrsBatch at hTail
                  exact congrArg (a :: ·) hTail
            intro i hSz hNo
            cases i with
            | call t =>
                cases t with
                | runtime _ => unfold NoRuntimeOpInstr at hNo; exact hNo.elim
                | declaration d =>
                    have hN : rewMap[CallTarget.declaration d]? = none := by
                      have hNe : (CallTarget.runtime opC == CallTarget.declaration d) = false := rfl
                      simp [rewMap, hNe]
                    unfold rlRewriteInstrBatch
                    simp [plan1, Std.HashMap.getD_eq_getD_getElem?, hN]
            | block l b => unfold NoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch; rw [goL b (by simp at hSz; omega) hNo]
            | loop l b => unfold NoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch; rw [goL b (by simp at hSz; omega) hNo]
            | ifElse t e =>
                unfold NoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch
                rw [goL t (by simp at hSz; omega) hNo.1, goL e (by simp at hSz; omega) hNo.2]
            | _ => unfold rlRewriteInstrBatch; rfl
      have goTop : ∀ xs, (∀ x ∈ xs, NoRuntimeOpInstr x) → rlRewriteInstrsBatch plan1 xs = xs := by
        intro xs; induction xs with
        | nil => intro _; unfold rlRewriteInstrsBatch; rfl
        | cons a tl ihL =>
            intro hNo
            unfold rlRewriteInstrsBatch
            rw [List.flatMap_cons, go (sizeOf a) a (Nat.le_refl _) (hNo a List.mem_cons_self),
              List.cons_append, List.nil_append]
            have hTail := ihL (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
            unfold rlRewriteInstrsBatch at hTail
            exact congrArg (a :: ·) hTail
      exact goTop f.body hf
    have hPlanNonEmpty : rewMap.isEmpty = false := by simp [rewMap]
    have hBatchFn : rlRewriteFunctionBatch plan1 fn = .ok fn' := by
      unfold rlRewriteFunctionBatch; dsimp only
      rw [refineFunctionLocals_empty, rcsReserveLocals_ok_of_no_calls #[] fn (fun _ h => by simp at h)]
      have hGetC : rewMap[CallTarget.runtime opC]? = some [.call (.declaration `fir_alloc_ctor_0)] := by
        simp [rewMap]
      have hGetS : rewMap[CallTarget.runtime opS]? = none := by
        have hNe : (CallTarget.runtime opC == CallTarget.runtime opS) = false := by decide
        simp [rewMap, hNe]
      have hBody : rlRewriteInstrsBatch plan1 fn.body = fn'.body := by
        simp [rlRewriteInstrsBatch, rlRewriteInstrBatch, plan1,           Std.HashMap.getD_eq_getD_getElem?, fn, fn', hGetC, hGetS]
      simp only [Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
      rw [hBody]
      simp only [plan1, hPlanNonEmpty, Bool.false_eq_true, ↓reduceIte]
      rfl
    have hBatchApp : rlRewriteFunctionBatch plan1
        (ResidentPanicReport.appendFunction floorReportDescriptor) =
        .ok (ResidentPanicReport.appendFunction floorReportDescriptor) := by
      unfold rlRewriteFunctionBatch; dsimp only
      rw [refineFunctionLocals_empty, rcsReserveLocals_ok_of_no_calls #[] _ (fun _ h => by simp at h)]
      simp [plan1, hPlanNonEmpty, Except.mapError, Bind.bind, Except.bind, pure, Except.pure,
        hRewNoRtBatch _ appendFunction_no_runtime_ops]
    have hBatchRes : rlRewriteFunctionBatch plan1
        (ResidentPanicReport.resetFunction floorReportDescriptor) =
        .ok (ResidentPanicReport.resetFunction floorReportDescriptor) := by
      unfold rlRewriteFunctionBatch; dsimp only
      rw [refineFunctionLocals_empty, rcsReserveLocals_ok_of_no_calls #[] _ (fun _ h => by simp at h)]
      simp [plan1, hPlanNonEmpty, Except.mapError, Bind.bind, Except.bind, pure, Except.pure,
        hRewNoRtBatch _ resetFunction_no_runtime_ops]
    have hBatchAll : instC.functions.mapM (rlRewriteFunctionBatch plan1) =
        .ok #[fn', ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor] := by
      simp [instC, List.mapM_toArray, List.mapM_cons, List.mapM_nil,
        hBatchFn, hBatchApp, hBatchRes, Bind.bind, Except.bind, pure, Except.pure,
        Functor.map, Except.map]
    rw [hBatchAll]; simp only []
    have hNewFns : mRel.functions.extract (skeletons.size + 1) mRel.functions.size =
        ResidentAllocator.functions 0 ++ #[usetCtorFn] ++
          #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0] := by
      have hSz : skeletons.size + 1 = (skeletons.push probe').size := by simp
      rw [hSz, show mRel.functions = (skeletons.push probe') ++
        (ResidentAllocator.functions 0 ++ #[usetCtorFn] ++
          #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0]) by
        simp [mRel, mCtor, Array.append_assoc]]
      exact array_extract_append_right _ _
    rw [hNewFns]
    have hOpsM1 : collectRuntimeOps m1.functions = #[opS] := by
      have hUserOps : collectRuntimeOps #[fn', ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor] = #[opS] := by
        have hF1 : collectRuntimeOps #[fn'] = #[opS] := by
          simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn', fn]
        change collectRuntimeOps (#[fn'] ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor]) = #[opS]
        rw [collectRuntimeOps_append_no_ops #[fn'] _ (fun f hf => by
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact appendFunction_no_runtime_ops
          · exact resetFunction_no_runtime_ops)]
        exact hF1
      rw [show m1.functions = #[fn', ResidentPanicReport.appendFunction floorReportDescriptor,
          ResidentPanicReport.resetFunction floorReportDescriptor] ++
          (ResidentAllocator.functions 0 ++ #[usetCtorFn] ++
            #[rrcIncOnceFn, ResidentRelease.releaseHeaderFunction, decOnce0]) from rfl]
      rw [collectRuntimeOps_append_no_ops _ _ (fun f hf => by
        simp only [Array.mem_append, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (hA | rfl) | (rfl | rfl | rfl)
        · exact noRuntimeOpInstr_of_noRtListBool _
            (List.all_eq_true.mp plan1Helpers_facts.2.1 f
              (by simp only [plan1Helpers, Array.toList_append, List.mem_append]; exact Or.inl (Array.mem_toList_iff.mpr hA)))
        · exact noRuntimeOpInstr_of_noRtListBool _ usetCtorFn_facts.2.2.2.2.2.1
        · exact noRuntimeOpInstr_of_noRtListBool _
            (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (by simp [plan1Helpers]))
        · exact noRuntimeOpInstr_of_noRtListBool _
            (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (by simp [plan1Helpers]))
        · exact noRuntimeOpInstr_of_noRtListBool _
            (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (by simp [plan1Helpers])))]
      exact hUserOps
    have hExtRel : mRel.imports.filter (·.operation?.isNone) = #[] := by
      simp [mRel, mCtor, Fir.Wasm.runtimeImport, Import.operation?]
    rw [hOpsM1, hExtRel]
    simp only [Array.append_empty]
    rfl
  -- Now run `.cacheSets` + Plan 2 + `helperTailCalls` (`plan2_and_tail_unhandled_ops` with `p1Mid = #[usetCtorFn]`)!
  let userFns' : Array Function :=
    #[fn', ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]
  have hUserOps' : collectRuntimeOps userFns' = #[opS] := by
    have hF1 : collectRuntimeOps #[fn'] = #[opS] := by
      simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn', fn]
    change collectRuntimeOps (#[fn'] ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]) = #[opS]
    rw [collectRuntimeOps_append_no_ops #[fn'] _ (fun f hf => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact appendFunction_no_runtime_ops
      · exact resetFunction_no_runtime_ops)]
    exact hF1
  have hUserNoProbe' : ∀ f ∈ userFns', f.name ≠ rlRewriteProbeName := by
    intro f hf
    simp only [userFns', List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> decide
  have hUserDisj' : ∀ f ∈ userFns', f.name ∉ residentInstalledHelperNames.toList := by
    intro f hf
    simp only [userFns', List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
    · exact residentInstalledHelperNames_facts.2.2.1
    · exact residentInstalledHelperNames_facts.2.2.2.1
  have hM1ExpDisj : ∀ e ∈ m1.exports,
      e ∉ (ResidentNumeric.helperNames ++ ResidentBigNumeric.helperNames).toList := by
    intro e he
    simp only [m1, Array.mem_push, Array.mem_append, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rw [Array.toList_append, rnum_helperNames_eq_lit, rbn_helperNames_eq_lit]
    rcases he with ((rfl | rfl) | hA) | rfl
    · decide +kernel
    · decide +kernel
    · have hAll : (ResidentAllocator.helperNames.toList.all fun x =>
          !(rnumHelperNamesLit ++ rbnHelperNamesLit).contains x) = true := by decide +kernel
      intro hIn
      have h := List.all_eq_true.mp hAll e (Array.mem_toList_iff.mpr hA)
      rw [List.contains_iff_mem.mpr hIn] at h; cases h
    · decide +kernel
  obtain ⟨m2, extraHelpers, hTailPlan, hM2Fns, hExtraNames, hExtraAlloc, hExtraMid, hExtraInv,
      hM2Imp, hM2Ops, hM2Init, hM2Glob, hM2Mem, hM2Data, hM2CDs, hM2CD, hM2ExpKeep⟩ :=
    plan2_and_tail_unhandled_ops userFns' #[usetCtorFn] m1 #[opS]
      rfl rfl rfl hUserOps' rfl rfl rfl
      (fun o ho => by simp at ho; subst ho; exact hUnhandledOpS)
      hUserNoProbe' hUserDisj' hM1ExpDisj
      ⟨by simp, fun f hf => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        exact ⟨usetCtorFn_facts.2.2.2.1, usetCtorFn_facts.2.2.2.2.1,
               usetCtorFn_facts.2.2.2.2.2.1, usetCtorFn_facts.2.2.2.2.2.2.1⟩⟩
  have hCtorInExtra : usetCtorFn ∈ extraHelpers := by
    have hTC : (TailCall.rewriteFunction usetCtorFn).1 = usetCtorFn :=
      tailCall_rewriteFunction_eq_of_no_self usetCtorFn usetCtorFn_facts.2.2.2.2.2.2.2.1
    rw [← hTC]
    exact hExtraMid usetCtorFn (by simp)
  have hStepsPlannedOk : rlApplyStepsPlanned instC.functions.size rprPolicy.steps.toList #[] instC =
      .ok m2 := by
    rw [hStepsList]
    have hSzEq : instC.functions.size = userFns'.size := rfl
    rw [hSzEq]
    exact rlApplyStepsPlanned_plan1_then_tail userFns'.size instC m1 m2 hPlan1Ok hTailPlan
  -- Prune `m2` to `pubExports` (closure `S nm := nm ∈ pubExports ∨ nm = `fir_alloc_ctor_0`)!
  let S : Name → Prop := fun nm => nm ∈ pubExports ∨ nm = `fir_alloc_ctor_0
  have hUserFnNd : (userFns'.map (·.name)).toList.Nodup := by
    rw [Array.toList_map]
    simp only [userFns', fn', fn, List.map_cons, List.map_nil,
      ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction]
    decide
  have hM2FnNd : (m2.functions.map (·.name)).toList.Nodup := by
    rw [hM2Fns, Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨hUserFnNd, hExtraNames.1, fun x hx y hy hEq => ?_⟩
    subst hEq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hx)
    rcases (hExtraNames.2 f.name).mp hy with hInR | hInMid
    · exact hUserDisj' f (Array.mem_toList_iff.mp hf) hInR
    · simp only [Array.toList_map, List.map_cons, List.map_nil, List.mem_singleton,
        usetCtorFn_facts.1] at hInMid
      have hf' := Array.mem_toList_iff.mp hf
      simp only [userFns', List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf'
      rcases hf' with rfl | rfl | rfl <;> exact absurd hInMid (by decide)
  have hFnCalls' : rdcFunctionCalls fn' [] = [`fir_alloc_ctor_0] := by
    simp [rdcFunctionCalls, rdcInstructionCalls, fn']
  have hExpSubM2 : ∀ e ∈ pubExports, e ∈ m2.exports := by
    intro e he
    apply hM2ExpKeep e
    rw [hPubExportsLit] at he
    simp only [m1, Array.mem_push, Array.mem_append, List.mem_toArray, List.mem_cons,
      List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inr (by simp [ResidentAllocator.helperNames]))
    · exact Or.inl (Or.inr (by simp [ResidentAllocator.helperNames]))
    · exact Or.inl (Or.inr (by simp [ResidentAllocator.helperNames]))
    · exact Or.inl (Or.inr (by simp [ResidentAllocator.helperNames]))
    · exact Or.inl (Or.inl (Or.inr rfl))
  have hExpDefM2 : ∀ e ∈ pubExports, e ∈ m2.functions.map (·.name) := by
    intro e he
    rw [hM2Fns, Array.map_append, Array.mem_append]
    rw [hPubExportsLit] at he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact Array.mem_map.mpr ⟨fn', by simp [userFns'], rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.2.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.2.2, rfl⟩
    · left; exact Array.mem_map.mpr ⟨ResidentPanicReport.resetFunction floorReportDescriptor,
        by simp [userFns'], rfl⟩
  have hCallsDefM2 : ∀ f ∈ m2.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m2.functions.map (·.name) := by
    intro f hf c hc
    rw [hM2Fns, Array.mem_append] at hf
    rw [hM2Fns, Array.map_append, Array.mem_append]
    rcases hf with hU | hEx
    · simp only [userFns', List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl
      · rw [hFnCalls'] at hc; simp only [List.mem_singleton] at hc; subst hc
        right; exact Array.mem_map.mpr ⟨usetCtorFn, hCtorInExtra, usetCtorFn_facts.1⟩
      · have : rdcFunctionCalls (ResidentPanicReport.appendFunction floorReportDescriptor) [] = [] := by decide +kernel
        rw [this] at hc; cases hc
      · have : rdcFunctionCalls (ResidentPanicReport.resetFunction floorReportDescriptor) [] = [] := by decide +kernel
        rw [this] at hc; cases hc
    · right
      have hSub := rdcFunctionCalls_subset_of_callsInList residentInstalledHelperNames.toList f
        (hExtraInv f hEx).2 c hc
      exact Array.mem_toList_iff.mp (Array.toList_map ▸ (hExtraNames.2 c).mpr (Or.inl hSub))
  have hSFnM2 : ∀ f ∈ m2.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c := by
    intro f hf hSf c hc
    rw [hM2Fns, Array.mem_append] at hf
    rcases hf with hU | hEx
    · simp only [userFns', List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl
      · rw [hFnCalls'] at hc; simp only [List.mem_singleton] at hc; subst hc; exact Or.inr rfl
      · have : rdcFunctionCalls (ResidentPanicReport.appendFunction floorReportDescriptor) [] = [] := by decide +kernel
        rw [this] at hc; cases hc
      · have : rdcFunctionCalls (ResidentPanicReport.resetFunction floorReportDescriptor) [] = [] := by decide +kernel
        rw [this] at hc; cases hc
    · have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
        fun g hg hNm => fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
      rcases hSf with hPub | hCtorNm
      · rw [hPubExportsLit] at hPub
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
        rcases hPub with h1 | h2 | h3 | h4 | h5 | h6
        · rcases (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩)) with hInR | hMid
          · rw [h1, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
          · simp [usetCtorFn_facts.1, h1] at hMid
        · have hEq := hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h2.symm)
          subst hEq; rw [plan1Helpers_facts.2.2.2.2.2.2.1] at hc; cases hc
        · have hEq := hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h3.symm)
          subst hEq; rw [plan1Helpers_facts.2.2.2.2.2.2.2.1] at hc; cases hc
        · have hEq := hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h4.symm)
          subst hEq; rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.1] at hc; cases hc
        · have hEq := hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h5.symm)
          subst hEq; rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.2] at hc; cases hc
        · rcases (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩)) with hInR | hMid
          · exact absurd (h6 ▸ hInR) residentInstalledHelperNames_facts.2.2.2.1
          · simp [usetCtorFn_facts.1, h6] at hMid; exact absurd hMid (by decide)
      · have hEq := hUniq usetCtorFn hCtorInExtra (usetCtorFn_facts.1.trans hCtorNm.symm)
        subst hEq
        rw [usetCtorFn_facts.2.2.2.2.2.2.2.2.2] at hc
        simp only [List.mem_singleton] at hc; subst hc
        left; rw [hPubExportsLit]; simp
  obtain ⟨pruned, hPruneOk, hPrunedExp, hPrunedOpsEq, hPrunedImpEq, hPrunedInit,
      hPrunedMem, hPrunedGlob, hPrunedData, hPrunedFnsSub, hPrunedExpSurv, hPrunedClosed,
      hPrunedFnNd, hPrunedCDs, hPrunedCD⟩ :=
    pruneToExports_false_ok_of_runtime_only S
      (by rw [hM2Imp]; simp [Fir.Wasm.runtimeImport, Import.operation?])
      (by rw [hM2Imp]; simp [Fir.Wasm.runtimeImport, Import.declaration?])
      hM2Init hM2FnNd hExpSubM2 hExpDefM2 hCallsDefM2 (fun _ he => Or.inl he) hSFnM2
  have hPrunedClassify : ∀ f ∈ pruned.functions,
      f = fn' ∨
      f = ResidentPanicReport.resetFunction floorReportDescriptor ∨
      f = usetCtorFn ∨
      f = ResidentAllocator.frontierFunction 0 ∨
      f = ResidentAllocator.setFrontierFunction 0 ∨
      f = ResidentAllocator.rewindFunction 0 ∨
      f = ResidentAllocator.allocateFunction 0 := by
    intro f hf
    obtain ⟨hInM2, hSf⟩ := hPrunedFnsSub f hf
    rw [hM2Fns, Array.mem_append] at hInM2
    rcases hInM2 with hU | hEx
    · simp only [userFns', List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        rcases hSf with hPub | hC
        · rw [hPubExportsLit] at hPub
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
          rcases hPub with h | h | h | h | h | h <;> exact absurd h (by decide)
        · exact absurd hC (by decide)
      · exact Or.inr (Or.inl rfl)
    · have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
        fun g hg hNm => fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
      rcases hSf with hPub | hCtorNm
      · rw [hPubExportsLit] at hPub
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
        rcases hPub with h1 | h2 | h3 | h4 | h5 | h6
        · rcases (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩)) with hInR | hMid
          · rw [h1, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
          · simp [usetCtorFn_facts.1, h1] at hMid
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h2.symm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h3.symm))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h4.symm)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h5.symm)))))))
        · rcases (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩)) with hInR | hMid
          · exact absurd (h6 ▸ hInR) residentInstalledHelperNames_facts.2.2.2.1
          · simp [usetCtorFn_facts.1, h6] at hMid; exact absurd hMid (by decide)
      · exact Or.inr (Or.inr (Or.inl (hUniq usetCtorFn hCtorInExtra (usetCtorFn_facts.1.trans hCtorNm.symm))))
  have hFnInPruned : fn' ∈ pruned.functions := by
    obtain ⟨g, hg, hNm⟩ := hPrunedExpSurv `main (by rw [hPubExportsLit]; simp)
    have hEq : g = fn' := fn_eq_of_name_eq_of_nodup hM2FnNd (hPrunedFnsSub g hg).1
      (by rw [hM2Fns, Array.mem_append]; left; simp [userFns']) hNm
    exact hEq ▸ hg
  have hCtorInPruned : usetCtorFn ∈ pruned.functions := by
    obtain ⟨g, hg, hNm⟩ := hPrunedClosed fn' hFnInPruned `fir_alloc_ctor_0 (by rw [hFnCalls']; simp)
    have hEq : g = usetCtorFn := fn_eq_of_name_eq_of_nodup hM2FnNd (hPrunedFnsSub g hg).1
      (by rw [hM2Fns, Array.mem_append]; right; exact hCtorInExtra) (hNm.trans usetCtorFn_facts.1.symm)
    exact hEq ▸ hg
  have hAllocInPruned : ResidentAllocator.allocateFunction 0 ∈ pruned.functions := by
    obtain ⟨g, hg, hNm⟩ := hPrunedExpSurv ResidentAllocator.allocateName (by rw [hPubExportsLit]; simp)
    have hEq : g = ResidentAllocator.allocateFunction 0 := fn_eq_of_name_eq_of_nodup hM2FnNd (hPrunedFnsSub g hg).1
      (by rw [hM2Fns, Array.mem_append]; right; exact hExtraAlloc.2.2.2) hNm
    exact hEq ▸ hg
  have hPrunedCollectOps : collectRuntimeOps pruned.functions = #[opS] := by
    apply collectRuntimeOps_singleton_of_unique_op hPrunedFnNd hFnInPruned
      (by simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn', fn])
    intro f hf hNe
    rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hNe
    · exact resetFunction_no_runtime_ops
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _ usetCtorFn_facts.2.2.2.2.2.1 i hi
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _
        (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (Array.mem_toList_iff.mpr plan1Helpers_facts.2.2.2.2.1.1)) i hi
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _
        (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (Array.mem_toList_iff.mpr plan1Helpers_facts.2.2.2.2.1.2.1)) i hi
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _
        (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (Array.mem_toList_iff.mpr plan1Helpers_facts.2.2.2.2.1.2.2.1)) i hi
    · exact fun i hi => noRuntimeOpInstr_of_noRtListBool _
        (List.all_eq_true.mp plan1Helpers_facts.2.1 _ (Array.mem_toList_iff.mpr plan1Helpers_facts.2.2.2.2.1.2.2.2)) i hi
  have hPrunedOps : pruned.runtimeOperations = #[opS] := hPrunedOpsEq.trans hPrunedCollectOps
  have hPrunedImp : pruned.imports = #[Fir.Wasm.runtimeImport 0 opS] := by
    rw [hPrunedImpEq, hPrunedCollectOps]; rfl
  have hPrunedMemEq : pruned.memory = some ResidentRuntime.residentMemory := hPrunedMem.trans hM2Mem
  have hPrunedGlobEq : pruned.globals = #[rprHeapStartGlobal] := hPrunedGlob.trans hM2Glob
  have hPrunedDataEq : pruned.dataSegments = #[] := hPrunedData.trans hM2Data
  have hPrunedDeclSig : ∀ g ∈ pruned.functions,
      pruned.checkIndex.callSignature? (.declaration g.name) = some g.signature := by
    intro g hg
    have hImpNoDecl : pruned.imports.filterMap (·.declaration?) = #[] := by
      rw [hPrunedImp]; rfl
    have hFind : pruned.functions.toList.find? (·.name == g.name) = some g := by
      have hNE : pruned.functions.toList.find? (·.name == g.name) ≠ none := by
        intro hN; exact List.find?_eq_none.mp hN g (Array.mem_toList_iff.mpr hg) (by simp)
      cases hF : pruned.functions.toList.find? (·.name == g.name) with
      | none => exact absurd hF hNE
      | some g' =>
          have hM' := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
          have hNm' := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == g.name) hF)
          exact congrArg some (fn_eq_of_name_eq_of_nodup hPrunedFnNd hM' hg hNm')
    have hDeclEq : pruned.checkIndex.callSignature? (.declaration g.name) =
        (pruned.functions.toList.find? (·.name == g.name)).map Function.signature := by
      have hNoImp := checkIndex_decl_of_empty_imports { pruned with imports := #[] } rfl hPrunedFnNd g.name
      have hSame : pruned.checkIndex.callSignature? (.declaration g.name) =
          ({ pruned with imports := #[] } : Fir.Wasm.Module).checkIndex.callSignature? (.declaration g.name) := by
        simp only [CheckIndex.callSignature?, Module.checkIndex, hPrunedImp]
        rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
        simp only [List.foldl_cons, List.foldl_nil, Fir.Wasm.runtimeImport, Import.declaration?,
          valInsertDeclCall, Std.HashMap.get?_eq_getElem?]
        have hEqFold : ∀ (xs : List Function) (s1 s2 : Std.HashMap Name Signature),
            (∀ (k : Name), s1[k]? = s2[k]?) →
            (xs.foldl (fun calls (function : Function) =>
              if calls.contains function.name then calls else calls.insert function.name function.signature) s1)[g.name]? =
            (xs.foldl (fun calls (function : Function) =>
              if calls.contains function.name then calls else calls.insert function.name function.signature) s2)[g.name]? := by
          intro xs; induction xs with
          | nil => intro s1 s2 h; exact h g.name
          | cons f rest ih =>
              intro s1 s2 h
              simp only [List.foldl_cons]
              have hC : s1.contains f.name = s2.contains f.name := by
                rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, h f.name]
              rw [hC]; split
              · exact ih s1 s2 h
              · exact ih _ _ (fun k => by simp [Std.HashMap.getElem?_insert, h k])
        exact hEqFold pruned.functions.toList _ _ (fun k => by simp)
      exact hSame.trans hNoImp
    rw [hDeclEq, hFind]; rfl
  have hValPruned : Fir.Wasm.validateModule pruned = .ok () := by
    apply validateModule_ok_of_parts
    · exact hPrunedFnNd
    · simp [hPrunedCD, hM2CD, m1]
    · simp [hPrunedCDs, hM2CDs, m1]
    · intro o ho; rw [hPrunedOps] at ho; simp at ho; subst ho; simp [opS, RuntimeOp.closureTarget?, RuntimeOp.closureDescriptor?]
    · simp [hPrunedOps, hPrunedCollectOps, runtimeOperationsCover]
    · intro o ho; rw [hPrunedOps] at ho; simp at ho; subst ho; rfl
    · intro o ho; rw [hPrunedOps] at ho; simp at ho; subst ho; rfl
    · rw [hPrunedImp, hPrunedOps]; rfl
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simpa [Fir.Wasm.runtimeImport, Import.declaration?] using hPrunedFnNd
    · rw [hPrunedExp, hPubExportsLit]; decide
    · intro e he
      rw [hPrunedExp] at he
      obtain ⟨f, hf, hNm⟩ := hPrunedExpSurv e he
      exact Array.mem_map.mpr ⟨f, hf, hNm⟩
    · rw [hPrunedMemEq]
      refine ⟨by decide, (fun _ h => by cases h), ?_, by rw [hPrunedDataEq]; intro d hd; simp at hd⟩
      intro expName hEN e he
      have hENEq : expName = "memory" := by simpa [ResidentRuntime.residentMemory] using hEN.symm
      subst hENEq
      rw [hPrunedExp, hPubExportsLit] at he
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact simple_name_toString_ne_memory _ (by decide)
    · rw [hPrunedInit]; simp
    · intro init hinit; rw [hPrunedInit] at hinit; simp at hinit
    · simp [Module.lazyCacheInitializersValid, hPrunedInit, listAllUnique]
    · intro g hg; rw [hPrunedGlobEq] at hg
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; rfl
    · have hPrunedMemSome : pruned.memory.isSome = true := by rw [hPrunedMemEq]; rfl
      have hPrunedGlob0 : pruned.globalKinds[0]? = some .uint32 := by
        simp [Module.globalKinds, Module.cacheGlobalKinds, hPrunedInit, hPrunedGlobEq]; rfl
      intro f hf
      rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine validateFunction_ok_of_nodup pruned fn' (by simp [fn', fn])
          (by simp [fn', collectLabels, collectLabelsInstruction])
          { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
        have hCtorSig : (validationContext pruned.checkIndex pruned fn').callSignature? (.declaration `fir_alloc_ctor_0) =
            some { params := #[], results := #[.object] } := by
          have hS := hPrunedDeclSig usetCtorFn hCtorInPruned
          rw [usetCtorFn_facts.1] at hS
          have hSigEq : usetCtorFn.signature = { params := #[], results := #[.object] } := by
            simp [Function.signature, usetCtorFn_facts.2.1, usetCtorFn_facts.2.2.1]
          simpa [validationContext, CheckContext.callSignature?, hSigEq] using hS
        have hOpSig : (validationContext pruned.checkIndex pruned fn').callSignature? (.runtime opS) =
            some opS.signature := by
          simp only [validationContext, CheckContext.callSignature?, CheckIndex.callSignature?,
            Module.checkIndex, hPrunedImp]
          rw [← Array.foldl_toList]
          simp [Fir.Wasm.runtimeImport, Import.operation?, opS]
        have hLocNd : ((fn'.params ++ fn'.locals).toList.map (·.1.name)).Nodup := by simp [fn', fn]
        have hLocU : (validationContext pruned.checkIndex pruned fn').localKind? ⟨`u⟩ = some .usize :=
          validationContext_localKind_of_nodup pruned.checkIndex pruned fn' [] hLocNd (⟨`u⟩, .usize) (by simp [fn', fn])
        have hLocP : (validationContext pruned.checkIndex pruned fn').localKind? ⟨`p⟩ = some .object :=
          validationContext_localKind_of_nodup pruned.checkIndex pruned fn' [] hLocNd (⟨`p⟩, .object) (by simp [fn', fn])
        have hFnRes : (validationContext pruned.checkIndex pruned fn').function.results = #[.object] := rfl
        simp [fn', fn, opS, hFnRes, checkInstructions_cons, checkInstructions_nil, checkInstruction,
          hLocU, hLocP, hCtorSig, hOpSig, RuntimeOp.signature, AbiKind.refines,           popKinds, stackMatches,
          Bind.bind, Except.bind, pure, Except.pure, Option.mapM, Option.map, Functor.map, Except.map]
      · exact validateFunction_resetFunction hPrunedMemSome
      · exact validateFunction_usetCtorFn hPrunedMemSome (by
          have hS := hPrunedDeclSig _ hAllocInPruned
          simpa [ResidentAllocator.allocateFunction, Function.signature] using hS)
      · exact validateFunction_frontierFunction hPrunedGlob0
      · exact validateFunction_setFrontierFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_rewindFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_allocateFunction hPrunedMemSome hPrunedGlob0
  have hPostCondErr : rlCheckPostconditions rprPolicy pruned =
      .error (.manifest "resident linker left 1 function import(s)") := by
    unfold rlCheckPostconditions
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      hValPruned, hPrunedMemEq, hPrunedImp, hMainBin,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    rfl
  have hLinkModErr : ResidentLinker.linkModule rprPolicy instC =
      .error (.manifest "resident linker left 1 function import(s)") := by
    unfold ResidentLinker.linkModule
    rw [hValPol]; simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hValI]
    change (CachedExport.route instC pubExports |>.mapError Source.CompileError.manifest) >>= (fun mod => _) = _
    rw [route_empty_initializers (m := instC) rfl]
    simp only [Except.mapError, Bind.bind, Except.bind]
    rw [hRewEmpty]
    have hVR : ResidentCallSite.validateRewrites #[] instC = .ok () := rfl
    rw [hVR]; simp only [hRefineId]
    have hRelIn : rprPolicy.steps.contains .releases = true := by
      rw [← Array.contains_toList, hStepsList]; decide
    rw [hRelIn]; simp only [↓reduceIte]
    have hModId : ({ instC with functions := instC.functions } : Fir.Wasm.Module) = instC := rfl
    rw [hModId, hSpecId, hSTC]; dsimp only
    rw [hValI]
    have hValEach : rprPolicy.validateEachStep = false := rfl
    rw [hValEach]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hStepsPlannedOk]; dsimp only
    have hPub : rprPolicy.publicExports = some pubExports := rfl
    rw [hPub]; dsimp only
    unfold rlTransform; dsimp only; rw [hPruneOk]
    simp only [Except.mapError]
    rw [hPostCondErr]
  have hLinkErr : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare rawC) (#[`main].map binaryName))
      (BinaryNames.prepare rawC) =
      .error (.linker (.manifest "resident linker left 1 function import(s)")) := by
    unfold ResidentPanicReport.link
    rw [hPrepId] at hInst ⊢
    rw [hInst]; simp only [Bind.bind, Except.bind]
    have hPolEq : ({ policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } :
        ResidentLinker.Policy) = rprPolicy := rfl
    rw [hPolEq, hLinkModErr]; rfl
  exact ⟨hAcc, hSup, hNoErased, hDirect, hNoApply, ⟨rawC, hTail, hLinkErr⟩,
    compileBinaryArtifact_error_of_link_error hTail hLinkErr⟩

/-! ### Part 5C (Gap 3 FIXED): General Call-Site Reservation & Positive Regression -/

/-- A `ResidentCallSite.Rewrite` array is well-scoped when every temporary local it
requests uses the reserved `_fir_` or `inline` prefix and all rewrites agree on the
`AbiKind` of any shared temporary local name. -/
def CallSiteRewritesWellScoped (rewrites : Array ResidentCallSite.Rewrite) : Prop :=
  (∀ rw ∈ rewrites, ∀ req ∈ rw.locals,
    req.1.name.toString.startsWith "_fir_" = true ∨
    req.1.name.toString.startsWith "inline" = true) ∧
  (∀ rw1 ∈ rewrites, ∀ req1 ∈ rw1.locals,
    ∀ rw2 ∈ rewrites, ∀ req2 ∈ rw2.locals,
      req1.1 = req2.1 → req1.2 = req2.2)

/-- **General Call-Site Reservation Coverage (`BinaryNames.prepare` eliminates `Error.reservedLocal`):**
For EVERY module `m`, EVERY function `f ∈ (BinaryNames.prepare m).functions`, and EVERY
well-scoped `rewrites` array, `ResidentCallSite.reserveLocals rewrites f` succeeds
without colliding with any source parameter or local `FVarId`. -/
theorem reserveLocals_ok_of_prepared
    {m : Fir.Wasm.Module} {f : Function}
    (hf : f ∈ (BinaryNames.prepare m).functions)
    {rewrites : Array ResidentCallSite.Rewrite}
    (hWell : CallSiteRewritesWellScoped rewrites) :
    ∃ locals', ResidentCallSite.reserveLocals rewrites f = .ok { f with locals := locals' } := by
  have ⟨hParamsSep, hLocalsSep⟩ := BinaryNames.prepare_locals_separate m f hf
  apply rcsReserveLocals_ok_of_disjoint rewrites f _ hWell.2
  intro rw hrw req hreq
  have hReqPrefix := hWell.1 rw hrw req hreq
  have hNotParam : f.params.any (·.1 == req.1) = false := by
    cases hA : f.params.any (·.1 == req.1) with
    | false => rfl
    | true =>
        obtain ⟨p, hp, hEq⟩ := Array.any_eq_true'.mp hA
        have hEq' : p.1 = req.1 := beq_iff_eq.mp hEq
        have ⟨hNoFir, hNoInl⟩ := hParamsSep p hp
        rw [hEq'] at hNoFir hNoInl
        rcases hReqPrefix with h1 | h2
        · rw [h1] at hNoFir; cases hNoFir
        · rw [h2] at hNoInl; cases hNoInl
  have hNotLocal : f.locals.any (·.1 == req.1) = false := by
    cases hA : f.locals.any (·.1 == req.1) with
    | false => rfl
    | true =>
        obtain ⟨l, hl, hEq⟩ := Array.any_eq_true'.mp hA
        have hEq' : l.1 = req.1 := beq_iff_eq.mp hEq
        have ⟨hNoFir, hNoInl⟩ := hLocalsSep l hl
        rw [hEq'] at hNoFir hNoInl
        rcases hReqPrefix with h1 | h2
        · rw [h1] at hNoFir; cases hNoFir
        · rw [h2] at hNoInl; cases hNoInl
  simp [hNotParam, hNotLocal]

private def allResidentSteps : List ResidentLinker.Step := [
  .getTag, .isShared, .getObjTagNatAvailable, .readProjections,
  .closureProjections, .closureMatches, .allocator, .constructors,
  .immediateNaturals, .partialApplications, .setters, .increments,
  .releases, .tagSetters, .cacheSets, .scalarBoxesAvailable,
  .numericStrict, .numericAvailable, .bigNumeric, .natArithmeticAvailable,
  .fixedWidthAvailable, .stringOperations, .stringOperationsAvailable,
  .hashAvailable, .nameAvailable, .stringLiterals, .fallbacks,
  .fallbacksAvailable, .floatStrict, .floatAvailable, .arraysStrict,
  .arraysAvailable, .arraysTrustedStrict, .arraysTrustedAvailable,
  .byteArraysAvailable, .byteArraysTrustedAvailable, .natModStrict,
  .natModAvailable, .natShiftAvailable, .platformAvailable, .usizeAvailable,
  .directSelfTailCallsRequired, .directSelfTailCallsAvailable]

private theorem mem_allResidentSteps (s : ResidentLinker.Step) : s ∈ allResidentSteps := by
  cases s <;> simp [allResidentSteps]

private theorem callSiteRewritesForStep_all_locals_prefixed :
    ∀ s ∈ allResidentSteps, ∀ rw ∈ rlCallSiteRewritesForStep s, ∀ req ∈ rw.locals,
      req.1.name.toString.startsWith "_fir_" = true ∨
      req.1.name.toString.startsWith "inline" = true := by
  have hB : allResidentSteps.all (fun s =>
      (rlCallSiteRewritesForStep s).all fun rw =>
        rw.locals.all fun req =>
          match req.1.name with
          | .str .anonymous str =>
              str.startsWith "_fir_" || str.startsWith "inline"
          | _ => false) = true := by
    decide +kernel
  have hStr : ∀ s ∈ allResidentSteps, ∀ rw ∈ rlCallSiteRewritesForStep s, ∀ req ∈ rw.locals,
      ∃ str, req.1.name = Name.mkSimple str ∧
        (str.startsWith "_fir_" = true ∨ str.startsWith "inline" = true) ∧
        str.utf8ByteSize > 0 ∧ Lean.isIdFirst str.front = true ∧
        ((str.toRawSubstring.drop 1).toSlice?.get!.copy.toList).all Lean.isIdRest = true := by
    have hB2 : allResidentSteps.all (fun s =>
        (rlCallSiteRewritesForStep s).all fun rw =>
          rw.locals.all fun req =>
            match req.1.name with
            | .str .anonymous str =>
                (str.startsWith "_fir_" || str.startsWith "inline") &&
                decide (str.utf8ByteSize > 0) &&
                Lean.isIdFirst str.front &&
                ((str.toRawSubstring.drop 1).toSlice?.get!.copy.toList).all Lean.isIdRest
            | _ => false) = true := by
      decide +kernel
    intro s hs rw hrw req hreq
    have h1 := List.all_eq_true.mp hB2 s hs
    have h2 := Array.all_eq_true'.mp h1 rw hrw
    have h3 := Array.all_eq_true'.mp h2 req hreq
    cases hNm : req.1.name with
    | anonymous => rw [hNm] at h3; cases h3
    | num _ _ => rw [hNm] at h3; cases h3
    | str parent str =>
        cases parent with
        | str _ _ => rw [hNm] at h3; cases h3
        | num _ _ => rw [hNm] at h3; cases h3
        | anonymous =>
            rw [hNm] at h3
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3
            exact ⟨str, rfl, h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩
  intro s hs rw hrw req hreq
  obtain ⟨str, hNm, hPre, hNE, hFirst, hRest⟩ := hStr s hs rw hrw req hreq
  rw [hNm, simple_id_toString str hNE hFirst hRest]
  exact hPre

private theorem callSiteRewritesForStep_consistent :
    ∀ s1 ∈ allResidentSteps, ∀ rw1 ∈ rlCallSiteRewritesForStep s1, ∀ q1 ∈ rw1.locals,
    ∀ s2 ∈ allResidentSteps, ∀ rw2 ∈ rlCallSiteRewritesForStep s2, ∀ q2 ∈ rw2.locals,
      q1.1 = q2.1 → q1.2 = q2.2 := by
  have hB : allResidentSteps.all (fun s1 =>
      (rlCallSiteRewritesForStep s1).all fun rw1 =>
        rw1.locals.all fun q1 =>
          allResidentSteps.all fun s2 =>
            (rlCallSiteRewritesForStep s2).all fun rw2 =>
              rw2.locals.all fun q2 =>
                !(q1.1 == q2.1) || (q1.2 == q2.2)) = true := by
    decide +kernel
  intro s1 hs1 rw1 hrw1 q1 hq1 s2 hs2 rw2 hrw2 q2 hq2 hEq
  have h1 := List.all_eq_true.mp hB s1 hs1
  have h2 := Array.all_eq_true'.mp h1 rw1 hrw1
  have h3 := Array.all_eq_true'.mp h2 q1 hq1
  have h4 := List.all_eq_true.mp h3 s2 hs2
  have h5 := Array.all_eq_true'.mp h4 rw2 hrw2
  have h6 := Array.all_eq_true'.mp h5 q2 hq2
  rw [hEq] at h6
  have hRefl : (q2.1 == q2.1) = true := by cases q2.1; exact beq_self_eq_true _
  simp only [hRefl, Bool.not_true, Bool.false_or, beq_iff_eq] at h6
  exact h6

/-- **General Resident-Linker Call-Site Reservation Coverage:**
For EVERY module `m`, EVERY prepared function `f ∈ (BinaryNames.prepare m).functions`,
EVERY linker step array `steps`, and EVERY module `m'`, `ResidentCallSite.reserveLocals`
on `availableCallSiteRewrites steps m'` succeeds unconditionally. -/
theorem reserveLocals_available_ok_of_prepared
    {m m' : Fir.Wasm.Module} {steps : Array ResidentLinker.Step} {f : Function}
    (hf : f ∈ (BinaryNames.prepare m).functions) :
    ∃ locals', ResidentCallSite.reserveLocals (rlAvailableCallSiteRewrites steps m') f =
      .ok { f with locals := locals' } := by
  apply reserveLocals_ok_of_prepared hf
  have hMemStep : ∀ rw ∈ rlAvailableCallSiteRewrites steps m',
      ∃ s ∈ allResidentSteps, rw ∈ rlCallSiteRewritesForStep s := by
    intro rw hrw
    unfold rlAvailableCallSiteRewrites at hrw
    obtain ⟨hFlat, _⟩ := Array.mem_filter.mp hrw
    obtain ⟨s, _, hrwS⟩ := Array.mem_flatMap.mp hFlat
    exact ⟨s, mem_allResidentSteps s, hrwS⟩
  refine ⟨?_, ?_⟩
  · intro rw hrw req hreq
    obtain ⟨s, hs, hrwS⟩ := hMemStep rw hrw
    exact callSiteRewritesForStep_all_locals_prefixed s hs rw hrwS req hreq
  · intro rw1 hrw1 q1 hq1 rw2 hrw2 q2 hq2 hEq
    obtain ⟨s1, hs1, hrw1S⟩ := hMemStep rw1 hrw1
    obtain ⟨s2, hs2, hrw2S⟩ := hMemStep rw2 hrw2
    exact callSiteRewritesForStep_consistent s1 hs1 rw1 hrw1S q1 hq1 s2 hs2 rw2 hrw2S q2 hq2 hEq

/-- Regression program for Gap 3 (`bugs/FIR-BUG-wasm-none-binary-linker-callsite-reserved-local.md`):
`main (⟨`_fir_inline_getTag_object⟩ : tobject, borrow := true) : uint32 := .cases ...`.
With `BinaryNames.prepare` escaping `_fir_` and `inline` local `FVarId`s, this module
now passes `ResidentCallSite.reserveLocals`, links cleanly through `ResidentPanicReport.link`,
and compiles cleanly through `compileBinaryArtifact`. -/
def reservedLocalCounterexampleDecl : LCNF.Decl .impure :=
  let x : FVarId := ⟨`_fir_inline_getTag_object⟩
  let r0 : FVarId := ⟨`r0⟩
  let r1 : FVarId := ⟨`r1⟩
  let letR0 : LCNF.LetDecl .impure :=
    { fvarId := r0, binderName := `r0, type := LCNF.ImpureType.uint32, value := .lit (.uint32 0) }
  let letR1 : LCNF.LetDecl .impure :=
    { fvarId := r1, binderName := `r1, type := LCNF.ImpureType.uint32, value := .lit (.uint32 1) }
  { name := `main
    levelParams := []
    type := LCNF.ImpureType.uint32
    params := #[{ fvarId := x, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true }]
    value := .code (.cases ⟨`Bool, LCNF.ImpureType.uint32, x, #[
      .ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩ (.let letR0 (.return r0)),
      .default (.let letR1 (.return r1))]⟩)
    inlineAttr? := none }

def reservedLocalCounterexampleProgram : ImpureProgram :=
  { decls := #[reservedLocalCounterexampleDecl] }

def reservedLocalCounterexampleModule : Spec.Module :=
  Spec.Module.ofProgram reservedLocalCounterexampleProgram

private theorem refineFunctionLocals_getTag (fn : Function) :
    ResidentCallSite.refineFunctionLocals ResidentRuntime.callSiteRewrites fn = fn := by
  have hOnce : ∀ s, rcsStateFn (rcsRefineOnce ResidentRuntime.callSiteRewrites s) = rcsStateFn s := by
    intro s
    unfold rcsRefineOnce
    dsimp only
    have hCand : (ResidentRuntime.callSiteRewrites.filterMap fun rewrite =>
        rewrite.conditionalResultRefinement?.map fun refinement =>
          (refinement, rcsRefinedResultLocals rewrite.target
            ((rcsStateFn s).params.toList ++ (rcsStateFn s).locals.toList)
            (rcsStateFacts s) refinement (rcsStateFn s).body)) = #[] := by
      simp [ResidentRuntime.callSiteRewrites, rrGetTagCS]
    rw [hCand]
    cases hf : rcsStateFn s with
    | mk nm ps rs ls bd =>
        congr 1
        apply Array.ext'
        simp only [Array.toList_map]
        exact List.map_id _
  have hLoop : ∀ n s, rcsStateFn (ResidentCallSite.refineFunctionLocals.loop
      ResidentRuntime.callSiteRewrites n s) = rcsStateFn s := by
    intro n
    induction n with
    | zero => intro s; unfold ResidentCallSite.refineFunctionLocals.loop; rfl
    | succ k ih =>
        intro s
        rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
        dsimp only
        split
        · exact hOnce s
        · exact (ih _).trans (hOnce s)
  unfold ResidentCallSite.refineFunctionLocals
  exact hLoop _ _

private theorem reservedLocalCounterexample_accepted :
    Accepted reservedLocalCounterexampleModule `main ∧
    WasmSupported reservedLocalCounterexampleProgram := by
  have hHyg : ImpureHygiene.declHygienic reservedLocalCounterexampleDecl = true := by
    simp [ImpureHygiene.declHygienic, reservedLocalCounterexampleDecl, ImpureHygiene.paramIds,
      ImpureHygiene.codeBinders, ImpureHygiene.altsBinders, LCNF.Cases.alts, LCNF.Cases.resultType,
      LCNF.Cases.discr, LCNF.Alt.getCode,
      ImpureHygiene.bindersUnique, bindersUnique_go_cons, bindersUnique_go_nil,
      ImpureHygiene.codeScoped, ImpureHygiene.altsScoped, ImpureHygiene.letValueScoped,
      LCNF.ImpureType.uint32, LCNF.ImpureType.tobject]
  have hAcc : Accepted reservedLocalCounterexampleModule `main := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith
    have hMod : Spec.checkModule .bits32 reservedLocalCounterexampleModule = true := by
      have hChk : (Spec.Check.declaration .bits32 .leanC reservedLocalCounterexampleProgram
          reservedLocalCounterexampleDecl).isOk = true := by decide +kernel
      have hTyped : Spec.checkTypedImpureProgram .bits32 .leanC reservedLocalCounterexampleProgram = true := by
        simp only [Spec.checkTypedImpureProgram, Bool.and_eq_true]
        refine ⟨⟨by decide, ?_⟩, ?_⟩
        · rw [Array.all_eq_true']; intro d hd
          simp only [reservedLocalCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hHyg
        · rw [Array.all_eq_true']; intro d hd
          simp only [reservedLocalCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd; exact hChk
      simp only [Spec.checkModule, reservedLocalCounterexampleModule, Spec.Module.ofProgram, hTyped,
        Bool.and_eq_true, List.nodup_nil, decide_true, List.all_nil, and_true, true_and]
      rw [Array.all_eq_true']; intro d hd
      simp only [reservedLocalCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd; decide +kernel
    rw [hMod]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hCert : (Spec.RC.certify true .bits32 reservedLocalCounterexampleModule `main).isOk = true := by decide +kernel
    cases hC : Spec.RC.certify true .bits32 reservedLocalCounterexampleModule `main with
    | ok _ => rfl
    | error _ => simp [hC, Except.isOk, Except.toBool] at hCert
  have hWasmSup : WasmSupported reservedLocalCounterexampleProgram := by
    unfold WasmSupported supportedProgram
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, by decide +kernel⟩, by decide +kernel⟩
    rw [Array.all_eq_true']; intro d hd
    simp only [reservedLocalCounterexampleProgram, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    simp only [supportedDecl, hHyg, Bool.true_and]
    have hAK : abiKind? LCNF.ImpureType.tobject = .ok (some AbiKind.tobject) := rfl
    have hKnown : abiTypeKnown LCNF.ImpureType.tobject = true := rfl
    have hNErased : erasedOnlyParameter reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl
        { fvarId := ⟨`_fir_inline_getTag_object⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } = false := by
      simp [erasedOnlyParameter, fvarUsesOnlyAtErasedParameters, lwFvarUsesOnlyAux,
        reservedLocalCounterexampleDecl, LCNF.Cases.discr, sameFVar]
    have hDPK : declarationParamKind? reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl
        { fvarId := ⟨`_fir_inline_getTag_object⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } =
        some AbiKind.tobject := by
      unfold declarationParamKind?
      simp [hAK, hNErased]
    have hP : addSupportedDeclarationParams? reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl =
        some [(⟨`_fir_inline_getTag_object⟩, .tobject)] := by
      unfold addSupportedDeclarationParams?
      rw [← Array.foldlM_toList]
      rw [show reservedLocalCounterexampleDecl.params.toList =
        [{ fvarId := ⟨`_fir_inline_getTag_object⟩, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true }] from rfl]
      simp [hKnown, hDPK, insertLocal, Bind.bind, Option.bind, pure]
    have hDeclParamUniq : declarationParameterIdsUnique reservedLocalCounterexampleDecl = true := by decide +kernel
    have hTypeKnown : abiTypeKnown reservedLocalCounterexampleDecl.type = true := rfl
    have hEffRes : effectiveDeclarationResultKind? reservedLocalCounterexampleDecl = some .uint32 := by decide +kernel
    simp only [hP, hDeclParamUniq, hTypeKnown, hEffRes, Bool.true_and,
      show reservedLocalCounterexampleDecl.value =
        .code (.cases ⟨`Bool, LCNF.ImpureType.uint32, ⟨`_fir_inline_getTag_object⟩, #[
          .ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩
            (.let { fvarId := ⟨`r0⟩, binderName := `r0, type := LCNF.ImpureType.uint32,
                    value := .lit (.uint32 0) } (.return ⟨`r0⟩)),
          .default
            (.let { fvarId := ⟨`r1⟩, binderName := `r1, type := LCNF.ImpureType.uint32,
                    value := .lit (.uint32 1) } (.return ⟨`r1⟩))]⟩) from rfl,
      supportedCode, supportedCodeWithJoins, LCNF.Cases.alts, LCNF.Cases.discr, LCNF.Cases.resultType,
      supportedAltsWithJoins]
    decide +kernel
  exact ⟨hAcc, hWasmSup⟩

private theorem getTagFunction_no_self :
    ∀ i ∈ ResidentRuntime.getTagFunction.body, NoDirectSelfCall ResidentRuntime.getTagFunction.name i := by
  have hAll : ResidentRuntime.getTagFunction.body.all
      (instrNoDirectSelfCall ResidentRuntime.getTagFunction.name) = true := by
    decide +kernel
  exact fun i hi => noDirectSelfCall_of_bool _ i (List.all_eq_true.mp hAll i hi)

private theorem ci_step {ctx : CheckContext} {st st' : Option OperandStack}
    {i : Instruction} {rest : List Instruction} {res : Flow}
    (hi : checkInstruction ctx st i = .ok { fallthrough := st', branches := [] })
    (hr : checkInstructions ctx st' rest = .ok res) :
    checkInstructions ctx st (i :: rest) = .ok res := by
  rw [checkInstructions_cons, hi]; dsimp only [Bind.bind, Except.bind]
  rw [hr]; simp [pure, Except.pure]

private theorem ci_nil {ctx : CheckContext} {st : Option OperandStack} :
    checkInstructions ctx st [] = .ok { fallthrough := st, branches := [] } := rfl

private theorem ci_localGet {ctx : CheckContext} {xs : OperandStack} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k) :
    checkInstruction ctx (some xs) (.localGet v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hv, pure, Except.pure]

private theorem ci_localSet {ctx : CheckContext} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k) :
    checkInstruction ctx (some [k]) (.localSet v) =
      .ok { fallthrough := some [], branches := [] } := by
  have hPop : popKinds ctx.function.name [k] [k] = .ok [] := by cases k <;> rfl
  simp [checkInstruction, hv, hPop, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem ci_i32Const {ctx : CheckContext} {xs : OperandStack} {k : AbiKind} {v : UInt32}
    (hk : k.valueType = .i32) :
    checkInstruction ctx (some xs) (.i32Const k v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hk, pure, Except.pure]

private theorem ci_i64Const {ctx : CheckContext} {xs : OperandStack} {k : AbiKind} {v : UInt64}
    (hk : k.valueType = .i64) :
    checkInstruction ctx (some xs) (.i64Const k v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hk, pure, Except.pure]

private theorem ci_i32And {ctx : CheckContext} {a b : AbiKind}
    (ha : a.valueType = .i32) (hb : b.valueType = .i32) :
    checkInstruction ctx (some [a, b]) .i32And =
      .ok { fallthrough := some [.uint32], branches := [] } := by
  cases a <;> cases b <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i32ShrU {ctx : CheckContext} {a b : AbiKind}
    (ha : a.valueType = .i32) (hb : b.valueType = .i32) :
    checkInstruction ctx (some [a, b]) .i32ShrU =
      .ok { fallthrough := some [.uint32], branches := [] } := by
  cases a <;> cases b <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i32Eq {ctx : CheckContext} {a : AbiKind} (ha : a.valueType = .i32) :
    checkInstruction ctx (some [a, a]) .i32Eq =
      .ok { fallthrough := some [.uint32], branches := [] } := by
  cases a <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i64Eq {ctx : CheckContext} {a b : AbiKind}
    (ha : a.valueType = .i64) (hb : b.valueType = .i64) :
    checkInstruction ctx (some [a, b]) .i64Eq =
      .ok { fallthrough := some [.uint32], branches := [] } := by
  cases a <;> cases b <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i64ExtendI32U {ctx : CheckContext} {a k : AbiKind}
    (ha : a.valueType = .i32) (hk : k.valueType = .i64) :
    checkInstruction ctx (some [a]) (.i64ExtendI32U k) =
      .ok { fallthrough := some [k], branches := [] } := by
  cases a <;> cases k <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i32Load {ctx : CheckContext} {a k : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (ha : a.valueType = .i32) (hk : k.valueType = .i32) :
    checkInstruction ctx (some [a]) (.i32Load k off) =
      .ok { fallthrough := some [k], branches := [] } := by
  simp only [checkInstruction, valCheckLoadPhysical, hMem, hk, beq_self_eq_true, ↓reduceIte,
    Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  cases a <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_i64Load {ctx : CheckContext} {a k : AbiKind} {off : UInt32}
    (hMem : ctx.module.memory.isSome = true) (ha : a.valueType = .i32) (hk : k.valueType = .i64) :
    checkInstruction ctx (some [a]) (.i64Load k off) =
      .ok { fallthrough := some [k], branches := [] } := by
  simp only [checkInstruction, valCheckLoadPhysical, hMem, hk, beq_self_eq_true, ↓reduceIte,
    Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  cases a <;> simp_all [AbiKind.valueType] <;> rfl

private theorem ci_ret1 {ctx : CheckContext} {k : AbiKind}
    (hr : ctx.function.results = #[k]) :
    checkInstruction ctx (some [k]) .ret =
      .ok { fallthrough := none, branches := [] } := by
  have hM : stackMatches [k] [k] = true := by cases k <;> rfl
  simp [checkInstruction, hr, hM, pure, Except.pure]

private theorem ci_unreachable {ctx : CheckContext} {st : Option OperandStack} :
    checkInstruction ctx st .unreachable =
      .ok { fallthrough := none, branches := [] } := by
  simp [checkInstruction, pure, Except.pure]

private theorem ci_call1 {ctx : CheckContext} {t : CallTarget} {a r : AbiKind}
    (hSig : ctx.callSignature? t = some { params := #[a], results := #[r] }) :
    checkInstruction ctx (some [a]) (.call t) =
      .ok { fallthrough := some [r], branches := [] } := by
  have hPop : popKinds ctx.function.name [a] [a] = .ok [] := by cases a <;> rfl
  simp [checkInstruction, hSig, hPop, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

private theorem ci_ifElse_u32 {ctx : CheckContext} {t e : List Instruction}
    {ft fe ftOut : Option OperandStack}
    (ht : checkInstructions ctx (some []) t = .ok { fallthrough := ft, branches := [] })
    (he : checkInstructions ctx (some []) e = .ok { fallthrough := fe, branches := [] })
    (hm : mergeFallthrough ctx.function.name ft fe = .ok ftOut)
    (hOk : ftOut = some [] ∨ ftOut = none) :
    checkInstruction ctx (some [.uint32]) (.ifElse t e) =
      .ok { fallthrough := ftOut, branches := [] } := by
  have hPop : popKinds ctx.function.name [.uint32] [.uint32] = .ok [] := rfl
  simp only [checkInstruction, hPop, ht, he, hm, Bind.bind, Except.bind, pure, Except.pure,
    Option.mapM, Functor.map, Except.map, List.append_nil]
  rcases hOk with rfl | rfl <;> rfl

private theorem validateFunction_getTagFunction
    {m : Fir.Wasm.Module} (hMem : m.memory.isSome = true) :
    Fir.Wasm.validateFunction m ResidentRuntime.getTagFunction = .ok () := by
  let fn := ResidentRuntime.getTagFunction
  let ctx := validationContext m.checkIndex m fn
  have hLocNd : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup := by decide +kernel
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup := by decide +kernel
  have hLabNd : (collectLabels fn.body).Nodup := by decide +kernel
  have hObj : ctx.localKind? ⟨`object⟩ = some .tobject :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (⟨`object⟩, .tobject)
      (by decide +kernel)
  have hRes : ctx.localKind? ⟨`result⟩ = some .uint64 :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (⟨`result⟩, .uint64)
      (by decide +kernel)
  have hMemCtx : ctx.module.memory.isSome = true := hMem
  have hResArr : ctx.function.results = #[.uint64] := rfl
  have hUnr : checkInstructions ctx (some []) [.unreachable] =
      .ok { fallthrough := none, branches := [] } :=
    ci_step ci_unreachable ci_nil
  have hInnerLoad : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i64Load .uint64 (UInt32.ofNat Fir.Wasm.Concrete.headerBytes),
        .localSet ⟨`result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i64Load hMemCtx rfl rfl)
      (ci_step (ci_localSet hRes) ci_nil))
  have hPromInner : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
        .i32Const .uint32 Fir.Wasm.Concrete.promotedTagMarker, .i32Eq,
        .ifElse
          [.localGet ⟨`object⟩, .i64Load .uint64 (UInt32.ofNat Fir.Wasm.Concrete.headerBytes),
            .localSet ⟨`result⟩]
          [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hInnerLoad hUnr rfl (Or.inl rfl)) ci_nil))))
  have hProm : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerFlagsOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.persistentFlag, .i32And,
        .i32Const .uint32 Fir.Wasm.Concrete.persistentFlag, .i32Eq,
        .ifElse
          [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
            .i32Const .uint32 Fir.Wasm.Concrete.promotedTagMarker, .i32Eq,
            .ifElse
              [.localGet ⟨`object⟩, .i64Load .uint64 (UInt32.ofNat Fir.Wasm.Concrete.headerBytes),
                .localSet ⟨`result⟩]
              [.unreachable]]
          [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
        (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
          (ci_step (ci_ifElse_u32 hPromInner hUnr rfl (Or.inl rfl)) ci_nil))))))
  have hCtorTag : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
        .i64ExtendI32U .uint64, .localSet ⟨`result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i64ExtendI32U rfl rfl) (ci_step (ci_localSet hRes) ci_nil)))
  have hNatBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerKindOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.natural.code, .i32Eq,
        .ifElse _ [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hProm hUnr rfl (Or.inl rfl)) ci_nil))))
  have hHeapKind : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerKindOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.constructor.code, .i32Eq,
        .ifElse _ _] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hCtorTag hNatBranch rfl (Or.inl rfl))
          ci_nil))))
  have hLiveBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerFlagsOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.liveFlag, .i32And,
        .i32Const .uint32 Fir.Wasm.Concrete.liveFlag, .i32Eq,
        .ifElse _ [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
        (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
          (ci_step (ci_ifElse_u32 hHeapKind hUnr rfl (Or.inl rfl)) ci_nil))))))
  have hAlignBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩,
        .i32Const .uint32 (UInt32.ofNat (Fir.Wasm.Concrete.target.heapAlignment - 1)), .i32And,
        .i32Const .uint32 0, .i32Eq,
        .ifElse _ [.unreachable]] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hLiveBranch hUnr rfl (Or.inl rfl)) ci_nil)))))
  have hHeapBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Const .tobject 0, .i32Eq,
        .ifElse [.unreachable] _] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
      (ci_step (ci_ifElse_u32 hUnr hAlignBranch rfl (Or.inl rfl)) ci_nil)))
  have hScalarBranch : checkInstructions ctx (some [])
      [.localGet ⟨`object⟩, .i32Const .uint32 1, .i32ShrU,
        .i64ExtendI32U .uint64, .localSet ⟨`result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObj) (ci_step (ci_i32Const rfl) (ci_step (ci_i32ShrU rfl rfl)
      (ci_step (ci_i64ExtendI32U rfl rfl) (ci_step (ci_localSet hRes) ci_nil))))
  refine validateFunction_ok_of_nodup m fn hLocNd hLabNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  change checkInstructions ctx (some [])
    [.localGet ⟨`object⟩, .i32Const .uint32 1, .i32And,
      .ifElse _ _, .localGet ⟨`result⟩, .ret] = _
  exact ci_step (ci_localGet hObj) (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
    (ci_step (ci_ifElse_u32 hScalarBranch hHeapBranch rfl (Or.inl rfl))
      (ci_step (ci_localGet hRes) (ci_step (ci_ret1 hResArr) ci_nil)))))

private theorem validateFunction_inlinedGetTagMain
    {m : Fir.Wasm.Module} {xEsc : FVarId}
    (hMem : m.memory.isSome = true)
    (hGetTagSig : m.checkIndex.callSignature? (.declaration ResidentRuntime.getTagName) =
      some { params := #[.tobject], results := #[.uint64] })
    (hNeR0 : xEsc ≠ ⟨`r0⟩) (hNeR1 : xEsc ≠ ⟨`r1⟩)
    (hNeObj : xEsc ≠ ⟨`_fir_inline_getTag_object⟩)
    (hNeRes : xEsc ≠ ⟨`_fir_inline_getTag_result⟩) :
    let b0 := rrGetTagCS.body.map (rrRewriteRtInstr .getTag ResidentRuntime.getTagName)
    let fn : Function := {
      name := `main
      params := #[(xEsc, .tobject)]
      results := #[.uint32]
      locals := #[(⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32)] ++ rrGetTagCS.locals
      body := [.localGet xEsc] ++ b0 ++ [
        .i64Const .uint64 0,
        .i64Eq,
        .ifElse
          [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
          [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] }
    Fir.Wasm.validateFunction m fn = .ok () := by
  intro b0 fn
  let ctx := validationContext m.checkIndex m fn
  have hLocNd : ((fn.params ++ fn.locals).map (·.fst)).toList.Nodup := by
    have hRestNd : ([⟨`r0⟩, ⟨`r1⟩, ⟨`_fir_inline_getTag_object⟩, ⟨`_fir_inline_getTag_result⟩] : List FVarId).Nodup := by
      decide
    have hNotMem : xEsc ∉ ([⟨`r0⟩, ⟨`r1⟩, ⟨`_fir_inline_getTag_object⟩, ⟨`_fir_inline_getTag_result⟩] : List FVarId) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hNeR0, hNeR1, hNeObj, hNeRes⟩
    have hEqL : ((fn.params ++ fn.locals).map (·.fst)).toList =
        xEsc :: [⟨`r0⟩, ⟨`r1⟩, ⟨`_fir_inline_getTag_object⟩, ⟨`_fir_inline_getTag_result⟩] := by
      simp [fn, rrGetTagCS]; exact ⟨rfl, rfl⟩
    rw [hEqL]
    exact List.nodup_cons.mpr ⟨hNotMem, hRestNd⟩
  have hLocNameNd : ((fn.params ++ fn.locals).toList.map (·.fst.name)).Nodup := by
    have hRestNd : ([`r0, `r1, `_fir_inline_getTag_object, `_fir_inline_getTag_result] : List Name).Nodup := by
      decide
    have hNotMem : xEsc.name ∉ ([`r0, `r1, `_fir_inline_getTag_object, `_fir_inline_getTag_result] : List Name) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => hNeR0 (by cases xEsc; simp at h; subst h; rfl),
              fun h => hNeR1 (by cases xEsc; simp at h; subst h; rfl),
              fun h => hNeObj (by cases xEsc; simp at h; subst h; rfl),
              fun h => hNeRes (by cases xEsc; simp at h; subst h; rfl)⟩
    have hEqL : ((fn.params ++ fn.locals).toList.map (·.fst.name)) =
        xEsc.name :: [`r0, `r1, `_fir_inline_getTag_object, `_fir_inline_getTag_result] := by
      simp [fn, rrGetTagCS]; exact ⟨rfl, rfl⟩
    rw [hEqL]
    exact List.nodup_cons.mpr ⟨hNotMem, hRestNd⟩
  have hLabNd : (collectLabels fn.body).Nodup := by
    simp [fn, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, collectLabels,
      collectLabelsInstruction]
  have hXEscLoc : ctx.localKind? xEsc = some .tobject :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (xEsc, .tobject)
      (by simp [fn])
  have hR0Loc : ctx.localKind? ⟨`r0⟩ = some .uint32 :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (⟨`r0⟩, .uint32)
      (by simp [fn])
  have hR1Loc : ctx.localKind? ⟨`r1⟩ = some .uint32 :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd (⟨`r1⟩, .uint32)
      (by simp [fn])
  have hObjLoc : ctx.localKind? ⟨`_fir_inline_getTag_object⟩ = some .tobject :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd
      (⟨`_fir_inline_getTag_object⟩, .tobject)
      (by change _ ∈ ([(xEsc, .tobject), (⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32),
            (⟨`_fir_inline_getTag_object⟩, .tobject), (⟨`_fir_inline_getTag_result⟩, .uint64)] :
            List (FVarId × AbiKind)); simp)
  have hResLoc : ctx.localKind? ⟨`_fir_inline_getTag_result⟩ = some .uint64 :=
    validationContext_localKind_of_nodup m.checkIndex m fn [] hLocNameNd
      (⟨`_fir_inline_getTag_result⟩, .uint64)
      (by change _ ∈ ([(xEsc, .tobject), (⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32),
            (⟨`_fir_inline_getTag_object⟩, .tobject), (⟨`_fir_inline_getTag_result⟩, .uint64)] :
            List (FVarId × AbiKind)); simp)
  have hSigCtx : ctx.callSignature? (.declaration ResidentRuntime.getTagName) =
      some { params := #[.tobject], results := #[.uint64] } := hGetTagSig
  have hMemCtx : ctx.module.memory.isSome = true := hMem
  have hResArr : ctx.function.results = #[.uint32] := rfl
  have hCtorFast : checkInstructions ctx (some [])
      [.localGet ⟨`_fir_inline_getTag_object⟩,
        .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
        .i64ExtendI32U .uint64,
        .localSet ⟨`_fir_inline_getTag_result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObjLoc) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i64ExtendI32U rfl rfl) (ci_step (ci_localSet hResLoc) ci_nil)))
  have hCallFallback : checkInstructions ctx (some [])
      [.localGet ⟨`_fir_inline_getTag_object⟩,
        .call (.declaration ResidentRuntime.getTagName),
        .localSet ⟨`_fir_inline_getTag_result⟩] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObjLoc) (ci_step (ci_call1 hSigCtx)
      (ci_step (ci_localSet hResLoc) ci_nil))
  have hHeapGetTag : checkInstructions ctx (some [])
      [.localGet ⟨`_fir_inline_getTag_object⟩,
        .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerKindOffset),
        .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.constructor.code, .i32Eq,
        .ifElse _ _] = .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObjLoc) (ci_step (ci_i32Load hMemCtx rfl rfl)
      (ci_step (ci_i32Const rfl) (ci_step (ci_i32Eq rfl)
        (ci_step (ci_ifElse_u32 hCtorFast hCallFallback rfl (Or.inl rfl)) ci_nil))))
  have hScalarGetTag : checkInstructions ctx (some [])
      [.localGet ⟨`_fir_inline_getTag_object⟩, .i32Const .uint32 1, .i32ShrU,
        .i64ExtendI32U .uint64, .localSet ⟨`_fir_inline_getTag_result⟩] =
      .ok { fallthrough := some [], branches := [] } :=
    ci_step (ci_localGet hObjLoc) (ci_step (ci_i32Const rfl) (ci_step (ci_i32ShrU rfl rfl)
      (ci_step (ci_i64ExtendI32U rfl rfl) (ci_step (ci_localSet hResLoc) ci_nil))))
  have hBranch0 : checkInstructions ctx (some [])
      [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret] =
      .ok { fallthrough := none, branches := [] } :=
    ci_step (ci_i32Const rfl) (ci_step (ci_localSet hR0Loc)
      (ci_step (ci_localGet hR0Loc) (ci_step (ci_ret1 hResArr) ci_nil)))
  have hBranch1 : checkInstructions ctx (some [])
      [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret] =
      .ok { fallthrough := none, branches := [] } :=
    ci_step (ci_i32Const rfl) (ci_step (ci_localSet hR1Loc)
      (ci_step (ci_localGet hR1Loc) (ci_step (ci_ret1 hResArr) ci_nil)))
  have hBodyEq : fn.body = [
      .localGet xEsc,
      .localSet ⟨`_fir_inline_getTag_object⟩,
      .localGet ⟨`_fir_inline_getTag_object⟩,
      .i32Const .uint32 1,
      .i32And,
      .ifElse
        [.localGet ⟨`_fir_inline_getTag_object⟩, .i32Const .uint32 1, .i32ShrU,
          .i64ExtendI32U .uint64, .localSet ⟨`_fir_inline_getTag_result⟩]
        [.localGet ⟨`_fir_inline_getTag_object⟩,
          .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerKindOffset),
          .i32Const .uint32 Fir.Wasm.Concrete.ObjectKind.constructor.code, .i32Eq,
          .ifElse
            [.localGet ⟨`_fir_inline_getTag_object⟩,
              .i32Load .uint32 (UInt32.ofNat Fir.Wasm.Concrete.headerAux0Offset),
              .i64ExtendI32U .uint64,
              .localSet ⟨`_fir_inline_getTag_result⟩]
            [.localGet ⟨`_fir_inline_getTag_object⟩,
              .call (.declaration ResidentRuntime.getTagName),
              .localSet ⟨`_fir_inline_getTag_result⟩]],
      .localGet ⟨`_fir_inline_getTag_result⟩,
      .i64Const .uint64 0,
      .i64Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
        [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] := by
    simp only [fn, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl
  refine validateFunction_ok_of_nodup m fn hLocNd hLabNd
    { fallthrough := none, branches := [] } ?_ rfl (fun _ h => by cases h)
  change checkInstructions ctx (some []) fn.body = _
  rw [hBodyEq]
  exact ci_step (ci_localGet hXEscLoc) (ci_step (ci_localSet hObjLoc)
    (ci_step (ci_localGet hObjLoc) (ci_step (ci_i32Const rfl) (ci_step (ci_i32And rfl rfl)
      (ci_step (ci_ifElse_u32 hScalarGetTag hHeapGetTag rfl (Or.inl rfl))
        (ci_step (ci_localGet hResLoc) (ci_step (ci_i64Const rfl) (ci_step (ci_i64Eq rfl rfl)
          (ci_step (ci_ifElse_u32 hBranch0 hBranch1 rfl (Or.inr rfl)) ci_nil)))))))))

private theorem rlApplyStepsPlanned_getTag_tail_eq_of_at3
    (m0 m1 m2 : Fir.Wasm.Module) (userFns1 extraHelpers : Array Function)
    (hPlan1 : rlApplyPersistentPlan
      #[.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters] m0 = .ok m1)
    (hTail4 : rlApplyStepsPlanned 4
      [.cacheSets, .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] #[] m1 = .ok m2)
    (hFns2 : m2.functions = userFns1 ++ extraHelpers)
    (hUser3 : userFns1[3]? = some ResidentRuntime.getTagFunction) :
    rlApplyStepsPlanned 3
      [.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] #[] m0 = .ok m2 := by
  have hEqCount : ∀ (mA : Fir.Wasm.Module),
      mA.functions[3]? = some ResidentRuntime.getTagFunction →
      rlHelperTailCalls 3 mA = rlHelperTailCalls 4 mA := by
    intro mA hAt3
    unfold rlHelperTailCalls
    congr 1
    apply Array.ext'
    rw [Array.toList_mapIdx, Array.toList_mapIdx]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_mapIdx, Array.getElem_toList]
    by_cases hLt3 : i < 3
    · have hLt4 : i < 4 := by omega
      simp [hLt3, hLt4]
    · by_cases hEq3 : i = 3
      · subst hEq3
        have hVal3 : mA.functions[3]'(by simpa using hi1) = ResidentRuntime.getTagFunction := by
          have := Array.getElem?_eq_getElem (by simpa using hi1 : 3 < mA.functions.size)
          exact Option.some.inj (this.symm.trans hAt3)
        simp only [show ¬ (3 < 3) from by omega, show (3 < 4) from by omega, ↓reduceIte, hVal3]
        exact tailCall_rewriteFunction_eq_of_no_self ResidentRuntime.getTagFunction getTagFunction_no_self
      · have hNot4 : ¬ (i < 4) := by omega
        simp [hLt3, hNot4]
  simp only [rlApplyStepsPlanned, rlIsTailCallStep, rlRequiresMaterializedBodies,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hTail4 ⊢
  have hP1Arr : (((((((((((((#[] : Array ResidentLinker.Step).push .getTag).push
      .getObjTagNatAvailable).push .readProjections).push .allocator).push
      .closureProjections).push .closureMatches).push .constructors).push
      .immediateNaturals).push .partialApplications).push .setters).push
      .increments).push .releases).push .tagSetters =
      #[.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters] := rfl
  rw [hP1Arr, hPlan1]
  dsimp only
  have hEmp : rlApplyPersistentPlan #[] m1 = .ok m1 := rfl
  rw [hEmp] at hTail4; dsimp only at hTail4
  cases hC : rlApplyStep false .cacheSets m1 with
  | error e => rw [hC] at hTail4; cases hTail4
  | ok mC =>
      rw [hC] at hTail4; dsimp only at hTail4 ⊢
      cases hP2 : rlApplyPersistentPlan _ mC with
      | error e => rw [hP2] at hTail4; cases hTail4
      | ok mPre =>
          rw [hP2] at hTail4; dsimp only at hTail4 ⊢
          have hTC4 : rlHelperTailCalls 4 mPre = m2 := by
            change rlApplyPersistentPlan #[] (rlHelperTailCalls 4 mPre) = .ok m2 at hTail4
            exact Except.ok.inj hTail4
          have hUser3Lt : 3 < userFns1.size := by
            cases hLt : decide (3 < userFns1.size) with
            | true => exact of_decide_eq_true hLt
            | false =>
                rw [Array.getElem?_eq_none (Nat.le_of_not_lt (of_decide_eq_false hLt))] at hUser3
                cases hUser3
          have hSzPre : 3 < mPre.functions.size := by
            have hSz := congrArg (fun mod => mod.functions.size) hTC4
            simp [rlHelperTailCalls, hFns2] at hSz; omega
          have hAt3 : mPre.functions[3]? = some ResidentRuntime.getTagFunction := by
            have h3 := congrArg (fun mod => mod.functions[3]?) hTC4
            rw [hFns2] at h3
            have hLhs : (rlHelperTailCalls 4 mPre).functions[3]? = mPre.functions[3]? := by
              simp [rlHelperTailCalls, Array.getElem?_eq_getElem hSzPre]
            have hRhs : (userFns1 ++ extraHelpers)[3]? = some ResidentRuntime.getTagFunction := by
              have hLt : 3 < (userFns1 ++ extraHelpers).size := by simp; omega
              rw [Array.getElem?_eq_getElem hLt, Array.getElem_append_left hUser3Lt]
              rw [← Array.getElem?_eq_getElem hUser3Lt]; exact hUser3
            exact hLhs.symm.trans (h3.trans hRhs)
          change rlApplyPersistentPlan #[] (rlHelperTailCalls 3 mPre) = .ok m2
          rw [hEqCount mPre hAt3, hTC4]; rfl

/-- **Positive Regression (Gap 3 FIXED — `bugs/FIR-BUG-wasm-none-binary-linker-callsite-reserved-local.md`):**
With `BinaryNames.prepare` escaping `_fir_` and `inline` local `FVarId`s,
`reservedLocalCounterexampleModule` (whose parameter is `⟨`_fir_inline_getTag_object⟩`)
now passes `ResidentCallSite.reserveLocals`, links cleanly through `ResidentPanicReport.link`,
and compiles cleanly through `compileBinaryArtifact`. -/
theorem reservedLocalCounterexample_fixed {Export Abi : Type}
    (lookupExport : ByteArray → Name → Option (Export × Abi)) :
    Accepted reservedLocalCounterexampleModule `main ∧
    (binaryBackend lookupExport).Supported reservedLocalCounterexampleModule.program #[`main] ∧
    (∃ source linked,
      Fir.Compiler.Contract.lowerWithTailCalls reservedLocalCounterexampleModule.program = .ok source ∧
      ResidentPanicReport.link { capacity := floorReportBytes }
        (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare source)
          (#[`main].map binaryName))
        (BinaryNames.prepare source) = .ok (linked, floorReportDescriptor) ∧
      Fir.Wasm.validateModule linked = .ok () ∧
      linked.imports = #[] ∧
      linked.runtimeOperations = #[] ∧
      binaryName `main ∈ linked.exports) ∧
    ((∃ art : BinaryArtifact,
        compileBinaryArtifact reservedLocalCounterexampleModule.program #[`main] = .ok art ∧
        Fir.Wasm.validateModule art.linked = .ok () ∧
        binaryName `main ∈ art.linked.exports) ∨
      compileBinaryArtifact reservedLocalCounterexampleModule.program #[`main] =
        .error binaryTooLargeError) := by
  have ⟨hAcc, hWasmSup⟩ := reservedLocalCounterexample_accepted
  have hSupEntries : SupportedEntries reservedLocalCounterexampleModule.program #[`main] := by
    refine ⟨hWasmSup, by simp, ?_⟩
    intro e he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨reservedLocalCounterexampleDecl,
      by simp [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram],
      rfl, _, rfl⟩
  have hResExt : ∀ d ∈ reservedLocalCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → residentExtern d = true := by
    intro d hd attr hExt
    simp only [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hNoPanic : ∀ d ∈ reservedLocalCounterexampleModule.program.decls, ∀ attr,
      d.value = .extern attr → d.name ≠ `panicCore := by
    intro d hd attr hExt
    simp only [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; cases hExt
  have hSup : (binaryBackend lookupExport).Supported reservedLocalCounterexampleModule.program #[`main] :=
    ⟨hSupEntries, hResExt⟩
  have hNoErased : NoErasedCachedCalls reservedLocalCounterexampleModule.program := by
    intro d hd _ _
    have hCache : cachedDeclarationNames reservedLocalCounterexampleProgram = #[] := by decide +kernel
    change d ∈ cachedDeclarationNames reservedLocalCounterexampleProgram at hd
    rw [hCache] at hd; simp at hd
  have hDirect : DirectErasedJumpsProgram reservedLocalCounterexampleModule.program := by
    intro d hd
    simp only [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    intro locals _
    simp [DirectErasedJumpsCode, DirectErasedJumpsAlts, LCNF.Cases.alts]
    constructor
    · split <;> trivial
    · split <;> trivial
  have hNoApply : NoApplyNameCollision reservedLocalCounterexampleModule.program := by
    intro d hd
    simp only [reservedLocalCounterexampleModule, Spec.Module.ofProgram, reservedLocalCounterexampleProgram,
      List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd; rfl
  obtain ⟨raw, lowered, installed, _, hLow, hTail, hInst, hValI, _, _, _, _⟩ :=
    installFunctions_and_route_ok_of_accepted hAcc hSupEntries hResExt hNoPanic hNoErased hDirect hNoApply
  let xRaw : FVarId := ⟨`_fir_inline_getTag_object⟩
  let xEsc : FVarId := binaryLocalName xRaw
  let fn : Function := {
    name := `main
    params := #[(xRaw, .tobject)]
    results := #[.uint32]
    locals := #[(⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32)]
    body := [
      .localGet xRaw,
      .call (.runtime .getTag),
      .i64Const .uint64 0,
      .i64Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
        [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] }
  let rawC : Fir.Wasm.Module := {
    imports := #[Fir.Wasm.runtimeImport 0 .getTag]
    functions := #[fn]
    exports := #[`main]
    initializers := #[]
    runtimeOperations := #[.getTag] }
  have hLowC : Fir.Wasm.lower reservedLocalCounterexampleModule.program = .ok rawC := by
    change Fir.Wasm.lower reservedLocalCounterexampleProgram = .ok rawC
    rw [Fir.Wasm.lower, Fir.Wasm.lowerWithClosureTargetFilter_ok_iff]
    refine ⟨#[fn], #[], ?_, ?_, ?_, ?_, ?_⟩
    · have hDecl : lowerDeclWithClosureCandidates reservedLocalCounterexampleProgram #[] none
          reservedLocalCounterexampleDecl = .ok (some fn) := by
        exact gcLowerDeclCodeEq
          (code := .cases ⟨`Bool, LCNF.ImpureType.uint32, xRaw, #[
            .ctorAlt ⟨`Bool.false, 0, 0, 0, 0⟩
              (.let { fvarId := ⟨`r0⟩, binderName := `r0, type := LCNF.ImpureType.uint32,
                      value := .lit (.uint32 0) } (.return ⟨`r0⟩)),
            .default
              (.let { fvarId := ⟨`r1⟩, binderName := `r1, type := LCNF.ImpureType.uint32,
                      value := .lit (.uint32 1) } (.return ⟨`r1⟩))]⟩)
          (params := [(xRaw, .tobject)])
          (collected := [(⟨`r1⟩, .uint32), (⟨`r0⟩, .uint32)])
          (refined := [(⟨`r1⟩, .uint32), (⟨`r0⟩, .uint32)])
          (resKind := .uint32)
          rfl
          (by have hCK : checkedAbiKind? LCNF.ImpureType.tobject = .ok (some AbiKind.tobject) := rfl
              have hNErased : erasedOnlyParameter reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl
                  { fvarId := xRaw, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } = false := by
                simp [erasedOnlyParameter, fvarUsesOnlyAtErasedParameters, lwFvarUsesOnlyAux,
                  reservedLocalCounterexampleDecl, LCNF.Cases.discr, sameFVar, xRaw]
              have hDPK : checkedDeclarationParamKind reservedLocalCounterexampleProgram reservedLocalCounterexampleDecl
                  { fvarId := xRaw, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true } =
                  .ok .tobject := by
                unfold checkedDeclarationParamKind
                simp [hCK, hNErased, Bind.bind, Except.bind, pure, Except.pure]
              unfold addDeclarationParams
              rw [← Array.foldlM_toList]
              rw [show reservedLocalCounterexampleDecl.params.toList =
                [{ fvarId := xRaw, binderName := `x, type := LCNF.ImpureType.tobject, borrow := true }] from rfl]
              simp [hDPK, insertLocal, Bind.bind, Except.bind, pure, Except.pure])
          (by
            have h1 : checkedAbiKind LCNF.ImpureType.uint32 = .ok .uint32 := rfl
            simp only [collectLocals, collectLocalKindInsertions, LCNF.Cases.alts,
              collectLocalKindInsertionsAlts, LCNF.Alt.getCode,
              applyLocalKindInsertions, letValueKind, h1, Bind.bind, Except.bind, pure, Except.pure]
            rfl)
          (by
            simp [refineNamedCallLocalKinds, collectEffectiveLocalKindUpdates, LCNF.Cases.alts,
              collectEffectiveLocalKindUpdatesAlts, LCNF.Alt.getCode,
              applyEffectiveLocalKindUpdates, Bind.bind, Except.bind, pure, Except.pure]; rfl)
          (by unfold compileCode finishCompileResult
              rw [compileCodeCore.eq_def]
              simp only [LCNF.Cases.alts, LCNF.Cases.discr,
                compileCaseFallbackWithM, compileCaseChainWithM, isDefaultAlt, List.find?,
                caseTagTest, caseTagEq, caseConstructorTagFits,
                Bind.bind, pure, List.reverse]
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; simp only [Bind.bind, pure]
              rw [compileCodeCore.eq_def]; rfl)
          rfl
      have hCache : cachedDeclarationNames reservedLocalCounterexampleProgram = #[] := by decide +kernel
      dsimp only [Option.map]
      rw [hCache]
      change Array.filterMapM _ ([reservedLocalCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [hDecl, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    · change Array.filterMapM _ ([reservedLocalCounterexampleDecl].toArray) = _
      rw [List.filterMapM_toArray]
      simp [Fir.Wasm.externalDeclarationRow, reservedLocalCounterexampleDecl, pure, Except.pure,
        Bind.bind, Except.bind, Functor.map, Except.map]
    · intro f hf
      simp [Fir.Wasm.applyFunctions, fn, Instruction.applyCountCode, Instruction.applyCount] at hf
    · intro o ho
      have hOps1 : collectRuntimeOps #[fn] = #[.getTag] := by
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn]
      have hApp0 : applyFunctions reservedLocalCounterexampleProgram reservedLocalCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, hOps1,
        List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho; rfl
    · have hOps1 : collectRuntimeOps #[fn] = #[.getTag] := by
        simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fn]
      have hApp0 : applyFunctions reservedLocalCounterexampleProgram reservedLocalCounterexampleProgram.decls #[fn] = #[] := by
        simp [Fir.Wasm.applyFunctions, fn, Instruction.applyCountCode, Instruction.applyCount]
      simp only [Option.map, Option.getD, hApp0, Array.append_empty, Fir.Wasm.loweredModule,
        hOps1, Array.append_empty]
      have hCache : cachedDeclarationNames reservedLocalCounterexampleProgram = #[] := by decide +kernel
      have hCD : collectClosureDispatch #[.getTag] = #[] := by
        unfold collectClosureDispatch; rw [← Array.foldl_toList]; simp [RuntimeOp.closureTarget?]
      have hCDs : collectClosureDescriptors #[.getTag] = #[] := by
        unfold collectClosureDescriptors; rw [← Array.foldl_toList]; simp [RuntimeOp.closureDescriptor?]
      have hImpMap : #[.getTag].mapIdx Fir.Wasm.runtimeImport = #[Fir.Wasm.runtimeImport 0 .getTag] := rfl
      have hExpMap : #[fn].map (·.name) = #[`main] := by simp [fn]
      simp only [hCache, hCD, hCDs, hImpMap, hExpMap, rawC]
  have hRawEq : raw = rawC := Except.ok.inj (hLow.symm.trans hLowC)
  subst hRawEq
  have hNoSelfFn : ∀ i ∈ fn.body, NoDirectSelfCall fn.name i := by
    intro i hi
    simp only [fn, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoDirectSelfCall]
  have hLowEq : lowered = rawC := by
    have ⟨r', hL', hVR'⟩ := (Coverage.lowerWithTailCalls_success_iff reservedLocalCounterexampleModule.program).mp ⟨lowered, hTail⟩
    have hEqR : r' = rawC := Except.ok.inj (hL'.symm.trans hLowC)
    have hT2 := Coverage.lowerWithTailCalls_eq_of_valid hLowC (hEqR ▸ hVR')
    have hEqL := Except.ok.inj (hTail.symm.trans hT2)
    rw [hEqL]
    have hMap1 : rawC.functions.map (fun f => (TailCall.rewriteFunction f).1) = rawC.functions := by
      apply Array.ext'
      simp only [rawC, Array.toList_map, List.map_cons, List.map_nil,
        tailCall_rewriteFunction_eq_of_no_self fn hNoSelfFn]
    simp [hMap1]
  subst hLowEq
  -- `BinaryNames.prepare rawC` escapes `xRaw = ⟨`_fir_inline_getTag_object⟩` to `xEsc`!
  have hR0Self : binaryLocalName ⟨`r0⟩ = ⟨`r0⟩ := binaryLocalName_eq_self r0_binaryLocalPlain
  have hR1Self : binaryLocalName ⟨`r1⟩ = ⟨`r1⟩ := binaryLocalName_eq_self r1_binaryLocalPlain
  have hXRawNotPlain : binaryLocalPlain xRaw.name = false := by
    unfold binaryLocalPlain
    have hToStr : xRaw.name.toString = "_fir_inline_getTag_object" :=
      simple_id_toString "_fir_inline_getTag_object" (by decide) (by decide) (by decide +kernel)
    rw [hToStr]
    have hPre : "_fir_inline_getTag_object".startsWith "_fir_" = true := by decide +kernel
    simp [hPre]
  let fnPrep : Function := {
    name := `main
    params := #[(xEsc, .tobject)]
    results := #[.uint32]
    locals := #[(⟨`r0⟩, .uint32), (⟨`r1⟩, .uint32)]
    body := [
      .localGet xEsc,
      .call (.runtime .getTag),
      .i64Const .uint64 0,
      .i64Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
        [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] }
  let prepC : Fir.Wasm.Module := { rawC with functions := #[fnPrep] }
  have hPrepEq : BinaryNames.prepare rawC = prepC := by
    unfold BinaryNames.prepare
    have hTbl : bnTable rawC = {} := by
      unfold bnTable
      rw [← Array.foldl_toList]
      simp only [rawC, fn, List.foldl_cons, List.foldl_nil, bnRegister, main_binaryPlain, ↓reduceIte]
    have hNotPlain : rawC.functions.all bnFunctionLocalsPlain = false := by
      rw [← Array.all_toList]
      simp [rawC, fn, bnFunctionLocalsPlain, hXRawNotPlain]
    simp only [hTbl, hNotPlain, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    unfold bnRewrite
    simp [rawC, prepC, fn, fnPrep, bnInstructions, hR0Self, hR1Self, xEsc,
      Fir.Wasm.runtimeImport, bnOperation]
  let instC : Fir.Wasm.Module := {
    prepC with
    functions := #[fnPrep, ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]
    exports := #[`main, ResidentPanicReport.resetName]
    memory := some ResidentRuntime.residentMemory }
  have hInstEq : installed = instC := by
    have hValP : Fir.Wasm.validateModule prepC = .ok () := by
      rw [← hPrepEq]
      unfold ResidentPanicReport.installFunctions rprValidateInput at hInst
      cases hV : Fir.Wasm.validateModule (BinaryNames.prepare rawC) with
      | ok _ => rfl
      | error _ => simp [hV, Except.mapError, Bind.bind, Except.bind] at hInst
    have hI2 := (installFunctions_ok_of_valid_no_panic hValP rfl rfl
      (fun imp himp => by
        simp only [prepC, rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at himp
        subst himp; simp [Fir.Wasm.runtimeImport, Import.declaration?])
      (fun imp himp => by
        simp only [prepC, rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at himp
        subst himp; simp [Fir.Wasm.runtimeImport, Import.declaration?])
      (fun f hf => by
        simp only [prepC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf; exact ⟨by decide, by decide, by decide⟩)
      (fun e he => by
        simp only [prepC, rawC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; exact simple_name_toString_ne_memory "main" (by decide))).1
    rw [hPrepEq] at hInst
    exact congrArg Prod.fst (Except.ok.inj (hInst.symm.trans hI2))
  subst hInstEq
  have hMainBin : binaryName `main = `main := by unfold binaryName; rw [main_binaryPlain]; rfl
  let policy := ResidentLinker.closedApplicationAvailablePolicy prepC (#[`main].map binaryName)
  let rprPolicy : ResidentLinker.Policy :=
    { policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) }
  let pubExports : Array Name :=
    (#[`main].map binaryName ++ ResidentLinker.allocatorExports).push ResidentPanicReport.resetName
  have hValPol : rlValidatePolicy rprPolicy = .ok () :=
    validatePolicy_closedApplicationAvailable_ok prepC (by simp)
  have hStepsList : rprPolicy.steps.toList =
      [.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] := by
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      ResidentLinker.availableCommonSteps, ResidentLinker.commonSteps,
      ResidentLinker.closedApplicationFamilySteps, prepC, rawC]
  have hRewGetTag : rlAvailableCallSiteRewrites rprPolicy.steps instC = ResidentRuntime.callSiteRewrites := by
    unfold rlAvailableCallSiteRewrites
    have hNoExt : instC.imports.filterMap (·.declaration?) = #[] := by
      simp [instC, prepC, rawC, Fir.Wasm.runtimeImport, Import.declaration?]
    rw [hNoExt]
    let restSteps : List ResidentLinker.Step :=
      [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
       .closureMatches, .constructors, .immediateNaturals, .partialApplications,
       .setters, .increments, .releases, .tagSetters, .cacheSets,
       .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
       .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
       .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
       .natShiftAvailable, .platformAvailable, .usizeAvailable,
       .stringOperationsAvailable, .hashAvailable, .nameAvailable,
       .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable]
    have hRestNoMatch : ∀ s ∈ restSteps,
        ∀ r ∈ rlCallSiteRewritesForStep s,
          (match r.target with
           | .declaration declaration => (#[] : Array Name).contains declaration
           | .runtime operation => instC.runtimeOperations.contains operation) = false := by
      intro s hs r hr
      cases hRT : r.target with
      | runtime ro =>
          exfalso
          have hNoRt : (rlCallSiteRewritesForStep s).all (fun rw_ =>
              match rw_.target with | .declaration _ => true | .runtime _ => false) = true := by
            simp only [restSteps, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl <;> (unfold rlCallSiteRewritesForStep; decide +kernel)
          have hB := Array.all_eq_true'.mp hNoRt r hr
          rw [hRT] at hB; cases hB
      | declaration d => simp
    apply Array.ext'
    rw [Array.toList_filter, Array.toList_flatMap, hStepsList]
    have hRestEq : [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
        .closureMatches, .constructors, .immediateNaturals, .partialApplications,
        .setters, .increments, .releases, .tagSetters, .cacheSets,
        .scalarBoxesAvailable, .numericAvailable, .bigNumeric,
        .natArithmeticAvailable, .fixedWidthAvailable, .floatAvailable,
        .arraysTrustedAvailable, .byteArraysTrustedAvailable, .natModAvailable,
        .natShiftAvailable, .platformAvailable, .usizeAvailable,
        .stringOperationsAvailable, .hashAvailable, .nameAvailable,
        .stringLiterals, .fallbacksAvailable, .directSelfTailCallsAvailable] = restSteps := rfl
    rw [List.flatMap_cons, hRestEq, List.filter_append]
    have hStepGetTag : rlCallSiteRewritesForStep .getTag = ResidentRuntime.callSiteRewrites := rfl
    rw [(List.filter_eq_nil_iff (l := List.flatMap (fun a => (rlCallSiteRewritesForStep a).toList) restSteps)).mpr (fun r hr => by
      obtain ⟨s, hs, hrIn⟩ := List.mem_flatMap.mp hr
      have hF := hRestNoMatch s hs r (Array.mem_toList_iff.mp hrIn)
      intro hT; exact Bool.false_ne_true (hF.symm.trans hT))]
    rw [List.append_nil, hStepGetTag]
    simp only [ResidentRuntime.callSiteRewrites, rrGetTagCS, instC, prepC, rawC,
      List.filter_cons, List.filter_nil, ← Array.contains_toList, List.contains_cons,
      beq_self_eq_true, Bool.true_or, ↓reduceIte]
  have hValRewGetTag : ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites instC = .ok () := by
    unfold ResidentCallSite.validateRewrites; dsimp only
    have hZ : (ResidentRuntime.callSiteRewrites.zipIdx).toList = [(rrGetTagCS, 0)] := rfl
    rw [← Array.forIn_toList, hZ]
    simp only [List.forIn_cons, List.forIn_nil, rrGetTagCS,
      Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_emptyWithCapacity,
      Bind.bind, Except.bind, pure, Except.pure]
    have hSig : instC.callSignature? (.runtime .getTag) =
        some { params := #[.tobject], results := #[.uint64] } := by
      simp [Module.callSignature?, instC, prepC, rawC, Fir.Wasm.runtimeImport, RuntimeOp.signature]
    rw [hSig]; simp
  have hRefineId : instC.functions.map (ResidentCallSite.refineFunctionLocals ResidentRuntime.callSiteRewrites) =
      instC.functions := by
    apply Array.ext'; rw [Array.toList_map]
    exact list_map_eq_self_of_forall _ _ (fun f _ => refineFunctionLocals_getTag f)
  have hOpsInst : collectRuntimeOps instC.functions = #[.getTag] := by
    have hFn1 : collectRuntimeOps #[fnPrep] = #[.getTag] := by
      simp [collectRuntimeOps, collectRuntimeOpsFrom, collectRuntimeOpsFrom.collectInstruction, fnPrep]
    change collectRuntimeOps (#[fnPrep] ++ #[ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor]) = #[.getTag]
    rw [collectRuntimeOps_append_no_ops #[fnPrep] _ (fun f hf => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact appendFunction_no_runtime_ops
      · exact resetFunction_no_runtime_ops)]
    exact hFn1
  have hSpecId : ResidentRelease.specializeCheckedDecrements instC = instC := by
    unfold ResidentRelease.specializeCheckedDecrements
    have hFns : instC.functions.map ResidentRelease.specializeCheckedDecrementFunction = instC.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      unfold ResidentRelease.specializeCheckedDecrementFunction
      have hBody : rrSpecDecInstrs (f.params.toList ++ f.locals.toList) f.body = f.body := by
        apply specializeCheckedDecrementInstructions_no_dec
        simp only [instC, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · intro i hi; simp only [fnPrep, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoCheckedDecInstr]
        · exact appendFunction_no_checked_dec
        · exact resetFunction_no_checked_dec
      rw [hBody]
    simp only [hFns, hOpsInst]; rfl
  have hNoSelfFnPrep : ∀ i ∈ fnPrep.body, NoDirectSelfCall fnPrep.name i := by
    intro i hi
    simp only [fnPrep, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [NoDirectSelfCall]
  have hSTC : rlSourceTailCalls rprPolicy.steps instC = .ok instC := by
    change rlSourceTailCalls (closedReportPolicy prepC (#[`main].map binaryName)).steps instC = .ok instC
    rw [sourceTailCalls_closedApplicationAvailable_ok prepC instC (#[`main].map binaryName)]
    have hNoTC : instC.functions.map (fun f => (TailCall.rewriteFunction f).1) = instC.functions := by
      apply Array.ext'; rw [Array.toList_map]
      apply list_map_eq_self_of_forall; intro f hf
      apply tailCall_rewriteFunction_eq_of_no_self
      simp only [instC, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact hNoSelfFnPrep
      · exact appendFunction_no_self_call
      · exact resetFunction_no_self_call
    rw [hNoTC]
  -- Plan 1 (`#[.getTag, ..., .tagSetters]`) NOW SUCCEEDS because `xEsc` avoids `_fir_inline_getTag_*`!
  let plan1Steps : Array ResidentLinker.Step :=
    #[.getTag, .getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
      .closureMatches, .constructors, .immediateNaturals, .partialApplications,
      .setters, .increments, .releases, .tagSetters]
  let b0 : List Instruction := rrGetTagCS.body.map (rrRewriteRtInstr .getTag ResidentRuntime.getTagName)
  let fnPlan1 : Function := {
    fnPrep with
    locals := fnPrep.locals ++ rrGetTagCS.locals
    body := [.localGet xEsc] ++ b0 ++ [
      .i64Const .uint64 0,
      .i64Eq,
      .ifElse
        [.i32Const .uint32 0, .localSet ⟨`r0⟩, .localGet ⟨`r0⟩, .ret]
        [.i32Const .uint32 1, .localSet ⟨`r1⟩, .localGet ⟨`r1⟩, .ret]] }
  let userFns1 : Array Function :=
    #[fnPlan1, ResidentPanicReport.appendFunction floorReportDescriptor,
      ResidentPanicReport.resetFunction floorReportDescriptor, ResidentRuntime.getTagFunction]
  let mPlan1 : Fir.Wasm.Module := {
    instC with
    imports := #[]
    functions := userFns1 ++ plan1Helpers
    exports := instC.exports.push ResidentRuntime.getTagName ++ ResidentAllocator.helperNames
    runtimeOperations := #[]
    globals := #[rprHeapStartGlobal] }
  have hXEscSep := binaryLocalName_separate xRaw
  have hXEscNeObj : xEsc ≠ ⟨`_fir_inline_getTag_object⟩ := by
    intro hEq
    have hNo : xEsc.name.toString.startsWith "_fir_" = false := hXEscSep.1
    rw [hEq] at hNo
    have hToStr : (`_fir_inline_getTag_object : Name).toString = "_fir_inline_getTag_object" :=
      simple_id_toString "_fir_inline_getTag_object" (by decide) (by decide) (by decide +kernel)
    rw [hToStr] at hNo; exact absurd hNo (by decide +kernel)
  have hXEscNeRes : xEsc ≠ ⟨`_fir_inline_getTag_result⟩ := by
    intro hEq
    have hNo : xEsc.name.toString.startsWith "_fir_" = false := hXEscSep.1
    rw [hEq] at hNo
    have hToStr : (`_fir_inline_getTag_result : Name).toString = "_fir_inline_getTag_result" :=
      simple_id_toString "_fir_inline_getTag_result" (by decide) (by decide) (by decide +kernel)
    rw [hToStr] at hNo; exact absurd hNo (by decide +kernel)
  have hXEscNeR0 : xEsc ≠ ⟨`r0⟩ := by
    intro hEq
    have hR : xRaw = ⟨`r0⟩ := binaryLocalName_inj (hEq.trans hR0Self.symm)
    exact absurd hR (by decide)
  have hXEscNeR1 : xEsc ≠ ⟨`r1⟩ := by
    intro hEq
    have hR : xRaw = ⟨`r1⟩ := binaryLocalName_inj (hEq.trans hR1Self.symm)
    exact absurd hR (by decide)
  have hPlan1Ok : rlApplyPersistentPlan plan1Steps instC = .ok mPlan1 := by
    let skeletons := instC.functions.map fun f => { f with body := [] }
    let targets : Array CallTarget := #[.runtime .getTag]
    let probe : Function := {
      name := rlRewriteProbeName, params := #[], results := #[], locals := #[]
      body := [.block (rlRewriteProbeLabel 0) [.call (.runtime .getTag)]] }
    let m0 : Fir.Wasm.Module := { instC with functions := skeletons.push probe }
    let probeCS : Function := {
      probe with
      locals := rrGetTagCS.locals
      body := [.block (rlRewriteProbeLabel 0) rrGetTagCS.body] }
    let probe' : Function := rrRewriteRtFn .getTag ResidentRuntime.getTagName probeCS
    let pm1 : Fir.Wasm.Module := {
      m0 with
      imports := #[]
      functions := (skeletons.push probe').push ResidentRuntime.getTagFunction
      exports := m0.exports.push ResidentRuntime.getTagName
      runtimeOperations := #[] }
    have hStep0 : rlApplyStep false .getTag m0 = .ok pm1 := by
      unfold rlApplyStep rlTransform; dsimp only
      unfold ResidentRuntime.internalizeGetTag rrInternalizeOpCS
      have hRewModFns : ResidentCallSite.rewriteModuleFunctions ResidentRuntime.callSiteRewrites m0 =
          .ok (skeletons.push probeCS) := by
        unfold ResidentCallSite.rewriteModuleFunctions
        have hValM0 : ResidentCallSite.validateRewrites ResidentRuntime.callSiteRewrites m0 = .ok () := by
          unfold ResidentCallSite.validateRewrites; dsimp only
          have hZ : (ResidentRuntime.callSiteRewrites.zipIdx).toList = [(rrGetTagCS, 0)] := rfl
          rw [← Array.forIn_toList, hZ]
          simp only [List.forIn_cons, List.forIn_nil, rrGetTagCS,
            Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_emptyWithCapacity,
            Bind.bind, Except.bind, pure, Except.pure]
          have hSig : m0.callSignature? (.runtime .getTag) =
              some { params := #[.tobject], results := #[.uint64] } := by
            simp [Module.callSignature?, m0, instC, prepC, rawC, Fir.Wasm.runtimeImport, RuntimeOp.signature]
          rw [hSig]; simp
        rw [hValM0]; simp only [Bind.bind, Except.bind]
        have hSkelOk : ∀ f ∈ skeletons, rcsRewriteFn ResidentRuntime.callSiteRewrites f = .ok f := by
          intro f hf
          obtain ⟨g, _, rfl⟩ := Array.mem_map.mp hf
          unfold rcsRewriteFn
          rw [refineFunctionLocals_getTag]; dsimp only
          rw [rcsReserveLocals_ok_of_no_calls ResidentRuntime.callSiteRewrites { g with body := [] }
            (fun _ _ => by simp)]
          simp [Bind.bind, Except.bind, pure, Except.pure, rcsRewriteInstrs]
        have hProbeOk : rcsRewriteFn ResidentRuntime.callSiteRewrites probe = .ok probeCS := by
          unfold rcsRewriteFn
          rw [refineFunctionLocals_getTag]; dsimp only
          have hResP : ResidentCallSite.reserveLocals ResidentRuntime.callSiteRewrites probe =
              .ok { probe with locals := rrGetTagCS.locals } := by
            unfold ResidentCallSite.reserveLocals; dsimp only
            rw [← Array.forIn_toList]
            simp only [ResidentRuntime.callSiteRewrites, List.forIn_cons,
              List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
            have hCalls : probe.body.any (rcsInstrCalls rrGetTagCS.target) = true := by
              simp [probe, rrGetTagCS, rcsInstrCalls]
            rw [hCalls]; simp only [↓reduceIte, probe, Array.empty_append]
            have hLocsList : rrGetTagCS.locals.toList =
                [(⟨`_fir_inline_getTag_object⟩, .tobject), (⟨`_fir_inline_getTag_result⟩, .uint64)] := rfl
            rw [← Array.forIn_toList, hLocsList]
            simp only [List.forIn_cons, List.forIn_nil, Array.any_empty, Bool.or_false,
              Bool.false_eq_true, ↓reduceIte, Array.find?_empty, Bind.bind, Except.bind, pure, Except.pure]
            have hNeLoc : (({ name := `_fir_inline_getTag_object } : FVarId) ==
                { name := `_fir_inline_getTag_result }) = false := by decide
            simp [hNeLoc, rrGetTagCS]; exact ⟨rfl, rfl⟩
          rw [hResP]; simp only [Bind.bind, Except.bind, pure, Except.pure]
          have hBodyP : rcsRewriteInstrs ResidentRuntime.callSiteRewrites probe.body =
              [.block (rlRewriteProbeLabel 0) rrGetTagCS.body] := by
            simp [rcsRewriteInstrs, rcsRewriteInstr, probe, ResidentRuntime.callSiteRewrites, rrGetTagCS]
          simp [hBodyP, probeCS]
        have hM0Fns : m0.functions = skeletons ++ #[probe] := by
          simp only [m0]; rw [Array.push_eq_append]
        rw [hM0Fns]
        rw [array_mapM_except_eq_ok (skeletons ++ #[probe]) _ (fun f => if f.name == rlRewriteProbeName then probeCS else f)
          (fun f hf => by
            rw [Array.mem_append] at hf
            rcases hf with hS | hP
            · have hNeP : (f.name == rlRewriteProbeName) = false := by
                obtain ⟨g, hg, rfl⟩ := Array.mem_map.mp hS
                simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;>
                  simp [fnPrep, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
                    ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName]
              simp [hNeP, hSkelOk f hS]
            · simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hP
              subst hP; simp [probe, hProbeOk])]
        apply congrArg Except.ok
        rw [Array.map_append, Array.push_eq_append]
        have hSkelMap : skeletons.map (fun f => if f.name == rlRewriteProbeName then probeCS else f) = skeletons := by
          apply Array.ext'; rw [Array.toList_map]
          apply list_map_eq_self_of_forall; intro f hf
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hf)
          have hNeP : (g.name == rlRewriteProbeName) = false := by
            have hg' := Array.mem_toList_iff.mp hg
            simp only [instC, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg'
            rcases hg' with rfl | rfl | rfl <;>
              simp [fnPrep, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
                ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName]
          simp [hNeP]
        have hProbeMap : #[probe].map (fun f => if f.name == rlRewriteProbeName then probeCS else f) = #[probeCS] := by
          simp [probe]
        rw [hSkelMap, hProbeMap]
      rw [hRewModFns]
      simp only [rrValidateInput, rrValidateOutput, Bool.false_eq_true, ↓reduceIte,
        Except.mapError, Bind.bind, Except.bind, pure, Except.pure]
      unfold rrInternalizeOpUnchecked
      have hSkelRew : skeletons.map (rrRewriteRtFn .getTag ResidentRuntime.getTagName) = skeletons := by
        apply Array.ext'; rw [Array.toList_map]
        apply list_map_eq_self_of_forall; intro f hf
        obtain ⟨g, _, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hf); rfl
      have hFindNone : (skeletons.push probe').find? (·.name == ResidentRuntime.getTagName) = none := by
        rw [Array.find?_eq_none]; intro f hf
        simp only [skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with ⟨g, (rfl | rfl | rfl), rfl⟩ | rfl <;>
          simp [fnPrep, probe', rrRewriteRtFn, probeCS, probe, ResidentPanicReport.appendFunction,
            ResidentPanicReport.resetFunction, ResidentPanicReport.appendName,
            ResidentPanicReport.resetName, rlRewriteProbeName, ResidentRuntime.getTagName]
      have hProbe'NoRt0 : ∀ i ∈ probe'.body, NoRuntimeOpInstr i :=
        noRuntimeOpInstr_of_noRtListBool probe'.body (by
          simp [probe', rrRewriteRtFn, rrRewriteRtInstr, probeCS, rrGetTagCS, rrGetTagBody,
            noRtListBool, noRtInstrBool])
      have hGetTagNoRt0 : ∀ i ∈ ResidentRuntime.getTagFunction.body, NoRuntimeOpInstr i :=
        noRuntimeOpInstr_of_noRtListBool ResidentRuntime.getTagFunction.body (by decide +kernel)
      have hOpsFinal0 : collectRuntimeOps ((skeletons.push probe').push ResidentRuntime.getTagFunction) = #[] := by
        apply collectRuntimeOps_eq_empty_of_no_ops; intro f hf
        simp only [skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (⟨_, _, rfl⟩ | rfl) | rfl
        · intro _ h; cases h
        · exact hProbe'NoRt0
        · exact hGetTagNoRt0
      have hAddExp0 : Fir.Wasm.addUnique m0.exports ResidentRuntime.getTagName =
          m0.exports.push ResidentRuntime.getTagName := by
        unfold Fir.Wasm.addUnique
        have hNotE : m0.exports.contains ResidentRuntime.getTagName = false := by
          rw [← Array.contains_toList]
          simp [m0, instC, ResidentPanicReport.resetName, ResidentRuntime.getTagName]
        simp only [hNotE, Bool.false_eq_true, ↓reduceIte]
      have hOpsRew0 : collectRuntimeOps (skeletons.push probeCS) = #[.getTag] := by
        have hSkelNo : ∀ f ∈ skeletons, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
          intro f hf i hi; obtain ⟨_, _, rfl⟩ := Array.mem_map.mp hf; cases hi
        rw [Array.push_eq_append, collectRuntimeOps_prepend_no_ops skeletons #[probeCS] hSkelNo]
        unfold collectRuntimeOps collectRuntimeOpsFrom; dsimp only
        rw [← Array.foldl_toList]
        simp [probeCS, rrGetTagCS, rrGetTagBody, collectRuntimeOpsFrom.collectInstruction]
      have hHasGT0 : (collectRuntimeOps (skeletons.push probeCS)).contains .getTag = true := by
        rw [hOpsRew0, ← Array.contains_toList]; simp
      have hNoImpGT0 : m0.imports.any (·.declaration? == some ResidentRuntime.getTagName) = false := by
        rw [← Array.any_toList]; rfl
      have hExtM0 : m0.imports.filter (·.operation?.isNone) = #[] := by
        simp [m0, instC, prepC, rawC, Fir.Wasm.runtimeImport, Import.operation?]
      simp only [hHasGT0, hNoImpGT0, Bool.false_eq_true, ↓reduceIte,
        show m0.memory = some ResidentRuntime.residentMemory from rfl,
        beq_self_eq_true, Array.map_push, hSkelRew, Bind.bind, Except.bind, pure, Except.pure]
      rw [hFindNone]; simp only []; rw [hOpsFinal0]
      simp only [hExtM0, hAddExp0, Array.mapIdx_empty, Array.append_empty]; rfl
    have hProbe'NoRt : ∀ i ∈ probe'.body, NoRuntimeOpInstr i :=
      noRuntimeOpInstr_of_noRtListBool probe'.body (by
        simp [probe', rrRewriteRtFn, rrRewriteRtInstr, probeCS, rrGetTagCS, rrGetTagBody,
          noRtListBool, noRtInstrBool])
    have hGetTagNoRt : ∀ i ∈ ResidentRuntime.getTagFunction.body, NoRuntimeOpInstr i :=
      noRuntimeOpInstr_of_noRtListBool ResidentRuntime.getTagFunction.body (by decide +kernel)
    have hOpsPm1 : collectRuntimeOps pm1.functions = #[] := by
      apply collectRuntimeOps_eq_empty_of_no_ops; intro f hf
      simp only [pm1, skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (⟨_, _, rfl⟩ | rfl) | rfl
      · intro _ h; cases h
      · exact hProbe'NoRt
      · exact hGetTagNoRt
    have hNoCDPm1 : ∀ f ∈ pm1.functions, ∀ i ∈ f.body, NoCheckedDecInstr i := fun f hf i hi =>
      noCheckedDecInstr_of_noRuntimeOpInstr (sizeOf i) i (Nat.le_refl _)
        (noRuntimeOpInstr_of_collectRuntimeOps_empty hOpsPm1 f hf i hi)
    have hFnDisjPm1 : ∀ f ∈ pm1.functions, f.name ∉ residentInstalledHelperNames.toList := by
      intro f hf
      simp only [pm1, skeletons, instC, Array.mem_push, Array.mem_map, List.mem_toArray,
        List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (⟨g, (rfl | rfl | rfl), rfl⟩ | rfl) | rfl
      · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
      · exact residentInstalledHelperNames_facts.2.2.1
      · exact residentInstalledHelperNames_facts.2.2.2.1
      · exact residentInstalledHelperNames_facts.2.2.2.2.2.1
      · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
    have hExpDisjPm1 : ∀ e ∈ pm1.exports, e ∉ residentInstalledHelperNames.toList := by
      intro e he
      simp only [pm1, m0, instC, Array.mem_push, List.mem_toArray, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with (rfl | rfl) | rfl
      · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
      · exact residentInstalledHelperNames_facts.2.2.2.1
      · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
    have hFold12 := plan1_fold12_unhandled_ops pm1 #[] rfl rfl hOpsPm1 rfl rfl rfl rfl
      (fun _ h => by simp at h) hNoCDPm1 hFnDisjPm1 hExpDisjPm1
    let mRel : Fir.Wasm.Module := {
      pm1 with
      functions := pm1.functions ++ plan1Helpers
      exports := pm1.exports ++ ResidentAllocator.helperNames
      memory := some ResidentRuntime.residentMemory
      globals := #[rprHeapStartGlobal] }
    have hAllSteps : rlApplySteps false plan1Steps.toList m0 = .ok mRel := by
      simp only [plan1Steps, rlApplySteps, Bind.bind, Except.bind]
      rw [hStep0]; dsimp only; exact hFold12
    unfold rlApplyPersistentPlan
    have hNotProbe : instC.functions.any (·.name == rlRewriteProbeName) = false := by
      simp [instC, fnPrep, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
        ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName]
    have hNoExt : instC.imports.filterMap (·.declaration?) = #[] := by
      simp [instC, prepC, rawC, Fir.Wasm.runtimeImport, Import.declaration?]
    have hTargetsEq : instC.runtimeOperations.map CallTarget.runtime = targets := by
      apply Array.ext'; rw [Array.toList_map]; rfl
    simp only [hNotProbe, hNoExt, hTargetsEq, show plan1Steps.isEmpty = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Array.filter_empty, Array.map_empty, Array.append_empty]
    change (rlApplySteps false plan1Steps.toList m0 >>= fun planned => _) = _
    rw [hAllSteps]; simp only [Bind.bind, Except.bind]
    have hPrefLe : (instC.functions.map fun f => { f with body := [] }).size + 1 ≤ mRel.functions.size := by
      simp [mRel, pm1, skeletons, instC]; omega
    simp only [hPrefLe, ↓reduceIte]
    have hAt : ∀ index, index < skeletons.size →
        mRel.functions[index]! = skeletons[index]! ∧ skeletons[index]!.body = [] := by
      intro index hLt
      have hLt1 : index < (skeletons.push probe').size := by simp; omega
      have hLt2 : index < pm1.functions.size := by simp [pm1]; omega
      have hLt3 : index < mRel.functions.size := by simp [mRel, pm1]; omega
      constructor
      · simp only [getElem!_pos, hLt, hLt3, mRel, pm1]
        rw [Array.getElem_append_left hLt2, Array.getElem_push_lt hLt1, Array.getElem_push_lt hLt]
      · simp only [getElem!_pos, hLt, skeletons, Array.getElem_map]
    rw [forIn_range_except_ok (h := fun index hLt => by
      have ⟨hEqFn, hBEmpty⟩ := hAt index hLt
      simp only [hEqFn, hBEmpty, skeletons, beq_self_eq_true, List.isEmpty_nil, Bool.and_self, ↓reduceIte]; rfl)]
    dsimp only
    have hProbeAt : mRel.functions[skeletons.size]! = probe' := by
      have hLt1 : skeletons.size < (skeletons.push probe').size := by simp
      have hLt2 : skeletons.size < pm1.functions.size := by simp [pm1]; omega
      have hLt3 : skeletons.size < mRel.functions.size := by simp [mRel, pm1]; omega
      simp only [getElem!_pos, hLt3, mRel, pm1]
      rw [Array.getElem_append_left hLt2, Array.getElem_push_lt hLt1, Array.getElem_push_eq]
    rw [hProbeAt]
    have hB0 : probe'.body = [.block (rlRewriteProbeLabel 0) b0] := by
      simp [probe', rrRewriteRtFn, rrRewriteRtInstr, probeCS, b0]
    have hProbeName : probe'.name = rlRewriteProbeName := rfl
    have hProbeLen : probe'.body.length = targets.size := by rw [hB0]; rfl
    simp only [hProbeName, hProbeLen, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hZip : ((targets.zip probe'.body.toArray).zipIdx).toList =
        [((.runtime .getTag, Instruction.block (rlRewriteProbeLabel 0) b0), 0)] := by
      rw [hB0]; simp [targets]
    rw [← Array.forIn_toList, hZip]
    simp only [List.forIn_cons, List.forIn_nil, beq_self_eq_true, ↓reduceIte,
      Bind.bind, Except.bind, pure, Except.pure]
    have hCSR : rlAvailableCallSiteRewrites plan1Steps instC = ResidentRuntime.callSiteRewrites := by
      unfold rlAvailableCallSiteRewrites
      rw [hNoExt]
      have hRestNo : ∀ s ∈ ([.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
          .closureMatches, .constructors, .immediateNaturals, .partialApplications,
          .setters, .increments, .releases, .tagSetters] : List ResidentLinker.Step),
          rlCallSiteRewritesForStep s = #[] := by
        intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hPlan1List : plan1Steps.toList = .getTag ::
          [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
           .closureMatches, .constructors, .immediateNaturals, .partialApplications,
           .setters, .increments, .releases, .tagSetters] := rfl
      have hTailE : List.flatMap (fun a => (rlCallSiteRewritesForStep a).toList)
          [.getObjTagNatAvailable, .readProjections, .allocator, .closureProjections,
           .closureMatches, .constructors, .immediateNaturals, .partialApplications,
           .setters, .increments, .releases, .tagSetters] = [] := by
        rw [List.flatMap_eq_nil_iff]; intro s hs; rw [hRestNo s hs]
      apply Array.ext'
      rw [Array.toList_filter, Array.toList_flatMap, hPlan1List, List.flatMap_cons, hTailE, List.append_nil]
      rw [show rlCallSiteRewritesForStep .getTag = ResidentRuntime.callSiteRewrites from rfl]
      simp only [ResidentRuntime.callSiteRewrites, rrGetTagCS, instC, prepC, rawC,
        List.filter_cons, List.filter_nil, ← Array.contains_toList, List.contains_cons,
        beq_self_eq_true, Bool.true_or, ↓reduceIte]
    rw [hCSR, hValRewGetTag]; simp only [Except.mapError]
    -- Now `fnPrep` SUCCEEDS in `ResidentCallSite.reserveLocals` and `rlRewriteFunctionBatch`!
    let rm : Std.HashMap CallTarget (List Instruction) :=
      (∅ : Std.HashMap CallTarget (List Instruction)).insert (.runtime .getTag) b0
    let plan1 := rlRewritePlanMk rm ResidentRuntime.callSiteRewrites
    have hRmNotEmpty : rm.isEmpty = false := by
      simp [rm, Std.HashMap.isEmpty_insert]
    have hReserveFnPrep : ResidentCallSite.reserveLocals ResidentRuntime.callSiteRewrites fnPrep =
        .ok { fnPrep with locals := fnPrep.locals ++ rrGetTagCS.locals } := by
      unfold ResidentCallSite.reserveLocals; dsimp only
      rw [← Array.forIn_toList]
      simp only [ResidentRuntime.callSiteRewrites, List.forIn_cons,
        List.forIn_nil, Bind.bind, Except.bind, pure, Except.pure]
      have hCalls : fnPrep.body.any (rcsInstrCalls rrGetTagCS.target) = true := by
        simp [fnPrep, rrGetTagCS, rcsInstrCalls]
      rw [hCalls]; simp only [↓reduceIte]
      have hLocsList : rrGetTagCS.locals.toList =
          [(⟨`_fir_inline_getTag_object⟩, .tobject), (⟨`_fir_inline_getTag_result⟩, .uint64)] := rfl
      rw [← Array.forIn_toList, hLocsList]
      have hR0Obj : (⟨`r0⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_object⟩ := by decide
      have hR1Obj : (⟨`r1⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_object⟩ := by decide
      have hR0Res : (⟨`r0⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_result⟩ := by decide
      have hR1Res : (⟨`r1⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_result⟩ := by decide
      have hObjRes : (⟨`_fir_inline_getTag_object⟩ : FVarId) ≠ ⟨`_fir_inline_getTag_result⟩ := by decide
      simp [fnPrep, List.forIn_cons, List.forIn_nil, hXEscNeObj, hXEscNeRes,
        hR0Obj, hR1Obj, hR0Res, hR1Res, hObjRes, rrGetTagCS,
        Bind.bind, Except.bind, pure, Except.pure]
      exact ⟨rfl, rfl⟩
    have hBatchFnPrep : rlRewriteFunctionBatch plan1 fnPrep = .ok fnPlan1 := by
      unfold rlRewriteFunctionBatch; dsimp only
      rw [refineFunctionLocals_getTag, hReserveFnPrep]
      simp only [Except.mapError, plan1, hRmNotEmpty, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, Except.bind, pure, Except.pure]
      have hGetGT : rm.getD (.runtime .getTag) [.call (.runtime .getTag)] = b0 := by
        simp [rm]
      have hFlat : rlRewriteInstrsBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) fnPrep.body = fnPlan1.body := by
        unfold rlRewriteInstrsBatch
        simp only [fnPrep, fnPlan1, List.flatMap_cons, List.flatMap_nil, rlRewriteInstrBatch, hGetGT]
        unfold rlRewriteInstrsBatch
        simp only [List.flatMap_cons, List.flatMap_nil, rlRewriteInstrBatch, List.cons_append,
          List.nil_append, List.append_nil]
      rw [hFlat]
    have hBatchNoOps : ∀ f : Function, (∀ i ∈ f.body, NoRuntimeOpInstr i) →
        rlRewriteFunctionBatch plan1 f = .ok f := by
      intro f hf
      unfold rlRewriteFunctionBatch; dsimp only
      rw [refineFunctionLocals_getTag]
      rw [rcsReserveLocals_ok_of_no_calls ResidentRuntime.callSiteRewrites f (fun r hr => by
        have hT : r.target = .runtime .getTag := by
          simp only [ResidentRuntime.callSiteRewrites, List.mem_toArray, List.mem_cons,
            List.not_mem_nil, or_false] at hr; subst hr; rfl
        rw [hT]
        cases hA : f.body.any (rcsInstrCalls (.runtime .getTag)) with
        | false => rfl
        | true =>
            obtain ⟨i, hi, hC⟩ := List.any_eq_true.mp hA
            have hNo : ∀ (n : Nat) (x : Instruction), sizeOf x ≤ n → NoRuntimeOpInstr x →
                rcsInstrCalls (.runtime .getTag) x = false := by
              intro n; induction n with
              | zero => intro x hSz; cases x <;> simp at hSz
              | succ k ih =>
                  intro x hSz hx
                  cases x with
                  | call t => cases t with | runtime _ => unfold NoRuntimeOpInstr at hx; exact hx.elim | declaration _ => unfold rcsInstrCalls; rfl
                  | block _ b | loop _ b =>
                      unfold NoRuntimeOpInstr at hx
                      simp only [rcsInstrCalls]
                      cases hAb : b.any (rcsInstrCalls (.runtime .getTag)) with
                      | false => rfl
                      | true =>
                          obtain ⟨y, hy, hyC⟩ := List.any_eq_true.mp hAb
                          have := ih y (by have := List.sizeOf_lt_of_mem hy; simp at hSz; omega) (hx y hy)
                          rw [this] at hyC; cases hyC
                  | ifElse t e =>
                      unfold NoRuntimeOpInstr at hx
                      simp only [rcsInstrCalls, Bool.or_eq_false_iff]
                      constructor <;> (
                        cases hAb : List.any _ (rcsInstrCalls (.runtime .getTag)) with
                        | false => rfl
                        | true =>
                            obtain ⟨y, hy, hyC⟩ := List.any_eq_true.mp hAb
                            have := ih y (by have := List.sizeOf_lt_of_mem hy; simp at hSz; omega)
                              (by first | exact hx.1 y hy | exact hx.2 y hy)
                            rw [this] at hyC; cases hyC)
                  | _ => unfold rcsInstrCalls; rfl
            rw [hNo (sizeOf i) i (Nat.le_refl _) (hf i hi)] at hC; cases hC)]
      simp only [Except.mapError, plan1, hRmNotEmpty, Bool.false_eq_true, ↓reduceIte,
        Bind.bind, Except.bind, pure, Except.pure]
      have hRewNoRtBatch : rlRewriteInstrsBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) f.body = f.body := by
        have go : ∀ (n : Nat) (i : Instruction), sizeOf i ≤ n → NoRuntimeOpInstr i →
            rlRewriteInstrBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) i = [i] := by
          intro n; induction n with
          | zero => intro i h; cases i <;> simp at h
          | succ k ih =>
              have goL : ∀ (xs : List Instruction), sizeOf xs ≤ k → (∀ x ∈ xs, NoRuntimeOpInstr x) →
                  rlRewriteInstrsBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) xs = xs := by
                intro xs; induction xs with
                | nil => intro _ _; unfold rlRewriteInstrsBatch; rfl
                | cons a tl ihL =>
                    intro hSz hNo
                    unfold rlRewriteInstrsBatch
                    rw [List.flatMap_cons, ih a (by simp at hSz; omega) (hNo a List.mem_cons_self),
                      List.cons_append, List.nil_append]
                    have hTail := ihL (by simp at hSz; omega) (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
                    unfold rlRewriteInstrsBatch at hTail
                    exact congrArg (a :: ·) hTail
              intro i hSz hNo
              cases i with
              | call t =>
                  cases t with
                  | runtime _ => unfold NoRuntimeOpInstr at hNo; exact hNo.elim
                  | declaration d =>
                      have hN : rm[CallTarget.declaration d]? = none := by
                        have hNe : (CallTarget.runtime .getTag == CallTarget.declaration d) = false := rfl
                        simp [rm, hNe]
                      unfold rlRewriteInstrBatch
                      simp [Std.HashMap.getD_eq_getD_getElem?, hN]
              | block l b => unfold NoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch; rw [goL b (by simp at hSz; omega) hNo]
              | loop l b => unfold NoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch; rw [goL b (by simp at hSz; omega) hNo]
              | ifElse t e =>
                  unfold NoRuntimeOpInstr at hNo; unfold rlRewriteInstrBatch
                  rw [goL t (by simp at hSz; omega) hNo.1, goL e (by simp at hSz; omega) hNo.2]
              | _ => unfold rlRewriteInstrBatch; rfl
        have goTop : ∀ xs, (∀ x ∈ xs, NoRuntimeOpInstr x) →
            rlRewriteInstrsBatch (rlRewritePlanMk rm ResidentRuntime.callSiteRewrites) xs = xs := by
          intro xs; induction xs with
          | nil => intro _; unfold rlRewriteInstrsBatch; rfl
          | cons a tl ihL =>
              intro hNo
              unfold rlRewriteInstrsBatch
              rw [List.flatMap_cons, go (sizeOf a) a (Nat.le_refl _) (hNo a List.mem_cons_self),
                List.cons_append, List.nil_append]
              have hTail := ihL (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
              unfold rlRewriteInstrsBatch at hTail
              exact congrArg (a :: ·) hTail
        exact goTop f.body hf
      rw [hRewNoRtBatch]
    have hMapBatch : instC.functions.mapM (rlRewriteFunctionBatch plan1) =
        .ok #[fnPlan1, ResidentPanicReport.appendFunction floorReportDescriptor,
              ResidentPanicReport.resetFunction floorReportDescriptor] := by
      change ([fnPrep, ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor].toArray).mapM _ = _
      rw [List.mapM_toArray]
      simp only [List.mapM_cons, List.mapM_nil, hBatchFnPrep,
        hBatchNoOps _ appendFunction_no_runtime_ops, hBatchNoOps _ resetFunction_no_runtime_ops,
        Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have hB0Two : ∃ a b rest, b0 = a :: b :: rest := by
      simp only [b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, List.map_cons, List.map_nil]
      exact ⟨_, _, _, rfl⟩
    obtain ⟨a, b, rest, hB0Eq⟩ := hB0Two
    rw [hB0Eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hB0Eq]
    change (instC.functions.mapM (rlRewriteFunctionBatch plan1) >>= fun rewrittenFunctions => _) = _
    rw [hMapBatch]
    simp only [Bind.bind, Except.bind]
    have hTailExtract : mRel.functions.extract (skeletons.size + 1) mRel.functions.size =
        #[ResidentRuntime.getTagFunction] ++ plan1Helpers := by
      have hMRelFns : mRel.functions = (skeletons.push probe') ++ (#[ResidentRuntime.getTagFunction] ++ plan1Helpers) := by
        simp only [mRel, pm1, Array.push_eq_append, Array.append_assoc]
      have hSz : (skeletons.push probe').size = skeletons.size + 1 := by simp
      rw [hMRelFns, ← hSz]
      exact array_extract_append_right (skeletons.push probe') (#[ResidentRuntime.getTagFunction] ++ plan1Helpers)
    have hSkelSz : (instC.functions.map fun f => { f with body := [] }).size = skeletons.size := rfl
    rw [hSkelSz, hTailExtract]
    have hFnPlan1NoRt : ∀ i ∈ fnPlan1.body, NoRuntimeOpInstr i :=
      noRuntimeOpInstr_of_noRtListBool fnPlan1.body (by
        simp [fnPlan1, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, noRtListBool, noRtInstrBool])
    have hOpsFinal : collectRuntimeOps ((#[fnPlan1, ResidentPanicReport.appendFunction floorReportDescriptor,
        ResidentPanicReport.resetFunction floorReportDescriptor] ++
        (#[ResidentRuntime.getTagFunction] ++ plan1Helpers))) = #[] := by
      apply collectRuntimeOps_eq_empty_of_no_ops; intro f hf
      simp only [Array.mem_append, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl | rfl) | (rfl | hP1)
      · exact hFnPlan1NoRt
      · exact appendFunction_no_runtime_ops
      · exact resetFunction_no_runtime_ops
      · exact hGetTagNoRt
      · exact noRuntimeOpInstr_of_noRtListBool f.body
          (List.all_eq_true.mp plan1Helpers_facts.2.1 f (Array.mem_toList_iff.mpr hP1))
    rw [hOpsFinal]
    simp [mPlan1, userFns1, mRel, pm1, m0, instC]
  -- Plan 2 + helperTailCalls on `mPlan1` (`ops = #[]`, `userFns1` + `plan1Helpers`):
  have hUserFns1NoRt : ∀ f ∈ userFns1, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
    intro f hf
    simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact noRuntimeOpInstr_of_noRtListBool fnPlan1.body (by
        simp [fnPlan1, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr, noRtListBool, noRtInstrBool])
    · exact appendFunction_no_runtime_ops
    · exact resetFunction_no_runtime_ops
    · exact noRuntimeOpInstr_of_noRtListBool ResidentRuntime.getTagFunction.body (by decide +kernel)
  have hOpsUser1 : collectRuntimeOps userFns1 = #[] :=
    collectRuntimeOps_eq_empty_of_no_ops userFns1 hUserFns1NoRt
  have ⟨m2, extraHelpers, hPlan2, hFns2, hExtraNd, hExtraAlloc, _, hExtraNoRtCalls,
      hImp2, hOps2, hInit2, hGlob2, hMem2, hData2, hCDs2, hCD2, hExp2⟩ :=
    plan2_and_tail_unhandled_ops userFns1 #[] mPlan1 #[]
      (by simp [mPlan1, plan1Helpers]) rfl rfl hOpsUser1 rfl rfl rfl
      (fun _ h => by simp at h)
      (fun f hf => by
        simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl <;>
          simp [fnPlan1, fnPrep, ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
            ResidentPanicReport.appendName, ResidentPanicReport.resetName, rlRewriteProbeName,
            ResidentRuntime.getTagFunction, ResidentRuntime.getTagName])
      (fun f hf => by
        simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · rw [residentInstalledHelperNames_eq_lit]; decide +kernel
        · exact residentInstalledHelperNames_facts.2.2.1
        · exact residentInstalledHelperNames_facts.2.2.2.1
        · rw [residentInstalledHelperNames_eq_lit]; decide +kernel)
      (fun e he => by
        simp only [mPlan1, instC, Array.mem_append, Array.mem_push, List.mem_toArray,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with ((rfl | rfl) | rfl) | hAl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · simp only [ResidentAllocator.helperNames, List.mem_toArray, List.mem_cons,
            List.not_mem_nil, or_false] at hAl
          rcases hAl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
      ⟨by simp, fun _ h => by simp at h⟩
  -- `helperTailCalls 3` = `helperTailCalls 4` because function 3 is `getTagFunction` (no self-calls)!
  have hStepsPlannedOk : rlApplyStepsPlanned instC.functions.size rprPolicy.steps.toList #[] instC = .ok m2 := by
    rw [hStepsList]
    exact rlApplyStepsPlanned_getTag_tail_eq_of_at3 instC mPlan1 m2 userFns1 extraHelpers
      hPlan1Ok hPlan2 hFns2 rfl
  -- Dead-code pruning on `m2`
  have hPubExportsLit : pubExports =
      #[`main, ResidentAllocator.frontierName, ResidentAllocator.setFrontierName,
        ResidentAllocator.rewindName, ResidentAllocator.allocateName,
        ResidentPanicReport.resetName] := by
    simp [pubExports, ResidentLinker.allocatorExports, hMainBin]
  let S : Name → Prop := fun nm => nm ∈ pubExports ∨ nm = ResidentRuntime.getTagName
  have hExtraNames :
      (extraHelpers.map (·.name)).toList.Nodup ∧
      ∀ nm, nm ∈ (extraHelpers.map (·.name)).toList ↔ nm ∈ residentInstalledHelperNames.toList :=
    ⟨hExtraNd.1, fun nm => by simpa using hExtraNd.2 nm⟩
  have hUserFns1Nd : (userFns1.map (·.name)).toList.Nodup := by
    rw [Array.toList_map]
    simp only [userFns1, List.map_cons, List.map_nil, fnPlan1, fnPrep,
      ResidentPanicReport.appendFunction, ResidentPanicReport.resetFunction,
      ResidentRuntime.getTagFunction]
    decide
  have hM2FnNd : (m2.functions.map (·.name)).toList.Nodup := by
    rw [hFns2, Array.map_append, Array.toList_append, List.nodup_append]
    refine ⟨hUserFns1Nd, hExtraNames.1, fun x hx y hy hEq => ?_⟩
    subst hEq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hx)
    have hf' := Array.mem_toList_iff.mp hf
    have hInR := (hExtraNames.2 f.name).mp hy
    simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl
    · rw [residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
    · exact absurd hInR residentInstalledHelperNames_facts.2.2.1
    · exact absurd hInR residentInstalledHelperNames_facts.2.2.2.1
    · rw [residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
  have hM2NoOps : ∀ f ∈ m2.functions, ∀ i ∈ f.body, NoRuntimeOpInstr i := by
    intro f hf
    rw [hFns2, Array.mem_append] at hf
    rcases hf with hU | hEx
    · exact hUserFns1NoRt f hU
    · exact noRuntimeOpInstr_of_noRtListBool f.body (hExtraNoRtCalls f hEx).1
  have hFnPlan1Calls : rdcFunctionCalls fnPlan1 [] = [ResidentRuntime.getTagName] := by
    simp [rdcFunctionCalls, rdcInstructionCalls, fnPlan1, b0, rrGetTagCS, rrGetTagBody, rrRewriteRtInstr]
  have hGetTagCalls : rdcFunctionCalls ResidentRuntime.getTagFunction [] = [] := by decide +kernel
  have hAppendCalls : rdcFunctionCalls (ResidentPanicReport.appendFunction floorReportDescriptor) [] = [] := by
    decide +kernel
  have hResetCalls : rdcFunctionCalls (ResidentPanicReport.resetFunction floorReportDescriptor) [] = [] := by
    decide +kernel
  have hExpSubM2 : ∀ e ∈ pubExports, e ∈ m2.exports := by
    intro e he
    apply hExp2 e
    rw [hPubExportsLit] at he
    simp only [mPlan1, instC, Array.mem_append, Array.mem_push, List.mem_toArray,
      List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inr (by simp [ResidentAllocator.helperNames])
    · exact Or.inl (Or.inl (Or.inr rfl))
  have hExpDefM2 : ∀ e ∈ pubExports, e ∈ m2.functions.map (·.name) := by
    intro e he
    rw [hFns2, Array.map_append, Array.mem_append]
    rw [hPubExportsLit] at he
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact Array.mem_map.mpr ⟨fnPlan1, by simp [userFns1], rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.2.1, rfl⟩
    · right; exact Array.mem_map.mpr ⟨_, hExtraAlloc.2.2.2, rfl⟩
    · left; exact Array.mem_map.mpr ⟨ResidentPanicReport.resetFunction floorReportDescriptor,
        by simp [userFns1], rfl⟩
  have hCallsDefM2 : ∀ f ∈ m2.functions, ∀ c ∈ rdcFunctionCalls f [], c ∈ m2.functions.map (·.name) := by
    intro f hf c hc
    rw [hFns2, Array.mem_append] at hf
    rw [hFns2, Array.map_append, Array.mem_append]
    rcases hf with hU | hEx
    · simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · rw [hFnPlan1Calls] at hc; simp only [List.mem_singleton] at hc; subst hc
        left; exact Array.mem_map.mpr ⟨ResidentRuntime.getTagFunction, by simp [userFns1], rfl⟩
      · rw [hAppendCalls] at hc; cases hc
      · rw [hResetCalls] at hc; cases hc
      · rw [hGetTagCalls] at hc; cases hc
    · right
      have hSub := rdcFunctionCalls_subset_of_callsInList residentInstalledHelperNames.toList f
        (hExtraNoRtCalls f hEx).2 c hc
      exact Array.mem_toList_iff.mp (Array.toList_map ▸ (hExtraNames.2 c).mpr hSub)
  have hSFnM2 : ∀ f ∈ m2.functions, S f.name → ∀ c ∈ rdcFunctionCalls f [], S c := by
    intro f hf hSf c hc
    rw [hFns2, Array.mem_append] at hf
    rcases hf with hU | hEx
    · simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · rw [hFnPlan1Calls] at hc; simp only [List.mem_singleton] at hc; subst hc
        exact Or.inr rfl
      · rw [hAppendCalls] at hc; cases hc
      · rw [hResetCalls] at hc; cases hc
      · rw [hGetTagCalls] at hc; cases hc
    · have hEqOneOf4 : f = ResidentAllocator.frontierFunction 0 ∨
          f = ResidentAllocator.setFrontierFunction 0 ∨
          f = ResidentAllocator.rewindFunction 0 ∨
          f = ResidentAllocator.allocateFunction 0 := by
        have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
          fun g hg hNm => fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
        rcases hSf with hPub | hGT
        · rw [hPubExportsLit] at hPub
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
          rcases hPub with h1 | h2 | h3 | h4 | h5 | h6
          · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
            rw [h1, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
          · exact Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h2.symm))
          · exact Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h3.symm)))
          · exact Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h4.symm))))
          · exact Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h5.symm))))
          · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
            exact absurd (h6 ▸ hInR) residentInstalledHelperNames_facts.2.2.2.1
        · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
          rw [hGT, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
      rcases hEqOneOf4 with rfl | rfl | rfl | rfl
      · rw [plan1Helpers_facts.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.1] at hc; cases hc
      · rw [plan1Helpers_facts.2.2.2.2.2.2.2.2.2] at hc; cases hc
  obtain ⟨pruned, hPruneOk, hPrunedExp, hPrunedImp, hPrunedOps, hPrunedInit,
      hPrunedMem, hPrunedGlob, hPrunedData, hPrunedFnsSub, hPrunedExpSurv, hPrunedClosed,
      hPrunedFnNd, hPrunedCDsEq0, hPrunedCDDispatch0, _⟩ :=
    pruneToExports_ok_of_closed_noInit S hImp2 hInit2 hM2FnNd hM2NoOps
      hExpSubM2 hExpDefM2 hCallsDefM2 (fun _ he => Or.inl he) hSFnM2
  have hPrunedClassify : ∀ f ∈ pruned.functions,
      f = fnPlan1 ∨
      f = ResidentPanicReport.resetFunction floorReportDescriptor ∨
      f = ResidentRuntime.getTagFunction ∨
      f = ResidentAllocator.frontierFunction 0 ∨
      f = ResidentAllocator.setFrontierFunction 0 ∨
      f = ResidentAllocator.rewindFunction 0 ∨
      f = ResidentAllocator.allocateFunction 0 := by
    intro f hf
    obtain ⟨hInM2, hSf⟩ := hPrunedFnsSub f hf
    rw [hFns2, Array.mem_append] at hInM2
    rcases hInM2 with hU | hEx
    · simp only [userFns1, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        rcases hSf with hPub | hGT
        · rw [hPubExportsLit] at hPub
          simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
          rcases hPub with h | h | h | h | h | h <;> exact absurd h (by decide)
        · exact absurd hGT (by decide)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hUniq : ∀ g ∈ extraHelpers, g.name = f.name → f = g :=
        fun g hg hNm => fn_eq_of_name_eq_of_nodup hExtraNames.1 hEx hg hNm.symm
      rcases hSf with hPub | hGT
      · rw [hPubExportsLit] at hPub
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hPub
        rcases hPub with h1 | h2 | h3 | h4 | h5 | h6
        · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
          rw [h1, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.1 (by simpa [ResidentAllocator.frontierFunction] using h2.symm)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.1 (by simpa [ResidentAllocator.setFrontierFunction] using h3.symm))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hUniq _ hExtraAlloc.2.2.1 (by simpa [ResidentAllocator.rewindFunction] using h4.symm)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hUniq _ hExtraAlloc.2.2.2 (by simpa [ResidentAllocator.allocateFunction] using h5.symm)))))))
        · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
          exact absurd (h6 ▸ hInR) residentInstalledHelperNames_facts.2.2.2.1
      · have hInR := (hExtraNames.2 f.name).mp (Array.mem_toList_iff.mpr (Array.mem_map.mpr ⟨f, hEx, rfl⟩))
        rw [hGT, residentInstalledHelperNames_eq_lit] at hInR; exact absurd hInR (by decide +kernel)
  have hFnPlan1InPruned : fnPlan1 ∈ pruned.functions := by
    obtain ⟨g, hg, hNm⟩ := hPrunedExpSurv `main (by rw [hPubExportsLit]; simp)
    rcases hPrunedClassify g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hg
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
  have hGetTagInPruned : ResidentRuntime.getTagFunction ∈ pruned.functions := by
    obtain ⟨g, hg, hNm⟩ := hPrunedClosed fnPlan1 hFnPlan1InPruned ResidentRuntime.getTagName
      (by rw [hFnPlan1Calls]; simp)
    rcases hPrunedClassify g hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact hg
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
    · exact absurd hNm (by decide)
  have hPrunedMemEq : pruned.memory = some ResidentRuntime.residentMemory := hPrunedMem.trans hMem2
  have hPrunedGlobEq : pruned.globals = #[rprHeapStartGlobal] := hPrunedGlob.trans hGlob2
  have hPrunedDataEq : pruned.dataSegments = #[] := hPrunedData.trans hData2
  have hPrunedCDsEq : pruned.closureDescriptors = #[] := hPrunedCDsEq0.trans hCDs2
  have hPrunedCDDispatchEq : pruned.closureDispatch = #[] := hPrunedCDDispatch0.trans hCD2
  have hValPruned : Fir.Wasm.validateModule pruned = .ok () := by
    apply validateModule_ok_of_parts
    · exact hPrunedFnNd
    · rw [hPrunedCDDispatchEq]; simp
    · simp [hPrunedCDsEq]
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · have hOps0 : collectRuntimeOps pruned.functions = #[] :=
        collectRuntimeOps_eq_empty_of_no_ops pruned.functions
          (fun f hf => hM2NoOps f (hPrunedFnsSub f hf).1)
      simp [hPrunedOps, hOps0, runtimeOperationsCover]
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · intro op hop; rw [hPrunedOps] at hop; simp at hop
    · rw [hPrunedImp, hPrunedOps]; rfl
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simp
    · rw [hPrunedImp]; simpa using hPrunedFnNd
    · rw [hPrunedExp, hPubExportsLit]; decide
    · intro e he
      rw [hPrunedExp] at he
      obtain ⟨f, hf, hNm⟩ := hPrunedExpSurv e he
      exact Array.mem_map.mpr ⟨f, hf, hNm⟩
    · rw [hPrunedMemEq]
      refine ⟨by decide, (fun _ h => by cases h), ?_, by rw [hPrunedDataEq]; intro d hd; simp at hd⟩
      intro expName hEN e he
      have hENEq : expName = "memory" := by simpa [ResidentRuntime.residentMemory] using hEN.symm
      subst hENEq
      rw [hPrunedExp, hPubExportsLit] at he
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact simple_name_toString_ne_memory "main" (by decide)
      · exact simple_name_toString_ne_memory _ (by decide)
      · exact simple_name_toString_ne_memory _ (by decide)
      · exact simple_name_toString_ne_memory _ (by decide)
      · exact simple_name_toString_ne_memory _ (by decide)
      · exact resetName_toString_ne_memory
    · rw [hPrunedInit]; simp
    · intro init hinit; rw [hPrunedInit] at hinit; simp at hinit
    · simp [Module.lazyCacheInitializersValid, hPrunedInit, listAllUnique]
    · intro g hg; rw [hPrunedGlobEq] at hg
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; rfl
    · have hPrunedMemSome : pruned.memory.isSome = true := by rw [hPrunedMemEq]; rfl
      have hPrunedGlob0 : pruned.globalKinds[0]? = some .uint32 := by
        simp [Module.globalKinds, Module.cacheGlobalKinds, hPrunedInit, hPrunedGlobEq]; rfl
      intro f hf
      rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- `validateFunction pruned fnPlan1 = .ok ()`
        have hGetTagSig : pruned.checkIndex.callSignature? (.declaration ResidentRuntime.getTagName) =
            some { params := #[.tobject], results := #[.uint64] } := by
          rw [checkIndex_decl_of_empty_imports pruned hPrunedImp hPrunedFnNd ResidentRuntime.getTagName]
          have hFindGT : pruned.functions.toList.find? (·.name == ResidentRuntime.getTagName) =
              some ResidentRuntime.getTagFunction := by
            have hNE : pruned.functions.toList.find? (·.name == ResidentRuntime.getTagName) ≠ none := by
              intro hN
              exact List.find?_eq_none.mp hN ResidentRuntime.getTagFunction
                (Array.mem_toList_iff.mpr hGetTagInPruned) (by simp [ResidentRuntime.getTagFunction])
            cases hF : pruned.functions.toList.find? (·.name == ResidentRuntime.getTagName) with
            | none => exact absurd hF hNE
            | some g =>
                have hMemG := Array.mem_toList_iff.mp (List.mem_of_find?_eq_some hF)
                have hNmG := beq_iff_eq.mp (List.find?_some (p := fun (y : Function) =>
                  y.name == ResidentRuntime.getTagName) hF)
                exact congrArg some (fn_eq_of_name_eq_of_nodup hPrunedFnNd hMemG hGetTagInPruned hNmG)
          rw [hFindGT]
          simp [Function.signature, ResidentRuntime.getTagFunction]
        exact validateFunction_inlinedGetTagMain hPrunedMemSome hGetTagSig
          hXEscNeR0 hXEscNeR1 hXEscNeObj hXEscNeRes
      · exact validateFunction_resetFunction hPrunedMemSome
      · exact validateFunction_getTagFunction hPrunedMemSome
      · exact validateFunction_frontierFunction hPrunedGlob0
      · exact validateFunction_setFrontierFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_rewindFunction hPrunedMemSome hPrunedGlob0
      · exact validateFunction_allocateFunction hPrunedMemSome hPrunedGlob0
  -- `rlCheckPostconditions rprPolicy pruned = .ok ()`
  have hPostCond : rlCheckPostconditions rprPolicy pruned = .ok () := by
    unfold rlCheckPostconditions
    simp [rprPolicy, policy, ResidentLinker.closedApplicationAvailablePolicy,
      hValPruned, hPrunedMemEq, hPrunedImp, hPrunedOps, hPrunedExp, pubExports,
      pure, Except.pure]
  -- Assemble `ResidentLinker.linkModule rprPolicy instC = .ok pruned`
  have hLinkModOk : ResidentLinker.linkModule rprPolicy instC = .ok pruned := by
    unfold ResidentLinker.linkModule
    rw [hValPol]; simp only [Bind.bind, Except.bind, pure, Except.pure]
    rw [hValI]
    change (CachedExport.route instC pubExports |>.mapError Source.CompileError.manifest) >>= (fun mod => _) = _
    rw [route_empty_initializers (by rfl : instC.initializers = #[])]
    simp only [Except.mapError, Bind.bind, Except.bind]
    rw [hRewGetTag, hValRewGetTag]
    simp only [hRefineId]
    have hRelIn : rprPolicy.steps.contains .releases = true := by
      rw [← Array.contains_toList, hStepsList]; decide
    rw [hRelIn]; simp only [↓reduceIte]
    have hModId : ({ instC with functions := instC.functions } : Fir.Wasm.Module) = instC := rfl
    rw [hModId, hSpecId, hSTC]; dsimp only
    rw [hValI]
    have hValEach : rprPolicy.validateEachStep = false := rfl
    rw [hValEach]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hStepsPlannedOk]; dsimp only
    have hPub : rprPolicy.publicExports = some pubExports := rfl
    rw [hPub]; dsimp only
    unfold rlTransform; dsimp only; rw [hPruneOk]
    simp only [Except.mapError]
    rw [hPostCond]
  -- Apply `reserveRange_ok_of_linked_noBounds`!
  have hAllocInPruned :
      ResidentAllocator.frontierFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.setFrontierFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.rewindFunction 0 ∈ pruned.functions ∧
      ResidentAllocator.allocateFunction 0 ∈ pruned.functions := by
    have hHasByName : ∀ (fn : Function), fn ∈ extraHelpers → fn.name ∈ ResidentLinker.allocatorExports →
        fn ∈ pruned.functions := by
      intro fn hfn hInExp
      obtain ⟨g, hg, hNm⟩ := hPrunedExpSurv fn.name (by
        simp only [pubExports, Array.mem_push, Array.mem_append]; exact Or.inl (Or.inr hInExp))
      have hGInM2 := (hPrunedFnsSub g hg).1
      have hFInM2 : fn ∈ m2.functions := by rw [hFns2, Array.mem_append]; exact Or.inr hfn
      have hGF : g = fn := fn_eq_of_name_eq_of_nodup hM2FnNd hGInM2 hFInM2 hNm
      exact hGF ▸ hg
    exact ⟨hHasByName _ hExtraAlloc.1 (by simp [ResidentAllocator.frontierFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.1 (by simp [ResidentAllocator.setFrontierFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.2.1 (by simp [ResidentAllocator.rewindFunction, ResidentLinker.allocatorExports]),
           hHasByName _ hExtraAlloc.2.2.2 (by simp [ResidentAllocator.allocateFunction, ResidentLinker.allocatorExports])⟩
  have hRprMatch : ∀ f ∈ pruned.functions,
      (f.name = ResidentPanicReport.appendName → f = ResidentPanicReport.appendFunction floorReportDescriptor) ∧
      f.name ≠ ResidentPanicReport.appendBoundsName ∧
      (f.name = ResidentPanicReport.resetName → f = ResidentPanicReport.resetFunction floorReportDescriptor) := by
    intro f hf
    rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun h => absurd h (by decide), by decide, fun h => ?_⟩
    · exact absurd h (by decide)
    · rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hNoFallback : ∀ f ∈ pruned.functions, f.name ∉ ResidentFallback.helperNames := by
    intro f hf hIn
    have hInLit : f.name = `fir_ext_panicCore := by
      have hMemL := Array.mem_toList_iff.mpr hIn
      rw [rfb_and_rarr_ext_eval.1] at hMemL
      simpa using hMemL
    rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert hInLit <;> decide
  have hNoBounds : ∀ f ∈ pruned.functions,
      ∀ bf ∈ ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName), f.name ≠ bf.name := by
    intro f hf bf hbf hEq
    have hBoundsNames : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
        [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!,
         `fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal, `fir_ext_Array_set!] := by
      have hRaw : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) =
          [ResidentArray.externalName `Array.get!InternalBorrowed,
           ResidentArray.externalName `Array.get!Internal,
           ResidentArray.externalName `Array.set!,
           ResidentArray.externalName `Array.get!InternalBorrowed,
           ResidentArray.externalName `Array.get!Internal,
           ResidentArray.externalName `Array.set!] := rfl
      rw [hRaw, rfb_and_rarr_ext_eval.2.1, rfb_and_rarr_ext_eval.2.2.1, rfb_and_rarr_ext_eval.2.2.2]
    have hInLit : f.name ∈ [`fir_ext_Array_get!InternalBorrowed, `fir_ext_Array_get!Internal,
        `fir_ext_Array_set!] := by
      have hMem : bf.name ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.map (·.name) :=
        List.mem_map.mpr ⟨bf, Array.mem_toList_iff.mpr hbf, rfl⟩
      rw [hBoundsNames] at hMem
      have hMem' := hEq ▸ hMem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem' ⊢
      rcases hMem' with h | h | h | h | h | h <;> simp [h]
    rcases hPrunedClassify f hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert hInLit <;> decide
  obtain ⟨hBoundsId, final, hResOk, hValFinal, hFinalMem, hFinalImp, hFinalOps, hFinalExp, _⟩ :=
    reserveRange_ok_of_linked_noBounds hValPruned hPrunedOps hPrunedMemEq hPrunedDataEq
      hPrunedInit hPrunedGlobEq (by rw [hPrunedExp]; simp [pubExports])
      hRprMatch hNoFallback hNoBounds hAllocInPruned
  have hLinkFull : ResidentPanicReport.link { capacity := floorReportBytes }
      (ResidentLinker.closedApplicationAvailablePolicy (BinaryNames.prepare rawC) (#[`main].map binaryName))
      (BinaryNames.prepare rawC) = .ok (final, floorReportDescriptor) := by
    unfold ResidentPanicReport.link
    rw [hInst]; simp only [Bind.bind, Except.bind, hPrepEq]
    have hPolEq : ({ policy with publicExports := policy.publicExports.map (·.push ResidentPanicReport.resetName) } :
        ResidentLinker.Policy) = rprPolicy := rfl
    rw [hPolEq, hLinkModOk]
    simp only [Except.mapError, hBoundsId, hResOk, pure, Except.pure]
  have hMainInFinalExp : binaryName `main ∈ final.exports := by
    rw [hFinalExp, hPrunedExp, hPubExportsLit, hMainBin]; simp
  have hComp := compileBinaryArtifact_of_link_ok hTail hLinkFull
  refine ⟨hAcc, hSup, ⟨rawC, final, hTail, hLinkFull, hValFinal, hFinalImp.trans hPrunedImp,
    hFinalOps, hMainInFinalExp⟩, ?_⟩
  rcases hComp with ⟨art, hArt, hArtLinked, _⟩ | hErr
  · exact Or.inl ⟨art, hArt, hArtLinked ▸ hValFinal, hArtLinked ▸ hMainInFinalExp⟩
  · exact Or.inr hErr

end Fir.Compiler.LinkCoverage
