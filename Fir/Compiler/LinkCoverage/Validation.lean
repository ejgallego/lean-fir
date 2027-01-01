import Lean.Elab.Command
import Fir.Compiler.LinkCoverage
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-!
# Stage 4 General Coverage (`Fir/Compiler/LinkCoverageGeneral.lean`)

Extends `Fir/Compiler/LinkCoverage.lean` from runtime-op-free, initializer-free
scalar modules to **general `Accepted ∧ SupportedEntries` modules** containing
core runtime operations (constructors, projections, setters, tag setters,
reference counting, releases/deletes, scalar/float boxing & unboxing,
natural & string literals, `getTag`, `isShared`, closures, and cached
constants with arbitrary `initializers` and non-empty resident `globals`).

## Architecture
1. **Part 1 — Compositional Symbolic-Validation Toolkit (`ci_*`):**
   Zero-bloat compositional rules for `Fir.Wasm.checkInstructions` and
   `Fir.Wasm.validateModule` (handling arbitrary `initializers`, `globals`,
   `closureDescriptors`, `closureDispatch`, and loops/flatMaps).
2. **Part 2 — General Dead-Code Pruning with Initializers & Globals:**
   `pruneToExports_ok_of_validated_closed` proves `ResidentDeadCode.pruneToExports`
   succeeds and preserves `validateModule = .ok ()` for arbitrary `initializers`,
   arbitrary resident `globals` (allocator frontier, closure application globals,
   persistent-cache floor), and arbitrary `closureDescriptors`/`closureDispatch`,
   together with exact remapping laws for allocator and global-free functions.
3. **Part 3 — General Panic-Report Finalization (`installBounds` + `reserveRange`):**
   `reserveRange_ok_of_general_linked` handles arbitrary `initializers`, both plain
   `rewindFunction` and `cacheAwareRewindFunction` (`persistentFloor = some _`),
   arbitrary extra resident globals, and `installBounds`.
4. **Part 4 — General `specializeCheckedDecrements` & Persistent Probe Planning:**
   Proves `specializeCheckedDecrements_preserves_validateModule`,
   `validateFunction_rewriteFunctionBatch`, and `applyPersistentPlan_ok_of_probe_steps`.
5. **Part 5 — Core Resident-Step Coverage & End-to-End General Theorems:**
   Proves step-by-step coverage for every core runtime-op step and assembles
   `link_ok_of_general_core_accepted` and
   `compileBinaryArtifact_ok_of_general_core_accepted`.
-/

namespace Fir.Compiler.LinkCoverageGeneral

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
open Fir.Compiler.LinkCoverage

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

open_priv Fir.Wasm.Validate Fir.Wasm.checkUnaryPhysical as checkUnaryPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkBinaryPhysical as checkBinaryPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkLoadPhysical as checkLoadPhysical
open_priv Fir.Wasm.Validate Fir.Wasm.checkStorePhysical as checkStorePhysical
open_priv Fir.Wasm.Validate Fir.Wasm.representativeKind as representativeKind
open_priv Fir.Wasm.Validate Fir.Wasm.firstDuplicateIndexed? as firstDuplicateIndexed?
open_priv Fir.Wasm.Validate Fir.Wasm.duplicateScan as duplicateScan
open_priv Fir.Wasm.Validate Fir.Wasm.duplicatePassStep as duplicatePassStep
open_priv Fir.Wasm.Validate Fir.Wasm.duplicatePass_absent_of_nodup as duplicatePass_absent_of_nodup
open_priv Fir.Wasm.Validate Fir.Wasm.firstDuplicateIndexed?_none_nodup as firstDuplicateIndexed?_none_nodup
open_priv Fir.Wasm.Validate Fir.Wasm.firstDuplicateIndexed?_none_of_nodup as firstDuplicateIndexed?_none_of_nodup
open_priv Fir.Wasm.Emit.ResidentAllocator Fir.Wasm.Emit.ResidentAllocator.trapWhenTrue as raTrapWhenTrue
open_priv Fir.Wasm.Emit.ResidentAllocator Fir.Wasm.Emit.ResidentAllocator.requireAligned as raRequireAligned
open_priv Fir.Wasm.Emit.ResidentAllocator Fir.Wasm.Emit.ResidentAllocator.pagesForEnd as raPagesForEnd
open_priv Fir.Wasm.Validate Fir.Wasm.hashSetOfArray as hashSetOfArray
open_priv Fir.Wasm.Validate Fir.Wasm.insertDeclarationCall as insertDeclarationCall
open_priv Fir.Wasm.Validate Fir.Wasm.validateModuleShapeWithIndex as validateModuleShapeWithIndex
open_priv Fir.Wasm.Validate Fir.Wasm.validateLazyCacheInitializers as validateLazyCacheInitializers
open_priv Fir.Wasm.Validate Fir.Wasm.validateFunctionWithIndex as validateFunctionWithIndex

open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.instructionCalls as instructionCalls
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.functionCalls as functionCalls
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.reachableNames as reachableNames
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.remapGlobalIndex as remapGlobalIndex
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.remapInstruction as remapInstruction
open_priv Fir.Wasm.Emit.ResidentDeadCode Fir.Wasm.Emit.ResidentDeadCode.remapFunction as remapFunction

open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.validateInput as rprValidateInput
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.validateOutput as rprValidateOutput
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.allocatorGlobals? as rprAllocatorGlobals?
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.AllocatorGlobals.mk as rprAllocGlobalsMk
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.heapStartGlobal as rprHeapStartGlobal
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.boundedRewind as rprBoundedRewind
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.u32 as rprU32
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.pageBytes as rprPageBytes
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.segmentEnd as rprSegmentEnd
open_priv Fir.Compiler.EncodeCoverage Fir.Compiler.EncodeCoverage.validateModule_parts as ecValidateModuleParts
open_priv Fir.Compiler.EncodeCoverage Fir.Compiler.EncodeCoverage.valHashSetOfArray_contains_iff as ecHashSetContainsIff

open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.specializeCheckedDecrementInstructions as rrSpecDecInstrs

open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.getTagCallSiteRewrite as rrGetTagCallSiteRewrite
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.getTagCallSiteBody as rrGetTagCallSiteBody
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.inlineGetTagObjectLocal as rrInlineGetTagObjectLocal
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.inlineGetTagResultLocal as rrInlineGetTagResultLocal
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.offset as rrOffset

open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.instructionCalls as rcsInstructionCalls
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.addFact as rcsAddFact
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.hasFact as rcsHasFact
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.intrinsicFacts as rcsIntrinsicFacts
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.RefinementState as rcsRefinementState
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.RefinementState.mk as rcsRefinementStateMk
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.refineFunctionLocalsOnce as rcsRefineFunctionLocalsOnce
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.refinedResultLocals as rcsRefinedResultLocals
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.occurrenceCount as rcsOccurrenceCount
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.assignedLocals as rcsAssignedLocals
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.readsAsObject as rcsReadsAsObject
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.refinementFact? as rcsRefinementFact?

open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.applySteps as rlApplySteps
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.applyStep as rlApplyStep
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.applyPersistentPlan as rlApplyPersistentPlan
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.applyStepsPlanned as rlApplyStepsPlanned
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.helperTailCalls as rlHelperTailCalls
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.availableCallSiteRewrites as rlAvailableCallSiteRewrites
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.callSiteRewritesForStep as rlCallSiteRewritesForStep
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.callSitePolicyForStep as rlCallSitePolicyForStep
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteProbeName as rlRewriteProbeName
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteProbeLabel as rlRewriteProbeLabel
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteFunctionBatch as rlRewriteFunctionBatch
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteInstructionsBatch as rlRewriteInstructionsBatch
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.rewriteInstructionBatch as rlRewriteInstructionBatch
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.RewritePlan as rlRewritePlan
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.RewritePlan.mk as rlRewritePlanMk
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.RewritePlan.callRewrites as rlPlanCallRewrites
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.RewritePlan.callSiteRewrites as rlPlanCallSiteRewrites
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.requiresMaterializedBodies as rlRequiresMaterializedBodies
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.isTailCallStep as rlIsTailCallStep
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.sourceTailCalls as rlSourceTailCalls
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.checkPostconditions as rlCheckPostconditions
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.transform as rlTransform

open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.internalizeOperationUnchecked as rrInternalizeOpUnchecked
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.internalizeOperationsUnchecked as rrInternalizeOpsUnchecked
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.rewriteRuntimeFunction as rrRewriteRuntimeFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.rewriteRuntimeInstruction as rrRewriteRuntimeInstr
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.rewriteRuntimeInstructionBatch as rrRewriteRuntimeInstrBatch
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.readProjectionFunction as rrReadProjectionFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.objectProjectionFunction as rrObjectProjectionFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.usizeProjectionFunction as rrUsizeProjectionFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.scalarProjectionFunction as rrScalarProjectionFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.checkedProjectionOffset as rrCheckedProjOffset
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.RuntimeBinding as rrRuntimeBinding
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.RuntimeBinding.mk as rrRuntimeBindingMk
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.internalizeOperation as rrInternalizeOp
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.internalizeOperationWithCallSiteRewrites as rrInternalizeOpCS
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.takeClosureApplicationName as rrTakeClosureAppName
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.closureApplicationGlobalDecls as rrClosureAppGlobalDecls
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.isClosureApplicationOperation as rrIsClosureAppOp
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.ClosureApplicationGlobals as rrClosureAppGlobals
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.ClosureApplicationGlobals.mk as rrClosureAppGlobalsMk
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.closureProjectionFunction as rrClosureProjFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.closureMatchFunction as rrClosureMatchFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.takeClosureApplicationFunction as rrTakeClosureAppFn
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.closureDescriptorApplicationBody as rrClosureDescAppBody
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.projectedCaptureCount as rrProjectedCaptureCount
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.beginClosureApplication as rrBeginClosureApp
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.retainClosureCaptures as rrRetainClosureCaptures
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.retainClosureCapture as rrRetainClosureCapture
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.checkedClosureWord as rrCheckedClosureWord
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.existingClosureApplicationGlobals as rrExistingClosureAppGlobals
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.installClosureApplicationGlobals as rrInstallClosureAppGlobals
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.closureHeapBody as rrClosureHeapBody
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.liveClosureBody as rrLiveClosureBody
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.requireFlag as rrRequireFlag
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.equalsConst as rrEqualsConst
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.loadFlags as rrLoadFlags
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.clearClosureApplication as rrClearClosureApp
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.validateInput as rrValidateInput
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.validateOutput as rrValidateOutput
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.objectProjectionSuffix? as rrObjProjSuffix?
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.scalarProjectionSuffix? as rrScalarProjSuffix?
open_priv Fir.Wasm.Emit.ResidentRuntime Fir.Wasm.Emit.ResidentRuntime.closureProjectionSuffix? as rrClosureProjSuffix?

open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.Binding as rctorBinding
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.Binding.mk as rctorBindingMk
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.rewriteInstruction as rctorRewriteInstr
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.rewriteFunction as rctorRewriteFn
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.installBinding as rctorInstallBinding
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.addressLocal as rctorAddressLocal
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.fieldId as rctorFieldId
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.zeroUnwrittenBytes as rctorZeroUnwritten
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.headerStores as rctorHeaderStores
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.fieldStores as rctorFieldStores
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.typedAddressResult as rctorTypedAddrRes
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.checkedWord as rctorCheckedWord
open_priv Fir.Wasm.Emit.ResidentConstructor Fir.Wasm.Emit.ResidentConstructor.store32 as rctorStore32

open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.Binding as rlitBinding
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.Binding.mk as rlitBindingMk
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.internalizeMatching as rlitInternalizeMatching
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.naturalFunction as rlitNaturalFn
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.stringFunction as rlitStringFn
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.rewriteInstruction as rlitRewriteInstr
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.rewriteFunction as rlitRewriteFn
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.addressLocal as rlitAddressLocal
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.savedScratchLocal as rlitSavedScratchLocal
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.resultLocal as rlitResultLocal
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.zeroAllocation as rlitZeroAlloc
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.stringHeaderStores as rlitStringHeaderStores
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.stringByteStores as rlitStringByteStores
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.retagAddress as rlitRetagAddr
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.checkedWord as rlitCheckedWord
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.checkedByteCount as rlitCheckedByteCount
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.store32 as rlitStore32
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.operationName as rlitOpName
open_priv Fir.Wasm.Emit.ResidentLiteral Fir.Wasm.Emit.ResidentLiteral.installBinding as rlitInstallBinding

open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.Binding as rmutBinding
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.Binding.mk as rmutBindingMk
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.internalizeBindings as rmutInternalizeBindings
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.rewriteInstruction as rmutRewriteInstr
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.objectSetFunction as rmutObjectSetFn
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.usizeSetFunction as rmutUsizeSetFn
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.scalarSetFunction as rmutScalarSetFn
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.scalarBytes as rmutScalarBytes
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.scalarStore as rmutScalarStore
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.requireLiveConstructor as rmutReqLiveCtor
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.equalsConst as rmutEqualsConst
open_priv Fir.Wasm.Emit.ResidentMutation Fir.Wasm.Emit.ResidentMutation.checkedOffset as rmutCheckedOffset

open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.Binding as rrcBinding
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.Binding.mk as rrcBindingMk
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.incrementOnceFunction as rrcIncOnceFn
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.rewriteInstruction as rrcRewriteInstr
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.heapBody as rrcHeapBody
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.alignedHeapBody as rrcAlignedHeapBody
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.liveHeapBody as rrcLiveHeapBody
open_priv Fir.Wasm.Emit.ResidentReferenceCount Fir.Wasm.Emit.ResidentReferenceCount.incrementBody as rrcIncrementBody

open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.operationFunction as rrelOpFn
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.decrementWrapper as rrelDecWrapper
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.deleteWrapper as rrelDelWrapper
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.decrementOnceCall as rrelDecOnceCall
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.checkedDecrementCalls as rrelCheckedDecCalls
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.objectParam as rrelObjectParam
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.checkParam as rrelCheckParam
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.addressLocal as rrelAddressLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.kindLocal as rrelKindLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.countLocal as rrelCountLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.descriptorLocal as rrelDescriptorLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.captureCountLocal as rrelCaptureCountLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.refCountLocal as rrelRefCountLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.flagsLocal as rrelFlagsLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.markerLocal as rrelMarkerLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.arrayCursorLocal as rrelArrayCursorLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.arrayIndexLocal as rrelArrayIndexLocal
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.rewriteInstruction as rrelRewriteInstr
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.rewriteFunction as rrelRewriteFn
open_priv Fir.Wasm.Emit.ResidentRelease Fir.Wasm.Emit.ResidentRelease.reserved as rrelReserved

open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.markPersistentName as rcaMarkPersistentName
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.markPersistentFunction as rcaMarkPersistentFn
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.cacheSetFunction as rcaCacheSetFn
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.descriptorBody as rcaDescriptorBody
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.descriptorOwnedFields as rcaDescriptorOwnedFields
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.markCaptureChild as rcaMarkCaptureChild
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.ownedBody as rcaOwnedBody
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.liveBody as rcaLiveBody
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.alignedBody as rcaAlignedBody
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.markSlots as rcaMarkSlots
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.constructorLoop as rcaConstructorLoop
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.opaqueBody as rcaOpaqueBody
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.canonicalFreedBody as rcaCanonicalFreedBody
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.addressLocal as rcaAddressLocal
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.descriptorLocal as rcaDescriptorLocal
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.captureCountLocal as rcaCaptureCountLocal
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.equalsConst as rcaEqualsConst
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.u32 as rcaU32
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.rewriteInstruction as rcaRewriteInstr
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.rewriteFunction as rcaRewriteFn
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.reserved as rcaReserved
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.retainedObjectCache as rcaRetainedObjCache
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.allocatorFrontierIndex? as rcaAllocFrontierIdx?
open_priv Fir.Wasm.Emit.ResidentCache Fir.Wasm.Emit.ResidentCache.installCacheAwareRewind as rcaInstallCacheAwareRewind

open_priv Fir.Wasm.Emit.ResidentNumeric Fir.Wasm.Emit.ResidentNumeric.rewriteInstruction as rnumRewriteInstr
open_priv Fir.Wasm.Emit.ResidentNumeric Fir.Wasm.Emit.ResidentNumeric.rewriteFunction as rnumRewriteFn
open_priv Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.internalCallSiteRewrites as rbnIntRew
open_priv Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.rewriteInstruction as rbnRewriteInstr
open_priv Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.rewriteFunction as rbnRewriteFn
open_priv Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentArray.internalizeSelected as rarrInternalizeSelected
open_priv Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentArray.rewriteInstruction as rarrRewriteInstr
open_priv Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentArray.functionsFor as rarrFunctionsFor
open_priv Fir.Wasm.Emit.ResidentArray Fir.Wasm.Emit.ResidentArray.trustedCalls as rarrTrustedCalls
open_priv Fir.Wasm.Emit.ResidentUSize Fir.Wasm.Emit.ResidentUSize.rewriteInstruction as rusizeRewriteInstr
open_priv Fir.Wasm.Emit.ResidentFloat Fir.Wasm.Emit.ResidentFloat.runtimeName? as rfRuntimeName?
open_priv Fir.Wasm.Emit.ResidentFloat Fir.Wasm.Emit.ResidentFloat.runtimeFunction as rfRuntimeFn
open_priv Fir.Wasm.Emit.ResidentFloat Fir.Wasm.Emit.ResidentFloat.internalizeRuntime as rfInternalizeRuntime
open_priv Fir.Wasm.Emit.ResidentFloat Fir.Wasm.Emit.ResidentFloat.internalizeRuntimeOne as rfInternalizeRuntimeOne
open_priv Fir.Wasm.Emit.ResidentFloat Fir.Wasm.Emit.ResidentFloat.rewriteRuntimeFunction as rfRewriteRuntimeFn
open_priv Fir.Wasm.Emit.ResidentFloat Fir.Wasm.Emit.ResidentFloat.rewriteRuntimeInstruction as rfRewriteRuntimeInstr
open_priv Fir.Wasm.Emit.ResidentFloat Fir.Wasm.Emit.ResidentFloat.rewriteExternalInstruction as rfRewriteExtInstr
open_priv Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.runtimeName? as rsbRuntimeName?
open_priv Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.runtimeFunction as rsbRuntimeFn
open_priv Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.rewriteInstruction as rsbRewriteInstr
open_priv Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.installBinding as rsbInstallBinding
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.Binding as rcaBinding
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.Binding.mk as rcaBindingMk
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.HelperKey.mk as rcaHelperKeyMk
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.RewriteBinding.mk as rcaRewriteBindingMk
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.partialApplicationFunctionForKey as rcaPapFnForKey
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.checkedWord as rcaCheckedWord
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.collectHelperKeys as rcaCollectHelperKeys
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.helperKey? as rcaHelperKey?
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.rewriteInstructions as rcaRewriteInstrs
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.rewriteInstruction as rcloRewriteInstr
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.HelperKey as rcaHelperKey
open_priv Fir.Wasm.Emit.ResidentClosureAllocation Fir.Wasm.Emit.ResidentClosureAllocation.RewriteBinding as rcaRewriteBinding
open_priv Fir.Wasm.Emit.ResidentBigNumeric Fir.Wasm.Emit.ResidentBigNumeric.replacementNames as rbnReplacementNames
open_priv Fir.Wasm.Symbol Fir.Wasm.Symbol.readOrdinary as symReadOrdinary
open_priv Fir.Wasm.Symbol Fir.Wasm.Symbol.escapedName as symEscapedName
open_priv Init.Data.ToString.Name Lean.Name.escape as nameEscape
open_priv Init.Data.ToString.Name Lean.Name.toStringWithSep.maybeEscape as nameMaybeEscape
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.simple_fir_name_ne_binaryName as lcSimpleFirNeBinary
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rnumHelperNamesLit as lcRnumHelperNamesLit
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rbnHelperNamesLit as lcRbnHelperNamesLit

def rrCAGObj : rrClosureAppGlobals → Nat | rrClosureAppGlobalsMk o _ => o
def rrCAGRem : rrClosureAppGlobals → Nat | rrClosureAppGlobalsMk _ r => r
def rcaHKFields : rcaHelperKey → Array AbiKind | rcaHelperKeyMk fs _ => fs
def rcaHKResult : rcaHelperKey → AbiKind | rcaHelperKeyMk _ r => r

theorem rcaHelperKey_beq_iff (a b : rcaHelperKey) : (a == b) = true ↔ a = b := by
  rcases a with ⟨f1, r1⟩; rcases b with ⟨f2, r2⟩
  constructor
  · intro h
    change (f1 == f2 && r1 == r2) = true at h
    rw [Bool.and_eq_true] at h
    rw [beq_iff_eq.mp h.1, beq_iff_eq.mp h.2]
  · intro h; cases h
    change (f1 == f1 && r1 == r1) = true
    simp

scoped instance : LawfulBEq rcaHelperKey where
  eq_of_beq h := (rcaHelperKey_beq_iff _ _).mp h
  rfl := (rcaHelperKey_beq_iff _ _).mpr rfl

scoped instance : LawfulHashable rcaHelperKey where
  hash_eq a b h := by rw [(rcaHelperKey_beq_iff a b).mp h]

theorem mem_fst_of_mem_zipIdx {α : Type} {xs : List α} {x : α} {i : Nat}
    (h : (x, i) ∈ xs.zipIdx) : x ∈ xs := by
  have ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp h
  have hk' : k < xs.length := by simpa using hk
  rw [List.getElem_zipIdx] at hEq
  have hX : xs[k] = x := (Prod.mk.inj hEq).1
  rw [← hX]; exact List.getElem_mem hk'
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rnum_helperNames_eq_lit as lcRnumHelperNamesEqLit
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rbn_helperNames_eq_lit as lcRbnHelperNamesEqLit
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.rewriteFunction as rcsRewriteFn
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.rewriteInstructions as rcsRewriteInstrs
open_priv Fir.Wasm.Emit.ResidentCallSite Fir.Wasm.Emit.ResidentCallSite.rewriteInstruction as rcsRewriteInstr
open_priv Fir.Wasm.Emit.ResidentLinker Fir.Wasm.Emit.ResidentLinker.validatePolicy as rlValidatePolicy
open_priv Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.Binding as rsbBinding
open_priv Fir.Wasm.Emit.ResidentScalarBox Fir.Wasm.Emit.ResidentScalarBox.Binding.mk as rsbBindingMk
open_priv Fir.Wasm.Emit.ResidentPanicReport Fir.Wasm.Emit.ResidentPanicReport.installPanic as rprInstallPanic
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.refineFunctionLocals_empty as lcRefineEmpty
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.refineFunctionLocals_getTag as lcRefineGetTag
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rcsRefine_preserves_shape as lcRcsRefinePreservesShape
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rcsReserveLocals_ok_of_disjoint as lcRcsReserveOkOfDisjoint
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.numeric_and_bigNumeric_facts as lcNumBigFacts
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.rcsRewriteInstr_preserves_noRt_calls as lcRcsRewritePreservesNoRtCalls
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.noRtListBool as lcNoRtListBool
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.callsInList as lcCallsInList
open_priv Fir.Compiler.LinkCoverage Fir.Compiler.LinkCoverage.residentInstalledHelperNames as lcResidentInstalledHelperNames

end Internal

end PrivateAliases

open Internal

/-! ## Part 1: Compositional Symbolic-Validation Toolkit (`ci_*`) -/

theorem ci_nil {ctx : CheckContext} {st : Option OperandStack} :
    checkInstructions ctx st [] = .ok { fallthrough := st, branches := [] } := rfl

theorem ci_step {ctx : CheckContext} {st st' : Option OperandStack}
    {i : Instruction} {rest : List Instruction} {res : Flow}
    (hi : checkInstruction ctx st i = .ok { fallthrough := st', branches := [] })
    (hr : checkInstructions ctx st' rest = .ok res) :
    checkInstructions ctx st (i :: rest) = .ok res := by
  rw [checkInstructions_cons, hi]
  dsimp only [Bind.bind, Except.bind]
  rw [hr]
  simp [pure, Except.pure]

theorem ci_append {ctx : CheckContext} {st st' : Option OperandStack}
    {xs ys : List Instruction} {res : Flow}
    (hxs : checkInstructions ctx st xs = .ok { fallthrough := st', branches := [] })
    (hys : checkInstructions ctx st' ys = .ok res) :
    checkInstructions ctx st (xs ++ ys) = .ok res := by
  induction xs generalizing st with
  | nil =>
      simp only [List.nil_append]
      simp only [checkInstructions_nil, Except.ok.injEq, Flow.mk.injEq] at hxs
      rw [hxs.1]; exact hys
  | cons i rest ih =>
      simp only [List.cons_append, checkInstructions_cons] at hxs ⊢
      cases h1 : checkInstruction ctx st i with
      | error e => simp [h1, Bind.bind, Except.bind] at hxs
      | ok f1 =>
          simp only [h1, Bind.bind, Except.bind] at hxs ⊢
          cases h2 : checkInstructions ctx f1.fallthrough rest with
          | error e => simp [h2] at hxs
          | ok f2 =>
              simp only [h2, pure, Except.pure, Except.ok.injEq, Flow.mk.injEq] at hxs
              obtain ⟨hFall, hBr⟩ := hxs
              have ⟨hBr1, hBr2⟩ := List.append_eq_nil_iff.mp hBr
              have hRestOk : checkInstructions ctx f1.fallthrough rest =
                  .ok { fallthrough := st', branches := [] } := by
                rw [h2]; cases f2; simp_all
              rw [ih hRestOk]
              simp [hBr1, pure, Except.pure]

theorem ci_flatMap_empty {α : Type} {ctx : CheckContext}
    {xs : List α} {f : α → List Instruction}
    (hf : ∀ x ∈ xs, checkInstructions ctx (some []) (f x) =
      .ok { fallthrough := some [], branches := [] }) :
    checkInstructions ctx (some []) (xs.flatMap f) =
      .ok { fallthrough := some [], branches := [] } := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      rw [List.flatMap_cons]
      exact ci_append (hf a List.mem_cons_self)
        (ih fun x hx => hf x (List.mem_cons_of_mem _ hx))

theorem ci_localGet {ctx : CheckContext} {xs : OperandStack} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k) :
    checkInstruction ctx (some xs) (.localGet v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hv, pure, Except.pure]

theorem ci_localSet {ctx : CheckContext} {xs : OperandStack} {v : FVarId} {k : AbiKind}
    (hv : ctx.localKind? v = some k) :
    checkInstruction ctx (some (xs ++ [k])) (.localSet v) =
      .ok { fallthrough := some xs, branches := [] } := by
  have hPop : popKinds ctx.function.name (xs ++ [k]) [k] = .ok xs := by
    unfold popKinds
    have hM : stackMatches [k] [k] = true := by cases k <;> rfl
    simp [hM, pure, Except.pure]
  simp [checkInstruction, hv, hPop, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem ci_globalGet {ctx : CheckContext} {xs : OperandStack} {idx : Nat} {k : AbiKind}
    (hg : ctx.globalKinds[idx]? = some k) :
    checkInstruction ctx (some xs) (.globalGet idx k) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hg, pure, Except.pure]

theorem ci_globalSet {ctx : CheckContext} {xs : OperandStack} {idx : Nat} {k : AbiKind}
    (hg : ctx.globalKinds[idx]? = some k) :
    checkInstruction ctx (some (xs ++ [k])) (.globalSet idx k) =
      .ok { fallthrough := some xs, branches := [] } := by
  have hPop : popKinds ctx.function.name (xs ++ [k]) [k] = .ok xs := by
    unfold popKinds
    have hM : stackMatches [k] [k] = true := by cases k <;> rfl
    simp [hM, pure, Except.pure]
  simp [checkInstruction, hg, hPop, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem ci_i32Const {ctx : CheckContext} {xs : OperandStack} {k : AbiKind} {v : UInt32}
    (hk : k.valueType = .i32) :
    checkInstruction ctx (some xs) (.i32Const k v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hk, pure, Except.pure]; intro h; cases h

theorem ci_i64Const {ctx : CheckContext} {xs : OperandStack} {k : AbiKind} {v : UInt64}
    (hk : k.valueType = .i64) :
    checkInstruction ctx (some xs) (.i64Const k v) =
      .ok { fallthrough := some (xs ++ [k]), branches := [] } := by
  simp [checkInstruction, hk, pure, Except.pure]; intro h; cases h

theorem ci_unreachable {ctx : CheckContext} {st : Option OperandStack} :
    checkInstruction ctx st .unreachable =
      .ok { fallthrough := none, branches := [] } := by
  simp [checkInstruction, pure, Except.pure]

theorem ci_ret0 {ctx : CheckContext}
    (hr : ctx.function.results = #[]) :
    checkInstruction ctx (some []) .ret =
      .ok { fallthrough := none, branches := [] } := by
  simp [checkInstruction, hr, stackMatches, pure, Except.pure]

theorem ci_ret1 {ctx : CheckContext} {k : AbiKind}
    (hr : ctx.function.results = #[k]) :
    checkInstruction ctx (some [k]) .ret =
      .ok { fallthrough := none, branches := [] } := by
  have hM : stackMatches [k] [k] = true := by cases k <;> rfl
  simp [checkInstruction, hr, hM, pure, Except.pure]

theorem ci_i32LtU {ctx : CheckContext} {xs : OperandStack} {a b : AbiKind}
    (ha : a.valueType = .i32) (hb : b.valueType = .i32) :
    checkInstruction ctx (some (xs ++ [a, b])) .i32LtU =
      .ok { fallthrough := some (xs ++ [.uint32]), branches := [] } := by
  simp only [checkInstruction, checkBinaryPhysical, Option.mapM,
    Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
    List.length_append, List.length_cons, List.length_nil]
  have hNLt : ¬ (xs.length + 2 < 2) := by omega
  have hRefl : (ValueType.i32 == ValueType.i32) = true := rfl
  simp [hNLt, ha, hb, hRefl]

theorem ci_ifElse_u32 {ctx : CheckContext} {t e : List Instruction}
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

/-- Generic `checkInstructions` monotonicity when moving to a context with the
same function, locals, labels, memory presence, extended global kinds, and
extended call signatures. -/
theorem checkInstructions_mono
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
  induction hSz : sizeOf code using Nat.strongRecOn generalizing code stack flow ctx1 ctx2 with
  | _ sz ih =>
      subst hSz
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
                have hLoadMono : ∀ k, checkLoadPhysical ctx1 stack k = .ok f →
                    checkLoadPhysical ctx2 stack k = .ok f := by
                  intro k hL
                  unfold checkLoadPhysical at hL ⊢
                  cases hM1 : ctx1.module.memory.isSome with
                  | false =>
                      simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hL
                  | true =>
                      rw [hM1, hFn] at hL
                      rw [hMem hM1]
                      exact hL
                have hStoreMono : ∀ k, checkStorePhysical ctx1 stack k = .ok f →
                    checkStorePhysical ctx2 stack k = .ok f := by
                  intro k hS
                  unfold checkStorePhysical at hS ⊢
                  cases hM1 : ctx1.module.memory.isSome with
                  | false =>
                      simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hS
                  | true =>
                      rw [hM1, hFn] at hS
                      rw [hMem hM1]
                      exact hS
                have hUnaryMono : ∀ vt k, checkUnaryPhysical ctx1 stack vt k = .ok f →
                    checkUnaryPhysical ctx2 stack vt k = .ok f := by
                  intro vt k hU; unfold checkUnaryPhysical at hU ⊢; rwa [← hFn]
                have hBinMono : ∀ vt k, checkBinaryPhysical ctx1 stack vt k = .ok f →
                    checkBinaryPhysical ctx2 stack vt k = .ok f := by
                  intro vt k hB; unfold checkBinaryPhysical at hB ⊢; rwa [← hFn]
                cases op with
                | localGet x | localGetObject x | localSet x =>
                    simp only [checkInstruction] at hFirst ⊢
                    rw [← hLocalEq x, ← hFn]; exact hFirst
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
                    · next hvt => simp only [hvt, ↓reduceIte]; exact hLoadMono k hFirst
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
                    · next hvt => simp only [hvt, ↓reduceIte]; exact hStoreMono k hFirst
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
                    | ok inner =>
                        have hB2 := ih (sizeOf body) (by simp +arith)
                          (ctx1 := { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels })
                          (ctx2 := { ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels })
                          hFn hLocs (by simp [hLabels]) hMem hGlobs hCalls hB rfl
                        rw [hB, hFn] at hFirst
                        rw [hB2]
                        exact hFirst
                | loop label body =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst ⊢
                    cases hB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } stack body with
                    | error e => simp [hB] at hFirst
                    | ok inner =>
                        have hB2 := ih (sizeOf body) (by simp +arith)
                          (ctx1 := { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels })
                          (ctx2 := { ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels })
                          hFn hLocs (by simp [hLabels]) hMem hGlobs hCalls hB rfl
                        rw [hB, hFn] at hFirst
                        rw [hB2]
                        exact hFirst
                | ifElse thenBody elseBody =>
                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst ⊢
                    cases hPop : stack.mapM (fun s => popKinds ctx1.function.name s [.uint32]) with
                    | error e => simp [hPop] at hFirst
                    | ok condStack =>
                        rw [hPop] at hFirst
                        rw [hFn] at hFirst hPop
                        rw [hPop]
                        dsimp only at hFirst ⊢
                        cases hT : checkInstructions ctx1 condStack thenBody with
                        | error e => simp [hT] at hFirst
                        | ok tf =>
                            have hT2 := ih (sizeOf thenBody) (by simp +arith)
                              hFn hLocs hLabels hMem hGlobs hCalls hT rfl
                            rw [hT] at hFirst; rw [hT2]; dsimp only at hFirst ⊢
                            cases hE : checkInstructions ctx1 condStack elseBody with
                            | error e => simp [hE] at hFirst
                            | ok ef =>
                                have hE2 := ih (sizeOf elseBody) (by simp +arith)
                                  hFn hLocs hLabels hMem hGlobs hCalls hE rfl
                                rw [hE] at hFirst; rw [hE2]
                                exact hFirst
                | br label =>
                    simp only [checkInstruction] at hFirst ⊢
                    rw [← hLabelEq label, ← hFn]; exact hFirst
                | i32Const _ _ | i64Const _ _ | ret | i32Eq =>
                    simp only [checkInstruction] at hFirst ⊢
                    rwa [← hFn]
                | f32Const _ | f64Const _ | unreachable =>
                    exact hFirst
                | i32Eqz | i32Clz | i32Ctz | i32Popcnt =>
                    exact hUnaryMono .i32 .uint32 hFirst
                | i64Eqz => exact hUnaryMono .i64 .uint32 hFirst
                | i64Clz | i64Ctz | i64Popcnt => exact hUnaryMono .i64 .uint64 hFirst
                | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
                | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
                | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | i32Rotl | i32Rotr =>
                    exact hBinMono .i32 .uint32 hFirst
                | i64Eq | i64Ne | i64LtS | i64LtU | i64GtS | i64GtU | i64LeS | i64LeU | i64GeS | i64GeU =>
                    exact hBinMono .i64 .uint32 hFirst
                | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
                | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU | i64Rotl | i64Rotr =>
                    exact hBinMono .i64 .uint64 hFirst
                | f32Eq | f32Ne | f32Lt | f32Gt | f32Le | f32Ge =>
                    exact hBinMono .f32 .uint32 hFirst
                | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign =>
                    exact hBinMono .f32 .float32 hFirst
                | f32Abs | f32Neg | f32Ceil | f32Floor | f32Trunc | f32Nearest | f32Sqrt =>
                    exact hUnaryMono .f32 .float32 hFirst
                | f64Eq | f64Ne | f64Lt | f64Gt | f64Le | f64Ge =>
                    exact hBinMono .f64 .uint32 hFirst
                | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign =>
                    exact hBinMono .f64 .float hFirst
                | f64Abs | f64Neg | f64Ceil | f64Floor | f64Trunc | f64Nearest | f64Sqrt =>
                    exact hUnaryMono .f64 .float hFirst
                | i32WrapI64 k | i32Extend8S k | i32Extend16S k
                | i32TruncF32S k | i32TruncF32U k | i32TruncF64S k | i32TruncF64U k
                | i32TruncSatF32S k | i32TruncSatF32U k | i32TruncSatF64S k | i32TruncSatF64U k
                | i32ReinterpretF32 k =>
                    simp only [checkInstruction] at hFirst ⊢
                    split at hFirst
                    · next hvt => simp only [hvt, ↓reduceIte]; exact hUnaryMono _ k hFirst
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                | i64ExtendI32S k | i64ExtendI32U k | i64Extend8S k | i64Extend16S k | i64Extend32S k
                | i64TruncF32S k | i64TruncF32U k | i64TruncF64S k | i64TruncF64U k
                | i64TruncSatF32S k | i64TruncSatF32U k | i64TruncSatF64S k | i64TruncSatF64U k
                | i64ReinterpretF64 k =>
                    simp only [checkInstruction] at hFirst ⊢
                    split at hFirst
                    · next hvt => simp only [hvt, ↓reduceIte]; exact hUnaryMono _ k hFirst
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                | f32ConvertI32S | f32ConvertI32U => exact hUnaryMono .i32 .float32 hFirst
                | f32ConvertI64S | f32ConvertI64U => exact hUnaryMono .i64 .float32 hFirst
                | f32DemoteF64 => exact hUnaryMono .f64 .float32 hFirst
                | f32ReinterpretI32 _ =>
                    simp only [checkInstruction] at hFirst ⊢
                    split at hFirst
                    · next hvt => simp only [hvt, ↓reduceIte]; exact hUnaryMono .i32 _ hFirst
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                | f64ConvertI32S | f64ConvertI32U => exact hUnaryMono .i32 .float hFirst
                | f64ConvertI64S | f64ConvertI64U => exact hUnaryMono .i64 .float hFirst
                | f64PromoteF32 => exact hUnaryMono .f32 .float hFirst
                | f64ReinterpretI64 _ =>
                    simp only [checkInstruction] at hFirst ⊢
                    split at hFirst
                    · next hvt => simp only [hvt, ↓reduceIte]; exact hUnaryMono .i64 _ hFirst
                    · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
              have hRest := ih (sizeOf rest) (by simp +arith)
                hFn hLocs hLabels hMem hGlobs hCalls hTail rfl
              rw [hOne]; dsimp only [Bind.bind, Except.bind]; rw [hRest]
              exact congrArg Except.ok hOk

/-! ## Part 2: General `ResidentDeadCode.pruneToExports` Coverage with Initializers & Globals -/

/-- Every global index `< m.cacheGlobalCount` referenced in a function body is
backed by a live initializer `m.initializers[idx / 2]? = some initName` that is
either the function itself (e.g. a `CachedExport.route` wrapper) or directly
called by the function (the cache-miss path). -/
def CacheGlobalIndicesBackedInInstrs (m : Fir.Wasm.Module) (fnName : Name)
    (calls : List Name) : List Instruction → Prop
  | [] => True
  | i :: rest =>
      (match i with
       | .globalGet idx _ | .globalSet idx _ =>
           idx < m.cacheGlobalCount →
             ∃ initName, m.initializers[idx / 2]? = some initName ∧
               (fnName = initName ∨ initName ∈ calls)
       | .block _ b | .loop _ b => CacheGlobalIndicesBackedInInstrs m fnName calls b
       | .ifElse t e =>
           CacheGlobalIndicesBackedInInstrs m fnName calls t ∧
           CacheGlobalIndicesBackedInInstrs m fnName calls e
       | _ => True) ∧
      CacheGlobalIndicesBackedInInstrs m fnName calls rest
termination_by xs => sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals omega

def CacheGlobalsBacked (m : Fir.Wasm.Module) : Prop :=
  ∀ f ∈ m.functions, CacheGlobalIndicesBackedInInstrs m f.name (functionCalls f []) f.body

theorem fn_eq_of_name_eq_of_nodup {fns : Array Function} {f g : Function}
    (hNd : (fns.map (·.name)).toList.Nodup)
    (hf : f ∈ fns) (hg : g ∈ fns) (hNm : f.name = g.name) : f = g := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hf
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hg
  have hPair : ∀ {a b : Nat} (ha : a < fns.size) (hb : b < fns.size), a < b →
      fns[a].name ≠ fns[b].name := by
    intro a b ha hb hlt
    have hPw := List.pairwise_iff_getElem.mp hNd
    have hNe := hPw a b (by simpa using ha) (by simpa using hb) hlt
    simpa using hNe
  have hEqIdx : i = j := by
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hNm (hPair hi hj hlt)
    · exact heq
    · exact absurd hNm.symm (hPair hj hi hgt)
  subst hEqIdx; rfl

theorem foldl_insert_fns_getElem? (fns : List Function) (acc : Std.HashMap Name Function)
    (hNd : (fns.map (·.name)).Nodup)
    (hDisj : ∀ f ∈ fns, f.name ∉ acc) :
    ∀ k, (fns.foldl (fun m f => m.insert f.name f) acc)[k]? =
      match fns.find? (·.name == k) with
      | some f => some f
      | none => acc[k]? := by
  induction fns generalizing acc with
  | nil => intro k; rfl
  | cons f rest ih =>
      intro k
      simp only [List.foldl_cons, List.find?_cons]
      have ⟨hNotInRest, hRestNd⟩ := List.nodup_cons.mp hNd
      have hRestDisj : ∀ g ∈ rest, g.name ∉ acc.insert f.name f := by
        intro g hg hIn
        rw [Std.HashMap.mem_insert] at hIn
        rcases hIn with hEq | hInAcc
        · exact hNotInRest (List.mem_map.mpr ⟨g, hg, (beq_iff_eq.mp hEq).symm⟩)
        · exact hDisj g (List.mem_cons_of_mem _ hg) hInAcc
      rw [ih (acc.insert f.name f) hRestNd hRestDisj k]
      by_cases hFk : f.name = k
      · subst hFk
        have hNone : rest.find? (·.name == f.name) = none := by
          rw [List.find?_eq_none]
          intro g hg hEq
          exact hNotInRest (List.mem_map.mpr ⟨g, hg, beq_iff_eq.mp hEq⟩)
        simp [hNone]
      · have hBeq : (f.name == k) = false := beq_false_of_ne hFk
        simp only [hBeq]
        cases rest.find? (·.name == k) with
        | some g => rfl
        | none => simp [Std.HashMap.getElem?_insert, hBeq]

theorem foldl_insert_init_getElem? (inits : List (Name × Nat))
    (acc : Std.HashMap Name Nat)
    (hNd : (inits.map Prod.fst).Nodup)
    (hDisj : ∀ p ∈ inits, p.1 ∉ acc) :
    ∀ k, (inits.foldl (fun m (nm, idx) => m.insert nm idx) acc)[k]? =
      match inits.find? (·.1 == k) with
      | some (_, idx) => some idx
      | none => acc[k]? := by
  induction inits generalizing acc with
  | nil => intro k; rfl
  | cons p rest ih =>
      rcases p with ⟨nm, idx⟩
      intro k
      simp only [List.foldl_cons, List.find?_cons]
      have ⟨hNotInRest, hRestNd⟩ := List.nodup_cons.mp hNd
      have hRestDisj : ∀ q ∈ rest, q.1 ∉ acc.insert nm idx := by
        intro q hq hIn
        rw [Std.HashMap.mem_insert] at hIn
        rcases hIn with hEq | hInAcc
        · exact hNotInRest (List.mem_map.mpr ⟨q, hq, (beq_iff_eq.mp hEq).symm⟩)
        · exact hDisj q (List.mem_cons_of_mem _ hq) hInAcc
      rw [ih (acc.insert nm idx) hRestNd hRestDisj k]
      by_cases hEq : nm = k
      · subst hEq
        have hNone : rest.find? (·.1 == nm) = none := by
          rw [List.find?_eq_none]
          intro q hq hBeq
          exact hNotInRest (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hBeq⟩)
        simp [hNone]
      · have hBeq : (nm == k) = false := beq_false_of_ne hEq
        simp only [hBeq]
        cases rest.find? (·.1 == k) with
        | some q => rfl
        | none => simp [Std.HashMap.getElem?_insert, hBeq]

theorem instructionCalls_append (instr : Instruction) (pending : List Name) :
    instructionCalls pending instr = instructionCalls [] instr ++ pending := by
  have goL : ∀ (xs : List Instruction) (acc : List Name),
      (∀ x ∈ xs, sizeOf x < sizeOf instr) →
      xs.foldl instructionCalls acc = xs.foldl instructionCalls [] ++ acc := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons a tl ih =>
        intro acc hLt
        simp only [List.foldl_cons]
        have hA := instructionCalls_append a acc
        have h1 := ih (instructionCalls acc a) (fun x hx => hLt x (List.mem_cons_of_mem _ hx))
        have h2 := ih (instructionCalls [] a) (fun x hx => hLt x (List.mem_cons_of_mem _ hx))
        rw [h1, h2, hA, List.append_assoc]
  cases instr with
  | call t => cases t <;> (unfold instructionCalls; rfl)
  | block _ b =>
      unfold instructionCalls
      exact goL b pending (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp +arith; omega)
  | loop _ b =>
      unfold instructionCalls
      exact goL b pending (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp +arith; omega)
  | ifElse t e =>
      unfold instructionCalls
      have hT := goL t pending (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp +arith; omega)
      have hE1 := goL e (t.foldl instructionCalls pending)
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp +arith; omega)
      have hE2 := goL e (t.foldl instructionCalls [])
        (fun x hx => by have := List.sizeOf_lt_of_mem hx; simp +arith; omega)
      rw [hE1, hT, hE2, List.append_assoc]
  | _ => unfold instructionCalls; rfl
termination_by sizeOf instr
decreasing_by
  all_goals simp_wf
  exact hLt a List.mem_cons_self

theorem foldl_instructionCalls_append (xs : List Instruction) (pending : List Name) :
    xs.foldl instructionCalls pending = xs.foldl instructionCalls [] ++ pending := by
  induction xs generalizing pending with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.foldl_cons]
      rw [ih (instructionCalls pending a), ih (instructionCalls [] a),
        instructionCalls_append a pending, List.append_assoc]

theorem functionCalls_append (f : Function) (pending : List Name) :
    functionCalls f pending = functionCalls f [] ++ pending :=
  foldl_instructionCalls_append f.body pending

theorem reachableNames_ok_of_closed
    (fns : Std.HashMap Name Function) (allFns : Std.HashMap Name Function)
    (pending : List Name) (seen : Std.HashSet Name)
    (hSub : ∀ (nm : Name) fn, fns[nm]? = some fn → allFns[nm]? = some fn ∧ nm ∉ seen)
    (hCover : ∀ (nm : Name) fn, allFns[nm]? = some fn → nm ∈ seen ∨ fns[nm]? = some fn)
    (hPend : ∀ nm ∈ pending, allFns.contains nm = true)
    (hCalls : ∀ (nm : Name) fn, allFns[nm]? = some fn →
      ∀ c ∈ functionCalls fn [], allFns.contains c = true) :
    ∃ finalSeen,
      reachableNames fns (Std.HashSet.emptyWithCapacity 0) pending seen = .ok finalSeen ∧
      (∀ nm, nm ∈ seen → nm ∈ finalSeen) ∧
      (∀ nm ∈ pending, nm ∈ finalSeen) ∧
      (∀ (nm : Name) fn, allFns[nm]? = some fn → nm ∈ finalSeen → nm ∉ seen →
        ∀ c ∈ functionCalls fn [], c ∈ finalSeen) := by
  induction hLex : (fns.size, pending.length) using WellFounded.induction
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf generalizing fns pending seen with
  | _ p ih =>
      subst hLex
      cases pending with
      | nil =>
          unfold reachableNames
          exact ⟨seen, rfl, fun _ h => h, (fun _ h => by cases h), fun _ _ _ h1 h2 => absurd h1 h2⟩
      | cons nm rest =>
          unfold reachableNames
          by_cases hSeen : seen.contains nm = true
          · simp only [hSeen, ↓reduceIte]
            obtain ⟨fin, hOk, hMono, hPendFin, hCl⟩ :=
              ih (fns.size, rest.length) (Prod.Lex.right _ (Nat.lt_succ_self rest.length))
                fns rest seen hSub hCover (fun x hx => hPend x (List.mem_cons_of_mem _ hx)) rfl
            refine ⟨fin, hOk, hMono, ?_, hCl⟩
            intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hR
            · exact hMono x (Std.HashSet.mem_iff_contains.mpr hSeen)
            · exact hPendFin x hR
          · have hNotSeenB : seen.contains nm = false := Bool.eq_false_iff.mpr hSeen
            have hNotSeen : nm ∉ seen := fun h => hSeen (Std.HashSet.mem_iff_contains.mpr h)
            simp only [hNotSeenB, Bool.false_eq_true, ↓reduceIte]
            have hInAll : allFns.contains nm = true := hPend nm List.mem_cons_self
            have hSomeAll : ∃ fn, allFns[nm]? = some fn := by
              cases hA : allFns[nm]? with
              | none =>
                  have := Std.HashMap.contains_eq_isSome_getElem? (m := allFns) (a := nm)
                  rw [hA] at this; simp [this] at hInAll
              | some fn => exact ⟨fn, rfl⟩
            obtain ⟨fn, hAllFn⟩ := hSomeAll
            have hFnsFn : fns[nm]? = some fn := by
              rcases hCover nm fn hAllFn with hInS | hInF
              · exact absurd hInS hNotSeen
              · exact hInF
            rw [hFnsFn]; dsimp only
            have hMemFns : nm ∈ fns := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hFnsFn])
            have hSizeLt : (fns.erase nm).size < fns.size := by
              have hNz : fns.size ≠ 0 := by
                intro hZ
                exact Std.HashMap.not_mem_of_isEmpty
                  (by simp [Std.HashMap.isEmpty_eq_size_eq_zero, hZ]) hMemFns
              rw [Std.HashMap.size_erase, ite_eq_left hMemFns]; omega
            have hSub' : ∀ k g, (fns.erase nm)[k]? = some g →
                allFns[k]? = some g ∧ k ∉ seen.insert nm := by
              intro k g hk
              by_cases hEq : nm = k
              · subst hEq; simp at hk
              · rw [Std.HashMap.getElem?_erase, beq_false_of_ne hEq] at hk
                have ⟨hA, hNS⟩ := hSub k g hk
                refine ⟨hA, fun hIn => ?_⟩
                rw [Std.HashSet.mem_insert] at hIn
                rcases hIn with hB | hS
                · exact hEq (beq_iff_eq.mp hB)
                · exact hNS hS
            have hCover' : ∀ k g, allFns[k]? = some g →
                k ∈ seen.insert nm ∨ (fns.erase nm)[k]? = some g := by
              intro k g hk
              by_cases hEq : nm = k
              · subst hEq; left; simp [Std.HashSet.mem_insert]
              · rcases hCover k g hk with hInS | hInF
                · left; rw [Std.HashSet.mem_insert]; exact Or.inr hInS
                · right; rw [Std.HashMap.getElem?_erase, beq_false_of_ne hEq]; exact hInF
            have hPend' : ∀ x ∈ functionCalls fn rest, allFns.contains x = true := by
              intro x hx
              rw [functionCalls_append, List.mem_append] at hx
              rcases hx with hC | hR
              · exact hCalls nm fn hAllFn x hC
              · exact hPend x (List.mem_cons_of_mem _ hR)
            obtain ⟨fin, hOk, hMono, hPendFin, hCl⟩ :=
              ih ((fns.erase nm).size, (functionCalls fn rest).length)
                (Prod.Lex.left _ _ hSizeLt)
                (fns.erase nm) (functionCalls fn rest) (seen.insert nm)
                hSub' hCover' hPend' rfl
            refine ⟨fin, hOk, fun x hx => hMono x (by rw [Std.HashSet.mem_insert]; exact Or.inr hx), ?_, ?_⟩
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hR
              · exact hMono x (by simp [Std.HashSet.mem_insert])
              · exact hPendFin x (by rw [functionCalls_append, List.mem_append]; exact Or.inr hR)
            · intro k g hkg hInFin hNotInSeen c hc
              by_cases hEq : nm = k
              · subst hEq
                have hFnEq : fn = g := Option.some.inj (hAllFn.symm.trans hkg)
                subst hFnEq
                exact hPendFin c (by rw [functionCalls_append, List.mem_append]; exact Or.inl hc)
              · apply hCl k g hkg hInFin _ c hc
                intro hIn
                rw [Std.HashSet.mem_insert] at hIn
                rcases hIn with hB | hS
                · exact hEq (beq_iff_eq.mp hB)
                · exact hNotInSeen hS

theorem remapGlobalIndex_ok
    (oldInits : Array Name) (newInitIdx : Std.HashMap Name Nat)
    (oldCacheSize newCacheSize idx : Nat)
    (hBacked : idx < oldCacheSize →
      ∃ nm newOrd, oldInits[idx / 2]? = some nm ∧ newInitIdx[nm]? = some newOrd) :
    ∃ idx',
      remapGlobalIndex oldInits newInitIdx oldCacheSize newCacheSize idx = .ok idx' ∧
      (idx < oldCacheSize →
        ∃ nm newOrd, oldInits[idx / 2]? = some nm ∧ newInitIdx[nm]? = some newOrd ∧
          idx' = 2 * newOrd + idx % 2) ∧
      (oldCacheSize ≤ idx → idx' = newCacheSize + (idx - oldCacheSize)) := by
  by_cases hLt : idx < oldCacheSize
  · obtain ⟨nm, newOrd, hOld, hNew⟩ := hBacked hLt
    refine ⟨2 * newOrd + idx % 2, ?_, fun _ => ⟨nm, newOrd, hOld, hNew, rfl⟩, fun h => by omega⟩
    unfold remapGlobalIndex
    simp only [hLt, ↓reduceIte, hOld, Std.HashMap.get?_eq_getElem?, hNew, pure, Except.pure]
  · refine ⟨newCacheSize + (idx - oldCacheSize), ?_, fun h => absurd h hLt, fun _ => rfl⟩
    unfold remapGlobalIndex
    simp only [hLt, ↓reduceIte, pure, Except.pure]

/-- Remapping preserves every non-cache global index by shifting by
`newCacheSize - oldCacheSize`, and preserves global-free instructions identically. -/
def NoCacheGlobalsInInstrs (oldCacheSize : Nat) : List Instruction → Prop
  | [] => True
  | i :: rest =>
      (match i with
       | .globalGet idx _ | .globalSet idx _ => oldCacheSize ≤ idx
       | .block _ b | .loop _ b => NoCacheGlobalsInInstrs oldCacheSize b
       | .ifElse t e => NoCacheGlobalsInInstrs oldCacheSize t ∧ NoCacheGlobalsInInstrs oldCacheSize e
       | _ => True) ∧
      NoCacheGlobalsInInstrs oldCacheSize rest
termination_by xs => sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals omega

def NoGlobalsInInstrs : List Instruction → Prop
  | [] => True
  | i :: rest =>
      (match i with
       | .globalGet _ _ | .globalSet _ _ => False
       | .block _ b | .loop _ b => NoGlobalsInInstrs b
       | .ifElse t e => NoGlobalsInInstrs t ∧ NoGlobalsInInstrs e
       | _ => True) ∧
      NoGlobalsInInstrs rest
termination_by xs => sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem remapInstruction_id_of_noGlobals
    (oldInits : Array Name) (newInitIdx : Std.HashMap Name Nat)
    (oldCacheSize newCacheSize : Nat) :
    ∀ (xs : List Instruction), NoGlobalsInInstrs xs →
      xs.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) = .ok xs := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => intro _; rfl
      | cons i rest =>
          intro hNo
          unfold NoGlobalsInInstrs at hNo
          obtain ⟨hI, hR⟩ := hNo
          have hRecRest := ih (sizeOf rest) (by simp +arith) rest rfl hR
          have hOne : remapInstruction oldInits newInitIdx oldCacheSize newCacheSize i = .ok i := by
            cases i with
            | globalGet _ _ | globalSet _ _ => exact False.elim hI
            | block l b =>
                unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b rfl hI]
                rfl
            | loop l b =>
                unfold remapInstruction
                rw [ih (sizeOf b) (by simp +arith) b rfl hI]
                rfl
            | ifElse t e =>
                unfold remapInstruction
                rw [ih (sizeOf t) (by simp +arith) t rfl hI.1,
                    ih (sizeOf e) (by simp +arith) e rfl hI.2]
                rfl
            | _ => unfold remapInstruction; rfl
          simp [List.mapM_cons, hOne, hRecRest, Bind.bind, Except.bind, pure, Except.pure]

/-- Shifting a single non-cache global index in an instruction list. -/
def shiftInstrGlobals (oldCacheSize newCacheSize : Nat) :
    Instruction → Instruction
  | .globalGet idx k => .globalGet (newCacheSize + (idx - oldCacheSize)) k
  | .globalSet idx k => .globalSet (newCacheSize + (idx - oldCacheSize)) k
  | .block l b => .block l (b.map (shiftInstrGlobals oldCacheSize newCacheSize))
  | .loop l b => .loop l (b.map (shiftInstrGlobals oldCacheSize newCacheSize))
  | .ifElse t e =>
      .ifElse (t.map (shiftInstrGlobals oldCacheSize newCacheSize))
        (e.map (shiftInstrGlobals oldCacheSize newCacheSize))
  | i => i
termination_by i => sizeOf i

theorem remapInstruction_eq_shift_of_noCache
    (oldInits : Array Name) (newInitIdx : Std.HashMap Name Nat)
    (oldCacheSize newCacheSize : Nat) :
    ∀ (xs : List Instruction), NoCacheGlobalsInInstrs oldCacheSize xs →
      xs.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) =
        .ok (xs.map (shiftInstrGlobals oldCacheSize newCacheSize)) := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => intro _; rfl
      | cons i rest =>
          intro hNo
          unfold NoCacheGlobalsInInstrs at hNo
          obtain ⟨hI, hR⟩ := hNo
          have hRecRest := ih (sizeOf rest) (by simp +arith) rest rfl hR
          have hOne : remapInstruction oldInits newInitIdx oldCacheSize newCacheSize i =
              .ok (shiftInstrGlobals oldCacheSize newCacheSize i) := by
            cases i with
            | globalGet idx k =>
                unfold remapInstruction shiftInstrGlobals
                unfold remapGlobalIndex
                have hNotLt : ¬ (idx < oldCacheSize) := by omega
                simp [hNotLt, Bind.bind, Except.bind, pure, Except.pure]
            | globalSet idx k =>
                unfold remapInstruction shiftInstrGlobals
                unfold remapGlobalIndex
                have hNotLt : ¬ (idx < oldCacheSize) := by omega
                simp [hNotLt, Bind.bind, Except.bind, pure, Except.pure]
            | block l b =>
                unfold remapInstruction shiftInstrGlobals
                rw [ih (sizeOf b) (by simp +arith) b rfl hI]
                rfl
            | loop l b =>
                unfold remapInstruction shiftInstrGlobals
                rw [ih (sizeOf b) (by simp +arith) b rfl hI]
                rfl
            | ifElse t e =>
                unfold remapInstruction shiftInstrGlobals
                rw [ih (sizeOf t) (by simp +arith) t rfl hI.1,
                    ih (sizeOf e) (by simp +arith) e rfl hI.2]
                rfl
            | _ => unfold remapInstruction shiftInstrGlobals; rfl
          simp [List.mapM_cons, hOne, hRecRest, Bind.bind, Except.bind, pure, Except.pure]

theorem remap_preserves_collectLabels
    (oldInits : Array Name) (newInitIdx : Std.HashMap Name Nat)
    (oldCacheSize newCacheSize : Nat) :
    ∀ (xs ys : List Instruction),
      xs.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) = .ok ys →
      collectLabels ys = collectLabels xs := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz
      intro ys hMap
      cases xs with
      | nil => simp [List.mapM_nil, pure, Except.pure] at hMap; subst hMap; rfl
      | cons i rest =>
          simp only [List.mapM_cons, Bind.bind, Except.bind] at hMap
          cases h1 : remapInstruction oldInits newInitIdx oldCacheSize newCacheSize i with
          | error e => simp [h1] at hMap
          | ok i' =>
              rw [h1] at hMap; dsimp only at hMap
              cases h2 : rest.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
              | error e => simp [h2] at hMap
              | ok rest' =>
                  rw [h2] at hMap; simp only [pure, Except.pure, Except.ok.injEq] at hMap
                  subst hMap
                  have hLabRest := ih (sizeOf rest) (by simp +arith) rest rfl rest' h2
                  have hLabI : collectLabelsInstruction i' = collectLabelsInstruction i := by
                    cases i with
                    | globalGet idx _ | globalSet idx _ =>
                        unfold remapInstruction at h1
                        cases hG : remapGlobalIndex oldInits newInitIdx oldCacheSize newCacheSize idx with
                        | error e => simp [hG, Functor.map, Except.map] at h1
                        | ok idx' =>
                            simp [hG, Functor.map, Except.map] at h1; subst h1
                            simp [collectLabelsInstruction]
                    | block l b =>
                        unfold remapInstruction at h1
                        cases hB : b.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                        | error e => simp [hB, Functor.map, Except.map] at h1
                        | ok b' =>
                            simp [hB, Functor.map, Except.map] at h1; subst h1
                            simp [collectLabelsInstruction, ih (sizeOf b) (by simp +arith) b rfl b' hB]
                    | loop l b =>
                        unfold remapInstruction at h1
                        cases hB : b.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                        | error e => simp [hB, Functor.map, Except.map] at h1
                        | ok b' =>
                            simp [hB, Functor.map, Except.map] at h1; subst h1
                            simp [collectLabelsInstruction, ih (sizeOf b) (by simp +arith) b rfl b' hB]
                    | ifElse t e =>
                        unfold remapInstruction at h1
                        cases hT : t.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                        | error err => simp [hT, Bind.bind, Except.bind] at h1
                        | ok t' =>
                            rw [hT] at h1; simp only [Bind.bind, Except.bind] at h1
                            cases hE : e.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                            | error err => simp [hE] at h1
                            | ok e' =>
                                simp [hE, pure, Except.pure] at h1; subst h1
                                simp [collectLabelsInstruction,
                                  ih (sizeOf t) (by simp +arith) t rfl t' hT,
                                  ih (sizeOf e) (by simp +arith) e rfl e' hE]
                    | _ =>
                        unfold remapInstruction at h1
                        simp [pure, Except.pure] at h1; subst h1; rfl
                  have hCLCons : ∀ (x : Instruction) (xs : List Instruction),
                      collectLabels (x :: xs) = collectLabelsInstruction x ++ collectLabels xs := by
                    intro x xs
                    simp [collectLabels, List.flatMap_map]
                  rw [hCLCons, hCLCons, hLabI, hLabRest]

def NoRuntimeOpInstr : Instruction → Prop
  | .call (.runtime _) => False
  | .block _ b | .loop _ b => ∀ i ∈ b, NoRuntimeOpInstr i
  | .ifElse t e => (∀ i ∈ t, NoRuntimeOpInstr i) ∧ (∀ i ∈ e, NoRuntimeOpInstr i)
  | _ => True
termination_by i => sizeOf i

theorem remap_preserves_noRuntimeOp
    (oldInits : Array Name) (newInitIdx : Std.HashMap Name Nat)
    (oldCacheSize newCacheSize : Nat) :
    ∀ (xs ys : List Instruction),
      xs.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) = .ok ys →
      (∀ i ∈ xs, NoRuntimeOpInstr i) →
      (∀ i ∈ ys, NoRuntimeOpInstr i) := by
  intro xs
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
  | _ sz ih =>
      subst hSz
      intro ys hMap hNo
      cases xs with
      | nil =>
          simp [List.mapM_nil, pure, Except.pure] at hMap; subst hMap
          intro i hi; cases hi
      | cons i rest =>
          simp only [List.mapM_cons, Bind.bind, Except.bind] at hMap
          cases h1 : remapInstruction oldInits newInitIdx oldCacheSize newCacheSize i with
          | error e => simp [h1] at hMap
          | ok i' =>
              rw [h1] at hMap; dsimp only at hMap
              cases h2 : rest.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
              | error e => simp [h2] at hMap
              | ok rest' =>
                  rw [h2] at hMap; simp only [pure, Except.pure, Except.ok.injEq] at hMap
                  subst hMap
                  have hNoI := hNo i List.mem_cons_self
                  have hNoRest := ih (sizeOf rest) (by simp +arith) rest rfl rest' h2
                    (fun x hx => hNo x (List.mem_cons_of_mem _ hx))
                  have hNoI' : NoRuntimeOpInstr i' := by
                    cases i with
                    | globalGet idx _ | globalSet idx _ =>
                        unfold remapInstruction at h1
                        cases hG : remapGlobalIndex oldInits newInitIdx oldCacheSize newCacheSize idx with
                        | error e => simp [hG, Functor.map, Except.map] at h1
                        | ok idx' =>
                            simp [hG, Functor.map, Except.map] at h1
                            subst h1; simp [NoRuntimeOpInstr]
                    | block l b =>
                        unfold remapInstruction at h1
                        cases hB : b.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                        | error e => simp [hB, Functor.map, Except.map] at h1
                        | ok b' =>
                            simp [hB, Functor.map, Except.map] at h1
                            subst h1
                            unfold NoRuntimeOpInstr at hNoI ⊢
                            exact ih (sizeOf b) (by simp +arith) b rfl b' hB hNoI
                    | loop l b =>
                        unfold remapInstruction at h1
                        cases hB : b.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                        | error e => simp [hB, Functor.map, Except.map] at h1
                        | ok b' =>
                            simp [hB, Functor.map, Except.map] at h1
                            subst h1
                            unfold NoRuntimeOpInstr at hNoI ⊢
                            exact ih (sizeOf b) (by simp +arith) b rfl b' hB hNoI
                    | ifElse t e =>
                        unfold remapInstruction at h1
                        cases hT : t.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                        | error err => simp [hT, Bind.bind, Except.bind] at h1
                        | ok t' =>
                            rw [hT] at h1; simp only [Bind.bind, Except.bind] at h1
                            cases hE : e.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                            | error err => simp [hE] at h1
                            | ok e' =>
                                simp [hE, pure, Except.pure] at h1; subst h1
                                unfold NoRuntimeOpInstr at hNoI ⊢
                                exact ⟨ih (sizeOf t) (by simp +arith) t rfl t' hT hNoI.1,
                                       ih (sizeOf e) (by simp +arith) e rfl e' hE hNoI.2⟩
                    | _ =>
                        unfold remapInstruction at h1
                        simp [pure, Except.pure] at h1; subst h1; exact hNoI
                  intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hR
                  · exact hNoI'
                  · exact hNoRest x hR

theorem checkInstructions_remap
    (oldInits : Array Name) (newInitIdx : Std.HashMap Name Nat)
    (oldCacheSize newCacheSize : Nat)
    {ctx1 ctx2 : CheckContext} {stack : Option OperandStack} {xs ys : List Instruction}
    {flow : Flow}
    (hFnName : ctx1.function.name = ctx2.function.name)
    (hFnRes : ctx1.function.results = ctx2.function.results)
    (hLocs : ctx1.locals = ctx2.locals ∧ ctx1.localIndex? = ctx2.localIndex?)
    (hLabels : ctx1.labels = ctx2.labels)
    (hMem : ctx1.module.memory.isSome = true → ctx2.module.memory.isSome = true)
    (hGlobs : ∀ (idx idx' : Nat) (k : AbiKind),
      remapGlobalIndex oldInits newInitIdx oldCacheSize newCacheSize idx = .ok idx' →
      ctx1.globalKinds[idx]? = some k → ctx2.globalKinds[idx']? = some k)
    (hCalls : ∀ t s, (∀ c, t = .declaration c → c ∈ xs.foldl instructionCalls []) →
      ctx1.callSignature? t = some s → ctx2.callSignature? t = some s)
    (hMap : xs.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) = .ok ys)
    (hOk : checkInstructions ctx1 stack xs = .ok flow) :
    checkInstructions ctx2 stack ys = .ok flow := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs ys stack flow ctx1 ctx2 with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil =>
          simp [List.mapM_nil, pure, Except.pure] at hMap; subst hMap
          exact hOk
      | cons op rest =>
          simp only [List.mapM_cons, Bind.bind, Except.bind] at hMap
          cases h1 : remapInstruction oldInits newInitIdx oldCacheSize newCacheSize op with
          | error e => simp [h1] at hMap
          | ok op' =>
              rw [h1] at hMap; dsimp only at hMap
              cases h2 : rest.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
              | error e => simp [h2] at hMap
              | ok rest' =>
                  rw [h2] at hMap; simp only [pure, Except.pure, Except.ok.injEq] at hMap
                  subst hMap
                  rw [checkInstructions_cons] at hOk ⊢
                  cases hFirst : checkInstruction ctx1 stack op with
                  | error e => simp [hFirst, Bind.bind, Except.bind] at hOk
                  | ok f =>
                      simp only [hFirst, Bind.bind, Except.bind] at hOk
                      cases hTail : checkInstructions ctx1 f.fallthrough rest with
                      | error e => simp [hTail] at hOk
                      | ok g =>
                          simp only [hTail, pure, Except.pure, Except.ok.injEq] at hOk
                          have hOne : checkInstruction ctx2 stack op' = .ok f := by
                            have hLocalEq : ∀ x, ctx1.localKind? x = ctx2.localKind? x := by
                              intro x; unfold CheckContext.localKind?; rw [hLocs.1, hLocs.2]
                            have hLabelEq : ∀ l, ctx1.findLabel? l = ctx2.findLabel? l := by
                              intro l; unfold CheckContext.findLabel?; rw [hLabels]
                            have hLoadMono : ∀ k, checkLoadPhysical ctx1 stack k = .ok f →
                                checkLoadPhysical ctx2 stack k = .ok f := by
                              intro k hL
                              unfold checkLoadPhysical at hL ⊢
                              cases hM1 : ctx1.module.memory.isSome with
                              | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hL
                              | true => rw [hM1, hFnName] at hL; rw [hMem hM1]; exact hL
                            have hStoreMono : ∀ k, checkStorePhysical ctx1 stack k = .ok f →
                                checkStorePhysical ctx2 stack k = .ok f := by
                              intro k hS
                              unfold checkStorePhysical at hS ⊢
                              cases hM1 : ctx1.module.memory.isSome with
                              | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hS
                              | true => rw [hM1, hFnName] at hS; rw [hMem hM1]; exact hS
                            have hUnaryMono : ∀ vt k, checkUnaryPhysical ctx1 stack vt k = .ok f →
                                checkUnaryPhysical ctx2 stack vt k = .ok f := by
                              intro vt k hU; unfold checkUnaryPhysical at hU ⊢; rwa [← hFnName]
                            have hBinMono : ∀ vt k, checkBinaryPhysical ctx1 stack vt k = .ok f →
                                checkBinaryPhysical ctx2 stack vt k = .ok f := by
                              intro vt k hB; unfold checkBinaryPhysical at hB ⊢; rwa [← hFnName]
                            cases op with
                            | globalGet idx k =>
                                unfold remapInstruction at h1
                                cases hG : remapGlobalIndex oldInits newInitIdx oldCacheSize newCacheSize idx with
                                | error e => simp [hG, Functor.map, Except.map] at h1
                                | ok idx' =>
                                    simp [hG, Functor.map, Except.map] at h1
                                    subst h1
                                    simp only [checkInstruction] at hFirst ⊢
                                    cases hGK : ctx1.globalKinds[idx]? with
                                    | none => simp [hGK, throw, throwThe, MonadExceptOf.throw] at hFirst
                                    | some ek =>
                                        rw [hGK, hFnName] at hFirst
                                        rw [hGlobs idx idx' ek hG hGK]
                                        by_cases hEq : (k == ek) = true
                                        · simp [hEq] at hFirst ⊢; exact hFirst
                                        · simp [hEq, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                            | globalSet idx k =>
                                unfold remapInstruction at h1
                                cases hG : remapGlobalIndex oldInits newInitIdx oldCacheSize newCacheSize idx with
                                | error e => simp [hG, Functor.map, Except.map] at h1
                                | ok idx' =>
                                    simp [hG, Functor.map, Except.map] at h1
                                    subst h1
                                    simp only [checkInstruction] at hFirst ⊢
                                    cases hGK : ctx1.globalKinds[idx]? with
                                    | none => simp [hGK, throw, throwThe, MonadExceptOf.throw] at hFirst
                                    | some ek =>
                                        rw [hGK, hFnName] at hFirst
                                        rw [hGlobs idx idx' ek hG hGK]
                                        by_cases hEq : (k == ek) = true
                                        · simp [hEq] at hFirst ⊢; exact hFirst
                                        · simp [hEq, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                            | block label body =>
                                unfold remapInstruction at h1
                                cases hB : body.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                                | error e => simp [hB, Functor.map, Except.map] at h1
                                | ok body' =>
                                    simp [hB, Functor.map, Except.map] at h1
                                    subst h1
                                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst ⊢
                                    cases hCB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } stack body with
                                    | error e => simp [hCB] at hFirst
                                    | ok inner =>
                                        have hCallsB : ∀ t s, (∀ c, t = .declaration c → c ∈ body.foldl instructionCalls []) →
                                            ({ ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } : CheckContext).callSignature? t = some s →
                                            ({ ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels } : CheckContext).callSignature? t = some s := by
                                          intro t s hIn
                                          apply hCalls t s
                                          intro c hc
                                          rw [List.foldl_cons, foldl_instructionCalls_append]
                                          exact List.mem_append_right _ (by unfold instructionCalls; exact hIn c hc)
                                        have hCB2 := ih (sizeOf body) (by simp +arith)
                                          (ctx1 := { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels })
                                          (ctx2 := { ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels })
                                          hFnName hFnRes hLocs (by simp [hLabels]) hMem hGlobs hCallsB hB hCB rfl
                                        rw [hCB, hFnName] at hFirst
                                        rw [hCB2]
                                        exact hFirst
                            | loop label body =>
                                unfold remapInstruction at h1
                                cases hB : body.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                                | error e => simp [hB, Functor.map, Except.map] at h1
                                | ok body' =>
                                    simp [hB, Functor.map, Except.map] at h1
                                    subst h1
                                    simp only [checkInstruction, Bind.bind, Except.bind] at hFirst ⊢
                                    cases hCB : checkInstructions { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } stack body with
                                    | error e => simp [hCB] at hFirst
                                    | ok inner =>
                                        have hCallsB : ∀ t s, (∀ c, t = .declaration c → c ∈ body.foldl instructionCalls []) →
                                            ({ ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels } : CheckContext).callSignature? t = some s →
                                            ({ ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels } : CheckContext).callSignature? t = some s := by
                                          intro t s hIn
                                          apply hCalls t s
                                          intro c hc
                                          rw [List.foldl_cons, foldl_instructionCalls_append]
                                          exact List.mem_append_right _ (by unfold instructionCalls; exact hIn c hc)
                                        have hCB2 := ih (sizeOf body) (by simp +arith)
                                          (ctx1 := { ctx1 with labels := ⟨label, stack⟩ :: ctx1.labels })
                                          (ctx2 := { ctx2 with labels := ⟨label, stack⟩ :: ctx2.labels })
                                          hFnName hFnRes hLocs (by simp [hLabels]) hMem hGlobs hCallsB hB hCB rfl
                                        rw [hCB, hFnName] at hFirst
                                        rw [hCB2]
                                        exact hFirst
                            | ifElse thenBody elseBody =>
                                unfold remapInstruction at h1
                                cases hT : thenBody.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                                | error err => simp [hT, Bind.bind, Except.bind] at h1
                                | ok thenBody' =>
                                    rw [hT] at h1; simp only [Bind.bind, Except.bind] at h1
                                    cases hE : elseBody.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) with
                                    | error err => simp [hE] at h1
                                    | ok elseBody' =>
                                        simp [hE, pure, Except.pure] at h1; subst h1
                                        simp only [checkInstruction, Bind.bind, Except.bind] at hFirst ⊢
                                        cases hPop : stack.mapM (fun s => popKinds ctx1.function.name s [.uint32]) with
                                        | error e => simp [hPop] at hFirst
                                        | ok condStack =>
                                            rw [hPop] at hFirst
                                            rw [hFnName] at hFirst hPop
                                            rw [hPop]; dsimp only at hFirst ⊢
                                            cases hCT : checkInstructions ctx1 condStack thenBody with
                                            | error e => simp [hCT] at hFirst
                                            | ok tf =>
                                                have hCallsT : ∀ t s, (∀ c, t = .declaration c → c ∈ thenBody.foldl instructionCalls []) →
                                                    ctx1.callSignature? t = some s → ctx2.callSignature? t = some s := by
                                                  intro t s hIn
                                                  apply hCalls t s
                                                  intro c hc
                                                  rw [List.foldl_cons, foldl_instructionCalls_append]
                                                  apply List.mem_append_right
                                                  unfold instructionCalls
                                                  rw [foldl_instructionCalls_append]
                                                  exact List.mem_append_right _ (hIn c hc)
                                                have hCT2 := ih (sizeOf thenBody) (by simp +arith)
                                                  hFnName hFnRes hLocs hLabels hMem hGlobs hCallsT hT hCT rfl
                                                rw [hCT] at hFirst; rw [hCT2]; dsimp only at hFirst ⊢
                                                cases hCE : checkInstructions ctx1 condStack elseBody with
                                                | error e => simp [hCE] at hFirst
                                                | ok ef =>
                                                    have hCallsE : ∀ t s, (∀ c, t = .declaration c → c ∈ elseBody.foldl instructionCalls []) →
                                                        ctx1.callSignature? t = some s → ctx2.callSignature? t = some s := by
                                                      intro t s hIn
                                                      apply hCalls t s
                                                      intro c hc
                                                      rw [List.foldl_cons, foldl_instructionCalls_append]
                                                      apply List.mem_append_right
                                                      unfold instructionCalls
                                                      rw [foldl_instructionCalls_append]
                                                      exact List.mem_append_left _ (hIn c hc)
                                                    have hCE2 := ih (sizeOf elseBody) (by simp +arith)
                                                      hFnName hFnRes hLocs hLabels hMem hGlobs hCallsE hE hCE rfl
                                                    rw [hCE] at hFirst; rw [hCE2]
                                                    exact hFirst
                            | localGet x | localGetObject x | localSet x =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                rw [← hLocalEq x, ← hFnName]; exact hFirst
                            | call t =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                cases hC : ctx1.callSignature? t with
                                | none => simp [hC, throw, throwThe, MonadExceptOf.throw] at hFirst
                                | some sig =>
                                    rw [hC, hFnName] at hFirst
                                    have hIn : ∀ c, t = .declaration c → c ∈ (Instruction.call t :: rest).foldl instructionCalls [] := by
                                      intro c hc; subst hc
                                      rw [List.foldl_cons, foldl_instructionCalls_append]
                                      exact List.mem_append_right _ (by unfold instructionCalls; simp)
                                    rw [hCalls t sig hIn hC]
                                    exact hFirst
                            | br label =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                rw [← hLabelEq label, ← hFnName]; exact hFirst
                            | ret =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                rwa [← hFnName, ← hFnRes]
                            | i32Const _ _ | i64Const _ _ | i32Eq =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                rwa [← hFnName]
                            | f32Const _ | f64Const _ | unreachable =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hFirst
                            | i32Load k _ | i32Load8U k _ | i32Load8S k _ | i32Load16U k _ | i32Load16S k _
                            | i64Load k _ | i64Load8S k _ | i64Load8U k _ | i64Load16S k _ | i64Load16U k _
                            | i64Load32S k _ | i64Load32U k _ =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                split at hFirst
                                · next hvt => simp only [hvt, ↓reduceIte]; exact hLoadMono k hFirst
                                · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                            | f32Load _ =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hLoadMono .float32 hFirst
                            | f64Load _ =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hLoadMono .float hFirst
                            | i32Store k _ | i32Store8 k _ | i32Store16 k _
                            | i64Store k _ | i64Store8 k _ | i64Store16 k _ | i64Store32 k _ =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                split at hFirst
                                · next hvt => simp only [hvt, ↓reduceIte]; exact hStoreMono k hFirst
                                · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                            | f32Store _ =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hStoreMono .float32 hFirst
                            | f64Store _ =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hStoreMono .float hFirst
                            | memorySize =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                cases hM1 : ctx1.module.memory.isSome with
                                | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                                | true => rw [hM1] at hFirst; rw [hMem hM1]; exact hFirst
                            | memoryGrow =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                cases hM1 : ctx1.module.memory.isSome with
                                | false => simp [hM1, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                                | true => rw [hM1, hFnName] at hFirst; rw [hMem hM1]; exact hFirst
                            | i32Eqz | i32Clz | i32Ctz | i32Popcnt =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .i32 .uint32 hFirst
                            | i64Eqz =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .i64 .uint32 hFirst
                            | i64Clz | i64Ctz | i64Popcnt =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .i64 .uint64 hFirst
                            | i32Ne | i32LtS | i32LtU | i32GtS | i32GtU | i32LeS | i32LeU | i32GeS | i32GeU
                            | i32Add | i32Sub | i32Mul | i32DivS | i32DivU | i32RemS | i32RemU
                            | i32And | i32Or | i32Xor | i32Shl | i32ShrS | i32ShrU | i32Rotl | i32Rotr =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hBinMono .i32 .uint32 hFirst
                            | i64Eq | i64Ne | i64LtS | i64LtU | i64GtS | i64GtU | i64LeS | i64LeU | i64GeS | i64GeU =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hBinMono .i64 .uint32 hFirst
                            | i64Add | i64Sub | i64Mul | i64DivS | i64DivU | i64RemS | i64RemU
                            | i64And | i64Or | i64Xor | i64Shl | i64ShrS | i64ShrU | i64Rotl | i64Rotr =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hBinMono .i64 .uint64 hFirst
                            | f32Eq | f32Ne | f32Lt | f32Gt | f32Le | f32Ge =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hBinMono .f32 .uint32 hFirst
                            | f32Add | f32Sub | f32Mul | f32Div | f32Min | f32Max | f32Copysign =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hBinMono .f32 .float32 hFirst
                            | f32Abs | f32Neg | f32Ceil | f32Floor | f32Trunc | f32Nearest | f32Sqrt =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .f32 .float32 hFirst
                            | f64Eq | f64Ne | f64Lt | f64Gt | f64Le | f64Ge =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hBinMono .f64 .uint32 hFirst
                            | f64Add | f64Sub | f64Mul | f64Div | f64Min | f64Max | f64Copysign =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hBinMono .f64 .float hFirst
                            | f64Abs | f64Neg | f64Ceil | f64Floor | f64Trunc | f64Nearest | f64Sqrt =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .f64 .float hFirst
                            | i32WrapI64 k | i32Extend8S k | i32Extend16S k
                            | i32TruncF32S k | i32TruncF32U k | i32TruncF64S k | i32TruncF64U k
                            | i32TruncSatF32S k | i32TruncSatF32U k | i32TruncSatF64S k | i32TruncSatF64U k
                            | i32ReinterpretF32 k =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                split at hFirst
                                · next hvt => simp only [hvt, ↓reduceIte]; exact hUnaryMono _ k hFirst
                                · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                            | i64ExtendI32S k | i64ExtendI32U k | i64Extend8S k | i64Extend16S k | i64Extend32S k
                            | i64TruncF32S k | i64TruncF32U k | i64TruncF64S k | i64TruncF64U k
                            | i64TruncSatF32S k | i64TruncSatF32U k | i64TruncSatF64S k | i64TruncSatF64U k
                            | i64ReinterpretF64 k =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                split at hFirst
                                · next hvt => simp only [hvt, ↓reduceIte]; exact hUnaryMono _ k hFirst
                                · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                            | f32ConvertI32S | f32ConvertI32U =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .i32 .float32 hFirst
                            | f32ConvertI64S | f32ConvertI64U =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .i64 .float32 hFirst
                            | f32DemoteF64 =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .f64 .float32 hFirst
                            | f32ReinterpretI32 _ =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                split at hFirst
                                · next hvt => simp only [hvt, ↓reduceIte]; exact hUnaryMono .i32 _ hFirst
                                · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                            | f64ConvertI32S | f64ConvertI32U =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .i32 .float hFirst
                            | f64ConvertI64S | f64ConvertI64U =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .i64 .float hFirst
                            | f64PromoteF32 =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                exact hUnaryMono .f32 .float hFirst
                            | f64ReinterpretI64 _ =>
                                unfold remapInstruction at h1; simp [pure, Except.pure] at h1; subst h1
                                simp only [checkInstruction] at hFirst ⊢
                                split at hFirst
                                · next hvt => simp only [hvt, ↓reduceIte]; exact hUnaryMono .i64 _ hFirst
                                · simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hFirst
                          have hCallsRest : ∀ t s, (∀ c, t = .declaration c → c ∈ rest.foldl instructionCalls []) →
                              ctx1.callSignature? t = some s → ctx2.callSignature? t = some s := by
                            intro t s hIn
                            apply hCalls t s
                            intro c hc
                            rw [List.foldl_cons, foldl_instructionCalls_append]
                            exact List.mem_append_left _ (hIn c hc)
                          have hRest := ih (sizeOf rest) (by simp +arith)
                            hFnName hFnRes hLocs hLabels hMem hGlobs hCallsRest h2 hTail rfl
                          rw [hOne]; dsimp only [Bind.bind, Except.bind]; rw [hRest]
                          exact congrArg Except.ok hOk

theorem foldl_insert_newInit_getElem? (xs : List (Name × Nat))
    (hNodup : (xs.map Prod.fst).Nodup)
    (init : Std.HashMap Name Nat)
    (hDisj : ∀ p ∈ xs, init.contains p.1 = false) :
    ∀ p ∈ xs, (xs.foldl (fun acc (nm, idx) => acc.insert nm idx) init)[p.1]? = some p.2 := by
  induction xs generalizing init with
  | nil => intro p hp; cases hp
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      intro p hp
      rw [List.foldl_cons]
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hTl
      · have hStep : ∀ (ys : List (Name × Nat)) (acc : Std.HashMap Name Nat),
            p.1 ∉ ys.map Prod.fst → acc[p.1]? = some p.2 →
            (ys.foldl (fun a (nm, idx) => a.insert nm idx) acc)[p.1]? = some p.2 := by
          intro ys
          induction ys with
          | nil => intro acc _ hA; exact hA
          | cons y yr ihy =>
              intro acc hNot hA
              rw [List.foldl_cons]
              simp only [List.map_cons, List.mem_cons, not_or] at hNot
              apply ihy _ hNot.2
              rw [Std.HashMap.getElem?_insert, beq_false_of_ne (Ne.symm hNot.1)]; exact hA
        apply hStep tl _ hNodup.1
        simp
      · apply ih hNodup.2 (init.insert hd.1 hd.2) ?_ p hTl
        intro q hq
        have hNe : hd.1 ≠ q.1 := fun hEq => hNodup.1 (hEq ▸ List.mem_map_of_mem hq)
        rw [Std.HashMap.contains_insert, beq_false_of_ne hNe, Bool.false_or]
        exact hDisj q (List.mem_cons_of_mem _ hq)

theorem cacheGlobalKinds_eq_foldl (m : Fir.Wasm.Module) :
    m.cacheGlobalKinds = m.initializers.toList.foldl (fun kinds name =>
      match m.callSignature? (.declaration name) with
      | some signature =>
          match signature.results[0]? with
          | some result => (kinds.push .uint32).push result
          | none => kinds
      | none => kinds) #[] := by
  unfold Module.cacheGlobalKinds
  rw [← Array.foldl_toList]
  apply congrFun (congrFun (congrArg List.foldl _) _) _
  funext kinds name
  cases m.callSignature? (.declaration name) with
  | none => rfl
  | some s => cases s.results[0]? <;> rfl

theorem cacheGlobalKinds_getElem?_of_validateModule
    (m : Fir.Wasm.Module) (hVal : validateModule m = .ok ()) :
    ∀ (i : Nat) (nm : Name), m.initializers[i]? = some nm →
      ∃ sig, m.callSignature? (.declaration nm) = some sig ∧
        sig.params = #[] ∧ sig.results.size = 1 ∧
        m.cacheGlobalKinds[2 * i]? = some .uint32 ∧
        m.cacheGlobalKinds[2 * i + 1]? = sig.results[0]? := by
  have hStep : ∀ (names : List Name) (acc : Array AbiKind),
      (∀ x ∈ names, x ∈ m.initializers.toList) →
      let res := names.foldl (fun kinds name =>
        match m.callSignature? (.declaration name) with
        | some signature =>
            match signature.results[0]? with
            | some result => (kinds.push .uint32).push result
            | none => kinds
        | none => kinds) acc
      (∀ k < acc.size, res[k]? = acc[k]?) ∧
      (∀ (j : Nat) (nm : Name), names[j]? = some nm →
        ∃ sig, m.callSignature? (.declaration nm) = some sig ∧
          sig.params = #[] ∧ sig.results.size = 1 ∧
          res[acc.size + 2 * j]? = some .uint32 ∧
          res[acc.size + 2 * j + 1]? = sig.results[0]?) := by
    intro names
    induction names with
    | nil =>
        intro acc _
        exact ⟨fun _ _ => rfl, fun j nm h => by simp at h⟩
    | cons hd tl ih =>
        intro acc hIn
        have hValid := lazyCacheInitializersValid_of_validateModule hVal
        simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at hValid
        have hHdValid := (Array.all_eq_true'.mp hValid.2) hd (by simpa using hIn hd List.mem_cons_self)
        cases hSig : m.callSignature? (.declaration hd) with
        | none => simp [hSig] at hHdValid
        | some sig =>
            have hSigOk : sig.params = #[] ∧ sig.results.size = 1 := by simpa [hSig] using hHdValid
            have hPos : 0 < sig.results.size := by omega
            have hRes0 : sig.results[0]? = some sig.results[0] := by simp [hPos]
            have hStepEq : (match m.callSignature? (.declaration hd) with
                | some signature =>
                    match signature.results[0]? with
                    | some result => (acc.push .uint32).push result
                    | none => acc
                | none => acc) = (acc.push .uint32).push sig.results[0] := by
              simp [hSig, hRes0]
            obtain ⟨hPref, hTail⟩ := ih ((acc.push .uint32).push sig.results[0])
              (fun x hx => hIn x (List.mem_cons_of_mem _ hx))
            simp only [List.foldl_cons, hStepEq]
            constructor
            · intro k hk
              have hk' : k < ((acc.push .uint32).push sig.results[0]).size := by
                simp only [Array.size_push]; omega
              rw [hPref k hk']
              rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega)]
              rw [Array.getElem?_push, ite_eq_right (by omega)]
            · intro j nm hj
              cases j with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                  subst hj
                  refine ⟨sig, hSig, hSigOk.1, hSigOk.2, ?_, ?_⟩
                  · have hLt : acc.size + 2 * 0 < ((acc.push .uint32).push sig.results[0]).size := by
                      simp only [Array.size_push]; omega
                    rw [hPref _ hLt]
                    rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega)]
                    rw [Array.getElem?_push, ite_eq_left (by omega)]
                  · have hLt : acc.size + 2 * 0 + 1 < ((acc.push .uint32).push sig.results[0]).size := by
                      simp only [Array.size_push]; omega
                    rw [hPref _ hLt]
                    have hEqS : acc.size + 2 * 0 + 1 = (acc.push .uint32).size := by
                      simp only [Array.size_push]
                    rw [Array.getElem?_push, ite_eq_left hEqS]
                    exact hRes0.symm
              | succ j' =>
                  simp only [List.getElem?_cons_succ] at hj
                  obtain ⟨sig', hS', hP', hR', hF', hV'⟩ := hTail j' nm hj
                  have hIdx1 : acc.size + 2 * (j' + 1) = ((acc.push .uint32).push sig.results[0]).size + 2 * j' := by
                    simp only [Array.size_push]; omega
                  have hIdx2 : acc.size + 2 * (j' + 1) + 1 = ((acc.push .uint32).push sig.results[0]).size + 2 * j' + 1 := by
                    simp only [Array.size_push]; omega
                  exact ⟨sig', hS', hP', hR', by rw [hIdx1]; exact hF', by rw [hIdx2]; exact hV'⟩
  intro i nm hInit
  have hInitL : m.initializers.toList[i]? = some nm := by simpa using hInit
  obtain ⟨sig, hS, hP, hR, hF, hV⟩ := (hStep m.initializers.toList #[] (fun _ h => h)).2 i nm hInitL
  have hCacheEq := cacheGlobalKinds_eq_foldl m
  refine ⟨sig, hS, hP, hR, ?_, ?_⟩
  · rw [hCacheEq]; simpa only [Array.size_empty, Nat.zero_add] using hF
  · rw [hCacheEq]; simpa only [Array.size_empty, Nat.zero_add] using hV

theorem checkInstructions_noRuntimeOp_and_calls_valid
    {ctx : CheckContext} {stack : Option OperandStack} {xs : List Instruction} {flow : Flow}
    (hNoRt : ∀ op, ctx.callSignature? (.runtime op) = none)
    (hOk : checkInstructions ctx stack xs = .ok flow) :
    (∀ i ∈ xs, NoRuntimeOpInstr i) ∧
    (∀ c ∈ xs.foldl instructionCalls [], (ctx.callSignature? (.declaration c)).isSome = true) := by
  induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs stack flow ctx with
  | _ sz ih =>
      subst hSz
      cases xs with
      | nil => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      | cons i rest =>
          rw [checkInstructions_cons] at hOk
          cases hFirst : checkInstruction ctx stack i with
          | error e => simp [hFirst, Bind.bind, Except.bind] at hOk
          | ok f =>
              simp only [hFirst, Bind.bind, Except.bind] at hOk
              cases hTail : checkInstructions ctx f.fallthrough rest with
              | error e => simp [hTail] at hOk
              | ok g =>
                  have ⟨hNoRest, hCallRest⟩ := ih (sizeOf rest) (by simp +arith) hNoRt hTail rfl
                  have hOne : NoRuntimeOpInstr i ∧
                      ∀ c ∈ instructionCalls [] i, (ctx.callSignature? (.declaration c)).isSome = true := by
                    cases i with
                    | call t =>
                        cases t with
                        | runtime op =>
                            simp [checkInstruction, hNoRt op, throw, throwThe, MonadExceptOf.throw] at hFirst
                        | declaration nm =>
                            refine ⟨by simp [NoRuntimeOpInstr], ?_⟩
                            intro c hc
                            unfold instructionCalls at hc
                            simp only [List.mem_singleton] at hc
                            subst hc
                            simp only [checkInstruction] at hFirst
                            cases hSig : ctx.callSignature? (.declaration c) with
                            | none => simp [hSig, throw, throwThe, MonadExceptOf.throw] at hFirst
                            | some s => simp
                    | block l body =>
                        simp only [checkInstruction, Bind.bind, Except.bind] at hFirst
                        cases hB : checkInstructions { ctx with labels := ⟨l, stack⟩ :: ctx.labels } stack body with
                        | error e => simp [hB] at hFirst
                        | ok bf =>
                            have hNoRt' : ∀ op, ({ ctx with labels := ⟨l, stack⟩ :: ctx.labels } : CheckContext).callSignature? (.runtime op) = none := hNoRt
                            have ⟨hNB, hCB⟩ := ih (sizeOf body) (by simp +arith) hNoRt' hB rfl
                            refine ⟨by simp [NoRuntimeOpInstr]; exact hNB, ?_⟩
                            intro c hc
                            unfold instructionCalls at hc
                            exact hCB c hc
                    | loop l body =>
                        simp only [checkInstruction, Bind.bind, Except.bind] at hFirst
                        cases hB : checkInstructions { ctx with labels := ⟨l, stack⟩ :: ctx.labels } stack body with
                        | error e => simp [hB] at hFirst
                        | ok bf =>
                            have hNoRt' : ∀ op, ({ ctx with labels := ⟨l, stack⟩ :: ctx.labels } : CheckContext).callSignature? (.runtime op) = none := hNoRt
                            have ⟨hNB, hCB⟩ := ih (sizeOf body) (by simp +arith) hNoRt' hB rfl
                            refine ⟨by simp [NoRuntimeOpInstr]; exact hNB, ?_⟩
                            intro c hc
                            unfold instructionCalls at hc
                            exact hCB c hc
                    | ifElse t e =>
                        simp only [checkInstruction, Bind.bind, Except.bind] at hFirst
                        cases hPop : stack.mapM (fun s => popKinds ctx.function.name s [.uint32]) with
                        | error err => simp [hPop] at hFirst
                        | ok condStack =>
                            rw [hPop] at hFirst; dsimp only at hFirst
                            cases hCT : checkInstructions ctx condStack t with
                            | error err => simp [hCT] at hFirst
                            | ok tf =>
                                rw [hCT] at hFirst; dsimp only at hFirst
                                cases hCE : checkInstructions ctx condStack e with
                                | error err => simp [hCE] at hFirst
                                | ok ef =>
                                    have ⟨hNT, hCTCalls⟩ := ih (sizeOf t) (by simp +arith) hNoRt hCT rfl
                                    have ⟨hNE, hCECalls⟩ := ih (sizeOf e) (by simp +arith) hNoRt hCE rfl
                                    refine ⟨by simp [NoRuntimeOpInstr]; exact ⟨hNT, hNE⟩, ?_⟩
                                    intro c hc
                                    unfold instructionCalls at hc
                                    rw [foldl_instructionCalls_append] at hc
                                    simp only [List.mem_append] at hc
                                    rcases hc with hcE | hcT
                                    · exact hCECalls c hcE
                                    · exact hCTCalls c hcT
                    | _ =>
                        refine ⟨by simp [NoRuntimeOpInstr], ?_⟩
                        intro c hc; unfold instructionCalls at hc; cases hc
                  constructor
                  · intro x hx
                    simp only [List.mem_cons] at hx
                    rcases hx with rfl | hR
                    · exact hOne.1
                    · exact hNoRest x hR
                  · intro c hc
                    rw [List.foldl_cons, foldl_instructionCalls_append] at hc
                    simp only [List.mem_append] at hc
                    rcases hc with hcR | hc1
                    · exact hCallRest c hcR
                    · exact hOne.2 c hc1

theorem collectRuntimeOps_empty_of_noRuntimeOp (fns : Array Function)
    (hNo : ∀ fn ∈ fns.toList, ∀ i ∈ fn.body, NoRuntimeOpInstr i) :
    collectRuntimeOps fns = #[] := by
  have hStep : ∀ (xs : List Instruction) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ i ∈ xs, NoRuntimeOpInstr i) →
      xs.foldl collectRuntimeOpsFrom.collectInstruction st = st := by
    intro xs
    induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
    | _ sz ih =>
        subst hSz
        intro st hX
        cases xs with
        | nil => rfl
        | cons i rest =>
            rw [List.foldl_cons]
            have hI := hX i List.mem_cons_self
            have hOne : collectRuntimeOpsFrom.collectInstruction st i = st := by
              cases i with
              | call t =>
                  cases t with
                  | runtime op => simp [NoRuntimeOpInstr] at hI
                  | declaration _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
              | block _ b =>
                  simp only [NoRuntimeOpInstr] at hI
                  unfold collectRuntimeOpsFrom.collectInstruction
                  exact ih (sizeOf b) (by simp +arith) b rfl st hI
              | loop _ b =>
                  simp only [NoRuntimeOpInstr] at hI
                  unfold collectRuntimeOpsFrom.collectInstruction
                  exact ih (sizeOf b) (by simp +arith) b rfl st hI
              | ifElse t e =>
                  simp only [NoRuntimeOpInstr] at hI
                  unfold collectRuntimeOpsFrom.collectInstruction
                  rw [ih (sizeOf t) (by simp +arith) t rfl st hI.1]
                  exact ih (sizeOf e) (by simp +arith) e rfl st hI.2
              | _ => unfold collectRuntimeOpsFrom.collectInstruction; rfl
            rw [hOne]
            exact ih (sizeOf rest) (by simp +arith) rest rfl st
              (fun x hx => hX x (List.mem_cons_of_mem _ hx))
  have hFns : ∀ (fs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
      (∀ fn ∈ fs, ∀ i ∈ fn.body, NoRuntimeOpInstr i) →
      fs.foldl (fun s fn => fn.body.foldl collectRuntimeOpsFrom.collectInstruction s) st = st := by
    intro fs
    induction fs with
    | nil => intro st _; rfl
    | cons fn rest ih =>
        intro st hF
        rw [List.foldl_cons, hStep fn.body st (hF fn List.mem_cons_self)]
        exact ih st (fun g hg => hF g (List.mem_cons_of_mem _ hg))
  dsimp only [collectRuntimeOps, collectRuntimeOpsFrom]
  rw [← Array.foldl_toList, hFns fns.toList _ hNo]

theorem checkIndex_declCalls_eq_of_closed (m : Fir.Wasm.Module)
    (hNoImp : m.imports = #[])
    (hNodup : (m.functions.toList.map Function.name).Nodup) :
    (∀ op, m.checkIndex.callSignature? (.runtime op) = none) ∧
    (∀ nm, m.checkIndex.callSignature? (.declaration nm) =
      (m.functions.find? (·.name == nm)).map Function.signature) := by
  have hFold : ∀ (fns : List Function) (acc : Std.HashMap Name Signature),
      (fns.map Function.name).Nodup →
      (∀ fn ∈ fns, acc.contains fn.name = false) →
      ∀ nm, (fns.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature) acc).get? nm =
        match acc.get? nm with
        | some s => some s
        | none => (fns.find? (·.name == nm)).map Function.signature := by
    intro fns
    induction fns with
    | nil =>
        intro acc _ _ nm
        simp only [List.foldl_nil, List.find?_nil, Option.map_none]
        cases acc.get? nm <;> rfl
    | cons fn rest ih =>
        intro acc hNd hDisj nm
        simp only [List.map_cons, List.nodup_cons] at hNd
        rw [List.foldl_cons]
        have hNotIn : acc.contains fn.name = false := hDisj fn List.mem_cons_self
        have hIns : insertDeclarationCall acc fn.name fn.signature = acc.insert fn.name fn.signature := by
          unfold insertDeclarationCall; simp [hNotIn]
        rw [hIns]
        have hDisj' : ∀ g ∈ rest, (acc.insert fn.name fn.signature).contains g.name = false := by
          intro g hg
          have hNe : fn.name ≠ g.name := fun hEq => hNd.1 (hEq ▸ List.mem_map_of_mem hg)
          rw [Std.HashMap.contains_insert, beq_false_of_ne hNe, Bool.false_or]
          exact hDisj g (List.mem_cons_of_mem _ hg)
        rw [ih (acc.insert fn.name fn.signature) hNd.2 hDisj' nm]
        by_cases hEq : fn.name = nm
        · subst hEq
          have hAccNone : acc[fn.name]? = none := Std.HashMap.getElem?_eq_none (by
            intro hM; have := Std.HashMap.contains_iff_mem.mpr hM; rw [hNotIn] at this; cases this)
          simp [Std.HashMap.get?_eq_getElem?, hAccNone]
        · have hAccEq : (acc.insert fn.name fn.signature).get? nm = acc.get? nm := by
            rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?,
              Std.HashMap.getElem?_insert, beq_false_of_ne hEq]; rfl
          rw [hAccEq]
          have hFindEq : ((fn :: rest).find? (·.name == nm)) = rest.find? (·.name == nm) := by
            simp [beq_false_of_ne hEq]
          rw [hFindEq]
  constructor
  · intro op
    simp [Module.checkIndex, CheckIndex.callSignature?, hNoImp]
  · intro nm
    unfold Module.checkIndex CheckIndex.callSignature?
    simp only [hNoImp, Array.size_empty, Nat.zero_add]
    rw [← Array.foldl_toList]
    have hMain := hFold m.functions.toList (Std.HashMap.emptyWithCapacity m.functions.size)
      hNodup (fun _ _ => by simp) nm
    simpa [← Array.find?_toList] using hMain

theorem mapM_remapFunction_ok
    (oldInits : Array Name) (newInitIdx : Std.HashMap Name Nat)
    (oldCacheSize newCacheSize : Nat) (fns : Array Function)
    (hEach : ∀ fn ∈ fns.toList, ∃ body',
      fn.body.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) = .ok body') :
    ∃ fns', fns.mapM (remapFunction oldInits newInitIdx oldCacheSize newCacheSize) = .ok fns' ∧
      fns'.size = fns.size ∧
      ∀ (i : Nat) (h1 : i < fns.size) (h2 : i < fns'.size),
        fns'[i].name = fns[i].name ∧
        fns'[i].params = fns[i].params ∧
        fns'[i].results = fns[i].results ∧
        fns'[i].locals = fns[i].locals ∧
        fns[i].body.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) =
          .ok fns'[i].body := by
  have hList : ∀ (xs : List Function),
      (∀ fn ∈ xs, ∃ body',
        fn.body.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) = .ok body') →
      ∃ ys, xs.mapM (remapFunction oldInits newInitIdx oldCacheSize newCacheSize) = .ok ys ∧
        ys.length = xs.length ∧
        ∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length),
          ys[i].name = xs[i].name ∧
          ys[i].params = xs[i].params ∧
          ys[i].results = xs[i].results ∧
          ys[i].locals = xs[i].locals ∧
          xs[i].body.mapM (remapInstruction oldInits newInitIdx oldCacheSize newCacheSize) =
            .ok ys[i].body := by
    intro xs
    induction xs with
    | nil =>
        intro _
        exact ⟨[], rfl, rfl, fun i h1 _ => by simp at h1⟩
    | cons fn rest ih =>
        intro hE
        obtain ⟨b', hB'⟩ := hE fn List.mem_cons_self
        obtain ⟨ys, hYs, hLen, hIdx⟩ := ih (fun g hg => hE g (List.mem_cons_of_mem _ hg))
        refine ⟨{ fn with body := b' } :: ys, ?_, by simp [hLen], ?_⟩
        · simp [List.mapM_cons, remapFunction, hB', hYs, Bind.bind, Except.bind,
            pure, Except.pure]
        · intro i h1 h2
          cases i with
          | zero => exact ⟨rfl, rfl, rfl, rfl, hB'⟩
          | succ i' => exact hIdx i' (by simpa using h1) (by simpa using h2)
  obtain ⟨ys, hYs, hLen, hIdx⟩ := hList fns.toList hEach
  have hArr : fns.mapM (remapFunction oldInits newInitIdx oldCacheSize newCacheSize) = .ok ys.toArray := by
    rw [Array.mapM_eq_mapM_toList, hYs]; rfl
  refine ⟨ys.toArray, hArr, by simp [hLen], ?_⟩
  intro i h1 h2
  exact hIdx i h1 (by simpa using h2)

/-- Structured decomposition of `validateModuleShapeWithIndex m.checkIndex m = .ok ()`,
avoiding repeated `ForIn.forIn` case-splitting across module transforms. -/
theorem localHashSetOfArray_contains_iff {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α) (q : α) :
    (hashSetOfArray values).contains q = true ↔ q ∈ values.toList := by
  have go : ∀ (xs : List α) (s : Std.HashSet α),
      (xs.foldl (fun acc v => acc.insert v) s).contains q = true ↔
        s.contains q = true ∨ q ∈ xs := by
    intro xs
    induction xs with
    | nil => intro s; simp
    | cons x tl ih =>
        intro s
        rw [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ((rfl | hS) | hTl)
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hS
          · exact Or.inr (List.mem_cons_of_mem _ hTl)
        · rintro (hS | hMem)
          · exact Or.inl (Or.inr hS)
          · rcases List.mem_cons.mp hMem with rfl | hTl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hTl
  unfold hashSetOfArray
  rw [← Array.foldl_toList, go]
  simp

theorem firstDuplicateIndexed?_none_of_nodup_poly {α : Type} [BEq α] [Hashable α]
    [LawfulBEq α] [LawfulHashable α] (values : Array α)
    (unique : values.toList.Nodup) : firstDuplicateIndexed? values = none := by
  let initial : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  let duplicates := (values.toList.foldl duplicatePassStep (initial, initial)).2
  have passAbsent : ∀ query,
      (values.toList.foldl duplicatePassStep (initial, initial)).2.contains query = false :=
    duplicatePass_absent_of_nodup values.toList initial initial unique
      (fun _ _ => by simp only [initial, Std.HashSet.contains_emptyWithCapacity])
      (fun _ => by simp only [initial, Std.HashSet.contains_emptyWithCapacity])
  have noMatch : ∀ query ∈ values.toList, duplicates.contains query = false :=
    fun query _ => passAbsent query
  simpa [duplicateScan, initial, duplicates, Array.foldl_toList, Array.find?_eq_none] using noMatch

theorem valueType_beq_iff (a b : ValueType) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

structure ModuleShapeFacts (m : Fir.Wasm.Module) : Prop where
  fnNamesNodup : firstDuplicateIndexed? (m.functions.map (·.name)) = none
  closureDispatchNodup : firstDuplicateIndexed? m.closureDispatch = none
  closureDescriptorsNodup : firstDuplicateIndexed? m.closureDescriptors = none
  rtOpsClosures : ∀ op ∈ m.runtimeOperations.toList,
    (∀ nm, op.closureTarget? = some nm → nm ∈ m.closureDispatch.toList) ∧
    (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors.toList)
  rtOpsCover : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) = true
  rtOpsValid : validateOperations m.runtimeOperations.toList 0 = .ok ()
  importPrefixValid : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 = .ok ()
  importKeysNodup : firstDuplicateIndexed? (m.imports.map (·.key)) = none
  importNamesNodup : firstDuplicateIndexed? (m.imports.map fun i => (i.moduleName, i.itemName)) = none
  declNamesNodup : firstDuplicateIndexed? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) = none
  exportsNodup : firstDuplicateIndexed? m.exports = none
  exportsInFns : ∀ e ∈ m.exports.toList, e ∈ (m.functions.map (·.name)).toList
  noDataWithoutMem : m.memory = none → m.dataSegments.isEmpty = true
  memValid : ∀ mem, m.memory = some mem →
    mem.pagesMin.toNat ≤ 65536 ∧
    (∀ pm, mem.pagesMax = some pm → mem.pagesMin.toNat ≤ pm.toNat ∧ pm.toNat ≤ 65536) ∧
    (∀ en, mem.exportName = some en → m.exports.any (·.toString == en) = false) ∧
    (∀ seg ∈ m.dataSegments.toList, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536)
  initializersNodup : firstDuplicateIndexed? m.initializers = none
  initializersValid : ∀ init ∈ m.initializers.toList,
    ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
      sig.params.isEmpty = true ∧ sig.results.size = 1
  globalsValid : ∀ g ∈ m.globals.toList, g.kind.valueType = g.init.valueType

theorem list_forIn_except_iff {α ε : Type} (ls : List α)
    (step : α → Except ε Unit) :
    ForIn.forIn (m := Except ε) ls PUnit.unit (fun a _ => do
      step a
      pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit ↔
    ∀ a ∈ ls, step a = .ok () := by
  induction ls with
  | nil => simp [pure, Except.pure]
  | cons hd tl ih =>
      rw [List.forIn_cons]
      cases hS : step hd with
      | error e =>
          simp only [Bind.bind, Except.bind, reduceCtorEq, false_iff]
          intro hAll; have := hAll hd List.mem_cons_self; rw [hS] at this; cases this
      | ok u =>
          cases u
          change ForIn.forIn (m := Except ε) tl PUnit.unit (fun a _ => do
              step a; pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit ↔ _
          rw [ih]
          exact ⟨fun h a ha => by rcases List.mem_cons.mp ha with rfl | ht; exact hS; exact h a ht,
                 fun h a ha => h a (List.mem_cons_of_mem _ ha)⟩

theorem array_forIn_except_iff {α ε : Type} (xs : Array α)
    (step : α → Except ε Unit) :
    ForIn.forIn (m := Except ε) xs PUnit.unit (fun a _ => do
      step a
      pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit ↔
    ∀ a ∈ xs.toList, step a = .ok () := by
  rw [Array.forIn_toList.symm]
  exact list_forIn_except_iff xs.toList step

theorem except_seq_ok_iff {ε α : Type} (x : Except ε Unit) (y : Except ε α) (a : α) :
    (do x; y) = .ok a ↔ x = .ok () ∧ y = .ok a := by
  cases x with
  | error e => simp [Bind.bind, Except.bind]
  | ok u => cases u; simp [Bind.bind, Except.bind]

theorem moduleShapeFacts_iff (m : Fir.Wasm.Module) :
    validateModuleShapeWithIndex m.checkIndex m = .ok () ↔ ModuleShapeFacts m := by
  have hRtLoop : ForIn.forIn (m := Except SymbolicError) m.runtimeOperations PUnit.unit
      (fun operation _ => do
        (if let some name := operation.closureTarget? then
          if (hashSetOfArray m.closureDispatch).contains name = true then pure ()
          else throw (SymbolicError.missingClosureTarget name)
        else pure ())
        (if let some descriptor := operation.closureDescriptor? then
          if (hashSetOfArray m.closureDescriptors).contains descriptor = true then pure ()
          else throw (SymbolicError.missingClosureDescriptor descriptor)
        else pure ())
        pure (ForInStep.yield PUnit.unit)) = .ok () ↔
      ∀ op ∈ m.runtimeOperations.toList,
        (∀ nm, op.closureTarget? = some nm → nm ∈ m.closureDispatch.toList) ∧
        (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors.toList) := by
    let step : RuntimeOp → Except SymbolicError Unit := fun operation => do
      (if let some name := operation.closureTarget? then
        if (hashSetOfArray m.closureDispatch).contains name = true then pure ()
        else throw (SymbolicError.missingClosureTarget name)
      else pure ())
      (if let some descriptor := operation.closureDescriptor? then
        if (hashSetOfArray m.closureDescriptors).contains descriptor = true then pure ()
        else throw (SymbolicError.missingClosureDescriptor descriptor)
      else pure ())
    have hBodyEq : (fun (operation : RuntimeOp) (_ : PUnit) =>
        (do
          (if let some name := operation.closureTarget? then
            if (hashSetOfArray m.closureDispatch).contains name = true then pure ()
            else throw (SymbolicError.missingClosureTarget name)
          else pure ())
          (if let some descriptor := operation.closureDescriptor? then
            if (hashSetOfArray m.closureDescriptors).contains descriptor = true then pure ()
            else throw (SymbolicError.missingClosureDescriptor descriptor)
          else pure ())
          pure (ForInStep.yield PUnit.unit) : Except SymbolicError (ForInStep PUnit))) =
      (fun operation _ => do step operation; pure (ForInStep.yield PUnit.unit)) := by
      funext op _
      dsimp only [step]
      cases op.closureTarget? with
      | none =>
          cases op.closureDescriptor? with
          | none => rfl
          | some d =>
              by_cases hc : (hashSetOfArray m.closureDescriptors).contains d = true <;>
                simp [hc, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      | some nm =>
          by_cases hc1 : (hashSetOfArray m.closureDispatch).contains nm = true
          · cases op.closureDescriptor? with
            | none => simp [hc1, Bind.bind, Except.bind, pure, Except.pure]
            | some d =>
                by_cases hc2 : (hashSetOfArray m.closureDescriptors).contains d = true <;>
                  simp [hc1, hc2, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          · simp [hc1, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    rw [hBodyEq, array_forIn_except_iff]
    constructor
    · intro h op hop
      have hOp := h op hop
      dsimp only [step] at hOp
      rw [except_seq_ok_iff] at hOp
      constructor
      · intro nm hnm
        have hT := hOp.1; rw [hnm] at hT
        by_cases hC : (hashSetOfArray m.closureDispatch).contains nm = true
        · exact (localHashSetOfArray_contains_iff m.closureDispatch nm).mp hC
        · simp [hC, throw, throwThe, MonadExceptOf.throw] at hT
      · intro d hd
        have hD := hOp.2; rw [hd] at hD
        by_cases hC : (hashSetOfArray m.closureDescriptors).contains d = true
        · exact (localHashSetOfArray_contains_iff m.closureDescriptors d).mp hC
        · simp [hC, throw, throwThe, MonadExceptOf.throw] at hD
    · intro h op hop
      obtain ⟨hT, hD⟩ := h op hop
      dsimp only [step]
      rw [except_seq_ok_iff]
      constructor
      · cases hnm : op.closureTarget? with
        | none => rfl
        | some nm =>
            have hC := (localHashSetOfArray_contains_iff m.closureDispatch nm).mpr (hT nm hnm)
            simp [hC, pure, Except.pure]
      · cases hd : op.closureDescriptor? with
        | none => rfl
        | some d =>
            have hC := (localHashSetOfArray_contains_iff m.closureDescriptors d).mpr (hD d hd)
            simp [hC, pure, Except.pure]
  let fnNames := m.functions.map (·.name)
  have hExpLoop : ForIn.forIn (m := Except SymbolicError) m.exports PUnit.unit
      (fun name _ =>
        if (hashSetOfArray fnNames).contains name = true then
          pure (ForInStep.yield PUnit.unit)
        else throw (SymbolicError.unknownExport name)) = .ok () ↔
      ∀ e ∈ m.exports.toList, e ∈ fnNames.toList := by
    have hBodyEq : (fun (name : Name) (_ : PUnit) =>
        (if (hashSetOfArray fnNames).contains name = true then
          pure (ForInStep.yield PUnit.unit)
        else throw (SymbolicError.unknownExport name) : Except SymbolicError (ForInStep PUnit))) =
      (fun name _ => do
        (if (hashSetOfArray fnNames).contains name = true then pure ()
        else throw (SymbolicError.unknownExport name))
        pure (ForInStep.yield PUnit.unit)) := by
      funext name _
      by_cases hC : (hashSetOfArray fnNames).contains name = true <;>
        simp [hC, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    rw [hBodyEq, array_forIn_except_iff]
    constructor
    · intro h e he
      have hE := h e he
      by_cases hC : (hashSetOfArray fnNames).contains e = true
      · exact (localHashSetOfArray_contains_iff fnNames e).mp hC
      · simp [hC, throw, throwThe, MonadExceptOf.throw] at hE
    · intro h e he
      have hC := (localHashSetOfArray_contains_iff fnNames e).mpr (h e he)
      simp [hC, pure, Except.pure]
  have hDataLoop : ∀ (mem : MemoryDecl),
      ForIn.forIn (m := Except SymbolicError) m.dataSegments.toList.zipIdx PUnit.unit
        (fun (segment, index) _ =>
          if segment.offset.toNat + segment.bytes.size ≤ mem.pagesMin.toNat * 65536 then
            pure (ForInStep.yield PUnit.unit)
          else throw (SymbolicError.dataSegmentOutOfBounds index)) = .ok () ↔
      ∀ seg ∈ m.dataSegments.toList, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536 := by
    intro mem
    have hBodyEq : (fun (p : DataSegment × Nat) (_ : PUnit) =>
        (if p.1.offset.toNat + p.1.bytes.size ≤ mem.pagesMin.toNat * 65536 then
          pure (ForInStep.yield PUnit.unit)
        else throw (SymbolicError.dataSegmentOutOfBounds p.2) : Except SymbolicError (ForInStep PUnit))) =
      (fun p _ => do
        (if p.1.offset.toNat + p.1.bytes.size ≤ mem.pagesMin.toNat * 65536 then pure ()
        else throw (SymbolicError.dataSegmentOutOfBounds p.2))
        pure (ForInStep.yield PUnit.unit)) := by
      funext p _
      by_cases hLe : p.1.offset.toNat + p.1.bytes.size ≤ mem.pagesMin.toNat * 65536 <;>
        simp [hLe, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    rw [hBodyEq, list_forIn_except_iff]
    constructor
    · intro h seg hSeg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hSeg
      have hInZ : (m.dataSegments.toList[i], i) ∈ m.dataSegments.toList.zipIdx := by
        have hZLt : i < m.dataSegments.toList.zipIdx.length := by simpa using hi
        have hZEl : m.dataSegments.toList.zipIdx[i] = (m.dataSegments.toList[i], i) := by
          rw [List.getElem_zipIdx, Nat.zero_add]
        rw [← hZEl]; exact List.getElem_mem hZLt
      have hE := h _ hInZ
      by_cases hLe : m.dataSegments.toList[i].offset.toNat + m.dataSegments.toList[i].bytes.size ≤ mem.pagesMin.toNat * 65536
      · exact hLe
      · simp only [hLe, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hE; cases hE
    · intro h p hp
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hp
      have hi' : i < m.dataSegments.toList.length := by simpa using hi
      have hP1 : p.1 = m.dataSegments.toList[i] := by rw [← hEq]; simp
      have hLe := h p.1 (hP1 ▸ List.getElem_mem hi')
      simp [hLe, pure, Except.pure]
  have hInitLoop : ForIn.forIn (m := Except SymbolicError) m.initializers PUnit.unit
      (fun initializer _ =>
        match m.checkIndex.callSignature? (.declaration initializer) with
        | some signature =>
            if (signature.params.isEmpty && signature.results.size == 1) = true then
              pure (ForInStep.yield PUnit.unit)
            else throw (SymbolicError.invalidInitializer initializer)
        | _ => throw (SymbolicError.invalidInitializer initializer)) = .ok () ↔
      ∀ init ∈ m.initializers.toList,
        ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧
          sig.params.isEmpty = true ∧ sig.results.size = 1 := by
    have hBodyEq : (fun (initializer : Name) (_ : PUnit) =>
        (match m.checkIndex.callSignature? (.declaration initializer) with
        | some signature =>
            if (signature.params.isEmpty && signature.results.size == 1) = true then
              pure (ForInStep.yield PUnit.unit)
            else throw (SymbolicError.invalidInitializer initializer)
        | _ => throw (SymbolicError.invalidInitializer initializer) : Except SymbolicError (ForInStep PUnit))) =
      (fun initializer _ => do
        (match m.checkIndex.callSignature? (.declaration initializer) with
        | some signature =>
            if (signature.params.isEmpty && signature.results.size == 1) = true then pure ()
            else throw (SymbolicError.invalidInitializer initializer)
        | _ => throw (SymbolicError.invalidInitializer initializer))
        pure (ForInStep.yield PUnit.unit)) := by
      funext init _
      cases m.checkIndex.callSignature? (.declaration init) with
      | none => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      | some sig =>
          by_cases hOk : (sig.params.isEmpty && sig.results.size == 1) = true <;>
            simp [hOk, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    rw [hBodyEq, array_forIn_except_iff]
    constructor
    · intro h init hInit
      have hE := h init hInit
      cases hS : m.checkIndex.callSignature? (.declaration init) with
      | none => simp [hS, throw, throwThe, MonadExceptOf.throw] at hE
      | some sig =>
          rw [hS] at hE
          by_cases hOk : (sig.params.isEmpty && sig.results.size == 1) = true
          · obtain ⟨hP, hR⟩ := Bool.and_eq_true_iff.mp hOk
            exact ⟨sig, rfl, hP, beq_iff_eq.mp hR⟩
          · simp [hOk, throw, throwThe, MonadExceptOf.throw] at hE
    · intro h init hInit
      obtain ⟨sig, hS, hP, hR⟩ := h init hInit
      simp [hS, hP, hR, pure, Except.pure]
  have hGlobLoop : ForIn.forIn (m := Except SymbolicError) m.globals.toList.zipIdx PUnit.unit
      (fun (global, index) _ =>
        if (global.kind.valueType == global.init.valueType) = true then
          pure (ForInStep.yield PUnit.unit)
        else throw (SymbolicError.invalidGlobalInitializer index)) = .ok () ↔
      ∀ g ∈ m.globals.toList, g.kind.valueType = g.init.valueType := by
    have hBodyEq : (fun (p : GlobalDecl × Nat) (_ : PUnit) =>
        (if (p.1.kind.valueType == p.1.init.valueType) = true then
          pure (ForInStep.yield PUnit.unit)
        else throw (SymbolicError.invalidGlobalInitializer p.2) : Except SymbolicError (ForInStep PUnit))) =
      (fun p _ => do
        (if (p.1.kind.valueType == p.1.init.valueType) = true then pure ()
        else throw (SymbolicError.invalidGlobalInitializer p.2))
        pure (ForInStep.yield PUnit.unit)) := by
      funext p _
      by_cases hOk : (p.1.kind.valueType == p.1.init.valueType) = true <;>
        simp [hOk, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    rw [hBodyEq, list_forIn_except_iff]
    constructor
    · intro h g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
      have hInZ : (m.globals.toList[i], i) ∈ m.globals.toList.zipIdx := by
        have hZLt : i < m.globals.toList.zipIdx.length := by simpa using hi
        have hZEl : m.globals.toList.zipIdx[i] = (m.globals.toList[i], i) := by
          rw [List.getElem_zipIdx, Nat.zero_add]
        rw [← hZEl]; exact List.getElem_mem hZLt
      have hE := h _ hInZ
      by_cases hOk : (m.globals.toList[i].kind.valueType == m.globals.toList[i].init.valueType) = true
      · exact (valueType_beq_iff _ _).mp hOk
      · simp only [hOk, throw, throwThe, MonadExceptOf.throw] at hE; cases hE
    · intro h p hp
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hp
      have hi' : i < m.globals.toList.length := by simpa using hi
      have hP1 : p.1 = m.globals.toList[i] := by rw [← hEq]; simp
      have hOk := (valueType_beq_iff _ _).mpr (h p.1 (hP1 ▸ List.getElem_mem hi'))
      simp [hOk, pure, Except.pure]
  simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hExpLoop hDataLoop hInitLoop hGlobLoop
  have hRtLoopNested : ForIn.forIn (m := Except SymbolicError) m.runtimeOperations PUnit.unit
      (fun operation _ =>
        match operation.closureTarget? with
        | some name =>
            if (hashSetOfArray m.closureDispatch).contains name = true then
              match operation.closureDescriptor? with
              | some descriptor =>
                  if (hashSetOfArray m.closureDescriptors).contains descriptor = true then
                    Except.ok (ForInStep.yield PUnit.unit)
                  else Except.error (SymbolicError.missingClosureDescriptor descriptor)
              | _ => Except.ok (ForInStep.yield PUnit.unit)
            else Except.error (SymbolicError.missingClosureTarget name)
        | _ =>
            match operation.closureDescriptor? with
            | some descriptor =>
                if (hashSetOfArray m.closureDescriptors).contains descriptor = true then
                  Except.ok (ForInStep.yield PUnit.unit)
                else Except.error (SymbolicError.missingClosureDescriptor descriptor)
            | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok () ↔
      ∀ op ∈ m.runtimeOperations.toList,
        (∀ nm, op.closureTarget? = some nm → nm ∈ m.closureDispatch.toList) ∧
        (∀ d, op.closureDescriptor? = some d → d ∈ m.closureDescriptors.toList) := by
    let step : RuntimeOp → Except SymbolicError Unit := fun op => do
      (match op.closureTarget? with
       | some name =>
           if (hashSetOfArray m.closureDispatch).contains name = true then pure ()
           else throw (SymbolicError.missingClosureTarget name)
       | none => pure ())
      (match op.closureDescriptor? with
       | some desc =>
           if (hashSetOfArray m.closureDescriptors).contains desc = true then pure ()
           else throw (SymbolicError.missingClosureDescriptor desc)
       | none => pure ())
    have hEqF : (fun (operation : RuntimeOp) (_ : PUnit) =>
        (match operation.closureTarget? with
        | some name =>
            if (hashSetOfArray m.closureDispatch).contains name = true then
              match operation.closureDescriptor? with
              | some descriptor =>
                  if (hashSetOfArray m.closureDescriptors).contains descriptor = true then
                    Except.ok (ForInStep.yield PUnit.unit)
                  else Except.error (SymbolicError.missingClosureDescriptor descriptor)
              | _ => Except.ok (ForInStep.yield PUnit.unit)
            else Except.error (SymbolicError.missingClosureTarget name)
        | _ =>
            match operation.closureDescriptor? with
            | some descriptor =>
                if (hashSetOfArray m.closureDescriptors).contains descriptor = true then
                  Except.ok (ForInStep.yield PUnit.unit)
                else Except.error (SymbolicError.missingClosureDescriptor descriptor)
            | _ => Except.ok (ForInStep.yield PUnit.unit) : Except SymbolicError (ForInStep PUnit))) =
      (fun op _ => do step op; pure (ForInStep.yield PUnit.unit)) := by
      funext op _
      dsimp only [step]
      cases op.closureTarget? with
      | none =>
          cases op.closureDescriptor? with
          | none => rfl
          | some d => by_cases hc : (hashSetOfArray m.closureDescriptors).contains d = true <;>
              simp [hc, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      | some nm =>
          by_cases hc1 : (hashSetOfArray m.closureDispatch).contains nm = true
          · cases op.closureDescriptor? with
            | none => simp [hc1, Bind.bind, Except.bind, pure, Except.pure]
            | some d => by_cases hc2 : (hashSetOfArray m.closureDescriptors).contains d = true <;>
                simp [hc1, hc2, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
          · simp [hc1, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    rw [hEqF, array_forIn_except_iff]
    constructor
    · intro h op hop
      have hOp := h op hop
      dsimp only [step] at hOp
      rw [except_seq_ok_iff] at hOp
      constructor
      · intro nm hnm
        have hT := hOp.1; rw [hnm] at hT
        by_cases hC : (hashSetOfArray m.closureDispatch).contains nm = true
        · exact (localHashSetOfArray_contains_iff m.closureDispatch nm).mp hC
        · simp [hC, throw, throwThe, MonadExceptOf.throw] at hT
      · intro d hd
        have hD := hOp.2; rw [hd] at hD
        by_cases hC : (hashSetOfArray m.closureDescriptors).contains d = true
        · exact (localHashSetOfArray_contains_iff m.closureDescriptors d).mp hC
        · simp [hC, throw, throwThe, MonadExceptOf.throw] at hD
    · intro h op hop
      obtain ⟨hT, hD⟩ := h op hop
      dsimp only [step]
      rw [except_seq_ok_iff]
      constructor
      · cases hnm : op.closureTarget? with
        | none => rfl
        | some nm =>
            have hC := (localHashSetOfArray_contains_iff m.closureDispatch nm).mpr (hT nm hnm)
            simp [hC, pure, Except.pure]
      · cases hd : op.closureDescriptor? with
        | none => rfl
        | some d =>
            have hC := (localHashSetOfArray_contains_iff m.closureDescriptors d).mpr (hD d hd)
            simp [hC, pure, Except.pure]
  constructor
  · intro h
    unfold validateModuleShapeWithIndex at h
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases h1 : firstDuplicateIndexed? (m.functions.map (·.name)) with
    | some _ => simp [h1] at h
    | none =>
      simp only [h1] at h
      cases h2 : firstDuplicateIndexed? m.closureDispatch with
      | some _ => simp [h2] at h
      | none =>
        simp only [h2] at h
        cases h3 : firstDuplicateIndexed? m.closureDescriptors with
        | some _ => simp [h3] at h
        | none =>
          simp only [h3] at h
          split at h
          · cases h
          · rename_i _ h4raw
            have h4 : ForIn.forIn (m := Except SymbolicError) m.runtimeOperations PUnit.unit
                (fun operation _ =>
                  match operation.closureTarget? with
                  | some name =>
                      if (hashSetOfArray m.closureDispatch).contains name = true then
                        match operation.closureDescriptor? with
                        | some descriptor =>
                            if (hashSetOfArray m.closureDescriptors).contains descriptor = true then
                              Except.ok (ForInStep.yield PUnit.unit)
                            else Except.error (SymbolicError.missingClosureDescriptor descriptor)
                        | _ => Except.ok (ForInStep.yield PUnit.unit)
                      else Except.error (SymbolicError.missingClosureTarget name)
                  | _ =>
                      match operation.closureDescriptor? with
                      | some descriptor =>
                          if (hashSetOfArray m.closureDescriptors).contains descriptor = true then
                            Except.ok (ForInStep.yield PUnit.unit)
                          else Except.error (SymbolicError.missingClosureDescriptor descriptor)
                      | _ => Except.ok (ForInStep.yield PUnit.unit)) = .ok () := by
              rw [← h4raw]; congr 1
            by_cases h5 : runtimeOperationsValid m m.checkIndex.callSignature? m.runtimeOperations (collectRuntimeOps m.functions) = true
            · simp only [h5, ↓reduceIte] at h
              cases h6 : validateOperations m.runtimeOperations.toList 0 with
              | error _ => rw [h6] at h; cases h
              | ok _ =>
                rw [h6] at h; dsimp only at h
                cases h7 : validateImportPrefix (m.runtimeOperations.mapIdx runtimeImport).toList m.imports.toList 0 with
                | error _ => rw [h7] at h; cases h
                | ok _ =>
                  rw [h7] at h; dsimp only at h
                  cases h8 : firstDuplicateIndexed? (m.imports.map (·.key)) with
                  | some _ => simp only [h8, Option.isSome_some, ↓reduceIte] at h; cases h
                  | none =>
                    simp only [h8, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
                    cases h9 : firstDuplicateIndexed? (m.imports.map fun i => (i.moduleName, i.itemName)) with
                    | some _ => rw [h9] at h; cases h
                    | none =>
                      rw [h9] at h; dsimp only at h
                      cases h10 : firstDuplicateIndexed? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) with
                      | some _ => rw [h10] at h; cases h
                      | none =>
                        rw [h10] at h; dsimp only at h
                        cases h11 : firstDuplicateIndexed? m.exports with
                        | some _ => rw [h11] at h; cases h
                        | none =>
                          rw [h11] at h; dsimp only at h
                          cases h12 : ForIn.forIn (m := Except SymbolicError) m.exports PUnit.unit
                              (fun name _ =>
                                if (hashSetOfArray fnNames).contains name = true then
                                  Except.ok (ForInStep.yield PUnit.unit)
                                else Except.error (SymbolicError.unknownExport name)) with
                          | error _ =>
                              have h12' := h12; dsimp only [fnNames] at h12'
                              rw [h12'] at h; cases h
                          | ok _ =>
                            have h12d := h12; dsimp only [fnNames] at h12d
                            rw [h12d] at h; dsimp only at h
                            have h12' : ∀ e ∈ m.exports.toList, e ∈ fnNames.toList := hExpLoop.mp h12
                            have hTail : ∀ (hM : match m.memory with
                                | none => m.dataSegments.isEmpty = true
                                | some mem =>
                                    mem.pagesMin.toNat ≤ 65536 ∧
                                    (∀ pm, mem.pagesMax = some pm → mem.pagesMin.toNat ≤ pm.toNat ∧ pm.toNat ≤ 65536) ∧
                                    (∀ en, mem.exportName = some en → m.exports.any (·.toString == en) = false) ∧
                                    (∀ seg ∈ m.dataSegments.toList, seg.offset.toNat + seg.bytes.size ≤ mem.pagesMin.toNat * 65536))
                                (h15 : firstDuplicateIndexed? m.initializers = none)
                                (h16 : ∀ init ∈ m.initializers.toList, ∃ sig, m.checkIndex.callSignature? (.declaration init) = some sig ∧ sig.params.isEmpty = true ∧ sig.results.size = 1)
                                (h17 : ∀ g ∈ m.globals.toList, g.kind.valueType = g.init.valueType),
                                ModuleShapeFacts m := by
                              intro hM h15 h16 h17
                              refine ⟨h1, h2, h3, hRtLoopNested.mp h4, h5, h6, h7, h8, h9, h10, h11, h12', ?_, ?_, h15, h16, h17⟩
                              · intro hNone; rw [hNone] at hM; exact hM
                              · intro mem hSome; rw [hSome] at hM; exact hM
                            cases hMem : m.memory with
                            | none =>
                                simp only [hMem] at h
                                cases hEmp : m.dataSegments.isEmpty with
                                | false => simp [hEmp] at h
                                | true =>
                                    simp only [hEmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                    cases h15 : firstDuplicateIndexed? m.initializers with
                                    | some _ => simp only [h15, Option.isSome_some, ↓reduceIte] at h; cases h
                                    | none =>
                                        simp only [h15, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
                                        split at h
                                        · cases h
                                        · rename_i _ h16raw
                                          split at h
                                          · cases h
                                          · rename_i _ h17raw
                                            exact hTail (by rw [hMem]; exact hEmp) h15
                                              (hInitLoop.mp (by rw [← h16raw]; congr 1))
                                              (hGlobLoop.mp h17raw)
                            | some mem =>
                                simp only [hMem] at h
                                by_cases hMin : mem.pagesMin.toNat ≤ 65536
                                · simp only [hMin, ↓reduceIte] at h
                                  have hMaxOk : ∀ pm, mem.pagesMax = some pm →
                                      mem.pagesMin.toNat ≤ pm.toNat ∧ pm.toNat ≤ 65536 := by
                                    intro pm hPm; rw [hPm] at h
                                    by_cases hOk : (mem.pagesMin.toNat ≤ pm.toNat && pm.toNat ≤ 65536) = true
                                    · simpa [Bool.and_eq_true] using hOk
                                    · simp [hOk] at h
                                  cases hPm : mem.pagesMax with
                                  | none =>
                                      simp only [hPm] at h
                                      have hExpOk : ∀ en, mem.exportName = some en → m.exports.any (·.toString == en) = false := by
                                        intro en hEn; rw [hEn] at h
                                        cases hA : m.exports.any (·.toString == en) with
                                        | false => rfl
                                        | true => simp [hA] at h
                                      cases hEn : mem.exportName with
                                      | none =>
                                          simp only [hEn] at h
                                          split at h
                                          · cases h
                                          · rename_i _ h14raw
                                            cases h15 : firstDuplicateIndexed? m.initializers with
                                            | some _ => simp only [h15, Option.isSome_some, ↓reduceIte] at h; cases h
                                            | none =>
                                                simp only [h15, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
                                                split at h
                                                · cases h
                                                · rename_i _ h16raw
                                                  split at h
                                                  · cases h
                                                  · rename_i _ h17raw
                                                    exact hTail (by rw [hMem]; exact ⟨hMin, hMaxOk, hExpOk, (hDataLoop mem).mp h14raw⟩)
                                                      h15 (hInitLoop.mp (by rw [← h16raw]; congr 1)) (hGlobLoop.mp h17raw)
                                      | some en =>
                                          have hA := hExpOk en hEn
                                          simp only [hEn, hA, Bool.false_eq_true, ↓reduceIte] at h
                                          split at h
                                          · cases h
                                          · rename_i _ h14raw
                                            cases h15 : firstDuplicateIndexed? m.initializers with
                                            | some _ => simp only [h15, Option.isSome_some, ↓reduceIte] at h; cases h
                                            | none =>
                                                simp only [h15, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
                                                split at h
                                                · cases h
                                                · rename_i _ h16raw
                                                  split at h
                                                  · cases h
                                                  · rename_i _ h17raw
                                                    exact hTail (by rw [hMem]; exact ⟨hMin, hMaxOk, hExpOk, (hDataLoop mem).mp h14raw⟩)
                                                      h15 (hInitLoop.mp (by rw [← h16raw]; congr 1)) (hGlobLoop.mp h17raw)
                                  | some pm =>
                                      obtain ⟨hP1, hP2⟩ := hMaxOk pm hPm
                                      simp only [hPm, hP1, hP2, decide_true, Bool.and_self, ↓reduceIte] at h
                                      have hExpOk : ∀ en, mem.exportName = some en → m.exports.any (·.toString == en) = false := by
                                        intro en hEn; rw [hEn] at h
                                        cases hA : m.exports.any (·.toString == en) with
                                        | false => rfl
                                        | true => simp [hA] at h
                                      cases hEn : mem.exportName with
                                      | none =>
                                          simp only [hEn] at h
                                          split at h
                                          · cases h
                                          · rename_i _ h14raw
                                            cases h15 : firstDuplicateIndexed? m.initializers with
                                            | some _ => simp only [h15, Option.isSome_some, ↓reduceIte] at h; cases h
                                            | none =>
                                                simp only [h15, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
                                                split at h
                                                · cases h
                                                · rename_i _ h16raw
                                                  split at h
                                                  · cases h
                                                  · rename_i _ h17raw
                                                    exact hTail (by rw [hMem]; exact ⟨hMin, hMaxOk, hExpOk, (hDataLoop mem).mp h14raw⟩)
                                                      h15 (hInitLoop.mp (by rw [← h16raw]; congr 1)) (hGlobLoop.mp h17raw)
                                      | some en =>
                                          have hA := hExpOk en hEn
                                          simp only [hEn, hA, Bool.false_eq_true, ↓reduceIte] at h
                                          split at h
                                          · cases h
                                          · rename_i _ h14raw
                                            cases h15 : firstDuplicateIndexed? m.initializers with
                                            | some _ => simp only [h15, Option.isSome_some, ↓reduceIte] at h; cases h
                                            | none =>
                                                simp only [h15, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
                                                split at h
                                                · cases h
                                                · rename_i _ h16raw
                                                  split at h
                                                  · cases h
                                                  · rename_i _ h17raw
                                                    exact hTail (by rw [hMem]; exact ⟨hMin, hMaxOk, hExpOk, (hDataLoop mem).mp h14raw⟩)
                                                      h15 (hInitLoop.mp (by rw [← h16raw]; congr 1)) (hGlobLoop.mp h17raw)
                                · simp [hMin] at h
            · simp [h5] at h
  · intro f
    unfold validateModuleShapeWithIndex
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    have h4 := hRtLoopNested.mpr f.rtOpsClosures
    have h12 := hExpLoop.mpr f.exportsInFns
    have h16 := hInitLoop.mpr f.initializersValid
    have h17 := hGlobLoop.mpr f.globalsValid
    have hFnNd : firstDuplicateIndexed? (m.functions.map (·.name)) = none := f.fnNamesNodup
    have hDeclNd : firstDuplicateIndexed? (m.imports.filterMap (·.declaration?) ++ m.functions.map (·.name)) = none := f.declNamesNodup
    rw [hFnNd, f.closureDispatchNodup, f.closureDescriptorsNodup]; dsimp only
    split
    · rename_i err hErr
      have hSame : ForIn.forIn (m := Except SymbolicError) m.runtimeOperations PUnit.unit
          (fun operation _ =>
            match operation.closureTarget? with
            | some name =>
                if (hashSetOfArray m.closureDispatch).contains name = true then
                  match operation.closureDescriptor? with
                  | some descriptor =>
                      if (hashSetOfArray m.closureDescriptors).contains descriptor = true then
                        Except.ok (ForInStep.yield PUnit.unit)
                      else Except.error (SymbolicError.missingClosureDescriptor descriptor)
                  | _ => Except.ok (ForInStep.yield PUnit.unit)
                else Except.error (SymbolicError.missingClosureTarget name)
            | _ =>
                match operation.closureDescriptor? with
                | some descriptor =>
                    if (hashSetOfArray m.closureDescriptors).contains descriptor = true then
                      Except.ok (ForInStep.yield PUnit.unit)
                    else Except.error (SymbolicError.missingClosureDescriptor descriptor)
                | _ => Except.ok (ForInStep.yield PUnit.unit)) = Except.error err := by
        rw [← hErr]; congr 1
      rw [h4] at hSame; cases hSame
    · simp only [f.rtOpsCover, f.rtOpsValid, ↓reduceIte]
      rw [f.importPrefixValid]; dsimp only
      simp only [f.importKeysNodup, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        f.importNamesNodup, hDeclNd, f.exportsNodup]
      dsimp only [fnNames] at h12
      rw [h12]; dsimp only
      cases hM : m.memory with
      | none =>
          simp only [f.noDataWithoutMem hM, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            f.initializersNodup, Option.isSome_none]
          split
          · rename_i err hErr; cases (h16.symm.trans (Eq.trans (by congr 1) hErr))
          · rw [h17]
      | some mem =>
          obtain ⟨hMin, hMax, hExp, hDS⟩ := f.memValid mem hM
          have h14 := (hDataLoop mem).mpr hDS
          simp only [hMin, ↓reduceIte]
          cases hPm : mem.pagesMax with
          | none =>
              cases hEn : mem.exportName with
              | none =>
                  rw [h14]; dsimp only
                  simp only [f.initializersNodup, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i err hErr; cases (h16.symm.trans (Eq.trans (by congr 1) hErr))
                  · rw [h17]
              | some en =>
                  simp only [hExp en hEn, Bool.false_eq_true, ↓reduceIte]
                  rw [h14]; dsimp only
                  simp only [f.initializersNodup, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i err hErr; cases (h16.symm.trans (Eq.trans (by congr 1) hErr))
                  · rw [h17]
          | some pm =>
              obtain ⟨hP1, hP2⟩ := hMax pm hPm
              simp only [hP1, hP2, decide_true, Bool.and_self, ↓reduceIte]
              cases hEn : mem.exportName with
              | none =>
                  rw [h14]; dsimp only
                  simp only [f.initializersNodup, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i err hErr; cases (h16.symm.trans (Eq.trans (by congr 1) hErr))
                  · rw [h17]
              | some en =>
                  simp only [hExp en hEn, Bool.false_eq_true, ↓reduceIte]
                  rw [h14]; dsimp only
                  simp only [f.initializersNodup, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rename_i err hErr; cases (h16.symm.trans (Eq.trans (by congr 1) hErr))
                  · rw [h17]

/-- General dead-code pruning coverage: `ResidentDeadCode.prune m true` succeeds
and produces a validated closed module for ANY validated closed module `m`
satisfying `CacheGlobalsBacked m` (arbitrary `initializers`, arbitrary resident
`globals`, arbitrary `closureDispatch`/`closureDescriptors`, arbitrary
`dataSegments`). -/
theorem prune_ok_of_validated_closed
    (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoImp : m.imports = #[])
    (hCacheBacked : CacheGlobalsBacked m) :
    ∃ (pruned : Fir.Wasm.Module) (kept : Std.HashSet Name),
      (∀ (v : Bool), ResidentDeadCode.prune m v = .ok pruned) ∧
      validateModule pruned = .ok () ∧
      pruned.imports = #[] ∧
      pruned.runtimeOperations = #[] ∧
      pruned.exports = m.exports ∧
      pruned.globals = m.globals ∧
      pruned.memory = m.memory ∧
      pruned.dataSegments = m.dataSegments ∧
      pruned.closureDispatch = m.closureDispatch ∧
      pruned.closureDescriptors = m.closureDescriptors ∧
      pruned.initializers = m.initializers.filter kept.contains ∧
      pruned.functions.size = (m.functions.filter (fun fn => kept.contains fn.name)).size ∧
      (∀ (i : Nat) (h1 : i < (m.functions.filter (fun fn => kept.contains fn.name)).size)
          (h2 : i < pruned.functions.size),
        let orig := (m.functions.filter (fun fn => kept.contains fn.name))[i]
        let remapped := pruned.functions[i]
        remapped.name = orig.name ∧
        remapped.params = orig.params ∧
        remapped.results = orig.results ∧
        remapped.locals = orig.locals ∧
        orig.body.mapM (remapInstruction m.initializers
          ((m.initializers.filter kept.contains).zipIdx.foldl
            (init := Std.HashMap.emptyWithCapacity (m.initializers.filter kept.contains).size)
            fun indices (name, index) => indices.insert name index)
          m.cacheGlobalCount (2 * (m.initializers.filter kept.contains).size)) =
          .ok remapped.body) ∧
      (∀ e ∈ m.exports.toList, e ∈ kept) ∧
      (∀ fn ∈ m.functions.toList, fn.name ∈ kept →
        ∀ c ∈ functionCalls fn [], c ∈ kept) := by
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp hParts.1
  have hFnsVal : ∀ fn ∈ m.functions.toList, validateFunction m fn = .ok () :=
    fun fn hMem => validateFunction_ok_of_validateModule m fn hVal hMem
  have hFnNodup : (m.functions.toList.map Function.name).Nodup := by
    simpa using firstDuplicateIndexed?_none_nodup (m.functions.map (·.name)) hFacts.fnNamesNodup
  have ⟨hIdxNoRt, hIdxDecl⟩ := checkIndex_declCalls_eq_of_closed m hNoImp hFnNodup
  have hFnCallsAndNoRt : ∀ fn ∈ m.functions.toList,
      (∀ i ∈ fn.body, NoRuntimeOpInstr i) ∧
      (∀ c ∈ functionCalls fn [], ∃ g ∈ m.functions.toList, g.name = c) := by
    intro fn hMem
    obtain ⟨flow, hCheck⟩ := checkInstructions_ok_of_validateFunction m fn (hFnsVal fn hMem)
    have hCtxNoRt : ∀ op, (validationContext m.checkIndex m fn).callSignature? (.runtime op) = none := by
      intro op; exact hIdxNoRt op
    obtain ⟨hNoRt, hCalls⟩ := checkInstructions_noRuntimeOp_and_calls_valid hCtxNoRt hCheck
    refine ⟨hNoRt, ?_⟩
    intro c hc
    have hSome := hCalls c hc
    change (m.checkIndex.callSignature? (.declaration c)).isSome = true at hSome
    rw [hIdxDecl c] at hSome
    cases hF : m.functions.find? (·.name == c) with
    | none => simp [hF] at hSome
    | some g =>
        have hMemG : g ∈ m.functions.toList := by
          rw [← Array.find?_toList] at hF
          exact List.mem_of_find?_eq_some hF
        have hEqG : (g.name == c) = true := by
          rw [← Array.find?_toList] at hF
          exact List.find?_some (p := fun (x : Function) => x.name == c) hF
        exact ⟨g, hMemG, beq_iff_eq.mp hEqG⟩
  have hExpInFns : ∀ e ∈ m.exports.toList, ∃ fn ∈ m.functions.toList, fn.name = e := by
    intro e he
    have hM := hFacts.exportsInFns e he
    simpa [Array.toList_map, List.mem_map] using hM
  have hListUniqueNodup : ∀ (xs : List Name), listAllUnique xs = true → xs.Nodup := by
    intro xs
    induction xs with
    | nil => intro _; exact List.nodup_nil
    | cons a tl ih =>
        intro hU
        unfold listAllUnique at hU
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hU
        refine List.nodup_cons.mpr ⟨?_, ih hU.2⟩
        intro hIn
        have hC : tl.contains a = true := List.contains_iff_mem.mpr hIn
        rw [hC] at hU; exact absurd hU.1 (by decide)
  have hListNodupUnique : ∀ (xs : List Name), xs.Nodup → listAllUnique xs = true := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a tl ih =>
        intro hNd
        obtain ⟨hNot, hTl⟩ := List.nodup_cons.mp hNd
        unfold listAllUnique
        simp [hNot, ih hTl]
  have hInitNodup : m.initializers.toList.Nodup :=
    hListUniqueNodup _ (initializerNamesUnique_of_validateModule hVal)
  -- Build `functionsByName` and run `reachableNames`
  let fnsByName := m.functions.foldl
    (init := Std.HashMap.emptyWithCapacity m.functions.size)
    fun functions function => functions.insert function.name function
  have hFnsMap : ∀ nm fn, fnsByName[nm]? = some fn ↔ fn ∈ m.functions.toList ∧ fn.name = nm := by
    intro nm fn
    have hArr : fnsByName = m.functions.toList.foldl (fun acc f => acc.insert f.name f)
        (Std.HashMap.emptyWithCapacity m.functions.size) := by
      simp [fnsByName, Array.foldl_toList]
    rw [hArr, foldl_insert_fns_getElem? m.functions.toList _ hFnNodup (fun _ _ => by simp) nm]
    constructor
    · intro h
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none => simp [hF] at h
      | some g =>
          rw [hF] at h; cases h
          exact ⟨List.mem_of_find?_eq_some hF, beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hF)⟩
    · rintro ⟨hMem, hEq⟩
      cases hF : m.functions.toList.find? (·.name == nm) with
      | none =>
          have hFalse := List.find?_eq_none.mp hF fn hMem
          simp [hEq] at hFalse
      | some g =>
          have hGMem := List.mem_of_find?_eq_some hF
          have hGEq : g.name = nm := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hF)
          have hSame := fn_eq_of_name_eq_of_nodup (by simpa [Array.toList_map] using hFnNodup)
            (Array.mem_toList_iff.mp hGMem) (Array.mem_toList_iff.mp hMem) (hGEq.trans hEq.symm)
          rw [hSame]
  have hFnsContains : ∀ nm, fnsByName.contains nm = true ↔ ∃ fn ∈ m.functions.toList, fn.name = nm := by
    intro nm
    rw [Std.HashMap.contains_eq_isSome_getElem?]
    cases hG : fnsByName[nm]? with
    | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro fn hMem hEq
        have := (hFnsMap nm fn).mpr ⟨hMem, hEq⟩
        rw [hG] at this; cases this
    | some fn =>
        simp only [Option.isSome_some, true_iff]
        exact ⟨fn, (hFnsMap nm fn).mp hG⟩
  have hImpEmpty : m.imports.foldl
      (init := Std.HashSet.emptyWithCapacity m.imports.size)
      (fun declarations import_ =>
        match import_.declaration? with
        | some name => declarations.insert name
        | none => declarations) = Std.HashSet.emptyWithCapacity 0 := by
    simp [hNoImp]
  -- Reachable names succeeds!
  obtain ⟨kept, hReachOk, _, hExpKept, hClosedKept⟩ :=
    reachableNames_ok_of_closed fnsByName fnsByName m.exports.toList
      (Std.HashSet.emptyWithCapacity (m.functions.size + 0))
      (fun nm fn h => ⟨h, by simp⟩)
      (fun nm fn h => Or.inr h)
      (fun nm hNm => (hFnsContains nm).mpr (hExpInFns nm hNm))
      (fun nm fn hFn c hc => by
        have ⟨hMemFn, _⟩ := (hFnsMap nm fn).mp hFn
        exact (hFnsContains c).mpr ((hFnCallsAndNoRt fn hMemFn).2 c hc))
  -- Setup `keptFns`, `keptInits`, `newInitIdx`, `oldCacheSize`, `newCacheSize`
  let keptFns := m.functions.filter fun fn => kept.contains fn.name
  let keptInits := m.initializers.filter kept.contains
  let newInitIdx := keptInits.zipIdx.foldl
    (init := Std.HashMap.emptyWithCapacity keptInits.size)
    fun indices (name, index) => indices.insert name index
  let oldCacheSize := m.cacheGlobalCount
  let newCacheSize := ({ m with functions := keptFns, initializers := keptInits } : Fir.Wasm.Module).cacheGlobalCount
  have hNewCacheEq : newCacheSize = 2 * keptInits.size := rfl
  have hKeptInitsNodup : keptInits.toList.Nodup := by
    have : keptInits.toList = m.initializers.toList.filter kept.contains := by
      simp [keptInits]
    rw [this]; exact hInitNodup.filter _
  have hNewInitIdxGet : ∀ (j : Nat) (nm : Name), keptInits[j]? = some nm →
      newInitIdx.get? nm = some j := by
    intro j nm hj
    have hZ : (nm, j) ∈ keptInits.zipIdx.toList := by
      have hLt : j < keptInits.size := by
        by_cases hC : j < keptInits.size
        · exact hC
        · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hC)] at hj
      have hEq : keptInits[j] = nm := by simpa [Array.getElem?_eq_getElem hLt] using hj
      rw [← hEq]
      have hZLt : j < keptInits.zipIdx.size := by simp [hLt]
      have hZEl : keptInits.zipIdx[j] = (keptInits[j], j) := by simp
      rw [← hZEl]
      exact Array.getElem_mem_toList hZLt
    have hZMap : keptInits.zipIdx.toList.map Prod.fst = keptInits.toList := by
      apply List.ext_getElem (by simp)
      intro i h1 h2; simp
    have hZNodup : (keptInits.zipIdx.toList.map Prod.fst).Nodup := by
      rw [hZMap]; exact hKeptInitsNodup
    rw [Std.HashMap.get?_eq_getElem?]
    have hFold := foldl_insert_newInit_getElem? keptInits.zipIdx.toList hZNodup
      (Std.HashMap.emptyWithCapacity keptInits.size) (fun _ _ => by simp) (nm, j) hZ
    dsimp only [newInitIdx]
    rw [← Array.foldl_toList]
    exact hFold
  have hNewInitIdxMem : ∀ nm ∈ m.initializers.toList, nm ∈ kept →
      ∃ j, keptInits[j]? = some nm ∧ newInitIdx.get? nm = some j := by
    intro nm hIn hK
    have hMemKept : nm ∈ keptInits.toList := by
      simp only [keptInits, Array.toList_filter, List.mem_filter]
      exact ⟨hIn, Std.HashSet.mem_iff_contains.mp hK⟩
    obtain ⟨j, hLt, hEq⟩ := List.mem_iff_getElem.mp hMemKept
    have hG : keptInits[j]? = some nm := by
      have hLt' : j < keptInits.size := by simpa using hLt
      rw [Array.getElem?_eq_getElem hLt']; exact congrArg some hEq
    exact ⟨j, hG, hNewInitIdxGet j nm hG⟩
  -- Remapping succeeds on every `fn ∈ keptFns`
  have hRemapEach : ∀ fn ∈ keptFns.toList, ∃ body',
      fn.body.mapM (remapInstruction m.initializers newInitIdx oldCacheSize newCacheSize) = .ok body' := by
    intro fn hMem
    simp only [keptFns, Array.toList_filter, List.mem_filter] at hMem
    obtain ⟨hFnMem, hFnKeptC⟩ := hMem
    have hFnKept : fn.name ∈ kept := Std.HashSet.mem_iff_contains.mpr hFnKeptC
    have hFnAll : fnsByName[fn.name]? = some fn := (hFnsMap fn.name fn).mpr ⟨hFnMem, rfl⟩
    have hBack := hCacheBacked fn (Array.mem_toList_iff.mp hFnMem)
    have hGo : ∀ (xs : List Instruction),
        CacheGlobalIndicesBackedInInstrs m fn.name (functionCalls fn []) xs →
        ∃ ys, xs.mapM (remapInstruction m.initializers newInitIdx oldCacheSize newCacheSize) = .ok ys := by
      intro xs
      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz
          intro hB
          cases xs with
          | nil => exact ⟨[], rfl⟩
          | cons i rest =>
              unfold CacheGlobalIndicesBackedInInstrs at hB
              obtain ⟨hBI, hBR⟩ := hB
              obtain ⟨rest', hRest'⟩ := ih (sizeOf rest) (by simp +arith) rest rfl hBR
              have hOne : ∃ i', remapInstruction m.initializers newInitIdx oldCacheSize newCacheSize i = .ok i' := by
                cases i with
                | globalGet idx k =>
                    unfold remapInstruction
                    by_cases hLt : idx < oldCacheSize
                    · obtain ⟨initName, hInit, hRel⟩ := hBI hLt
                      have hInitMem : initName ∈ m.initializers.toList := by
                        have hOrdLt : idx / 2 < m.initializers.size := by
                          simp only [oldCacheSize, Module.cacheGlobalCount] at hLt; omega
                        have hEq : m.initializers[idx / 2] = initName := by
                          simpa [Array.getElem?_eq_getElem hOrdLt] using hInit
                        rw [← hEq]; exact Array.getElem_mem_toList hOrdLt
                      have hInitKept : initName ∈ kept := by
                        rcases hRel with rfl | hCall
                        · exact hFnKept
                        · exact hClosedKept fn.name fn hFnAll hFnKept (by simp) initName hCall
                      obtain ⟨newOrd, _, hNewIdx⟩ := hNewInitIdxMem initName hInitMem hInitKept
                      refine ⟨.globalGet (2 * newOrd + idx % 2) k, ?_⟩
                      have hRG : remapGlobalIndex m.initializers newInitIdx oldCacheSize newCacheSize idx =
                          .ok (2 * newOrd + idx % 2) := by
                        unfold remapGlobalIndex
                        simp only [hLt, ↓reduceIte]; rw [hInit]; dsimp only; rw [hNewIdx]; rfl
                      rw [hRG]; rfl
                    · refine ⟨.globalGet (newCacheSize + (idx - oldCacheSize)) k, ?_⟩
                      have hRG : remapGlobalIndex m.initializers newInitIdx oldCacheSize newCacheSize idx =
                          .ok (newCacheSize + (idx - oldCacheSize)) := by
                        unfold remapGlobalIndex
                        simp [hLt, pure, Except.pure]
                      rw [hRG]; rfl
                | globalSet idx k =>
                    unfold remapInstruction
                    by_cases hLt : idx < oldCacheSize
                    · obtain ⟨initName, hInit, hRel⟩ := hBI hLt
                      have hInitMem : initName ∈ m.initializers.toList := by
                        have hOrdLt : idx / 2 < m.initializers.size := by
                          simp only [oldCacheSize, Module.cacheGlobalCount] at hLt; omega
                        have hEq : m.initializers[idx / 2] = initName := by
                          simpa [Array.getElem?_eq_getElem hOrdLt] using hInit
                        rw [← hEq]; exact Array.getElem_mem_toList hOrdLt
                      have hInitKept : initName ∈ kept := by
                        rcases hRel with rfl | hCall
                        · exact hFnKept
                        · exact hClosedKept fn.name fn hFnAll hFnKept (by simp) initName hCall
                      obtain ⟨newOrd, _, hNewIdx⟩ := hNewInitIdxMem initName hInitMem hInitKept
                      refine ⟨.globalSet (2 * newOrd + idx % 2) k, ?_⟩
                      have hRG : remapGlobalIndex m.initializers newInitIdx oldCacheSize newCacheSize idx =
                          .ok (2 * newOrd + idx % 2) := by
                        unfold remapGlobalIndex
                        simp only [hLt, ↓reduceIte]; rw [hInit]; dsimp only; rw [hNewIdx]; rfl
                      rw [hRG]; rfl
                    · refine ⟨.globalSet (newCacheSize + (idx - oldCacheSize)) k, ?_⟩
                      have hRG : remapGlobalIndex m.initializers newInitIdx oldCacheSize newCacheSize idx =
                          .ok (newCacheSize + (idx - oldCacheSize)) := by
                        unfold remapGlobalIndex
                        simp [hLt, pure, Except.pure]
                      rw [hRG]; rfl
                | block l b =>
                    obtain ⟨b', hB'⟩ := ih (sizeOf b) (by simp +arith) b rfl hBI
                    exact ⟨.block l b', by unfold remapInstruction; rw [hB']; rfl⟩
                | loop l b =>
                    obtain ⟨b', hB'⟩ := ih (sizeOf b) (by simp +arith) b rfl hBI
                    exact ⟨.loop l b', by unfold remapInstruction; rw [hB']; rfl⟩
                | ifElse t e =>
                    obtain ⟨t', hT'⟩ := ih (sizeOf t) (by simp +arith) t rfl hBI.1
                    obtain ⟨e', hE'⟩ := ih (sizeOf e) (by simp +arith) e rfl hBI.2
                    exact ⟨.ifElse t' e', by
                      unfold remapInstruction; rw [hT']; simp only [Bind.bind, Except.bind]; rw [hE']; rfl⟩
                | _ => exact ⟨_, by unfold remapInstruction; rfl⟩
              obtain ⟨i', hI'⟩ := hOne
              exact ⟨i' :: rest', by
                simp [List.mapM_cons, hI', hRest', Bind.bind, Except.bind, pure, Except.pure]⟩
    exact hGo fn.body hBack
  obtain ⟨remappedFns, hRemapFnsOk, hRemapSize, hRemapIdx⟩ :=
    mapM_remapFunction_ok m.initializers newInitIdx oldCacheSize newCacheSize keptFns hRemapEach
  -- No runtime ops in `remappedFns`
  have hRemapNoRt : ∀ fn ∈ remappedFns.toList, ∀ i ∈ fn.body, NoRuntimeOpInstr i := by
    intro fn hMem
    obtain ⟨idx, hLt, rfl⟩ := List.mem_iff_getElem.mp hMem
    have hLt2 : idx < remappedFns.size := by simpa using hLt
    have hLt1 : idx < keptFns.size := by omega
    have hOrigMem : keptFns[idx] ∈ m.functions.toList := by
      have hM : keptFns[idx] ∈ keptFns.toList := Array.getElem_mem_toList hLt1
      simp only [keptFns, Array.toList_filter, List.mem_filter] at hM
      exact hM.1
    have hMapB := (hRemapIdx idx hLt1 hLt2).2.2.2.2
    exact remap_preserves_noRuntimeOp m.initializers newInitIdx oldCacheSize newCacheSize
      keptFns[idx].body remappedFns[idx].body hMapB (hFnCallsAndNoRt keptFns[idx] hOrigMem).1
  have hColRtEmpty : collectRuntimeOps remappedFns = #[] :=
    collectRuntimeOps_empty_of_noRuntimeOp remappedFns hRemapNoRt
  -- Construct the pruned module
  let pruned : Fir.Wasm.Module := {
    m with
    functions := remappedFns
    initializers := keptInits
    runtimeOperations := #[]
    imports := #[] }
  -- Now prove `validateModule pruned = .ok ()`!
  have hRemapNames : remappedFns.map Function.name = keptFns.map Function.name := by
    apply Array.ext (by simp [hRemapSize])
    intro i h1 h2
    simp only [Array.getElem_map]
    exact (hRemapIdx i (by simpa using h2) (by simpa using h1)).1
  have hKeptNamesNodup : (remappedFns.toList.map Function.name).Nodup := by
    have hEq : remappedFns.toList.map Function.name =
        (m.functions.toList.filter (fun fn => kept.contains fn.name)).map Function.name := by
      have := congrArg Array.toList hRemapNames
      simpa [keptFns, Array.toList_filter] using this
    rw [hEq]
    have hSub := List.Sublist.map Function.name (List.filter_sublist (p := fun fn => kept.contains fn.name) (l := m.functions.toList))
    exact hFnNodup.sublist hSub
  have hPrunedFind : ∀ nm, nm ∈ kept →
      (pruned.functions.find? (·.name == nm)).map Function.signature =
        (m.functions.find? (·.name == nm)).map Function.signature := by
    intro nm hK
    have hFindMap : ∀ (f : Function), f ∈ keptFns.toList →
        ∃ f' ∈ remappedFns.toList, f'.name = f.name ∧ f'.signature = f.signature := by
      intro f hf
      obtain ⟨idx, hLt, hEq⟩ := List.mem_iff_getElem.mp hf
      have hLt1 : idx < keptFns.size := by simpa using hLt
      have hLt2 : idx < remappedFns.size := by omega
      have hInfo := hRemapIdx idx hLt1 hLt2
      refine ⟨remappedFns[idx], Array.getElem_mem_toList hLt2, ?_, ?_⟩
      · rw [hInfo.1]; exact congrArg Function.name hEq
      · simp only [Function.signature, hInfo.2.1, hInfo.2.2.1]
        exact congrArg Function.signature hEq
    cases hM : m.functions.find? (·.name == nm) with
    | none =>
        have hPNone : pruned.functions.find? (·.name == nm) = none := by
          cases hP : pruned.functions.find? (·.name == nm) with
          | none => rfl
          | some g =>
              rw [← Array.find?_toList] at hP
              have hMemG := List.mem_of_find?_eq_some hP
              have hEqG : g.name = nm := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hP)
              obtain ⟨idx, hLt, hG⟩ := List.mem_iff_getElem.mp hMemG
              have hLt2 : idx < remappedFns.size := by simpa using hLt
              have hLt1 : idx < keptFns.size := by omega
              have hOrigM : keptFns[idx] ∈ m.functions.toList := by
                have h := Array.getElem_mem_toList hLt1
                simp only [keptFns, Array.toList_filter, List.mem_filter] at h; exact h.1
              have hOrigNm : keptFns[idx].name = nm := by
                have := (hRemapIdx idx hLt1 hLt2).1
                have hG' : remappedFns[idx] = g := by simpa using hG
                rw [← this, hG', hEqG]
              rw [← Array.find?_toList] at hM
              have hFalse := List.find?_eq_none.mp hM keptFns[idx] hOrigM
              simp [hOrigNm] at hFalse
        simp [hPNone]
    | some fn =>
        rw [← Array.find?_toList] at hM
        have hMemFn := List.mem_of_find?_eq_some hM
        have hEqFn : fn.name = nm := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hM)
        have hInKept : fn ∈ keptFns.toList := by
          simp only [keptFns, Array.toList_filter, List.mem_filter]
          exact ⟨hMemFn, by rw [hEqFn]; exact Std.HashSet.mem_iff_contains.mp hK⟩
        obtain ⟨fn', hMemFn', hNm', hSig'⟩ := hFindMap fn hInKept
        have hEqNm' : fn'.name = nm := hNm'.trans hEqFn
        cases hP : pruned.functions.find? (·.name == nm) with
        | none =>
            rw [← Array.find?_toList] at hP
            have hFalse := List.find?_eq_none.mp hP fn' hMemFn'
            simp [hEqNm'] at hFalse
        | some g =>
            rw [← Array.find?_toList] at hP
            have hMemG := List.mem_of_find?_eq_some hP
            have hEqG : g.name = nm := beq_iff_eq.mp (List.find?_some (p := fun (x : Function) => x.name == nm) hP)
            have hGEq : g = fn' := fn_eq_of_name_eq_of_nodup
              (by simpa [Array.toList_map] using hKeptNamesNodup)
              (Array.mem_toList_iff.mp hMemG) (Array.mem_toList_iff.mp hMemFn') (hEqG.trans hEqNm'.symm)
            subst hGEq; simp [hSig']
  have ⟨hPIdxNoRt, hPIdxDecl⟩ := checkIndex_declCalls_eq_of_closed pruned rfl hKeptNamesNodup
  -- Lazy-cache initializers valid on `pruned`
  have hPrunedInitValid : pruned.lazyCacheInitializersValid = true := by
    unfold Module.lazyCacheInitializersValid
    rw [Bool.and_eq_true]
    refine ⟨hListNodupUnique _ hKeptInitsNodup, ?_⟩
    rw [Array.all_eq_true']
    intro initNm hInKept
    have hInPair : initNm ∈ m.initializers.toList ∧ kept.contains initNm = true := by
      have hL : initNm ∈ keptInits.toList := Array.mem_toList_iff.mpr hInKept
      simpa [keptInits, Array.toList_filter] using hL
    have hInitK : initNm ∈ kept := Std.HashSet.mem_iff_contains.mpr hInPair.2
    have hMValid := lazyCacheInitializersValid_of_validateModule hVal
    simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at hMValid
    have hMInit := (Array.all_eq_true'.mp hMValid.2) initNm (Array.mem_toList_iff.mp hInPair.1)
    have hSigEq : pruned.callSignature? (.declaration initNm) = m.callSignature? (.declaration initNm) := by
      simp only [Module.callSignature?, hNoImp, Array.find?_empty]
      exact hPrunedFind initNm hInitK
    rw [hSigEq]; exact hMInit
  -- Module shape valid on `pruned` via `moduleShapeFacts_iff`!
  have hPrunedShape : validateModuleShapeWithIndex pruned.checkIndex pruned = .ok () := by
    apply (moduleShapeFacts_iff pruned).mpr
    have hNoDupFn : firstDuplicateIndexed? (pruned.functions.map (·.name)) = none := by
      have hNd : (pruned.functions.map (·.name)).toList.Nodup := by simpa using hKeptNamesNodup
      exact firstDuplicateIndexed?_none_of_nodup_poly _ hNd
    refine ⟨hNoDupFn, hFacts.closureDispatchNodup, hFacts.closureDescriptorsNodup,
      (fun _ h => by cases h),
      (by simp [pruned, hColRtEmpty, runtimeOperationsValid, runtimeOperationsCover]), rfl, rfl,
      (by simp [pruned, firstDuplicateIndexed?]),
      (by simp [pruned, firstDuplicateIndexed?]),
      (by simpa [pruned] using hNoDupFn),
      hFacts.exportsNodup, ?_, hFacts.noDataWithoutMem, hFacts.memValid,
      firstDuplicateIndexed?_none_of_nodup_poly _ hKeptInitsNodup, ?_, hFacts.globalsValid⟩
    · intro e he
      obtain ⟨fn, hMemFn, hEqFn⟩ := hExpInFns e he
      have hEK : e ∈ kept := hExpKept e he
      have hInKept : fn ∈ keptFns.toList := by
        simp only [keptFns, Array.toList_filter, List.mem_filter]
        exact ⟨hMemFn, by rw [hEqFn]; exact Std.HashSet.mem_iff_contains.mp hEK⟩
      have hMemNm : e ∈ (keptFns.map Function.name).toList := by
        simp only [Array.toList_map, List.mem_map]
        exact ⟨fn, hInKept, hEqFn⟩
      simpa [pruned, hRemapNames] using hMemNm
    · intro initNm hInit
      have hV := hPrunedInitValid
      simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at hV
      have hA := (Array.all_eq_true'.mp hV.2) initNm (Array.mem_toList_iff.mp hInit)
      have hSigEq : pruned.checkIndex.callSignature? (.declaration initNm) =
          pruned.callSignature? (.declaration initNm) := by
        rw [hPIdxDecl initNm]; simp [Module.callSignature?, pruned]
      rw [hSigEq]
      cases hS : pruned.callSignature? (.declaration initNm) with
      | none => simp [hS] at hA
      | some sig =>
          simp only [hS, Bool.and_eq_true, beq_iff_eq] at hA
          exact ⟨sig, rfl, hA.1, hA.2⟩
  -- Global-kind preservation across `remapGlobalIndex`
  have hPrunedCacheKindsSize : pruned.cacheGlobalKinds.size = newCacheSize := by
    -- Compute directly from `hPrunedInitValid` (same proof as `cacheGlobalKinds_size_of_validateModule`)
    have hStep : ∀ (names : List Name) (acc : Array AbiKind),
        (∀ x ∈ names, x ∈ pruned.initializers.toList) →
        (names.foldl (fun kinds name =>
          match pruned.callSignature? (.declaration name) with
          | some signature =>
              match signature.results[0]? with
              | some result => (kinds.push .uint32).push result
              | none => kinds
          | none => kinds) acc).size = acc.size + 2 * names.length := by
      intro names
      induction names with
      | nil => intro acc _; simp
      | cons a tl ih =>
          intro acc hIn
          have hV := hPrunedInitValid
          simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at hV
          have hA := (Array.all_eq_true'.mp hV.2) a (Array.mem_toList_iff.mp (hIn a List.mem_cons_self))
          cases hS : pruned.callSignature? (.declaration a) with
          | none => simp [hS] at hA
          | some sig =>
              have hSOk : sig.params = #[] ∧ sig.results.size = 1 := by simpa [hS] using hA
              have hPos : 0 < sig.results.size := by omega
              rw [List.foldl_cons]
              simp only [hS, Array.getElem?_eq_getElem hPos]
              rw [ih _ (fun x hx => hIn x (List.mem_cons_of_mem _ hx))]
              simp only [Array.size_push, List.length_cons]; omega
    have hCacheEq := cacheGlobalKinds_eq_foldl pruned
    rw [hCacheEq, hStep _ _ (fun _ h => h)]
    simp [pruned, hNewCacheEq]
  have hPrunedCacheKindsGet : ∀ (j : Nat) (nm : Name), keptInits[j]? = some nm →
      ∃ sig, pruned.callSignature? (.declaration nm) = some sig ∧
        sig.params = #[] ∧ sig.results.size = 1 ∧
        pruned.cacheGlobalKinds[2 * j]? = some .uint32 ∧
        pruned.cacheGlobalKinds[2 * j + 1]? = sig.results[0]? := by
    have hStep : ∀ (names : List Name) (acc : Array AbiKind),
        (∀ x ∈ names, x ∈ pruned.initializers.toList) →
        let res := names.foldl (fun kinds name =>
          match pruned.callSignature? (.declaration name) with
          | some signature =>
              match signature.results[0]? with
              | some result => (kinds.push .uint32).push result
              | none => kinds
          | none => kinds) acc
        (∀ k < acc.size, res[k]? = acc[k]?) ∧
        (∀ (j : Nat) (nm : Name), names[j]? = some nm →
          ∃ sig, pruned.callSignature? (.declaration nm) = some sig ∧
            sig.params = #[] ∧ sig.results.size = 1 ∧
            res[acc.size + 2 * j]? = some .uint32 ∧
            res[acc.size + 2 * j + 1]? = sig.results[0]?) := by
      intro names
      induction names with
      | nil => intro acc _; exact ⟨fun _ _ => rfl, fun _ _ h => by simp at h⟩
      | cons hd tl ih =>
          intro acc hIn
          have hV := hPrunedInitValid
          simp only [Module.lazyCacheInitializersValid, Bool.and_eq_true] at hV
          have hHd := (Array.all_eq_true'.mp hV.2) hd (Array.mem_toList_iff.mp (hIn hd List.mem_cons_self))
          cases hSig : pruned.callSignature? (.declaration hd) with
          | none => simp [hSig] at hHd
          | some sig =>
              have hSigOk : sig.params = #[] ∧ sig.results.size = 1 := by simpa [hSig] using hHd
              have hPos : 0 < sig.results.size := by omega
              have hRes0 : sig.results[0]? = some sig.results[0] := by simp [hPos]
              have hStepEq : (match pruned.callSignature? (.declaration hd) with
                  | some signature =>
                      match signature.results[0]? with
                      | some result => (acc.push .uint32).push result
                      | none => acc
                  | none => acc) = (acc.push .uint32).push sig.results[0] := by
                simp [hSig, hRes0]
              obtain ⟨hPref, hTail⟩ := ih ((acc.push .uint32).push sig.results[0])
                (fun x hx => hIn x (List.mem_cons_of_mem _ hx))
              simp only [List.foldl_cons, hStepEq]
              constructor
              · intro k hk
                have hk' : k < ((acc.push .uint32).push sig.results[0]).size := by
                  simp only [Array.size_push]; omega
                rw [hPref k hk']
                rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega)]
                rw [Array.getElem?_push, ite_eq_right (by omega)]
              · intro j nm hj
                cases j with
                | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
                    refine ⟨sig, hSig, hSigOk.1, hSigOk.2, ?_, ?_⟩
                    · have hLt : acc.size + 2 * 0 < ((acc.push .uint32).push sig.results[0]).size := by
                        simp only [Array.size_push]; omega
                      rw [hPref _ hLt]
                      rw [Array.getElem?_push, ite_eq_right (by simp only [Array.size_push]; omega)]
                      rw [Array.getElem?_push, ite_eq_left (by omega)]
                    · have hLt : acc.size + 2 * 0 + 1 < ((acc.push .uint32).push sig.results[0]).size := by
                        simp only [Array.size_push]; omega
                      rw [hPref _ hLt]
                      have hEqS : acc.size + 2 * 0 + 1 = (acc.push .uint32).size := by
                        simp only [Array.size_push]
                      rw [Array.getElem?_push, ite_eq_left hEqS]
                      exact hRes0.symm
                | succ j' =>
                    simp only [List.getElem?_cons_succ] at hj
                    obtain ⟨sig', hS', hP', hR', hF', hV'⟩ := hTail j' nm hj
                    have hIdx1 : acc.size + 2 * (j' + 1) = ((acc.push .uint32).push sig.results[0]).size + 2 * j' := by
                      simp only [Array.size_push]; omega
                    have hIdx2 : acc.size + 2 * (j' + 1) + 1 = ((acc.push .uint32).push sig.results[0]).size + 2 * j' + 1 := by
                      simp only [Array.size_push]; omega
                    exact ⟨sig', hS', hP', hR', by rw [hIdx1]; exact hF', by rw [hIdx2]; exact hV'⟩
    intro j nm hj
    have hjL : pruned.initializers.toList[j]? = some nm := by simpa [pruned] using hj
    obtain ⟨sig, hS, hP, hR, hF, hV⟩ := (hStep pruned.initializers.toList #[] (fun _ h => h)).2 j nm hjL
    have hCacheEq := cacheGlobalKinds_eq_foldl pruned
    refine ⟨sig, hS, hP, hR, ?_, ?_⟩
    · rw [hCacheEq]; simpa only [Array.size_empty, Nat.zero_add] using hF
    · rw [hCacheEq]; simpa only [Array.size_empty, Nat.zero_add] using hV
  have hOldCacheSizeEq : m.cacheGlobalKinds.size = oldCacheSize :=
    Module.cacheGlobalKinds_size_of_validateModule hVal
  have hGlobPres : ∀ (idx idx' : Nat) (k : AbiKind),
      remapGlobalIndex m.initializers newInitIdx oldCacheSize newCacheSize idx = .ok idx' →
      m.globalKinds[idx]? = some k → pruned.globalKinds[idx']? = some k := by
    intro idx idx' k hRG hGK
    unfold remapGlobalIndex at hRG
    by_cases hLt : idx < oldCacheSize
    · simp only [hLt, ↓reduceIte] at hRG
      cases hOldI : m.initializers[idx / 2]? with
      | none => simp [hOldI, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hRG
      | some initNm =>
          simp only [hOldI] at hRG
          cases hNewI : newInitIdx.get? initNm with
          | none =>
              rw [Std.HashMap.get?_eq_getElem?] at hNewI
              simp [hNewI, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hRG
          | some newOrd =>
              simp only [hNewI, pure, Except.pure, Except.ok.injEq] at hRG
              subst hRG
              rw [Std.HashMap.get?_eq_getElem?] at hNewI
              have hInKept : initNm ∈ keptInits.toList := by
                have hMemN : initNm ∈ newInitIdx :=
                  Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hNewI])
                have hAllIn : ∀ (xs : List (Name × Nat)) (acc : Std.HashMap Name Nat) (q : Name),
                    q ∈ xs.foldl (fun a (nm, i) => a.insert nm i) acc →
                    q ∈ acc ∨ q ∈ xs.map Prod.fst := by
                  intro xs
                  induction xs with
                  | nil => intro acc q hq; exact Or.inl hq
                  | cons p rest ih =>
                      intro acc q hq
                      rw [List.foldl_cons] at hq
                      rcases ih _ q hq with hAcc | hR
                      · rw [Std.HashMap.mem_insert] at hAcc
                        rcases hAcc with hEq | hOld
                        · exact Or.inr (List.mem_cons.mpr (Or.inl (beq_iff_eq.mp hEq).symm))
                        · exact Or.inl hOld
                      · exact Or.inr (List.mem_cons_of_mem _ hR)
                have hMem' : initNm ∈ keptInits.zipIdx.toList.foldl (fun a (nm, i) => a.insert nm i)
                    (Std.HashMap.emptyWithCapacity keptInits.size) := by
                  dsimp only [newInitIdx] at hMemN
                  rwa [← Array.foldl_toList] at hMemN
                rcases hAllIn _ _ _ hMem' with hEmp | hZip
                · simp at hEmp
                · have hZMap : keptInits.zipIdx.toList.map Prod.fst = keptInits.toList := by
                    apply List.ext_getElem (by simp); intro i _ _; simp
                  rwa [hZMap] at hZip
              obtain ⟨j, hJLt, hJEq⟩ := List.mem_iff_getElem.mp hInKept
              have hJLt' : j < keptInits.size := by simpa using hJLt
              have hKeptJ : keptInits[j]? = some initNm := by
                rw [Array.getElem?_eq_getElem hJLt']; exact congrArg some hJEq
              have hNewJ : newInitIdx.get? initNm = some j := hNewInitIdxGet j initNm hKeptJ
              rw [Std.HashMap.get?_eq_getElem?] at hNewJ
              have hOrdEq : newOrd = j := by rw [hNewJ] at hNewI; exact Option.some.inj hNewI.symm
              subst hOrdEq
              have hInitKept : initNm ∈ kept := by
                simp only [keptInits, Array.toList_filter, List.mem_filter] at hInKept
                exact Std.HashSet.mem_iff_contains.mpr hInKept.2
              obtain ⟨sig1, hS1, _, _, hF1, hV1⟩ :=
                cacheGlobalKinds_getElem?_of_validateModule m hVal (idx / 2) initNm hOldI
              obtain ⟨sig2, hS2, _, _, hF2, hV2⟩ := hPrunedCacheKindsGet newOrd initNm hKeptJ
              have hSigEq : sig2 = sig1 := by
                have hCS : pruned.callSignature? (.declaration initNm) = m.callSignature? (.declaration initNm) := by
                  simp only [Module.callSignature?, hNoImp, Array.find?_empty]
                  exact hPrunedFind initNm hInitKept
                rw [hS2, hS1] at hCS; exact Option.some.inj hCS
              subst hSigEq
              have hIdxLtM : idx < m.cacheGlobalKinds.size := by omega
              have hIdx'LtP : 2 * newOrd + idx % 2 < pruned.cacheGlobalKinds.size := by
                rw [hPrunedCacheKindsSize, hNewCacheEq]; omega
              simp only [Module.globalKinds] at hGK ⊢
              rw [Array.getElem?_append_left hIdxLtM] at hGK
              rw [Array.getElem?_append_left hIdx'LtP]
              have hMod : idx % 2 = 0 ∨ idx % 2 = 1 := by omega
              rcases hMod with hM0 | hM1
              · have hIdxEq : idx = 2 * (idx / 2) := by omega
                rw [hIdxEq, hF1] at hGK; rw [hM0, Nat.add_zero, hF2]; exact hGK
              · have hIdxEq : idx = 2 * (idx / 2) + 1 := by omega
                rw [hIdxEq, hV1] at hGK; rw [hM1, hV2]; exact hGK
    · simp only [hLt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRG
      subst hRG
      have hGe : m.cacheGlobalKinds.size ≤ idx := by omega
      have hGeP : pruned.cacheGlobalKinds.size ≤ newCacheSize + (idx - oldCacheSize) := by omega
      simp only [Module.globalKinds] at hGK ⊢
      rw [Array.getElem?_append_right hGe] at hGK
      rw [Array.getElem?_append_right hGeP]
      have hSubEq : newCacheSize + (idx - oldCacheSize) - pruned.cacheGlobalKinds.size =
          idx - m.cacheGlobalKinds.size := by omega
      rw [hSubEq]; exact hGK
  -- Validate every function in `pruned.functions`
  have hPrunedFnsVal : ∀ fn ∈ pruned.functions.toList, validateFunction pruned fn = .ok () := by
    intro fn hMem
    obtain ⟨idx, hLt, hEqFn⟩ := List.mem_iff_getElem.mp hMem
    have hLt2 : idx < remappedFns.size := by simpa [pruned] using hLt
    have hLt1 : idx < keptFns.size := by omega
    have hInfo := hRemapIdx idx hLt1 hLt2
    let orig := keptFns[idx]
    have hOrigIn : orig ∈ m.functions.toList ∧ orig.name ∈ kept := by
      have h := Array.getElem_mem_toList hLt1
      simp only [keptFns, Array.toList_filter, List.mem_filter] at h
      exact ⟨h.1, Std.HashSet.mem_iff_contains.mpr h.2⟩
    have hOrigVal := hFnsVal orig hOrigIn.1
    have hOrigValid : validateFunctionWithIndex m.checkIndex m orig = .ok () := by
      simpa only [validateFunction] using hOrigVal
    unfold validateFunctionWithIndex at hOrigValid
    simp only [Bind.bind, Except.bind] at hOrigValid
    cases hLocDup : firstDuplicateIndexed? ((orig.params ++ orig.locals).map (·.fst)) with
    | some _ => rw [hLocDup] at hOrigValid; simp [throw, throwThe, MonadExceptOf.throw] at hOrigValid
    | none =>
        cases hLabDup : firstDuplicateIndexed? (collectLabels orig.body).toArray with
        | some _ => rw [hLocDup, hLabDup] at hOrigValid; simp [throw, throwThe, MonadExceptOf.throw] at hOrigValid
        | none =>
            cases hCheck : checkInstructions (validationContext m.checkIndex m orig) (some []) orig.body with
            | error _ => rw [hLocDup, hLabDup, hCheck] at hOrigValid; cases hOrigValid
            | ok flow =>
                rw [hLocDup, hLabDup, hCheck] at hOrigValid
                dsimp only at hOrigValid
                have hBr : flow.branches.head? = none := by
                  cases hb : flow.branches.head? with
                  | none => rfl
                  | some _ => simp [hb, throw, throwThe, MonadExceptOf.throw] at hOrigValid
                have hFall : ∀ actual, flow.fallthrough = some actual →
                    stackMatches actual orig.results.toList = true := by
                  intro actual hF
                  rw [hBr, hF] at hOrigValid
                  by_cases hM : stackMatches actual orig.results.toList = true
                  · exact hM
                  · simp [hM, throw, throwThe, MonadExceptOf.throw] at hOrigValid
                have hFnEq : remappedFns[idx] = fn := by simpa [pruned] using hEqFn
                have hMapB : orig.body.mapM (remapInstruction m.initializers newInitIdx oldCacheSize newCacheSize) =
                    .ok fn.body := by
                  rw [← hFnEq]; exact hInfo.2.2.2.2
                have hFnName : orig.name = fn.name := by rw [← hFnEq]; exact hInfo.1.symm
                have hFnParams : orig.params = fn.params := by rw [← hFnEq]; exact hInfo.2.1.symm
                have hFnResults : orig.results = fn.results := by rw [← hFnEq]; exact hInfo.2.2.1.symm
                have hFnLocals : orig.locals = fn.locals := by rw [← hFnEq]; exact hInfo.2.2.2.1.symm
                have hCallPres : ∀ t s, (∀ c, t = .declaration c → c ∈ orig.body.foldl instructionCalls []) →
                    (validationContext m.checkIndex m orig).callSignature? t = some s →
                    (validationContext pruned.checkIndex pruned fn).callSignature? t = some s := by
                  intro t s hIn hS
                  cases t with
                  | runtime op =>
                      change m.checkIndex.callSignature? (.runtime op) = some s at hS
                      rw [hIdxNoRt op] at hS; cases hS
                  | declaration c =>
                      have hCInCalls : c ∈ functionCalls orig [] := hIn c rfl
                      have hOrigAll : fnsByName[orig.name]? = some orig :=
                        (hFnsMap orig.name orig).mpr ⟨hOrigIn.1, rfl⟩
                      have hCKept : c ∈ kept := hClosedKept orig.name orig hOrigAll hOrigIn.2 (by simp) c hCInCalls
                      change m.checkIndex.callSignature? (.declaration c) = some s at hS
                      change pruned.checkIndex.callSignature? (.declaration c) = some s
                      rw [hIdxDecl c] at hS
                      rw [hPIdxDecl c, hPrunedFind c hCKept]
                      exact hS
                have hLocEq : (validationContext m.checkIndex m orig).locals =
                    (validationContext pruned.checkIndex pruned fn).locals ∧
                    (validationContext m.checkIndex m orig).localIndex? =
                    (validationContext pruned.checkIndex pruned fn).localIndex? := by
                  simp [validationContext, hFnParams, hFnLocals]
                have hCheckPruned : checkInstructions (validationContext pruned.checkIndex pruned fn)
                    (some []) fn.body = .ok flow :=
                  checkInstructions_remap m.initializers newInitIdx oldCacheSize newCacheSize
                    hFnName hFnResults hLocEq rfl (fun h => h) hGlobPres hCallPres hMapB hCheck
                have hLabEq : collectLabels fn.body = collectLabels orig.body :=
                  remap_preserves_collectLabels m.initializers newInitIdx oldCacheSize newCacheSize
                    orig.body fn.body hMapB
                unfold validateFunction validateFunctionWithIndex
                simp only [Bind.bind, Except.bind]
                rw [← hFnParams, ← hFnLocals, hLocDup, hLabEq, hLabDup, hCheckPruned]
                dsimp only
                rw [hBr]
                cases hFT : flow.fallthrough with
                | none => rfl
                | some actual => rw [← hFnResults]; simp [hFall actual hFT, pure, Except.pure]
  have hPrunedVal : validateModule pruned = .ok () := by
    unfold validateModule
    simp only [Bind.bind, Except.bind, hPrunedShape]
    have hInitOk : validateLazyCacheInitializers pruned = .ok () := by
      unfold validateLazyCacheInitializers; simp [hPrunedInitValid, pure, Except.pure]
    rw [hInitOk]; dsimp only
    have hForM : pruned.functions.toList.foldlM
        (fun _ fn => validateFunctionWithIndex pruned.checkIndex pruned fn) PUnit.unit = .ok PUnit.unit := by
      have hGo : ∀ (xs : List Function),
          (∀ fn ∈ xs, validateFunctionWithIndex pruned.checkIndex pruned fn = .ok ()) →
          xs.foldlM (fun _ fn => validateFunctionWithIndex pruned.checkIndex pruned fn) PUnit.unit = .ok PUnit.unit := by
        intro xs hX
        induction xs with
        | nil => rfl
        | cons a tl ih =>
            rw [List.foldlM_cons, hX a List.mem_cons_self]
            exact ih (fun g hg => hX g (List.mem_cons_of_mem _ hg))
      exact hGo pruned.functions.toList (fun fn hM => hPrunedFnsVal fn hM)
    simpa [Array.forM, Array.foldlM_toList] using hForM
  -- Finally, evaluate `ResidentDeadCode.prune m true = .ok pruned`!
  have hRootLoop : (ForIn.forIn (m := Except ResidentDeadCode.PruneError) m.exports PUnit.unit fun root _ =>
      if fnsByName.contains root then pure (ForInStep.yield PUnit.unit)
      else throw (ResidentDeadCode.PruneError.missingRoot root)) = Except.ok PUnit.unit := by
    have hBodyEq : (fun (root : Name) (_ : PUnit) =>
        (if fnsByName.contains root then pure (ForInStep.yield PUnit.unit)
         else throw (ResidentDeadCode.PruneError.missingRoot root) : Except ResidentDeadCode.PruneError (ForInStep PUnit))) =
      (fun root _ => do
        (if fnsByName.contains root then pure () else throw (ResidentDeadCode.PruneError.missingRoot root))
        pure (ForInStep.yield PUnit.unit)) := by
      funext root _
      by_cases hC : fnsByName.contains root = true <;>
        simp [hC, Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    rw [hBodyEq, array_forIn_except_iff]
    intro e he
    have hC := (hFnsContains e).mpr (hExpInFns e he)
    simp [hC, pure, Except.pure]
  have hPruneEq : ∀ (v : Bool), ResidentDeadCode.prune m v = .ok pruned := by
    intro v
    unfold ResidentDeadCode.prune
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    cases v <;> simp only [hVal, ↓reduceIte, Bool.false_eq_true]
    all_goals
      have hRootLoop' : (ForIn.forIn (m := Except ResidentDeadCode.PruneError) m.exports PUnit.unit fun root _ =>
          if fnsByName.contains root = true then Except.ok (ForInStep.yield PUnit.unit)
          else Except.error (ResidentDeadCode.PruneError.missingRoot root)) = .ok () := by
        simpa [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] using hRootLoop
      dsimp only [fnsByName] at hRootLoop'
      rw [hRootLoop']
      dsimp only
      have hImpFold : ∀ (f : Std.HashSet Name → Fir.Wasm.Import → Std.HashSet Name),
          m.imports.foldl f (Std.HashSet.emptyWithCapacity m.imports.size) =
          Std.HashSet.emptyWithCapacity 0 := fun f => by simp [hNoImp]
      rw [hImpFold]
      have hSzEmp : (Std.HashSet.emptyWithCapacity 0 : Std.HashSet Name).size = 0 := by simp
      rw [hSzEmp, hReachOk]
      dsimp only
      rw [hRemapFnsOk]
      dsimp only
      simp only [hColRtEmpty, hNoImp, Array.mapIdx_empty, Array.filter_empty, Array.empty_append]
      first
      | rfl
      | (change (match validateModule pruned with
           | Except.ok () => Except.ok pruned
           | Except.error err => Except.error (ResidentDeadCode.PruneError.invalidOutput err)) = Except.ok pruned
         rw [hPrunedVal])
  refine ⟨pruned, kept, hPruneEq, hPrunedVal, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRemapSize, ?_, hExpKept, ?_⟩
  · intro i h1 h2
    exact hRemapIdx i h1 h2
  · intro fn hMem hInK c hc
    exact hClosedKept fn.name fn ((hFnsMap fn.name fn).mpr ⟨hMem, rfl⟩) hInK (by simp) c hc

/-- `ResidentDeadCode.pruneToExports` succeeds on any validated closed module
whose requested `exports` are distinct and contained in `m.exports`. -/
theorem pruneToExports_ok_of_validated_closed
    (m : Fir.Wasm.Module) (exports : Array Name)
    (hVal : validateModule m = .ok ())
    (hNoImp : m.imports = #[])
    (hCacheBacked : CacheGlobalsBacked m)
    (hExpNodup : exports.toList.Nodup)
    (hExpSub : ∀ e ∈ exports.toList, e ∈ m.exports.toList) :
    ∃ (pruned : Fir.Wasm.Module) (kept : Std.HashSet Name),
      (∀ (v : Bool), ResidentDeadCode.pruneToExports m exports v = .ok pruned) ∧
      validateModule pruned = .ok () ∧
      pruned.imports = #[] ∧
      pruned.runtimeOperations = #[] ∧
      pruned.exports = exports ∧
      pruned.globals = m.globals ∧
      pruned.memory = m.memory ∧
      pruned.dataSegments = m.dataSegments ∧
      pruned.closureDispatch = m.closureDispatch ∧
      pruned.closureDescriptors = m.closureDescriptors ∧
      pruned.initializers = m.initializers.filter kept.contains ∧
      pruned.functions.size = (m.functions.filter (fun fn => kept.contains fn.name)).size ∧
      (∀ (i : Nat) (h1 : i < (m.functions.filter (fun fn => kept.contains fn.name)).size)
          (h2 : i < pruned.functions.size),
        let orig := (m.functions.filter (fun fn => kept.contains fn.name))[i]
        let remapped := pruned.functions[i]
        remapped.name = orig.name ∧
        remapped.params = orig.params ∧
        remapped.results = orig.results ∧
        remapped.locals = orig.locals ∧
        orig.body.mapM (remapInstruction m.initializers
          ((m.initializers.filter kept.contains).zipIdx.foldl
            (init := Std.HashMap.emptyWithCapacity (m.initializers.filter kept.contains).size)
            fun indices (name, index) => indices.insert name index)
          m.cacheGlobalCount (2 * (m.initializers.filter kept.contains).size)) =
          .ok remapped.body) ∧
      (∀ e ∈ exports.toList, e ∈ kept) ∧
      (∀ fn ∈ m.functions.toList, fn.name ∈ kept →
        ∀ c ∈ functionCalls fn [], c ∈ kept) := by
  let m' : Fir.Wasm.Module := { m with exports := exports }
  have hCheckIdxEq : m'.checkIndex = m.checkIndex := rfl
  have hParts := ecValidateModuleParts hVal
  have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp hParts.1
  have hM'Val : validateModule m' = .ok () := by
    have hShape' : validateModuleShapeWithIndex m'.checkIndex m' = .ok () := by
      apply (moduleShapeFacts_iff m').mpr
      refine ⟨hFacts.fnNamesNodup, hFacts.closureDispatchNodup, hFacts.closureDescriptorsNodup,
        hFacts.rtOpsClosures, hFacts.rtOpsCover, hFacts.rtOpsValid, hFacts.importPrefixValid,
        hFacts.importKeysNodup, hFacts.importNamesNodup, hFacts.declNamesNodup,
        firstDuplicateIndexed?_none_of_nodup_poly _ hExpNodup,
        (fun e he => hFacts.exportsInFns e (hExpSub e he)),
        hFacts.noDataWithoutMem, ?_, hFacts.initializersNodup, hFacts.initializersValid,
        hFacts.globalsValid⟩
      intro mem hMem
      obtain ⟨hMin, hMax, hExpConf, hDS⟩ := hFacts.memValid mem hMem
      refine ⟨hMin, hMax, ?_, hDS⟩
      intro en hEn
      have hFalse := hExpConf en hEn
      cases hAny : exports.any (·.toString == en) with
      | false => rfl
      | true =>
          have hAnyL : exports.toList.any (·.toString == en) = true := by simpa [Array.any_toList] using hAny
          obtain ⟨e, he, hEqE⟩ := List.any_eq_true.mp hAnyL
          have hInM : e ∈ m.exports.toList := hExpSub e he
          have hTrueM : m.exports.any (·.toString == en) = true := by
            rw [← Array.any_toList]; exact List.any_eq_true.mpr ⟨e, hInM, hEqE⟩
          rw [hTrueM] at hFalse; cases hFalse
    have hMValOrig := hVal
    unfold validateModule at hVal ⊢
    simp only [Bind.bind, Except.bind, hCheckIdxEq] at hVal ⊢
    rw [hCheckIdxEq] at hShape'
    rw [hShape']; dsimp only
    cases hS0 : validateModuleShapeWithIndex m.checkIndex m <;> simp [hS0] at hVal
    have hInitEq : validateLazyCacheInitializers m' = validateLazyCacheInitializers m := rfl
    rw [hInitEq]
    cases hI0 : validateLazyCacheInitializers m <;> simp [hI0] at hVal
    have hFnsOk : m'.functions.forM (validateFunctionWithIndex m.checkIndex m') = .ok () := by
      have hGo : ∀ fn ∈ m.functions.toList, validateFunctionWithIndex m.checkIndex m' fn = .ok () := by
        intro fn hMem
        have hV := validateFunction_ok_of_validateModule m fn hMValOrig (by simpa using hMem)
        have hEq := validateFunction_context_eq (left := m) (right := m') fn rfl rfl
        rw [hEq] at hV; exact hV
      have hFold : m.functions.toList.foldlM
          (fun _ fn => validateFunctionWithIndex m.checkIndex m' fn) PUnit.unit = .ok PUnit.unit := by
        have hRec : ∀ (xs : List Function),
            (∀ fn ∈ xs, validateFunctionWithIndex m.checkIndex m' fn = .ok ()) →
            xs.foldlM (fun _ fn => validateFunctionWithIndex m.checkIndex m' fn) PUnit.unit = .ok PUnit.unit := by
          intro xs hX
          induction xs with
          | nil => rfl
          | cons a tl ih =>
              rw [List.foldlM_cons, hX a List.mem_cons_self]
              exact ih (fun g hg => hX g (List.mem_cons_of_mem _ hg))
        exact hRec m.functions.toList hGo
      simpa [m', Array.forM, Array.foldlM_toList] using hFold
    exact hFnsOk
  have hCheckExp : (ForIn.forIn (m := Except ResidentDeadCode.PruneError) exports PUnit.unit fun name _ =>
      if m.exports.contains name = true then Except.ok (ForInStep.yield PUnit.unit)
      else Except.error (ResidentDeadCode.PruneError.unavailableExport name)) = Except.ok PUnit.unit := by
    have hBodyEq : (fun (name : Name) (_ : PUnit) =>
        (if m.exports.contains name = true then Except.ok (ForInStep.yield PUnit.unit)
         else Except.error (ResidentDeadCode.PruneError.unavailableExport name) :
           Except ResidentDeadCode.PruneError (ForInStep PUnit))) =
      (fun name _ => do
        (if m.exports.contains name = true then pure ()
         else throw (ResidentDeadCode.PruneError.unavailableExport name))
        pure (ForInStep.yield PUnit.unit)) := by
      funext name _
      by_cases hC : m.exports.contains name = true
      · simp only [hC, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure]
      · simp only [hC, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    rw [hBodyEq, array_forIn_except_iff]
    intro e he
    have hC : m.exports.contains e = true := by
      rw [Array.contains_iff_mem]; exact Array.mem_toList_iff.mp (hExpSub e he)
    simp only [hC, ↓reduceIte, pure, Except.pure]
  have hCacheBacked' : CacheGlobalsBacked m' := by
    intro fn hFn
    have hGo : ∀ (xs : List Instruction),
        CacheGlobalIndicesBackedInInstrs m fn.name (functionCalls fn []) xs →
        CacheGlobalIndicesBackedInInstrs m' fn.name (functionCalls fn []) xs := by
      intro xs
      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
      | _ sz ih =>
          subst hSz; intro hB
          cases xs with
          | nil => unfold CacheGlobalIndicesBackedInInstrs; trivial
          | cons i rest =>
              unfold CacheGlobalIndicesBackedInInstrs at hB ⊢
              refine ⟨?_, ih (sizeOf rest) (by simp +arith) rest rfl hB.2⟩
              cases i with
              | globalGet _ _ | globalSet _ _ => exact hB.1
              | block _ b | loop _ b => exact ih (sizeOf b) (by simp +arith) b rfl hB.1
              | ifElse t e => exact ⟨ih (sizeOf t) (by simp +arith) t rfl hB.1.1, ih (sizeOf e) (by simp +arith) e rfl hB.1.2⟩
              | _ => trivial
    exact hGo fn.body (hCacheBacked fn hFn)
  obtain ⟨pruned, kept, hPrune, hRest⟩ :=
    prune_ok_of_validated_closed m' hM'Val hNoImp hCacheBacked'
  refine ⟨pruned, kept, ?_, hRest⟩
  intro v
  unfold ResidentDeadCode.pruneToExports
  simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hCheckExp]
  exact hPrune v

/-! ## Part 3: General Panic-Report Finalization (`installBounds` + `reserveRange`) -/

def firstGlobal : List Instruction → Option Nat
  | [] => none
  | .globalGet k _ :: _ => some k
  | .block _ b :: rest => firstGlobal b <|> firstGlobal rest
  | .loop _ b :: rest => firstGlobal b <|> firstGlobal rest
  | .ifElse t e :: rest => firstGlobal t <|> firstGlobal e <|> firstGlobal rest
  | _ :: rest => firstGlobal rest

theorem allocateFunction_eq_iff (g1 g2 : Nat) :
    ResidentAllocator.allocateFunction g1 = ResidentAllocator.allocateFunction g2 ↔ g1 = g2 := by
  constructor
  · intro h
    have hB : (ResidentAllocator.allocateFunction g1).body =
        (ResidentAllocator.allocateFunction g2).body := congrArg Function.body h
    have hFG : ∀ g, firstGlobal (ResidentAllocator.allocateFunction g).body = some g := by
      intro g
      simp [ResidentAllocator.allocateFunction, ResidentAllocator.oomWhenTrue,
        raTrapWhenTrue, raRequireAligned, raPagesForEnd, firstGlobal,
        HOrElse.hOrElse, OrElse.orElse, Option.orElse]
    have hSame := congrArg firstGlobal hB
    rw [hFG g1, hFG g2] at hSame
    exact Option.some.inj hSame
  · intro h; subst h; rfl

theorem cacheAwareRewindFunction_eq_iff (f g1 g2 : Nat) :
    ResidentAllocator.cacheAwareRewindFunction f g1 = ResidentAllocator.cacheAwareRewindFunction f g2 ↔ g1 = g2 := by
  constructor
  · intro h
    have hB : (ResidentAllocator.cacheAwareRewindFunction f g1).body =
        (ResidentAllocator.cacheAwareRewindFunction f g2).body := congrArg Function.body h
    simp [ResidentAllocator.cacheAwareRewindFunction] at hB
    exact hB
  · intro h; subst h; rfl

theorem cacheAwareRewindFunction_ne_rewindFunction (f g : Nat) :
    ResidentAllocator.cacheAwareRewindFunction f g ≠ ResidentAllocator.rewindFunction f := by
  intro h
  have hLen : (ResidentAllocator.cacheAwareRewindFunction f g).body.length =
      (ResidentAllocator.rewindFunction f).body.length :=
    congrArg (fun fn => fn.body.length) h
  simp only [ResidentAllocator.cacheAwareRewindFunction, ResidentAllocator.rewindFunction,
    List.length_append, List.length_cons, List.length_nil] at hLen
  omega

theorem list_find?_unique_of_iff {α : Type} (xs : List α) (p : α → Bool) (a : α)
    (hMem : a ∈ xs) (hUniq : ∀ x ∈ xs, p x = true ↔ x = a) :
    xs.find? p = some a := by
  induction xs with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.find?_cons]
      by_cases hEq : hd = a
      · subst hEq
        rw [(hUniq hd List.mem_cons_self).mpr rfl]
      · have hFalse : p hd = false := Bool.eq_false_iff.mpr (fun hT => hEq ((hUniq hd List.mem_cons_self).mp hT))
        rw [hFalse]
        apply ih
        · rcases List.mem_cons.mp hMem with rfl | hTl
          · exact absurd rfl hEq
          · exact hTl
        · intro x hx; exact hUniq x (List.mem_cons_of_mem _ hx)

theorem validateFunction_boundedRewind
    (m : Fir.Wasm.Module) (descriptor : ResidentPanicReport.Descriptor) (fn : Function)
    (hVal : validateFunction m fn = .ok ())
    (hParam0 : ∀ addr k, fn.params[0]? = some (addr, k) → k.valueType = .i32) :
    validateFunction m (rprBoundedRewind descriptor fn) = .ok () := by
  unfold rprBoundedRewind
  cases hP0 : fn.params[0]? with
  | none => exact hVal
  | some p =>
      rcases p with ⟨addr, k⟩
      have hKt : k.valueType = .i32 := hParam0 addr k hP0
      have hValid : validateFunctionWithIndex m.checkIndex m fn = .ok () := by
        simpa only [validateFunction] using hVal
      unfold validateFunctionWithIndex at hValid
      simp only [Bind.bind, Except.bind] at hValid
      cases hLocDup : firstDuplicateIndexed? ((fn.params ++ fn.locals).map (·.fst)) with
      | some _ => rw [hLocDup] at hValid; simp [throw, throwThe, MonadExceptOf.throw] at hValid
      | none =>
          cases hLabDup : firstDuplicateIndexed? (collectLabels fn.body).toArray with
          | some _ => rw [hLocDup, hLabDup] at hValid; simp [throw, throwThe, MonadExceptOf.throw] at hValid
          | none =>
              cases hCheck : checkInstructions (validationContext m.checkIndex m fn) (some []) fn.body with
              | error _ => rw [hLocDup, hLabDup, hCheck] at hValid; cases hValid
              | ok flow =>
                  rw [hLocDup, hLabDup, hCheck] at hValid
                  dsimp only at hValid
                  have hBr : flow.branches.head? = none := by
                    cases hb : flow.branches.head? with
                    | none => rfl
                    | some _ => simp [hb, throw, throwThe, MonadExceptOf.throw] at hValid
                  have hFall : ∀ actual, flow.fallthrough = some actual →
                      stackMatches actual fn.results.toList = true := by
                    intro actual hF
                    rw [hBr, hF] at hValid
                    by_cases hM : stackMatches actual fn.results.toList = true
                    · exact hM
                    · simp [hM, throw, throwThe, MonadExceptOf.throw] at hValid
                  let fn' : Function := {
                    fn with
                    body := [.localGet addr, .i32Const .uint32 (rprU32 descriptor.finish),
                      .i32LtU, .ifElse [.unreachable] []] ++ fn.body }
                  have hLabEq : collectLabels fn'.body = collectLabels fn.body := by
                    simp [fn', collectLabels, collectLabelsInstruction, List.flatMap_map]
                  -- Check the 4-instruction guard prefix on `validationContext m.checkIndex m fn'`
                  let ctx' := validationContext m.checkIndex m fn'
                  have hLocKind : ctx'.localKind? addr = some k := by
                    have hNamesNd : ((fn.params ++ fn.locals).toList.map (·.1.name)).Nodup :=
                      localNamesNodup_of_validateFunction m fn hVal
                    have hPos : 0 < fn.params.size := by
                      by_cases hL : 0 < fn.params.size
                      · exact hL
                      · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hL)] at hP0
                    have hP0Eq : fn.params[0] = (addr, k) := by
                      simpa [Array.getElem?_eq_getElem hPos] using hP0
                    have hMem : (addr, k) ∈ (fn.params ++ fn.locals).toList := by
                      rw [Array.toList_append, List.mem_append]; left
                      rw [← hP0Eq]; exact Array.getElem_mem_toList hPos
                    -- Show `localIndex?` maps `addr.name` to `some k`
                    have hMapGet : ∀ (xs : List (FVarId × AbiKind)) (acc : Std.HashMap Name AbiKind),
                        (xs.map (·.1.name)).Nodup →
                        (∀ p ∈ xs, acc.contains p.1.name = false) →
                        ∀ p ∈ xs, (xs.foldl (fun a (fv, kd) => a.insert fv.name kd) acc).get? p.1.name = some p.2 := by
                      intro xs
                      induction xs with
                      | nil => intro acc _ _ p hp; cases hp
                      | cons hd tl ih =>
                          intro acc hNd hDisj p hp
                          simp only [List.map_cons, List.nodup_cons] at hNd
                          rw [List.foldl_cons]
                          rcases List.mem_cons.mp hp with rfl | hTl
                          · have hStay : ∀ (ys : List (FVarId × AbiKind)) (a : Std.HashMap Name AbiKind),
                                p.1.name ∉ ys.map (·.1.name) → a.get? p.1.name = some p.2 →
                                (ys.foldl (fun acc' (fv, kd) => acc'.insert fv.name kd) a).get? p.1.name = some p.2 := by
                              intro ys
                              induction ys with
                              | nil => intro a _ hA; exact hA
                              | cons y yr ihy =>
                                  intro a hNot hA
                                  rw [List.foldl_cons]
                                  simp only [List.map_cons, List.mem_cons, not_or] at hNot
                                  apply ihy _ hNot.2
                                  rw [Std.HashMap.get?_insert, beq_false_of_ne (Ne.symm hNot.1)]; exact hA
                            apply hStay tl _ hNd.1
                            simp
                          · apply ih (acc.insert hd.1.name hd.2) hNd.2 ?_ p hTl
                            intro q hq
                            have hNe : hd.1.name ≠ q.1.name := fun hE => hNd.1 (hE ▸ List.mem_map_of_mem hq)
                            rw [Std.HashMap.contains_insert, beq_false_of_ne hNe, Bool.false_or]
                            exact hDisj q (List.mem_cons_of_mem _ hq)
                    unfold CheckContext.localKind?
                    simp only [ctx', validationContext, fn']
                    have hIdx := hMapGet (fn.params ++ fn.locals).toList
                      (Std.HashMap.emptyWithCapacity (fn.params ++ fn.locals).size)
                      hNamesNd (fun _ _ => by simp) (addr, k) hMem
                    simpa [Array.foldl_toList] using hIdx
                  have hPrefix : checkInstructions ctx' (some [])
                      [.localGet addr, .i32Const .uint32 (rprU32 descriptor.finish),
                       .i32LtU, .ifElse [.unreachable] []] =
                      .ok { fallthrough := some [], branches := [] } := by
                    apply ci_step (ci_localGet (xs := []) hLocKind)
                    apply ci_step (ci_i32Const (xs := [k]) (k := .uint32) rfl)
                    apply ci_step (ci_i32LtU (xs := []) hKt rfl)
                    apply ci_step (ci_ifElse_u32
                      (ht := ci_step ci_unreachable ci_nil)
                      (he := ci_nil)
                      (hm := by simp [mergeFallthrough, pure, Except.pure])
                      (hOk := Or.inl rfl))
                    exact ci_nil
                  have hBodyCheck : checkInstructions ctx' (some []) fn.body = .ok flow := by
                    have hIdMap : ∀ (xs : List Instruction),
                        xs.mapM (remapInstruction #[] (Std.HashMap.emptyWithCapacity 0) 0 0) = .ok xs := by
                      intro xs
                      induction hSz : sizeOf xs using Nat.strongRecOn generalizing xs with
                      | _ sz ih =>
                          subst hSz
                          cases xs with
                          | nil => rfl
                          | cons i rest =>
                              have hR := ih (sizeOf rest) (by simp +arith) rest rfl
                              have hI : remapInstruction #[] (Std.HashMap.emptyWithCapacity 0) 0 0 i = .ok i := by
                                cases i with
                                | globalGet _ _ =>
                                    unfold remapInstruction remapGlobalIndex
                                    simp [Nat.not_lt_zero, Nat.sub_zero, Nat.zero_add, Bind.bind, Except.bind, pure, Except.pure]
                                | globalSet _ _ =>
                                    unfold remapInstruction remapGlobalIndex
                                    simp [Nat.not_lt_zero, Nat.sub_zero, Nat.zero_add, Bind.bind, Except.bind, pure, Except.pure]
                                | block l b =>
                                    unfold remapInstruction
                                    rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
                                | loop l b =>
                                    unfold remapInstruction
                                    rw [ih (sizeOf b) (by simp +arith) b rfl]; rfl
                                | ifElse t e =>
                                    unfold remapInstruction
                                    rw [ih (sizeOf t) (by simp +arith) t rfl]
                                    simp only [Bind.bind, Except.bind]
                                    rw [ih (sizeOf e) (by simp +arith) e rfl]; rfl
                                | _ => unfold remapInstruction; rfl
                              simp only [List.mapM_cons, hI, Bind.bind, Except.bind, hR, pure, Except.pure]
                    have hGlobId : ∀ (idx idx' : Nat) (k : AbiKind),
                        remapGlobalIndex #[] (Std.HashMap.emptyWithCapacity 0) 0 0 idx = .ok idx' →
                        (validationContext m.checkIndex m fn).globalKinds[idx]? = some k →
                        ctx'.globalKinds[idx']? = some k := by
                      intro idx idx' kd hR hG
                      unfold remapGlobalIndex at hR
                      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.zero_add,
                        pure, Except.pure, Except.ok.injEq] at hR
                      subst hR; exact hG
                    exact checkInstructions_remap #[] (Std.HashMap.emptyWithCapacity 0) 0 0
                      (ctx1 := validationContext m.checkIndex m fn) (ctx2 := ctx')
                      rfl rfl ⟨rfl, rfl⟩ rfl (fun h => h) hGlobId (fun _ _ _ h => h)
                      (hIdMap fn.body) hCheck
                  have hFull : checkInstructions ctx' (some []) fn'.body = .ok flow :=
                    ci_append hPrefix hBodyCheck
                  change validateFunctionWithIndex m.checkIndex m fn' = .ok ()
                  unfold validateFunctionWithIndex
                  simp only [Bind.bind, Except.bind]
                  have hLocDup' : firstDuplicateIndexed? ((fn'.params ++ fn'.locals).map (·.fst)) = none := hLocDup
                  have hFull' : checkInstructions (validationContext m.checkIndex m fn') (some []) fn'.body = .ok flow := hFull
                  rw [hLocDup', hLabEq, hLabDup, hFull']
                  dsimp only
                  rw [hBr]
                  dsimp only
                  cases hFT : flow.fallthrough with
                  | none => rfl
                  | some actual => simp [fn', hFall actual hFT, pure, Except.pure]

/-- General `ResidentPanicReport.reserveRange` coverage supporting arbitrary
`initializers`, arbitrary resident `globals`, and both plain `rewindFunction`
and `cacheAwareRewindFunction` (`persistentFloor = some _`). -/
theorem reserveRange_ok_of_general_linked
    (descriptor : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module)
    (hVal : validateModule m = .ok ())
    (hNoRt : m.runtimeOperations = #[])
    (hMem : m.memory = some ResidentRuntime.residentMemory)
    (hData : m.dataSegments = #[])
    (hFinish : descriptor.finish < UInt32.size)
    (hResetExp : ResidentPanicReport.resetName ∈ m.exports.toList)
    (hReportFns : ∀ f ∈ #[ResidentPanicReport.appendFunction descriptor,
        ResidentPanicReport.appendBoundsFunction descriptor,
        ResidentPanicReport.resetFunction descriptor].toList,
      ∀ c ∈ m.functions.toList, c.name = f.name → c = f)
    (hNoTrap : ∀ nm ∈ ResidentFallback.helperNames.toList,
      ∀ c ∈ m.functions.toList, c.name ≠ nm)
    (hNoSilent : ∀ c ∈ m.functions.toList,
      ∀ r ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList,
        c.name = r.name → c ∈ (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList)
    (hAlloc : ∃ frontPos, frontPos < m.globals.size ∧
      m.globals[frontPos]? = some rprHeapStartGlobal ∧
      m.functions.find? (·.name == ResidentAllocator.allocateName) =
        some (ResidentAllocator.allocateFunction (m.cacheGlobalKinds.size + frontPos)) ∧
      (∀ f, m.functions.find? (·.name == ResidentAllocator.frontierName) = some f →
        f = ResidentAllocator.frontierFunction (m.cacheGlobalKinds.size + frontPos)) ∧
      (∀ f, m.functions.find? (·.name == ResidentAllocator.setFrontierName) = some f →
        f = ResidentAllocator.setFrontierFunction (m.cacheGlobalKinds.size + frontPos)) ∧
      ((∀ f, m.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
          f = ResidentAllocator.rewindFunction (m.cacheGlobalKinds.size + frontPos)) ∨
        (∃ floorPos, floorPos < m.globals.size ∧ floorPos ≠ frontPos ∧
          m.globals[floorPos]? = some rprHeapStartGlobal ∧
          (∀ f, m.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
            f = ResidentAllocator.cacheAwareRewindFunction
              (m.cacheGlobalKinds.size + frontPos) (m.cacheGlobalKinds.size + floorPos))))) :
    ∃ final,
      ResidentPanicReport.reserveRange descriptor m = .ok final ∧
      validateModule final = .ok () ∧
      final.imports = m.imports ∧
      final.exports = m.exports ∧
      final.runtimeOperations = m.runtimeOperations ∧
      final.initializers = m.initializers ∧
      final.functions.map Function.name = m.functions.map Function.name ∧
      final.memory = some { ResidentRuntime.residentMemory with
        pagesMin := rprU32 ((descriptor.finish + rprPageBytes - 1) / rprPageBytes) } := by
  obtain ⟨frontPos, hFrontLt, hFrontGlob, hFindAlloc, hFindFront, hFindSetFront, hRewindCase⟩ := hAlloc
  let indices := (List.range m.globals.size).map (m.cacheGlobalKinds.size + ·)
  have hFrontInIndices : m.cacheGlobalKinds.size + frontPos ∈ indices := by
    simp only [indices, List.mem_map, List.mem_range]
    exact ⟨frontPos, hFrontLt, rfl⟩
  have hFindFrontIdx : indices.find? (fun index =>
      ResidentAllocator.allocateFunction index ==
        ResidentAllocator.allocateFunction (m.cacheGlobalKinds.size + frontPos)) =
      some (m.cacheGlobalKinds.size + frontPos) := by
    apply list_find?_unique_of_iff indices _ _ hFrontInIndices
    intro x _
    rw [beq_iff_eq, allocateFunction_eq_iff]
  have hSameFront : (m.functions.find? (·.name == ResidentAllocator.frontierName)).all
      (· == ResidentAllocator.frontierFunction (m.cacheGlobalKinds.size + frontPos)) = true := by
    cases hF : m.functions.find? (·.name == ResidentAllocator.frontierName) with
    | none => rfl
    | some f => simp [hFindFront f hF]
  have hSameSetFront : (m.functions.find? (·.name == ResidentAllocator.setFrontierName)).all
      (· == ResidentAllocator.setFrontierFunction (m.cacheGlobalKinds.size + frontPos)) = true := by
    cases hF : m.functions.find? (·.name == ResidentAllocator.setFrontierName) with
    | none => rfl
    | some f => simp [hFindSetFront f hF]
  have hFnNmFront : ∀ g, (ResidentAllocator.frontierFunction g).name = ResidentAllocator.frontierName := fun _ => rfl
  have hFnNmSetFront : ∀ g, (ResidentAllocator.setFrontierFunction g).name = ResidentAllocator.setFrontierName := fun _ => rfl
  have hFnNmRew : ∀ g, (ResidentAllocator.rewindFunction g).name = ResidentAllocator.rewindName := fun _ => rfl
  have hFnNmCacheRew : ∀ f g, (ResidentAllocator.cacheAwareRewindFunction f g).name = ResidentAllocator.rewindName := fun _ _ => rfl
  -- Determine `rprAllocatorGlobals? m`
  have hAllocGlobals : ∃ floorOpt,
      rprAllocatorGlobals? m = some (rprAllocGlobalsMk (m.cacheGlobalKinds.size + frontPos) floorOpt) ∧
      (∀ fl, floorOpt = some fl →
        ∃ floorPos, fl = m.cacheGlobalKinds.size + floorPos ∧
          floorPos < m.globals.size ∧ floorPos ≠ frontPos ∧
          m.globals[floorPos]? = some rprHeapStartGlobal) ∧
      (floorOpt = none →
        ∀ f, m.functions.find? (·.name == ResidentAllocator.rewindName) = some f →
          f = ResidentAllocator.rewindFunction (m.cacheGlobalKinds.size + frontPos)) := by
    cases hFindRew : m.functions.find? (·.name == ResidentAllocator.rewindName) with
    | none =>
        refine ⟨none, ?_, (fun _ h => by cases h), (fun _ f h => by cases h)⟩
        unfold rprAllocatorGlobals?
        dsimp only [Bind.bind, Option.bind, pure, guard]
        rw [hFindAlloc]
        dsimp only
        rw [hFindFrontIdx]
        dsimp only
        simp only [hFnNmFront, hFnNmSetFront, hFnNmRew, hSameFront, hSameSetFront, hFindRew]
        rfl
    | some rewFn =>
        rcases hRewindCase with hPlain | ⟨floorPos, hFloorLt, hFloorNe, hFloorGlob, hCacheRew⟩
        · have hRewEq := hPlain rewFn hFindRew
          refine ⟨none, ?_, (fun _ h => by cases h), fun _ f h => hPlain f (by rwa [hFindRew])⟩
          unfold rprAllocatorGlobals?
          dsimp only [Bind.bind, Option.bind, pure, guard]
          rw [hFindAlloc]
          dsimp only
          rw [hFindFrontIdx]
          dsimp only
          simp only [hFnNmFront, hFnNmSetFront, hFnNmRew, hSameFront, hSameSetFront, hFindRew, hRewEq]
          simp
        · have hRewEq := hCacheRew rewFn hFindRew
          have hNotPlain : (rewFn == ResidentAllocator.rewindFunction (m.cacheGlobalKinds.size + frontPos)) = false := by
            rw [hRewEq]
            exact beq_false_of_ne (cacheAwareRewindFunction_ne_rewindFunction _ _)
          have hFloorInIndices : m.cacheGlobalKinds.size + floorPos ∈ indices := by
            simp only [indices, List.mem_map, List.mem_range]
            exact ⟨floorPos, hFloorLt, rfl⟩
          have hFindFloorIdx : indices.find? (fun index =>
              (some rewFn).all (· == ResidentAllocator.cacheAwareRewindFunction
                (m.cacheGlobalKinds.size + frontPos) index)) =
              some (m.cacheGlobalKinds.size + floorPos) := by
            apply list_find?_unique_of_iff indices _ _ hFloorInIndices
            intro x _
            simp only [Option.all_some, beq_iff_eq, hRewEq]
            rw [cacheAwareRewindFunction_eq_iff]; exact eq_comm
          refine ⟨some (m.cacheGlobalKinds.size + floorPos), ?_, ?_, (fun h => by cases h)⟩
          · unfold rprAllocatorGlobals?
            dsimp only [Bind.bind, Option.bind, pure, guard]
            rw [hFindAlloc]
            dsimp only
            rw [hFindFrontIdx]
            dsimp only
            simp only [hFnNmFront, hFnNmSetFront, hFnNmRew, hFnNmCacheRew, hSameFront, hSameSetFront, hFindRew]
            simp only [Option.all_some, hNotPlain, Bool.false_eq_true, ↓reduceIte]
            change Option.bind (indices.find? _) _ = _
            have hFindFloorIdx' : indices.find? (fun index =>
                rewFn == ResidentAllocator.cacheAwareRewindFunction
                  (m.cacheGlobalKinds.size + frontPos) index) =
                some (m.cacheGlobalKinds.size + floorPos) := by
              simpa only [Option.all_some] using hFindFloorIdx
            rw [hFindFloorIdx']; rfl
          · intro fl hFl; cases hFl; exact ⟨floorPos, rfl, hFloorLt, hFloorNe, hFloorGlob⟩
  obtain ⟨floorOpt, hAllocG, hFloorInfo, hPlainIfNone⟩ := hAllocGlobals
  -- Check the guard conditions of `reserveRange`
  have hValIn : rprValidateInput m = .ok () := by
    unfold rprValidateInput; simp [hVal, Except.mapError]
  have hResetC : m.exports.contains ResidentPanicReport.resetName = true := by
    rw [Array.contains_iff_mem]; exact Array.mem_toList_iff.mp hResetExp
  have hExpectedAll : (#[ResidentPanicReport.appendFunction descriptor,
      ResidentPanicReport.appendBoundsFunction descriptor,
      ResidentPanicReport.resetFunction descriptor].all fun function =>
      m.functions.all fun candidate =>
        candidate.name != function.name || candidate == function) = true := by
    rw [Array.all_eq_true']
    intro f hf
    rw [Array.all_eq_true']
    intro c hc
    by_cases hEq : c.name = f.name
    · have hCF := hReportFns f (Array.mem_toList_iff.mpr hf) c (Array.mem_toList_iff.mpr hc) hEq
      simp [hCF]
    · simp [bne_iff_ne, hEq]
  have hNoTrapBool : (ResidentFallback.helperNames.any fun name =>
      m.functions.any (·.name == name)) = false := by
    cases hAny : (ResidentFallback.helperNames.any fun name => m.functions.any (·.name == name)) with
    | false => rfl
    | true =>
        have hAnyL : (ResidentFallback.helperNames.toList.any fun name =>
            m.functions.any (·.name == name)) = true := by simpa [Array.any_toList] using hAny
        obtain ⟨nm, hNm, hFns⟩ := List.any_eq_true.mp hAnyL
        have hFnsL : (m.functions.toList.any (·.name == nm)) = true := by simpa [Array.any_toList] using hFns
        obtain ⟨fn, hFn, hEq⟩ := List.any_eq_true.mp hFnsL
        exact absurd (beq_iff_eq.mp hEq) (hNoTrap nm hNm fn hFn)
  have hNoSilentLoop : (ForIn.forIn (m := Except ResidentPanicReport.Error) m.functions PUnit.unit fun function _ =>
      if ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
            (·.name == function.name) &&
          !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).contains function) = true then
        throw (ResidentPanicReport.Error.silentBounds function.name)
      else pure (ForInStep.yield PUnit.unit)) = Except.ok PUnit.unit := by
    have hBodyEq : (fun (function : Function) (_ : PUnit) =>
        (if ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
              (·.name == function.name) &&
            !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).contains function) = true then
          throw (ResidentPanicReport.Error.silentBounds function.name)
        else pure (ForInStep.yield PUnit.unit) : Except ResidentPanicReport.Error (ForInStep PUnit))) =
      (fun function _ => do
        (if ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
              (·.name == function.name) &&
            !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).contains function) = true then
          throw (ResidentPanicReport.Error.silentBounds function.name)
        else pure ())
        pure (ForInStep.yield PUnit.unit)) := by
      funext function _
      by_cases hC : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
            (·.name == function.name) &&
          !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).contains function) = true
      · simp only [hC, ↓reduceIte, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
      · simp only [hC, ↓reduceIte, Bind.bind, Except.bind, pure, Except.pure, Bool.false_eq_true]
    rw [hBodyEq, array_forIn_except_iff]
    intro a ha
    have hCondFalse : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
          (·.name == a.name) &&
        !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).contains a) = false := by
      cases hA : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any (·.name == a.name) with
      | false => rfl
      | true =>
          have hAL : ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).toList.any
              (·.name == a.name)) = true := by simpa [Array.any_toList] using hA
          obtain ⟨b, hB, hEq⟩ := List.any_eq_true.mp hAL
          have hIn := hNoSilent a ha b hB (beq_iff_eq.mp hEq).symm
          have hC : (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).contains a = true := by
            rw [Array.contains_iff_mem]; exact Array.mem_toList_iff.mp hIn
          rw [hC]; rfl
    rw [hCondFalse]; rfl
  -- Update globals (`frontier` and optional `persistentFloor`)
  let newGlob : GlobalDecl := { rprHeapStartGlobal with init := .i32 (rprU32 descriptor.finish) }
  have hGlobUpdate : ∃ newGlobs : Array GlobalDecl,
      (ForIn.forIn (m := Except ResidentPanicReport.Error) ([m.cacheGlobalKinds.size + frontPos] ++ floorOpt.toList) m.globals fun index declarations =>
        let position := index - m.cacheGlobalKinds.size
        if (declarations[position]? == some rprHeapStartGlobal) = true then
          pure (ForInStep.yield (declarations.set! position newGlob))
        else throw ResidentPanicReport.Error.unrecognizedAllocator) = Except.ok newGlobs ∧
      newGlobs.map (·.kind) = m.globals.map (·.kind) ∧
      ∀ g ∈ newGlobs.toList, g.kind.valueType = g.init.valueType := by
    have hSetKind : ∀ (gs : Array GlobalDecl) (pos : Nat),
        gs[pos]? = some rprHeapStartGlobal →
        (gs.set! pos newGlob).map (·.kind) = gs.map (·.kind) := by
      intro gs pos hG
      have hLt : pos < gs.size := by
        by_cases hL : pos < gs.size
        · exact hL
        · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hL)] at hG
      have hEq : gs[pos] = rprHeapStartGlobal := by simpa [Array.getElem?_eq_getElem hLt] using hG
      apply Array.ext (by simp [Array.set!_eq_setIfInBounds])
      intro i h1 h2
      have hILt : i < gs.size := by simpa using h2
      simp only [Array.getElem_map, Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds]
      · by_cases hI : pos = i
        · subst hI; simp [hEq, newGlob]
        · simp [hI]
      · exact hILt
    have hOrigGlobOk : ∀ g ∈ m.globals.toList, g.kind.valueType = g.init.valueType :=
      ((moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1).globalsValid
    have hSetValOk : ∀ (gs : Array GlobalDecl) (pos : Nat),
        (∀ g ∈ gs.toList, g.kind.valueType = g.init.valueType) →
        ∀ g ∈ (gs.set! pos newGlob).toList, g.kind.valueType = g.init.valueType := by
      intro gs pos hAll g hg
      obtain ⟨idx, hLt, hEq⟩ := List.mem_iff_getElem.mp hg
      rw [← hEq]
      have hLt' : idx < (gs.set! pos newGlob).size := by simpa using hLt
      have hLtG : idx < gs.size := by simpa [Array.set!_eq_setIfInBounds] using hLt'
      simp only [Array.getElem_toList, Array.set!_eq_setIfInBounds]
      rw [Array.getElem_setIfInBounds]
      by_cases hI : pos = idx
      · subst hI; simp [newGlob, rprHeapStartGlobal]; rfl
      · simp only [hI, ↓reduceIte]
        exact hAll gs[idx] (Array.getElem_mem_toList hLtG)
    have hHeapBeq : (some rprHeapStartGlobal == some rprHeapStartGlobal) = true := rfl
    cases hFO : floorOpt with
    | none =>
        refine ⟨m.globals.set! frontPos newGlob, ?_, hSetKind m.globals frontPos hFrontGlob,
          hSetValOk m.globals frontPos hOrigGlobOk⟩
        simp only [Option.toList_none, List.append_nil, List.forIn_cons, List.forIn_nil,
          Nat.add_sub_cancel_left, hFrontGlob, hHeapBeq, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
    | some fl =>
        obtain ⟨floorPos, hFlEq, hFloorLt, hFloorNe, hFloorGlob⟩ := hFloorInfo fl hFO
        subst hFlEq
        have hFloorAfter : (m.globals.set! frontPos newGlob)[floorPos]? = some rprHeapStartGlobal := by
          have hLt' : floorPos < (m.globals.set! frontPos newGlob).size := by
            simpa [Array.set!_eq_setIfInBounds] using hFloorLt
          rw [Array.getElem?_eq_getElem hLt']
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.getElem_setIfInBounds]
          simp only [Ne.symm hFloorNe, ↓reduceIte]
          simpa [Array.getElem?_eq_getElem hFloorLt] using hFloorGlob
        refine ⟨(m.globals.set! frontPos newGlob).set! floorPos newGlob, ?_,
          (hSetKind _ floorPos hFloorAfter).trans (hSetKind m.globals frontPos hFrontGlob),
          hSetValOk _ floorPos (hSetValOk m.globals frontPos hOrigGlobOk)⟩
        simp only [Option.toList_some, List.cons_append, List.nil_append, List.forIn_cons, List.forIn_nil,
          Nat.add_sub_cancel_left, hFrontGlob, hFloorAfter, hHeapBeq, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
  obtain ⟨newGlobs, hGlobsLoop, hGlobsKindEq, hGlobsOk⟩ := hGlobUpdate
  let pagesMin := (descriptor.finish + rprPageBytes - 1) / rprPageBytes
  let newFns := m.functions.map fun function =>
    if function.name == ResidentAllocator.rewindName && floorOpt.isNone then
      rprBoundedRewind descriptor function
    else function
  let final : Fir.Wasm.Module := {
    m with
    functions := newFns
    globals := newGlobs
    memory := some { ResidentRuntime.residentMemory with pagesMin := rprU32 pagesMin } }
  -- Prove `final.functions` preserves signatures, names, and runtimeOps
  have hNewFnsMeta : ∀ (i : Nat) (h1 : i < m.functions.size) (h2 : i < newFns.size),
      newFns[i].name = m.functions[i].name ∧
      newFns[i].params = m.functions[i].params ∧
      newFns[i].results = m.functions[i].results ∧
      newFns[i].locals = m.functions[i].locals := by
    intro i h1 h2
    simp only [newFns, Array.getElem_map]
    split
    · unfold rprBoundedRewind
      cases m.functions[i].params[0]? <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  have hNewFnsNames : newFns.map Function.name = m.functions.map Function.name := by
    apply Array.ext (by simp [newFns])
    intro i h1 h2
    simp only [Array.getElem_map]
    exact (hNewFnsMeta i (by simpa using h2) (by simpa [newFns] using h2)).1
  have hCheckIdxEq : final.checkIndex = m.checkIndex := by
    have hFnFoldEq : ∀ (xs : List Function) (acc : Std.HashMap Name Signature),
        (xs.map fun fn =>
          if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
            rprBoundedRewind descriptor fn
          else fn).foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature) acc =
        xs.foldl (fun calls fn => insertDeclarationCall calls fn.name fn.signature) acc := by
      intro xs
      induction xs with
      | nil => intro acc; rfl
      | cons fn rest ih =>
          intro acc
          simp only [List.map_cons, List.foldl_cons]
          have hNS : (if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
              rprBoundedRewind descriptor fn else fn).name = fn.name ∧
            (if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
              rprBoundedRewind descriptor fn else fn).signature = fn.signature := by
            split
            · unfold rprBoundedRewind Function.signature; cases fn.params[0]? with | none => exact ⟨rfl, rfl⟩ | some p => exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
          rw [hNS.1, hNS.2, ih]
    have hCallSigEq : ∀ t, final.callSignature? t = m.callSignature? t := by
      intro t
      cases t with
      | runtime op => rfl
      | declaration nm =>
          unfold Module.callSignature?
          cases hImp : m.imports.find? (·.declaration? == some nm) with
          | some imp => simp [final, hImp]
          | none =>
              have hFind : ∀ (xs : List Function),
                  ((xs.map fun fn =>
                    if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
                      rprBoundedRewind descriptor fn
                    else fn).find? (·.name == nm)).map Function.signature =
                  (xs.find? (·.name == nm)).map Function.signature := by
                intro xs
                induction xs with
                | nil => rfl
                | cons fn rest ih =>
                    simp only [List.map_cons, List.find?_cons]
                    have hNS : (if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
                        rprBoundedRewind descriptor fn else fn).name = fn.name ∧
                      (if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
                        rprBoundedRewind descriptor fn else fn).signature = fn.signature := by
                      by_cases hC : (fn.name == ResidentAllocator.rewindName && floorOpt.isNone) = true
                      · simp only [hC, ↓reduceIte]
                        unfold rprBoundedRewind Function.signature
                        cases fn.params[0]? with | none => exact ⟨rfl, rfl⟩ | some p => exact ⟨rfl, rfl⟩
                      · simp only [hC]; exact ⟨rfl, rfl⟩
                    rw [hNS.1]
                    cases hEq : (fn.name == nm)
                    · exact ih
                    · simp only [Option.map_some]; exact congrArg some hNS.2
              simpa [final, newFns, hImp, ← Array.find?_toList, Array.toList_map] using hFind m.functions.toList
    have hCacheKindsEq : final.cacheGlobalKinds = m.cacheGlobalKinds := by
      unfold Module.cacheGlobalKinds
      congr 1; funext kinds nm; rw [hCallSigEq]
    have hGlobalKindsEq : final.globalKinds = m.globalKinds := by
      unfold Module.globalKinds
      rw [hCacheKindsEq]; simp only [final, hGlobsKindEq]
    unfold Module.checkIndex
    simp only [final, hGlobalKindsEq]
    congr 1
    simp only [← Array.foldl_toList]
    simp only [newFns, Array.toList_map, Array.size_map]
    exact hFnFoldEq m.functions.toList _
  have hFinalRtOps : collectRuntimeOps newFns = collectRuntimeOps m.functions := by
    have hPreNoRt : ∀ (st : Array RuntimeOp × Std.HashSet RuntimeOp) (fn : Function),
        (rprBoundedRewind descriptor fn).body.foldl collectRuntimeOpsFrom.collectInstruction st =
        fn.body.foldl collectRuntimeOpsFrom.collectInstruction st := by
      intro st fn
      unfold rprBoundedRewind
      cases fn.params[0]? with
      | none => rfl
      | some p =>
          simp [collectRuntimeOpsFrom.collectInstruction]
    have hListEq : ∀ (xs : List Function) (st : Array RuntimeOp × Std.HashSet RuntimeOp),
        (xs.map fun fn =>
          if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
            rprBoundedRewind descriptor fn
          else fn).foldl (fun s f => f.body.foldl collectRuntimeOpsFrom.collectInstruction s) st =
        xs.foldl (fun s f => f.body.foldl collectRuntimeOpsFrom.collectInstruction s) st := by
      intro xs
      induction xs with
      | nil => intro st; rfl
      | cons fn rest ih =>
          intro st
          simp only [List.map_cons, List.foldl_cons]
          have hOne : (if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
              rprBoundedRewind descriptor fn else fn).body.foldl collectRuntimeOpsFrom.collectInstruction st =
              fn.body.foldl collectRuntimeOpsFrom.collectInstruction st := by
            split
            · exact hPreNoRt st fn
            · rfl
          rw [hOne, ih]
    unfold collectRuntimeOps collectRuntimeOpsFrom
    simp only [← Array.foldl_toList]
    simp only [newFns, Array.toList_map, Array.size_map]
    exact congrArg Prod.fst (hListEq m.functions.toList _)
  -- Prove `validateModule final = .ok ()`
  have hPagesMinLe : (rprU32 pagesMin).toNat ≤ 65536 := by
    have hP : pagesMin ≤ 65536 := by
      simp only [pagesMin, rprPageBytes]
      have hU : UInt32.size = 4294967296 := rfl
      omega
    have hMod : (rprU32 pagesMin).toNat = pagesMin % UInt32.size := by
      simp [rprU32]
    rw [hMod]
    have hU : UInt32.size = 4294967296 := rfl
    rw [Nat.mod_eq_of_lt (by omega)]; exact hP
  have hFinalShape : validateModuleShapeWithIndex final.checkIndex final = .ok () := by
    have hFacts : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
    apply (moduleShapeFacts_iff final).mpr
    refine ⟨by simpa [final, hNewFnsNames] using hFacts.fnNamesNodup,
      hFacts.closureDispatchNodup, hFacts.closureDescriptorsNodup,
      hFacts.rtOpsClosures, by
        rw [show runtimeOperationsValid final = runtimeOperationsValid m from rfl]
        simpa [final, hFinalRtOps, hCheckIdxEq] using hFacts.rtOpsCover,
      hFacts.rtOpsValid, hFacts.importPrefixValid, hFacts.importKeysNodup,
      hFacts.importNamesNodup, by simpa [final, hNewFnsNames] using hFacts.declNamesNodup,
      hFacts.exportsNodup, by simpa [final, hNewFnsNames] using hFacts.exportsInFns,
      (fun h => by simp [final] at h), ?_, hFacts.initializersNodup,
      by simpa [final, hCheckIdxEq] using hFacts.initializersValid, hGlobsOk⟩
    intro mem hMemF
    have hMemEq : mem = { ResidentRuntime.residentMemory with pagesMin := rprU32 pagesMin } :=
      Option.some.inj hMemF.symm
    subst hMemEq
    obtain ⟨_, _, hExpConf, _⟩ := hFacts.memValid ResidentRuntime.residentMemory hMem
    refine ⟨hPagesMinLe, (fun _ h => by simp [ResidentRuntime.residentMemory] at h),
      (fun en hEn => hExpConf en (by simpa [ResidentRuntime.residentMemory] using hEn)),
      (fun _ h => by simp [final, hData] at h)⟩
  have hFinalInit : validateLazyCacheInitializers final = .ok () := by
    have hV := lazyCacheInitializersValid_of_validateModule hVal
    have hEq : final.lazyCacheInitializersValid = m.lazyCacheInitializersValid := by
      unfold Module.lazyCacheInitializersValid
      congr 1; congr 1; funext decl
      -- `final.callSignature?` agrees with `m.callSignature?` (proved inside `hCheckIdxEq`, reprove in 3 lines)
      have hCS : final.callSignature? (.declaration decl) = m.callSignature? (.declaration decl) := by
        unfold Module.callSignature?
        cases hImp : m.imports.find? (·.declaration? == some decl) with
        | some imp => simp [final, hImp]
        | none =>
            have hFind : ∀ (xs : List Function),
                ((xs.map fun fn =>
                  if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
                    rprBoundedRewind descriptor fn
                  else fn).find? (·.name == decl)).map Function.signature =
                (xs.find? (·.name == decl)).map Function.signature := by
              intro xs
              induction xs with
              | nil => rfl
              | cons fn rest ih =>
                  simp only [List.map_cons, List.find?_cons]
                  have hNS : (if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
                      rprBoundedRewind descriptor fn else fn).name = fn.name ∧
                    (if fn.name == ResidentAllocator.rewindName && floorOpt.isNone then
                      rprBoundedRewind descriptor fn else fn).signature = fn.signature := by
                    by_cases hC : (fn.name == ResidentAllocator.rewindName && floorOpt.isNone) = true
                    · simp only [hC, ↓reduceIte]
                      unfold rprBoundedRewind Function.signature
                      cases fn.params[0]? with | none => exact ⟨rfl, rfl⟩ | some p => exact ⟨rfl, rfl⟩
                    · simp only [hC]; exact ⟨rfl, rfl⟩
                  rw [hNS.1]
                  cases hEq : (fn.name == decl)
                  · exact ih
                  · simp only [Option.map_some]; exact congrArg some hNS.2
            simpa [final, newFns, hImp, ← Array.find?_toList, Array.toList_map] using hFind m.functions.toList
      rw [hCS]
    unfold validateLazyCacheInitializers
    rw [hEq, hV]; rfl
  have hFinalFns : final.functions.forM (validateFunctionWithIndex final.checkIndex final) = .ok () := by
    have hEach : ∀ fn ∈ newFns.toList, validateFunction final fn = .ok () := by
      intro fn hMem
      simp only [newFns, Array.toList_map, List.mem_map] at hMem
      obtain ⟨orig, hOrigMem, rfl⟩ := hMem
      have hOrigVal : validateFunction m orig = .ok () :=
        validateFunction_ok_of_validateModule m orig hVal hOrigMem
      have hTransfer : ∀ f, validateFunction m f = .ok () → validateFunction final f = .ok () := by
        intro f hf
        have hV : validateFunctionWithIndex m.checkIndex m f = .ok () := hf
        change validateFunctionWithIndex final.checkIndex final f = .ok ()
        rw [hCheckIdxEq]
        unfold validateFunctionWithIndex at hV ⊢
        simp only [Bind.bind, Except.bind] at hV ⊢
        cases hLD : firstDuplicateIndexed? ((f.params ++ f.locals).map (·.fst)) with
        | some _ => rw [hLD] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
        | none =>
            rw [hLD] at hV; dsimp only at hV ⊢
            cases hLab : firstDuplicateIndexed? (collectLabels f.body).toArray with
            | some _ => rw [hLab] at hV; simp [throw, throwThe, MonadExceptOf.throw] at hV
            | none =>
                rw [hLab] at hV; dsimp only at hV ⊢
                cases hC : checkInstructions (validationContext m.checkIndex m f) (some []) f.body with
                | error _ => rw [hC] at hV; cases hV
                | ok flow =>
                    have hC2 := checkInstructions_mono
                      (ctx1 := validationContext m.checkIndex m f)
                      (ctx2 := validationContext m.checkIndex final f)
                      rfl ⟨rfl, rfl⟩ rfl
                      (fun _ => by simp [validationContext, final]) (fun _ _ h => h) (fun _ _ h => h) hC
                    rw [hC] at hV; rw [hC2]; exact hV
      by_cases hCond : (orig.name == ResidentAllocator.rewindName && floorOpt.isNone) = true
      · simp only [hCond, ↓reduceIte]
        have hCondParts := Bool.and_eq_true_iff.mp hCond
        have hRewNm : orig.name = ResidentAllocator.rewindName := beq_iff_eq.mp hCondParts.1
        have hFloorNone : floorOpt = none := Option.isNone_iff_eq_none.mp hCondParts.2
        have hParam0 : ∀ addr k, orig.params[0]? = some (addr, k) → k.valueType = .i32 := by
          have hFindSome : m.functions.find? (·.name == ResidentAllocator.rewindName) = some orig := by
            have hFactsM : ModuleShapeFacts m := (moduleShapeFacts_iff m).mp (ecValidateModuleParts hVal).1
            have hNd : (m.functions.map (·.name)).toList.Nodup :=
              firstDuplicateIndexed?_none_nodup _ hFactsM.fnNamesNodup
            rw [← Array.find?_toList]
            cases hF : m.functions.toList.find? (·.name == ResidentAllocator.rewindName) with
            | none =>
                have hFalse := List.find?_eq_none.mp hF orig hOrigMem
                simp [hRewNm] at hFalse
            | some g =>
                have hGMem := List.mem_of_find?_eq_some hF
                have hGNm : g.name = ResidentAllocator.rewindName :=
                  beq_iff_eq.mp (List.find?_some (p := fun x : Function => x.name == ResidentAllocator.rewindName) hF)
                have hEq := fn_eq_of_name_eq_of_nodup hNd
                  (Array.mem_toList_iff.mp hGMem) (Array.mem_toList_iff.mp hOrigMem) (hGNm.trans hRewNm.symm)
                rw [hEq]
          have hOrigRew := hPlainIfNone hFloorNone orig hFindSome
          intro addr k hp
          rw [hOrigRew] at hp
          simp [ResidentAllocator.rewindFunction] at hp
          rcases hp with ⟨_, rfl⟩; rfl
        exact hTransfer _ (validateFunction_boundedRewind m descriptor orig hOrigVal hParam0)
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        exact hTransfer orig hOrigVal
    have hGo : ∀ (xs : List Function),
        (∀ fn ∈ xs, validateFunctionWithIndex final.checkIndex final fn = .ok ()) →
        xs.foldlM (fun _ fn => validateFunctionWithIndex final.checkIndex final fn) PUnit.unit = .ok PUnit.unit := by
      intro xs hX
      induction xs with
      | nil => rfl
      | cons a tl ih =>
          rw [List.foldlM_cons, hX a List.mem_cons_self]
          exact ih (fun g hg => hX g (List.mem_cons_of_mem _ hg))
    simpa [final, Array.forM, Array.foldlM_toList] using hGo newFns.toList hEach
  have hFinalVal : validateModule final = .ok () := by
    unfold validateModule
    simp only [Bind.bind, Except.bind, hFinalShape, hFinalInit]
    exact hFinalFns
  have hFinalOut : rprValidateOutput final = .ok final := by
    unfold rprValidateOutput; simp [hFinalVal, Except.mapError, Except.map]
  have hReserveEq : ResidentPanicReport.reserveRange descriptor m = .ok final := by
    unfold ResidentPanicReport.reserveRange
    simp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
      hValIn, hNoRt, Array.any_empty, Bool.false_eq_true, ↓reduceIte,
      hMem, hData, List.zipIdx_nil, hResetC, hExpectedAll, Bool.and_self,
      hNoTrapBool, hAllocG]
    have hMemBeq : (some ResidentRuntime.residentMemory == some ResidentRuntime.residentMemory) = true := rfl
    have hNoSilentLoop' : (ForIn.forIn (m := Except ResidentPanicReport.Error) m.functions PUnit.unit fun function _ =>
        if ((ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).any
              (·.name == function.name) &&
            !(ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName)).contains function) = true then
          Except.error (ResidentPanicReport.Error.silentBounds function.name)
        else Except.ok (ForInStep.yield PUnit.unit)) = Except.ok PUnit.unit := by
      simpa [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] using hNoSilentLoop
    have hGlobsLoop' : (ForIn.forIn (m := Except ResidentPanicReport.Error)
        ([m.cacheGlobalKinds.size + frontPos] ++ floorOpt.toList) m.globals fun index declarations =>
        if (declarations[index - m.cacheGlobalKinds.size]? == some rprHeapStartGlobal) = true then
          Except.ok (ForInStep.yield (declarations.set! (index - m.cacheGlobalKinds.size) newGlob))
        else Except.error ResidentPanicReport.Error.unrecognizedAllocator) = Except.ok newGlobs := by
      simpa [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] using hGlobsLoop
    dsimp only [newGlob] at hGlobsLoop'
    simp only [hMemBeq, ↓reduceIte, List.forIn_nil, pure, Except.pure, hNoSilentLoop', hGlobsLoop']
    dsimp only [final, newFns, pagesMin] at hFinalOut ⊢
    simp only [hNoRt, hData] at hFinalOut ⊢
    exact hFinalOut
  exact ⟨final, hReserveEq, hFinalVal, rfl, rfl, rfl, rfl, hNewFnsNames, rfl⟩

/-- When no silent array bounds functions are present in `m.functions`,
`ResidentPanicReport.installBounds descriptor m` is the exact identity. -/
theorem installBounds_eq_self_of_no_array_bounds
    (descriptor : ResidentPanicReport.Descriptor) (m : Fir.Wasm.Module)
    (hNoArr : ∀ fn ∈ m.functions.toList,
      ∀ b ∈ (ResidentArray.boundsFunctions none).toList, fn ≠ b) :
    ResidentPanicReport.installBounds descriptor m = m := by
  unfold ResidentPanicReport.installBounds
  have hMapEq : (m.functions.map fun function =>
      match (ResidentArray.boundsFunctions.zip
          (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
          (·.1 == function) with
      | some (_, reporting) => reporting
      | none => function) = m.functions := by
    apply Array.ext (by simp)
    intro i h1 h2
    simp only [Array.getElem_map]
    have hNone : ((ResidentArray.boundsFunctions.zip
        (ResidentArray.boundsFunctions (some ResidentPanicReport.appendBoundsName))).find?
        (·.1 == m.functions[i])) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro p hp
      have hP1 : p.1 ∈ (ResidentArray.boundsFunctions none).toList := by
        have hM := List.of_mem_zip (by simpa [Array.toList_zip] using hp)
        exact hM.1
      have hNe := hNoArr m.functions[i] (Array.getElem_mem_toList h2) p.1 hP1
      simp [beq_iff_eq, Ne.symm hNe]
    rw [hNone]
  dsimp only
  split
  · rfl
  · rename_i hNe
    exact absurd (beq_iff_eq.mpr hMapEq) hNe


end Fir.Compiler.LinkCoverageGeneral
