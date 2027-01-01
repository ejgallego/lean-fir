import Verso
import VersoManual
import VersoBlueprint
import FirBlueprint.Chapters.Counterexamples
import Fir.LeanIR.Spec
import Fir.Compiler.Contract
import Fir.Compiler.Simulation.Ranked
import Fir.Compiler.GeneralCoverage
import Fir.Compiler.RoutedCoverage
import Fir.Compiler.EncodeCoverage
import Fir.Compiler.LinkCoverage
import Fir.Compiler.LinkCoverageGeneral
import Fir.Wasm.LowerInversion
import Fir.Compiler.HeapHeadroom
import Fir.Compiler.HeapResult
import Fir.Compiler.DirectResult
import Fir.Compiler.CacheCalls
import Fir.Compiler.CacheArity
import Fir.Compiler.EmptyStart
import Fir.Compiler.HeapBoxes
import Fir.Compiler.HeapConstructors
import Fir.Compiler.HeapPartialApply
import Fir.Compiler.PrimitiveString
import Fir.Compiler.LeafPrimitives
import Fir.Compiler.PrimitiveTable
import Fir.Compiler.PrimitiveHeap
import Fir.Compiler.PrimitiveHost
import Fir.Compiler.LiveBoundary
import Fir.Wasm.Concrete.SpecHeapRead
import FirTalos.Binary.CompilerImports
import FirTalos.Binary.CompilerExports
import FirTalos.Binary.CompiledDecode
import FirTalos.Binary.CompiledTransport
import FirTalos.Binary.CompiledAbi
import FirTalos.Binary.HelperExports
import FirTalos.Binary.CompiledEntry
import FirTalos.HostedBackend
import FirTalos.HostedSteps
import FirTalos.HostedAllocation
import FirTalos.HostedAllocateStep
import FirTalos.HostedBindings
import FirTalos.HostedConstants
import FirTalos.HostedConstructors
import FirTalos.HostedReads
import FirTalos.HostedTrace
import FirTalos.HostedContinuation
import FirTalos.HostedReturn
import FirTalos.HostedEntry
import FirTalos.HostedScalarPrefix
import FirTalos.HostedScalarModule
import FirTalos.HostedScalarNullary
import FirTalos.HostedNullaryContract
import FirTalos.HostedDirect
import FirTalos.HostedAdapterCoverage
import FirTalos.HostedBoxes
import FirTalos.HostedRuntimeLaws
import FirTalos.HostedExecution
import FirTalos.HostedCacheState
import FirTalos.HostedSlotted
import FirTalos.HostedModel
import FirTalos.HostedVoidEntry
import FirTalos.HostedUnslottedLazy
import FirTalos.HostedSimpleGround
import FirTalos.HostedWideContract
import FirTalos.Binary.LinkerGlobals
import FirTalos.Binary.MarkerLoopRuns
import FirTalos.Binary.ClosureEntry
import FirTalos.Binary.JointAll
import FirTalos.Binary.JointTheorem
import FirTalos.Binary.JointCorrect
import FirTalos.Binary.JointCheck
import FirTalos.Binary.SignatureGaps
import FirTalos.Binary.MainTheorem
import FirTalos.ReturnShape
import FirTalos.HostedReturnTypes
import FirTalos.HostedReturnInterface
import FirTalos.HostedReturnValidator
import FirTalos.HostedReturnCoverage
import FirTalos.HostedScalarCoverage
import FirTalos.HostedReadContract
import FirTalos.HostedReadResolver
import FirTalos.HostedReadModule
import FirTalos.HostedOracleBridge
import FirTalos.HostedOracleRelated
import FirTalos.HostedOracleTraps
import FirTalos.HostedImportSequence
import FirTalos.HostedIncrement
import FirTalos.HostedCases
import FirTalos.HostedCaseDefault
import FirTalos.HostedCaseParameter
import FirTalos.HostedCaseLowering
import FirTalos.HostedCaseContract
import FirTalos.HostedOperands
import FirTalos.HostedSegments
import FirTalos.Simulation
import Fir.Wasm.Bits32
import Fir.Wasm.Concrete.ReferenceCountCorrectness
import FirTalos.ConcreteResidentRelease
import FirTalos.VerticalSliceBits32
import FirTalos.ControlReusePreservedScalar

open Verso.Genre Verso.Genre.Manual Informal
open Verso.Genre.Manual.InlineLean

set_option verso.blueprint.autoDeps true

#doc (Manual) "Track A: Executable typing and revised source semantics" =>

:::definition "typed-impure-program-checker" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.TypedImpureProgram, Fir.LeanIR.Spec.checkTypedImpureProgram, Fir.LeanIR.Spec.checkTypedImpureProgram_sound, Fir.LeanIR.Spec.Module.WF, Fir.LeanIR.Spec.checkModule, Fir.LeanIR.Spec.checkModule_sound")
Module-level `TypedImpureProgram` and `Module.WF` paired with sound executable
checkers (`checkTypedImpureProgram`, `checkModule`) verified on 443/443 corpus
captures and 23,612/23,612 declarations across 130 Lean/Std modules at both
`bits32` and `bits64`: finite 12-way `ImpureType.ofExpr?`, lexical non-recursive
`jp`, raw `reset`/`reuse` rejected, saturated `.fap`, boxed-ABI `.pap`,
non-empty `.fvar`, justified `persistent` RC flags, normalized `cases`,
heap-only `isShared`, and `ObjectLayoutLimits.leanC`.
:::

:::theorem "v2-step-accounting" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.step_ownership, Fir.LeanIR.Spec.step_preserves, Fir.LeanIR.Spec.external_let_preserves, Fir.LeanIR.Spec.publicBehavior, Fir.LeanIR.Spec.publicBehavior_reacts, Fir.LeanIR.Spec.publicBehavior_silent")
Conditional step-accounting and public-behavior projection proved at both
`bits32` and `bits64` (Track A2/A2.1): given `Module.WF`, admissible leaf
external oracles (including borrowed array reads and mandatory out-of-bounds
reports), pre-ownership, and local share-transfer permissions (`StepUse`),
every nonterminal `step` preserves `Ownership` and `HeapWF` (without post-step
RC, acyclicity, or globals premises), and `publicBehavior` projects infinite
private-primitive loops to `silentDiverges`.
:::

:::theorem "v2-source-execution" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.Executes, Fir.LeanIR.Spec.runs_total, Fir.LeanIR.Spec.executes_unique")
Total operational run-to-`Behavior` semantics for `Fir.LeanIR.Spec` (Track A3):
for every module, word size, fixed exclusivity policy, external oracle, entry,
arguments, and empty-trace runtime, `executes_unique` proves existence and
uniqueness of the public `Fir.Compiler.Behavior` (covering returns, refusals,
`goesWrong`, reactive infinite streams, and hidden private loops projected to
`silentDiverges`), ready for `ArtifactRefines.SourceBehaves`.
:::

:::theorem "v2-ownership-soundness" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.WellOwned, Fir.LeanIR.Spec.Instruction.progress, Fir.LeanIR.Spec.Guided.stepUse, Fir.LeanIR.Spec.WellOwned.guided, Fir.LeanIR.Spec.WellOwned.safe")
Code-and-environment-indexed live ownership soundness (Track A3): given
`Module.WF`, an admissible leaf oracle, initial ownership, and a `WellOwned`
control invariant over the covered instruction forms, `WellOwned.safe` and
`Guided.stepUse` discharge both progress and `StepUse`/`HeapWF` safety
unconditionally along the execution path.
:::

:::theorem "v2-ownership-checker" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.checkOwnership, Fir.LeanIR.Spec.checkOwnership_sound, Fir.LeanIR.Spec.source_preservation, Fir.LeanIR.Spec.checked_executes")
The strict checker constructs the control invariant. Given `EntryArgs`,
`Owned` at the start with host-held shares `base`, and an admissible leaf
oracle, `source_preservation` and `checked_executes` yield step permissions
and a unique safe public behavior.
:::

:::theorem "v2-source-preservation" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.checkTier1Ownership, Fir.LeanIR.Spec.Preserved, Fir.LeanIR.Spec.tier1_preservation, Fir.LeanIR.Spec.tier1_safe, Fir.LeanIR.Spec.RC.Report, Fir.LeanIR.Spec.RC.reports")
For every entry accepted by `checkTier1Ownership`, supply canonical entry
arguments, initial ownership and an admissible oracle. For any exclusivity
policy, `tier1_preservation` gives one sequence of ownership cuts for the
whole run. Each reachable state is owned, every continuing step has
`StepUse`, and a step to `goesWrong` implies a `ShapeGuard` at that state.
Ruling out those guards gives `tier1_safe`. The producer still owes the
data-shape facts, including exact constructor arity for erased `del`.

A call of `panicCore` is an ordinary step (`RC.reports`): it consumes the
message and returns the default with a share of its own. A message that is no
live string is a `ShapeGuard`. The check rejects a `del` of an object whose
number of fields it does not know.
:::

:::theorem "v2-ownership-loans" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.RC.Anchored, Fir.LeanIR.Spec.RC.Here, Fir.LeanIR.Spec.RC.Body, Fir.LeanIR.Spec.RC.steady_anchored, Fir.LeanIR.Spec.RC.Stack.lift, Fir.LeanIR.Spec.RC.lend, Fir.LeanIR.Spec.RC.openField, Fir.LeanIR.Spec.RC.storeField, Fir.LeanIR.Spec.RC.delete, Fir.LeanIR.Spec.RC.passToken, Fir.LeanIR.Spec.RC.jumpConstant")
One invariant for a function body (`Body`, with `Here` for the current state)
covers borrowed values, open fields and calls. Every borrowed location has a
path from a held share through fields that are not open (`Anchored`).
`steady_anchored` keeps the loans of a step from facts that the checker
records about names, and `Stack.lift` keeps the loans of the callers.

Rules for single instructions build on it: a borrowed result of an import
(`lend`), taking a field out of an exclusive object and storing it back
(`openField`, `storeField`), freeing an object with a known number of fields
(`delete`), and passing a reset token or a constant to a join point
(`passToken`, `jumpConstant`).
:::

:::theorem "v2-ownership-closure-rules" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.applyClosure_outcome, Fir.LeanIR.Spec.RC.PendingClosures, Fir.LeanIR.Spec.RC.closure_rules")
Ownership judgement rules for partial application and closure application
(`OwnershipClosure`): `applyClosure_outcome` classifies partial, exact, and
excess closure application at `.apply`, while `PendingClosures` and
`closure_rules` track shares held in pending application stacks across
recursive closure entries.
:::

:::theorem "v2-ownership-closures" (parent := "frontier") (owner := "semantics") (lean := "Fir.LeanIR.Spec.checkTier1Closures, Fir.LeanIR.Spec.checkTier1Closures_of_ownership, Fir.LeanIR.Spec.closures_preservation, Fir.LeanIR.Spec.checkTier1Wide, Fir.LeanIR.Spec.checkTier1Wide_of_closures, Fir.LeanIR.Spec.wide_preservation, Fir.LeanIR.Spec.checkTier1Erased, Fir.LeanIR.Spec.checkTier1Erased_of_wide, Fir.LeanIR.Spec.erased_preservation")
Extended Tier 1 ownership checkers (`OwnershipCheck`): `checkTier1Closures`
extends `checkTier1Ownership` to bodies building and applying closures
(`closures_preservation`); `checkTier1Wide` uses case-scrutinee representations
in wider checks (`wide_preservation`); and `checkTier1Erased` permits passing
local values at erased parameters (`erased_preservation`), all proved
parametrically at `bits32` and `bits64`.
:::
